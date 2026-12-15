//! Compile static initializers. Offsets here are measured from the start of
//! storage, before adding the tag used by a GOAL reference.
use super::*;
use crate::ir::DataLink;
use crate::type_system::{
    BASIC_TAG_OFFSET, BitFieldType, OBJECT_METHOD_COUNT, PAIR_TAG_OFFSET, POINTER_SIZE, Type,
};

#[derive(Clone, Copy)]
struct Destination {
    offset: u32,
    ty: TypeSpecId,
    inline: bool,
    array: Option<Array>,
}

impl Destination {
    fn scalar(ty: TypeSpecId, offset: u32) -> Self {
        Self {
            offset,
            ty,
            inline: false,
            array: None,
        }
    }
}

struct ArrayInitializer {
    element: TypeSpecId,
    length: u32,
    capacity: u32,
    items: ListIterator,
}

impl StaticData {
    fn new(segment: usize, tag: u8, size: u32, form: Object) -> Result<Self, Error> {
        // Object file pointers have 24 bits of segment offset.
        if size >= 1 << 24 {
            return Err(form.err("static object too large"));
        }
        Ok(Self {
            segment,
            tag,
            bytes: vec![0; size as usize],
            links: Vec::new(),
        })
    }

    fn write(&mut self, offset: u32, bytes: &[u8], form: Object) -> Result<(), Error> {
        let start = offset as usize;
        self.bytes
            .get_mut(start..start + bytes.len())
            .ok_or_else(|| form.err("initializer exceeds field storage"))?
            .copy_from_slice(bytes);
        Ok(())
    }

    fn link(&mut self, offset: u32, link: DataLink, form: Object) -> Result<(), Error> {
        if offset + 4 > self.bytes.len() as u32 {
            return Err(form.err("link exceeds static object storage"));
        }
        self.links.push((offset, link));
        Ok(())
    }
}

fn type_link(ty: &Type, form: Object) -> Result<DataLink, Error> {
    if ty.methods.len() >= 128 {
        return Err(form.err("too many methods for a type link"));
    }
    Ok(DataLink::Type(ty.name, ty.methods.len() as u8))
}

impl FileCompiler<'_> {
    pub(super) fn constant_value(&mut self, form: Object) -> Result<Val, Error> {
        let prev = std::mem::replace(&mut self.emit_enabled, false);
        let value = self.compile_form(form, false);
        self.emit_enabled = prev;
        value
    }

    fn data_segment(&self) -> usize {
        match self.current.function.segment {
            TOP_LEVEL_SEGMENT => MAIN_SEGMENT,
            segment => segment,
        }
    }

    pub(super) fn new_static(
        &mut self,
        name: SymId,
        args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        // A bit-field constructor in ordinary code can have runtime operands.
        if let Some(ty) = self.defs.try_lookup_type(name, form.span_e()?)
            && let TypeKind::BitField(bits) = &ty.kind
        {
            let bits = bits.clone();
            let spec = self.specs.simple(name);
            return self.static_bits(spec, &bits, args, form);
        }
        self.new_static_reference(name, args, form)
    }

    fn new_static_reference(
        &mut self,
        name: SymId,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let segment = self.data_segment();
        let ty = self.specs.simple(name);
        let data = match name {
            sym!("array") | sym!("inline-array") => return self.static_array(name, args, form),
            sym!("pair") => {
                let [car, cdr] = args.collect_exact(&self.goos.heap)?;
                let mut data = StaticData::new(segment, PAIR_TAG_OFFSET, 8, form)?;
                let object = self.specs.simple(self.goos.st.intern("object"));
                self.compile_static(&mut data, Destination::scalar(object, 0), car)?;
                self.compile_static(&mut data, Destination::scalar(object, 4), cdr)?;
                data
            }
            sym!("string") => {
                let [arg] = args.collect_exact(&self.goos.heap)?;
                self.expand_static(arg, |this, arg| this.string_data(arg.str_e()?, arg))?
            }
            _ => {
                let info = self.defs.lookup_type(&self.goos.st, name, form.span_e()?)?;
                let TypeKind::Structure(layout) = &info.kind else {
                    return Err(form.err("expected a structure type"));
                };
                let mut data = StaticData::new(segment, layout.tag_offset, layout.size, form)?;
                self.static_structure(&mut data, 0, name, args, form, false)?;
                data
            }
        };
        Ok(Val::new(ty, ValKind::Static(Box::new(data))))
    }

    fn static_structure(
        &mut self,
        data: &mut StaticData,
        base: u32,
        name: SymId,
        mut args: ListIterator,
        form: Object,
        inline: bool,
    ) -> Result<u32, Error> {
        let ty = self.defs.lookup_type(&self.goos.st, name, form.span_e()?)?;
        let TypeKind::Structure(layout) = &ty.kind else {
            return Err(form.err("expected a structure type"));
        };
        let mut used = Vec::new();
        if layout.tag_offset == BASIC_TAG_OFFSET {
            data.link(base, type_link(ty, form)?, form)?;
            used.push(base..base + 4);
        }
        let size = layout.size;
        let fields = layout.fields.clone();
        while let Some(key) = args.next(&self.goos.heap) {
            let key = key?;
            let field_name = key
                .keyword(&self.goos.st)
                .ok_or_else(|| key.err("expected a :field name"))?;
            let id = SymId::new(field_name);
            let field = fields.iter().find(|f| f.name == id).ok_or_else(|| {
                key.err(format!("unknown field {} in {}", field_name, self.goos.st.lookup(name)))
            })?;
            if inline && field.array == Some(Array::Dynamic) {
                return Err(key.err("cannot extend an inline structure"));
            }
            let mut arg = args.next_e(&self.goos.heap)?;
            arg.span = arg.span.or(form.span);
            let dest = Destination {
                offset: base + field.offset,
                ty: field.ty,
                inline: field.inline,
                array: field.array,
            };
            let size = self.compile_static(data, dest, arg)?;
            let end = dest.offset + size;
            if used.iter().any(|r| dest.offset < r.end && r.start < end) {
                return Err(key.err("overlapping static field initializers"));
            }
            used.push(dest.offset..end);
        }
        Ok(size)
    }

    // Keep expansion and diagnostics in the same scope as the initializer.
    fn expand_static<T>(
        &mut self,
        mut form: Object,
        compile: impl FnOnce(&mut Self, Object) -> Result<T, Error>,
    ) -> Result<T, Error> {
        form.span = form.span.or(self.macro_site);
        let at = form.span_e()?;
        if let Value::Pair(id) = form.value {
            let pair = self.goos.heap.pairs.get(id);
            if let Ok(op) = pair.car.symi_e()
                && let Some(id) = self.defs.try_lookup_macro(op, at)
            {
                return self.compile_macro(id, op, pair.cdr, at, |this, expanded| {
                    this.expand_static(expanded, compile)
                });
            }
        }
        if self.depth >= 64 {
            return Err(form.err("compilation depth limit exceeded"));
        }
        self.depth += 1;
        let result = if let Value::Symbol(Symbol::Interned(name)) = form.value
            && !matches!(name, sym!("#t") | sym!("#f"))
            && let Some(value) = self.defs.try_lookup_constant(name, at)
        {
            self.expand_static(value, compile)
        } else {
            compile(self, form)
        };
        self.depth -= 1;
        result
    }

    /// Write one initializer and return the space occupied by its destination.
    fn compile_static(
        &mut self,
        data: &mut StaticData,
        dest: Destination,
        form: Object,
    ) -> Result<u32, Error> {
        if dest.array.is_none()
            && !dest.inline
            && let Some(v) = self.value_type(dest.ty, form)?
            && (v.integer || v.fpr)
        {
            let value = self.constant_value(form)?;
            let bits = constant_bits(&value, v, 8 * u32::from(v.size), form)?;
            data.write(dest.offset, &bits.to_le_bytes()[..v.size as usize], form)?;
            return Ok(v.size.into());
        }
        self.expand_static(form, |this, form| {
            if dest.inline || dest.array.is_some() {
                return this.compile_inline(data, dest, form);
            }
            let value = this.static_reference(form)?;
            this.write_reference(data, dest.offset, dest.ty, value, form)?;
            Ok(POINTER_SIZE.into())
        })
    }

    fn compile_inline(
        &mut self,
        data: &mut StaticData,
        dest: Destination,
        form: Object,
    ) -> Result<u32, Error> {
        let mut args = it(form);
        if args.next_e(&self.goos.heap)?.symi_e()? != sym!("new") {
            return Err(form.err("expected a static initializer"));
        }
        let name = self.static_new_args(&mut args)?;
        let Some(count) = dest.array else {
            if self.specs.get(dest.ty).base != name {
                return Err(form.err("inline initializer must have the exact field type"));
            }
            return self.static_structure(data, dest.offset, name, args, form, true);
        };

        if !matches!(name, sym!("array") | sym!("inline-array")) {
            return Err(form.err("expected a static array"));
        }
        let init = self.array_initializer(args, form)?;
        if init.element != dest.ty {
            return Err(form.err("array element type does not match field"));
        }
        let capacity = match count {
            Array::Constant(n) if init.capacity > n => {
                return Err(form.err("array capacity exceeds field size"));
            }
            Array::Constant(n) => n,
            Array::Dynamic => init.capacity,
        };
        let layout = self.field_layout(dest.ty, dest.inline, form)?;
        let size = layout.storage_size(Some(Array::Constant(capacity)), form)?;
        if count == Array::Dynamic {
            let end = dest
                .offset
                .checked_add(size)
                .filter(|&n| n < 1 << 24)
                .ok_or_else(|| form.err("static field too large"))?;
            if end as usize > data.bytes.len() {
                data.bytes.resize(end as usize, 0);
            }
        }
        self.write_elements(data, dest.offset, init, dest.inline, layout.stride, form)?;
        Ok(size)
    }

    fn static_new_args(&self, args: &mut ListIterator) -> Result<SymId, Error> {
        let (heap, _, name) = self.new_args(args)?;
        if self.quoted_symbol(heap) != Some(sym!("static")) {
            return Err(heap.err("expected 'static allocation"));
        }
        Ok(name)
    }

    fn static_reference(&mut self, form: Object) -> Result<Val, Error> {
        match form.value {
            Value::String(id) => Ok(self.simple_val("string", ValKind::String(id))),
            Value::Symbol(Symbol::Interned(name)) => {
                if matches!(name, sym!("#t") | sym!("#f")) {
                    return Ok(self.simple_val("symbol", ValKind::Symbol(name)));
                }
                let ty = self
                    .defs
                    .lookup_global(&self.goos.st, name, form.span_e()?)?;
                Ok(Val::new(ty, ValKind::Global(name)))
            }
            Value::Pair(_) => {
                let mut args = it(form);
                let head = args.next_e(&self.goos.heap)?;
                match head.symi_e()? {
                    sym!("new") => {
                        let name = self.static_new_args(&mut args)?;
                        self.new_static_reference(name, args, form)
                    }
                    sym!("quote") => self.compile_quote(args),
                    sym!("lambda") => self.compile_lambda(args),
                    sym!("the") => {
                        let [spec, arg] = args.collect_exact(&self.goos.heap)?;
                        let ty = self.parse_typespec(spec)?;
                        let value = self.expand_static(arg, Self::static_reference)?;
                        Ok(Val::new(ty, value.kind))
                    }
                    _ => Err(head.err("unsupported static initializer")),
                }
            }
            _ => Err(form.err("expected a static reference")),
        }
    }

    fn write_reference(
        &mut self,
        data: &mut StaticData,
        offset: u32,
        expected: TypeSpecId,
        value: Val,
        form: Object,
    ) -> Result<(), Error> {
        let at = form.span_e()?;
        let mut actual = value.ty;
        let link = match value.kind {
            ValKind::Lambda(lambda) => {
                let (id, signature) = self.lower_lambda(*lambda, form)?;
                actual = signature;
                DataLink::Pointer(Address::Function(id))
            }
            ValKind::Symbol(id) => DataLink::Symbol(id),
            ValKind::EmptyList => DataLink::Symbol(self.goos.st.intern("_empty_")),
            ValKind::Global(id) if self.specs.get(actual).base == sym!("type") => {
                let ty = self.defs.lookup_type(&self.goos.st, id, at)?;
                type_link(ty, form)?
            }
            ValKind::Static(_) | ValKind::String(_) => {
                DataLink::Pointer(Address::Data(self.static_id(value, form)?))
            }
            _ => return Err(form.err("expected a static reference")),
        };
        if !matches!(link, DataLink::Symbol(sym!("#f")))
            && !self.typespec_matches(expected, actual, at)?
        {
            return Err(form.err(format!(
                "expected {}, got {}",
                self.specs.format(expected, &self.goos.st),
                self.specs.format(actual, &self.goos.st)
            )));
        }
        data.link(offset, link, form)
    }

    // Literal strings are shared by segment. An explicit new gets its own storage.
    fn string_data(
        &mut self,
        id: crate::scheme_object::StringId,
        form: Object,
    ) -> Result<StaticData, Error> {
        let text = self.goos.heap.strings.get(id);
        let mut data =
            StaticData::new(self.data_segment(), BASIC_TAG_OFFSET, 9 + text.len() as u32, form)?;
        data.link(0, DataLink::Type(self.goos.st.intern("string"), OBJECT_METHOD_COUNT), form)?;
        data.write(4, &(text.len() as u32).to_le_bytes(), form)?;
        data.write(8, text.as_bytes(), form)?;
        Ok(data)
    }

    pub(super) fn static_id(&mut self, value: Val, form: Object) -> Result<usize, Error> {
        let segment = self.data_segment();
        let data = match value.kind {
            ValKind::Static(obj) => *obj,
            ValKind::String(id) => {
                let text = self.goos.heap.strings.get(id);
                let key = (segment, text.clone());
                if let Some(&id) = self.strings.get(&key) {
                    return Ok(id);
                }
                self.strings.insert(key, self.objects.len());
                self.string_data(id, form)?
            }
            _ => unreachable!(),
        };
        let id = self.objects.len();
        self.objects.push(data);
        Ok(id)
    }

    fn array_initializer(
        &mut self,
        mut args: ListIterator,
        form: Object,
    ) -> Result<ArrayInitializer, Error> {
        let mut content = args.next_e(&self.goos.heap)?;
        if let Ok([quote, ty]) = it(content).collect_exact(&self.goos.heap)
            && quote.symi_e().ok() == Some(sym!("quote"))
        {
            content = ty;
        }
        content.span = content.span.or(form.span);
        let element = self.parse_typespec(content)?;
        let minimum = self.constant_u32(args.next_e(&self.goos.heap)?)?;
        let mut items = it(args.p);
        let mut length = 0;
        while let Some(item) = items.next(&self.goos.heap) {
            item?;
            length += 1;
        }
        Ok(ArrayInitializer {
            element,
            length,
            capacity: minimum.max(length),
            items: args,
        })
    }

    fn static_array(
        &mut self,
        name: SymId,
        args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let array = self.array_initializer(args, form)?;
        let ty = self.specs.intern(name, &[array.element], None);
        let unboxed = name == sym!("inline-array");
        let at = form.span_e()?;
        let segment = self.data_segment();
        let element = self.specs.get(array.element).base;
        let content = self.defs.lookup_type(&self.goos.st, element, at)?;
        let inline = unboxed && matches!(content.kind, TypeKind::Structure(_));
        let tag = match &content.kind {
            TypeKind::Structure(s) if inline => s.tag_offset,
            _ => 0,
        };
        let content_link = type_link(content, form)?;
        let layout = self.field_layout(array.element, inline, form)?;
        let size = layout.storage_size(Some(Array::Constant(array.capacity)), form)?;
        let (mut data, start) = if unboxed {
            (StaticData::new(segment, tag, size, form)?, 0)
        } else {
            let ty = self.defs.lookup_type(&self.goos.st, sym!("array"), at)?;
            let TypeKind::Structure(s) = &ty.kind else {
                return Err(form.err("expected array structure"));
            };
            let field = |name| {
                s.fields
                    .iter()
                    .find(|f| f.name == name)
                    .map(|f| f.offset)
                    .ok_or_else(|| form.err("missing array header field"))
            };
            let start = field(sym!("data"))?;
            let mut data = StaticData::new(
                segment,
                s.tag_offset,
                start
                    .checked_add(size)
                    .ok_or_else(|| form.err("array too large"))?,
                form,
            )?;
            data.link(0, type_link(ty, form)?, form)?;
            data.write(field(sym!("length"))?, &array.length.to_le_bytes(), form)?;
            data.write(field(sym!("allocated-length"))?, &array.capacity.to_le_bytes(), form)?;
            data.link(field(sym!("content-type"))?, content_link, form)?;
            (data, start)
        };
        self.write_elements(&mut data, start, array, inline, layout.stride, form)?;
        Ok(Val::new(ty, ValKind::Static(Box::new(data))))
    }

    fn write_elements(
        &mut self,
        data: &mut StaticData,
        mut offset: u32,
        mut array: ArrayInitializer,
        inline: bool,
        stride: u32,
        form: Object,
    ) -> Result<(), Error> {
        while let Some(item) = array.items.next(&self.goos.heap) {
            let mut arg = item?;
            arg.span = arg.span.or(form.span);
            let dest = Destination {
                offset,
                ty: array.element,
                inline,
                array: None,
            };
            self.compile_static(data, dest, arg)?;
            offset += stride;
        }
        Ok(())
    }

    fn static_pair(&mut self, first: Val, rest: Val, form: Object) -> Result<Val, Error> {
        let mut data = StaticData::new(self.data_segment(), PAIR_TAG_OFFSET, 8, form)?;
        let object = self.specs.simple(self.goos.st.intern("object"));
        self.write_reference(&mut data, 0, object, first, form)?;
        self.write_reference(&mut data, 4, object, rest, form)?;
        Ok(self.simple_val("pair", ValKind::Static(Box::new(data))))
    }

    pub(super) fn quoted_value(&mut self, mut form: Object, depth: usize) -> Result<Val, Error> {
        form.span = form.span.or(self.macro_site);
        if depth > 256 {
            return Err(form.err("quoted pair nesting too deep"));
        }
        match form.value {
            Value::Pair(_) => {
                let mut items = Vec::new();
                let mut tail = form;
                while let Value::Pair(id) = tail.value {
                    let pair = self.goos.heap.pairs.get(id);
                    items.push(pair.car);
                    tail = pair.cdr;
                }
                let mut result = self.quoted_value(tail, depth + 1)?;
                for item in items.into_iter().rev() {
                    let first = self.quoted_value(item, depth + 1)?;
                    result = self.static_pair(first, result, form)?;
                }
                Ok(result)
            }
            Value::SInteger(_) | Value::UInteger(_) | Value::Float(_) => {
                Err(form.err("boxed numbers in quoted data are not implemented"))
            }
            Value::EmptyList => Ok(self.simple_val("pair", ValKind::EmptyList)),
            Value::String(id) => Ok(self.simple_val("string", ValKind::String(id))),
            _ => Ok(self.simple_val("symbol", ValKind::Symbol(form.symi_e()?))),
        }
    }
}

fn constant_bits(value: &Val, ty: ValueType, width: u32, form: Object) -> Result<u128, Error> {
    let mask = u128::MAX >> (128 - width);
    let n = match value.kind {
        ValKind::Constant(Constant::Float(x)) if ty.fpr && width == 32 => {
            return Ok(x.to_bits().into());
        }
        ValKind::Constant(Constant::Integer(n)) if ty.integer => i128::from(n),
        ValKind::Constant(Constant::Unsigned(n)) if ty.integer => i128::from(n),
        ValKind::Quadword(bits) if width == 128 && ty.integer => return Ok(bits),
        _ if ty.fpr => return Err(form.err("expected a constant float")),
        _ => return Err(form.err("expected a constant integer")),
    };
    let fits = if ty.sign_extend {
        let shift = 128 - width;
        (n << shift) >> shift == n
    } else {
        n >= 0 && n as u128 <= mask
    };
    if !fits {
        return Err(form.err(format!("integer does not fit in {width} bits")));
    }
    Ok(n as u128 & mask)
}

impl FileCompiler<'_> {
    fn static_bits(
        &mut self,
        ty: TypeSpecId,
        bits: &BitFieldType,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let mut used = 0u128;
        let mut constant = 0u128;
        let mut regs = [None, None];
        while let Some(key) = args.next(&self.goos.heap) {
            let key = key?;
            let name = key
                .keyword(&self.goos.st)
                .ok_or_else(|| key.err("expected a :field name"))?;
            let f = bits
                .fields
                .iter()
                .find(|f| f.name == SymId::new(name))
                .ok_or_else(|| key.err(format!("unknown bit-field {name}")))?;
            let mask = (u128::MAX >> (128 - f.size)) << f.offset;
            if used & mask != 0 {
                return Err(key.err("overlapping bit-field initializers"));
            }
            used |= mask;
            let mut arg = args.next_e(&self.goos.heap)?;
            arg.span = arg.span.or(form.span);
            let value = self.compile_form(arg, false)?;
            let expected = self.value_type(f.ty, arg)?;
            if let Some(v) = expected
                && (v.integer || v.fpr)
                && matches!(value.kind, ValKind::Constant(_) | ValKind::Quadword(_))
            {
                constant |= constant_bits(&value, v, f.size, arg)? << f.offset;
                continue;
            }
            let actual = self.value_type(value.ty, arg)?;
            let numeric = expected
                .zip(actual)
                .is_some_and(|(a, b)| (a.integer && b.integer) || (a.fpr && b.fpr));
            let null = matches!(value.kind, ValKind::Symbol(sym!("#f")))
                && !expected.is_some_and(|v| v.integer || v.fpr);
            if !numeric && !null && !self.typespec_matches(f.ty, value.ty, arg.span_e()?)? {
                return Err(arg.err("incompatible bit-field initializer"));
            }
            let shift = f.offset % 64;
            if shift + f.size > 64 {
                return Err(arg.err("runtime bit-field crosses a 64-bit boundary"));
            }
            let mut src = self.to_reg_kind(value, RegKind::Gpr, arg)?;
            // Shift out unwanted high bits, then place the field in its half.
            if f.size < 64 {
                src = self.shift_gpr(src, Opcode::Dsll, (64 - f.size) as u8, arg)?;
            }
            if shift + f.size < 64 {
                src = self.shift_gpr(src, Opcode::Dsrl, (64 - shift - f.size) as u8, arg)?;
            }
            let half = &mut regs[(f.offset / 64) as usize];
            *half = Some(self.merge_bits(*half, src, arg)?);
        }
        if bits.base.size == 16 {
            if matches!(regs, [None, None]) {
                return Ok(Val::new(ty, ValKind::Quadword(constant)));
            }
            let reg = self.pack_quadword(constant, regs, form)?;
            return Ok(Val::reg(ty, reg, false));
        }
        if regs[0].is_some() {
            let mut reg = self.bit_half(constant as u64, regs[0], form)?;
            if bits.base.sign_extend && bits.base.size < 8 {
                let shift = 64 - bits.base.size * 8;
                reg = self.shift_gpr(reg, Opcode::Dsll, shift, form)?;
                reg = self.shift_gpr(reg, Opcode::Dsra, shift, form)?;
            }
            return Ok(Val::reg(ty, reg, false));
        }
        let value = if bits.base.sign_extend {
            let shift = 64 - bits.base.size * 8;
            Constant::Integer(((constant as i64) << shift) >> shift)
        } else {
            Constant::Unsigned(constant as u64)
        };
        Ok(Val::new(ty, ValKind::Constant(value)))
    }

    fn merge_bits(
        &mut self,
        prev: Option<VRegId>,
        src: VRegId,
        form: Object,
    ) -> Result<VRegId, Error> {
        let Some(prev) = prev else { return Ok(src) };
        let dst = self.new_gpr();
        self.emit(Ir::Asm(Opcode::Or, [VReg(dst), VReg(prev), VReg(src)].into()), form)?;
        Ok(dst)
    }

    fn bit_half(&mut self, bits: u64, reg: Option<VRegId>, form: Object) -> Result<VRegId, Error> {
        if bits == 0
            && let Some(reg) = reg
        {
            return Ok(reg);
        }
        let constant = self.new_gpr();
        self.load_integer(constant, bits as i64, form)?;
        self.merge_bits(reg, constant, form)
    }

    pub(super) fn pack_quadword(
        &mut self,
        bits: u128,
        regs: [Option<VRegId>; 2],
        form: Object,
    ) -> Result<VRegId, Error> {
        let lo = self.bit_half(bits as u64, regs[0], form)?;
        let hi = self.bit_half((bits >> 64) as u64, regs[1], form)?;
        let dst = self.new_gpr();
        self.current.function.regs[dst.index()].wide = true;
        self.emit(Ir::Asm(Opcode::Pcpyld, [VReg(dst), VReg(hi), VReg(lo)].into()), form)?;
        Ok(dst)
    }
}
