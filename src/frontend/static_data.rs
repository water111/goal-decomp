//! Compile static initializers. Offsets here are measured from the start of
//! storage, before adding the tag used by a GOAL reference.
use super::*;
use crate::ir::DataLink;
use crate::scheme_object::StringId;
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
            TOP_LEVEL_SEGMENT => self.default_segment,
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
        if let Some(ty) = self.defs.try_lookup_type(name, form.span)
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
                let object = self.ty("object");
                self.compile_static(&mut data, Destination::scalar(object, 0), car)?;
                self.compile_static(&mut data, Destination::scalar(object, 4), cdr)?;
                data
            }
            sym!("string") => {
                let [arg] = args.collect_exact(&self.goos.heap)?;
                self.with_expanded_form(arg, |this, arg| this.string_data(arg.str_e()?, arg))?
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
        Ok(self.add_static(ty, data))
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

    /// Write one initializer and return the space occupied by its destination.
    fn compile_static(
        &mut self,
        data: &mut StaticData,
        dest: Destination,
        form: Object,
    ) -> Result<u32, Error> {
        if dest.array.is_none()
            && !dest.inline
            && let Some(v) = self.value_type(dest.ty)?
            && (v.integer || v.fpr)
        {
            let value = self.constant_value(form)?;
            let unsigned = self.is_unsigned(value.ty)?;
            let bits = constant_bits(&value, unsigned, v, 8 * u32::from(v.size), form)?;
            data.write(dest.offset, &bits.to_le_bytes()[..v.size as usize], form)?;
            return Ok(v.size.into());
        }
        self.with_expanded_form(form, |this, form| {
            if dest.inline || dest.array.is_some() {
                return this.compile_inline(data, dest, form);
            }
            if let Value::Pair(pair) = form.value
                && this.goos.heap.pairs.get(pair).car.symi_e().ok() == Some(sym!("type-ref"))
            {
                let ty = this.ty("type");
                if !this.typespec_matches(dest.ty, ty)? {
                    return Err(form.err("type reference is incompatible with destination"));
                }
                let link = this.static_type_ref(form)?;
                data.link(dest.offset, link, form)?;
                return Ok(POINTER_SIZE.into());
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

    // Static tables can refer to types defined in a level package.
    // The linker needs their method counts before those packages load.
    fn static_type_ref(&mut self, form: Object) -> Result<DataLink, Error> {
        let [_, name, key, count] = it(form).collect_exact(&self.goos.heap)?;
        if key.symi_e()? != sym!(":method-count") {
            return Err(key.err("expected :method-count"));
        }
        let methods = self.constant_u32(count)?;
        if methods >= 128 {
            return Err(count.err("too many methods for a type link"));
        }
        let id = name.symi_e()?;
        if let Some(ty) = self.defs.try_lookup_type(id, name.span)
            && ty.methods.len() != methods as usize
        {
            return Err(count.err("method count does not match type definition"));
        }
        Ok(DataLink::Type(id, methods as u8))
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
                    sym!("lambda") => {
                        let lambda = self.compile_lambda(args)?;
                        self.lower(lambda, form)
                    }
                    sym!("the") | sym!("the-as") => {
                        let [spec, arg] = args.collect_exact(&self.goos.heap)?;
                        let ty = self.parse_typespec(spec)?;
                        let value = self.with_expanded_form(arg, Self::static_reference)?;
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
        let actual = value.ty;
        let link = match value.kind {
            ValKind::Function { id, .. } => DataLink::Pointer(Address::Function(id)),
            ValKind::Symbol(id) => DataLink::Symbol(id),
            ValKind::EmptyList => DataLink::Symbol(self.goos.st.intern("_empty_")),
            ValKind::Global(id) if self.specs.get(actual).base == sym!("type") => {
                let ty = self.defs.lookup_type(&self.goos.st, id, at)?;
                type_link(ty, form)?
            }
            ValKind::Static(id) => DataLink::Pointer(Address::Data(id)),
            ValKind::String(id) => DataLink::Pointer(Address::Data(self.string_id(id, form)?)),
            _ => return Err(form.err("expected a static reference")),
        };
        if !matches!(link, DataLink::Symbol(sym!("#f")))
            && !self.typespec_matches(expected, actual)?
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
    fn string_data(&mut self, id: StringId, form: Object) -> Result<StaticData, Error> {
        let text = self.goos.heap.strings.get(id);
        // String literals include the terminator and fill out the last word.
        let size = (9 + text.len() as u32).next_multiple_of(4);
        let mut data = StaticData::new(self.data_segment(), BASIC_TAG_OFFSET, size, form)?;
        data.link(0, DataLink::Type(self.goos.st.intern("string"), OBJECT_METHOD_COUNT), form)?;
        data.write(4, &(text.len() as u32).to_le_bytes(), form)?;
        data.write(8, text.as_bytes(), form)?;
        Ok(data)
    }

    pub(super) fn add_static(&mut self, ty: TypeSpecId, data: StaticData) -> Val {
        let id = self.objects.len();
        self.objects.push(data);
        Val::new(ty, ValKind::Static(id))
    }

    pub(super) fn string_id(&mut self, string: StringId, form: Object) -> Result<usize, Error> {
        let text = self.goos.heap.strings.get(string);
        let key = (self.data_segment(), text.clone());
        if let Some(&id) = self.strings.get(&key) {
            return Ok(id);
        }
        let data = self.string_data(string, form)?;
        let id = self.objects.len();
        self.objects.push(data);
        self.strings.insert(key, id);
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
        Ok(self.add_static(ty, data))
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
        let object = self.ty("object");
        self.write_reference(&mut data, 0, object, first, form)?;
        self.write_reference(&mut data, 4, object, rest, form)?;
        let ty = self.ty("pair");
        Ok(self.add_static(ty, data))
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
                    let (first, rest) = (pair.car, pair.cdr);
                    items.push(self.quoted_value(first, depth + 1)?);
                    tail = rest;
                }
                let mut result = self.quoted_value(tail, depth + 1)?;
                // Allocate the contents in source order, then cons from the tail.
                for first in items.into_iter().rev() {
                    result = self.static_pair(first, result, form)?;
                }
                Ok(result)
            }
            Value::SInteger(_) | Value::UInteger(_) | Value::Float(_) => {
                Err(form.err("boxed numbers in quoted data are not implemented"))
            }
            Value::EmptyList => Ok(self.simple_val("pair", ValKind::EmptyList)),
            Value::String(id) => {
                let data = self.string_id(id, form)?;
                Ok(self.simple_val("string", ValKind::Static(data)))
            }
            _ => Ok(self.simple_val("symbol", ValKind::Symbol(form.symi_e()?))),
        }
    }
}

fn constant_bits(
    value: &Val,
    unsigned: bool,
    ty: ValueType,
    width: u32,
    form: Object,
) -> Result<u128, Error> {
    let mask = u128::MAX >> (128 - width);
    let n = match value.kind {
        ValKind::Constant(Constant::Float(x)) if ty.fpr && width == 32 => {
            return Ok(x.to_bits().into());
        }
        ValKind::Constant(Constant::Int(n)) if ty.integer && unsigned => i128::from(n as u64),
        ValKind::Constant(Constant::Int(n)) if ty.integer => i128::from(n),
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
    // Unlike ordinary arithmetic, a field can also be initialized by a nested
    // constructor. Build it first so its bits can fold into the enclosing word.
    fn fold_field(&mut self, form: Object) -> Result<(Object, Option<Val>), Error> {
        // In static data every field must resolve to a constant, including
        // values known only after compilation, such as VU label addresses.
        if !self.emit_enabled {
            return Ok((form, Some(self.compile_form(form, false)?)));
        }
        self.with_expanded_form(form, |this, form| {
            if let Value::Pair(pair) = form.value
                && this.goos.heap.pairs.get(pair).car.symi_e().ok() == Some(sym!("new"))
            {
                return Ok((form, Some(this.compile_pair(form, false)?)));
            }
            let (code, constant) = this.fold_expanded(form)?;
            Ok((code, constant.map(|c| c.into_val())))
        })
    }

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
            let index = (f.offset / 64) as usize;
            let half = &mut regs[index];
            let (arg, folded) = self.fold_field(arg)?;
            // Only folded fields join the constant mask. A runtime expression can still
            // produce an integer literal during compilation, for example a VU label.
            let expected = self.value_type(f.ty)?;
            if let (Some(v), Some(value)) = (expected, &folded)
                && (v.integer || v.fpr)
                && matches!(value.kind, ValKind::Constant(_) | ValKind::Quadword(_))
            {
                let unsigned = self.is_unsigned(value.ty)?;
                constant |= constant_bits(value, unsigned, v, f.size, arg)? << f.offset;
                continue;
            }
            let value = if let Some(value) = folded {
                value
            } else {
                // Finish the constant part before evaluating a runtime field.
                let start = index * 64;
                let pending = (constant >> start) as u64;
                if pending != 0 {
                    *half = Some(self.merge_constant_bits(pending, *half, arg)?);
                    constant &= !((u64::MAX as u128) << start);
                }
                self.compile_form(arg, false)?
            };
            let actual = self.value_type(value.ty)?;
            let numeric = expected
                .zip(actual)
                .is_some_and(|(a, b)| (a.integer && b.integer) || (a.fpr && b.fpr));
            let null = matches!(value.kind, ValKind::Symbol(sym!("#f")))
                && !expected.is_some_and(|v| v.integer || v.fpr);
            if !numeric && !null && !self.typespec_matches(f.ty, value.ty)? {
                return Err(arg.err("incompatible bit-field initializer"));
            }
            let src = self.to_vreg(&value, RegKind::Gpr, arg)?;
            let src = self.place_bits(src, f, arg)?;
            *half = Some(self.merge_bits(*half, src, arg)?);
        }
        if bits.base.size == 16 {
            if matches!(regs, [None, None]) {
                return Ok(Val::new(ty, ValKind::Quadword(constant)));
            }
            let reg = self.pack_quadword(constant, regs, form)?;
            return Ok(Val::reg(ty, reg));
        }
        if regs[0].is_some() {
            let mut reg = self.merge_constant_bits(constant as u64, regs[0], form)?;
            if bits.base.sign_extend && bits.base.size < 8 {
                let shift = 64 - bits.base.size * 8;
                reg = self.shift_gpr(reg, Opcode::Dsll, shift, form)?;
                reg = self.shift_gpr(reg, Opcode::Dsra, shift, form)?;
            }
            return Ok(Val::reg(ty, reg));
        }
        let value = if bits.base.sign_extend {
            let shift = 64 - bits.base.size * 8;
            ((constant as i64) << shift) >> shift
        } else {
            constant as i64
        };
        Ok(Val::new(ty, ValKind::Constant(Constant::Int(value))))
    }

    pub(super) fn place_bits(
        &mut self,
        mut src: VRegId,
        field: &BitField,
        form: Object,
    ) -> Result<VRegId, Error> {
        let end = field.offset % 64 + field.size;
        if end > 64 {
            return Err(form.err("runtime bit-field crosses a 64-bit boundary"));
        }
        // Shift out unwanted high bits, then place the field in its half.
        if field.size < 64 {
            src = self.shift_gpr(src, Opcode::Dsll, (64 - field.size) as u8, form)?;
        }
        if end < 64 {
            src = self.shift_gpr(src, Opcode::Dsrl, (64 - end) as u8, form)?;
        }
        Ok(src)
    }

    fn merge_bits(
        &mut self,
        prev: Option<VRegId>,
        src: VRegId,
        form: Object,
    ) -> Result<VRegId, Error> {
        let Some(prev) = prev else { return Ok(src) };
        self.gpr_op(Opcode::Or, [VReg(prev), VReg(src)], form)
    }

    pub(super) fn merge_constant_bits(
        &mut self,
        bits: u64,
        reg: Option<VRegId>,
        form: Object,
    ) -> Result<VRegId, Error> {
        if let Some(reg) = reg {
            if bits == 0 {
                return Ok(reg);
            }
            if let Ok(n) = u16::try_from(bits) {
                return self.gpr_op(Opcode::Ori, [VReg(reg), imm(Immediate::U16(n))], form);
            }
        }
        let constant = self.new_integer(bits as i64, LoadKind::Operand, form)?;
        self.merge_bits(reg, constant, form)
    }

    pub(super) fn pack_quadword(
        &mut self,
        bits: u128,
        regs: [Option<VRegId>; 2],
        form: Object,
    ) -> Result<VRegId, Error> {
        let mut half = |bits, reg: Option<VRegId>| {
            match reg {
                Some(_) => self.merge_constant_bits(bits, reg, form).map(VReg),
                None if bits == 0 => Ok(gpr(Gpr::R0)),
                None => self.new_integer(bits as i64, LoadKind::Direct, form).map(VReg),
            }
        };
        let hi = half((bits >> 64) as u64, regs[1])?;
        let lo = half(bits as u64, regs[0])?;
        let dst = self.current.function.new_reg(VRegDef {
            layout: MemoryLayout::QUADWORD,
            ..VRegDef::new(RegKind::Gpr)
        });
        self.asm(Opcode::Pcpyld, [VReg(dst), hi, lo], form)?;
        Ok(dst)
    }
}
