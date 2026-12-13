//! Compile-time handling of type definitions.
use crate::frontend::FileCompiler;
use crate::intern::{SymId, sym};
use crate::scheme_object::{Error, ListIterator, Object, Value, it};
use crate::type_system::*;
use std::collections::BTreeMap;

#[derive(Default)]
struct FieldOptions {
    array: Option<Array>,
    inline: bool,
    replace: bool,
    align: Option<u8>,
    offset: Option<u32>,
    overlay: Option<Object>,
    size: Option<u32>,
    assert_offset: Option<Object>,
}

#[derive(Default)]
struct TypeOptions {
    pad_inline_arrays: bool,
    align_inline: bool,
    heap_base: Option<u32>,
    assertions: Vec<(SymId, Object)>,
}

struct FieldLayout {
    size: u32,
    align: u8,
    stride: u32,
}

impl FieldLayout {
    fn scalar(size: u8) -> Self {
        Self {
            size: size.into(),
            align: size,
            stride: size.into(),
        }
    }

    fn storage_size(&self, array: Option<Array>, form: Object) -> Result<u32, Error> {
        match array {
            Some(Array::Dynamic) => Ok(0),
            Some(Array::Constant(n)) => self
                .stride
                .checked_mul(n)
                .ok_or_else(|| form.err("array size overflow")),
            None => Ok(self.size),
        }
    }
}

impl FileCompiler<'_> {
    fn check_type_name(&mut self, name: SymId, at: Object) -> Result<(), Error> {
        let type_name = self.goos.st.intern("type");
        if self.defs.try_lookup_global(name, at.span_e()?) != Some(self.specs.simple(type_name)) {
            return Err(at.err(format!("unknown type {}", self.goos.st.lookup(name))));
        }
        Ok(())
    }

    fn parse_type_name(&mut self, form: Object) -> Result<SymId, Error> {
        let name = form.symi_e()?;
        if name != sym!("_type_") {
            self.check_type_name(name, form)?;
        }
        Ok(name)
    }

    /// Get the ID of the typespec.
    pub fn parse_typespec(&mut self, form: Object) -> Result<TypeSpecId, Error> {
        if !matches!(form.value, Value::Pair(_)) {
            let name = self.parse_type_name(form)?;
            return Ok(self.specs.simple(name));
        }
        let mut rest = it(form);
        let base = self.parse_type_name(rest.next_e(&self.goos.heap)?)?;
        let mut args = Vec::new();
        let mut behavior = None;
        while let Some(arg) = rest.next(&self.goos.heap) {
            let arg = arg?;
            if arg.symi_e().ok() == Some(sym!(":behavior")) {
                if behavior.is_some() {
                    return Err(arg.err("duplicate :behavior"));
                }
                behavior = Some(self.parse_type_name(rest.next_e(&self.goos.heap)?)?);
            } else {
                args.push(self.parse_typespec(arg)?);
            }
        }
        Ok(self.specs.intern(base, &args, behavior))
    }

    /// Define a global for the type.
    fn define_type_global(&mut self, name: Object) -> Result<(), Error> {
        let ty = self.goos.st.intern("type");
        self.defs
            .define_global(name.symi_e()?, self.specs.simple(ty), name.span_e()?)
    }

    /// Parse a deftype-extern form.
    pub fn deftype_extern(&mut self, mut args: ListIterator) -> Result<(), Error> {
        let mut child = args.next_e(&self.goos.heap)?;
        self.define_type_global(child)?;

        // iterate parent list, defining each as a type, and declaring.
        while let Some(parent) = args.next(&self.goos.heap) {
            let parent = parent?;
            self.define_type_global(parent)?;
            self.defs
                .declare_type(child.symi_e()?, parent.symi_e()?, child.span_e()?)?;
            child = parent;
        }

        Ok(())
    }

    /// Parse a defenum form.
    pub fn defenum(&mut self, mut args: ListIterator) -> Result<(), Error> {
        let name = args.next_e(&self.goos.heap)?;
        let members = args.next_e(&self.goos.heap)?;
        let mut parent = self.goos.st.intern("integer");
        let mut bit_list = false;
        let mut min = None;
        let mut max = None;
        while let Some(key) = args.next(&self.goos.heap) {
            let key = key?;
            let val = args.next_e(&self.goos.heap)?;
            match key.symi_e()? {
                sym!(":type") => parent = val.symi_e()?,
                sym!(":bit-list") => bit_list = val.bool_e()?,
                sym!(":min") => min = Some(val),
                sym!(":max") => max = Some(val),
                _ => return Err(key.err("unsupported defenum option")),
            }
        }
        let ty = self.defs.lookup_type(parent, name.span_e()?)?;
        let base = ty
            .kind
            .value_type()
            .filter(|v| v.integer)
            .ok_or_else(|| name.err("expected an integer enum parent"))?;
        let methods = ty.methods.clone();
        let bits = base.size * 8;
        if bits > 64 {
            return Err(name.err("enum storage wider than 64 bits is unsupported"));
        }
        let signed = base.sign_extend && !bit_list;
        let value = |fc: &mut Self, val| {
            if signed {
                Ok(fc.constant_i64(val)? as u64)
            } else {
                fc.constant_u64(val)
            }
        };
        let (mut lo, mut hi) = if bit_list {
            (0, u64::from(bits - 1))
        } else if signed {
            ((i64::MIN >> (64 - bits)) as u64, (i64::MAX >> (64 - bits)) as u64)
        } else {
            (0, u64::MAX >> (64 - bits))
        };
        let less = |a: u64, b: u64| {
            if signed {
                (a as i64) < (b as i64)
            } else {
                a < b
            }
        };
        if let Some(min) = min {
            let n = value(self, min)?;
            if less(lo, n) {
                lo = n;
            }
        }
        if let Some(max) = max {
            let n = value(self, max)?;
            if less(n, hi) {
                hi = n;
            }
        }
        if less(hi, lo) {
            return Err(name.err("invalid enum range"));
        }
        let mut entries = BTreeMap::new();
        let mut rest = it(members);
        let mut next = Some(0);
        while let Some(entry) = rest.next(&self.goos.heap) {
            let entry = entry?;
            let (key, n) = if matches!(entry.value, Value::Pair(_)) {
                let [key, val] = it(entry).collect_exact(&self.goos.heap)?;
                (key, value(self, val)?)
            } else {
                (entry, next.ok_or_else(|| entry.err("enum counter overflow"))?)
            };
            if less(n, lo) || less(hi, n) {
                return Err(entry.err("enum value outside allowed range"));
            }
            if entries.insert(key.symi_e()?, n).is_some() {
                return Err(key.err("duplicate enum entry"));
            }
            next = if n == hi {
                None
            } else {
                Some(n.wrapping_add(1))
            };
        }
        // TODO: generate the GOAL and GOOS enum macros.
        self.define_type_global(name)?;
        self.defs.define_type(
            Type {
                name: name.symi_e()?,
                parent: Some(parent),
                kind: TypeKind::Enum(EnumType {
                    base,
                    bit_list,
                    entries,
                }),
                methods,
                heap_base: 0,
                runtime: false,
            },
            name.span_e()?,
        )
    }

    /// Parse a deftype form.
    pub fn deftype(&mut self, mut args: ListIterator) -> Result<(), Error> {
        let name = args.next_e(&self.goos.heap)?;
        let id = name.symi_e()?;
        let mut parents = it(args.next_e(&self.goos.heap)?);
        let mut ty = if matches!(id, sym!("object") | sym!("none")) {
            Type {
                name: id,
                parent: None,
                kind: if id == sym!("none") {
                    TypeKind::None
                } else {
                    TypeKind::Value(ValueType {
                        size: POINTER_SIZE,
                        integer: false,
                        sign_extend: false,
                        fpr: false,
                    })
                },
                methods: Vec::new(),
                heap_base: 0,
                runtime: id != sym!("none"),
            }
        } else {
            let parent = parents.next_e(&self.goos.heap)?;
            let pid = parent.symi_e()?;
            let mut ty = self.defs.lookup_type(pid, parent.span_e()?)?.clone();
            ty.name = id;
            ty.parent = Some(pid);
            ty.heap_base = 0;
            ty.runtime = true;
            ty
        };
        parents.ended_e()?;
        self.define_type_global(name)?;
        let fields = args.next(&self.goos.heap).transpose()?;
        let mut opts = TypeOptions {
            pad_inline_arrays: true,
            align_inline: true,
            ..Default::default()
        };
        if matches!(id, sym!("structure") | sym!("pair")) {
            ty.kind = TypeKind::Structure(StructureType::default());
        }
        if let Some(fields) = fields {
            match &mut ty.kind {
                TypeKind::Structure(s) => {
                    if id == sym!("basic") {
                        s.tag_offset = BASIC_TAG_OFFSET;
                    }
                    if id == sym!("pair") {
                        s.tag_offset = PAIR_TAG_OFFSET;
                    }
                    self.structure_fields(s, fields)?;
                }
                TypeKind::Value(_) if id == sym!("object") => it(fields).ended_e()?,
                kind => {
                    let base = kind
                        .value_type()
                        .filter(|v| v.integer)
                        .ok_or_else(|| name.err("invalid bit-field parent"))?;
                    let mut bits = match kind {
                        TypeKind::BitField(b) => b.clone(),
                        _ => BitFieldType {
                            base,
                            fields: Vec::new(),
                        },
                    };
                    self.bit_fields(&mut bits, fields)?;
                    ty.kind = TypeKind::BitField(bits);
                    ty.runtime = false;
                }
            }
        } else if let TypeKind::Value(v) = &mut ty.kind {
            v.size = match id {
                sym!("int8") | sym!("uint8") => 1,
                sym!("int16") | sym!("uint16") => 2,
                sym!("int32") | sym!("uint32") | sym!("float") => 4,
                sym!("number") | sym!("object64") | sym!("int64") | sym!("uint64") => 8,
                sym!("int128") | sym!("uint128") => 16,
                _ => v.size,
            };
            if id == sym!("integer") {
                v.integer = true;
                v.sign_extend = true;
            }
            if id == sym!("uinteger") {
                v.sign_extend = false;
            }
            if id == sym!("float") {
                v.fpr = true;
            }
        }
        self.parse_type_options(&mut ty, &mut opts, args)?;
        self.finish_layout(&mut ty, &opts, name)?;
        for (key, val) in opts.assertions {
            let actual = match key {
                sym!(":size-assert") => ty.flag_size().into(),
                sym!(":method-count-assert") => ty.methods.len() as u64,
                sym!(":flag-assert") => ty.flags(),
                _ => unreachable!(),
            };
            self.check_assertion(val, actual, key)?;
        }
        // TODO: emit runtime type creation, inspector and field accessors.
        self.defs.define_type(ty, name.span_e()?)
    }

    fn finish_layout(
        &mut self,
        ty: &mut Type,
        opts: &TypeOptions,
        name: Object,
    ) -> Result<(), Error> {
        if let TypeKind::Structure(s) = &mut ty.kind {
            let mut natural = 1;
            if !opts.align_inline || !opts.pad_inline_arrays {
                for field in &s.fields {
                    let align = match field.align_override {
                        Some(align) => align,
                        None => self.field_layout(field.ty, field.inline, name)?.align,
                    };
                    natural = natural.max(align);
                }
            }
            s.align = if !opts.align_inline {
                natural
            } else if !opts.pad_inline_arrays {
                if s.tag_offset == BASIC_TAG_OFFSET {
                    natural.max(BASIC_ALIGNMENT)
                } else {
                    natural
                }
            } else {
                STRUCTURE_ALIGNMENT
            };
            let stride_align = if opts.pad_inline_arrays {
                INLINE_ARRAY_STRIDE_ALIGNMENT
            } else {
                natural
            };
            s.array_stride = s
                .size
                .checked_next_multiple_of(stride_align.into())
                .ok_or_else(|| name.err("inline array stride overflow"))?;
            if ty.name == sym!("process") {
                s.process_size = Some(s.size);
            }
            let alignment = u32::from(STRUCTURE_ALIGNMENT);
            let min_heap = (s.size - s.process_size.unwrap_or(s.size))
                .checked_next_multiple_of(alignment)
                .ok_or_else(|| name.err("heap base overflow"))?;
            let heap = opts.heap_base.unwrap_or(min_heap);
            if heap < min_heap || !heap.is_multiple_of(alignment) {
                return Err(name.err(format!(
                    "heap base must be {alignment}-byte aligned and at least {min_heap}"
                )));
            }
            ty.heap_base = heap
                .try_into()
                .map_err(|_| name.err("heap base too large"))?;
        }
        Ok(())
    }

    fn check_assertion(&mut self, val: Object, actual: u64, what: SymId) -> Result<(), Error> {
        let expected = self.constant_u64(val)?;
        if actual != expected {
            let what = self.goos.st.lookup(what);
            return Err(val.err(format!("{what} expected {expected:#x}, got {actual:#x}")));
        }
        Ok(())
    }

    fn parse_type_options(
        &mut self,
        ty: &mut Type,
        opts: &mut TypeOptions,
        mut args: ListIterator,
    ) -> Result<(), Error> {
        while let Some(opt) = args.next(&self.goos.heap) {
            let opt = opt?;
            if matches!(opt.value, Value::Pair(_)) {
                let mut rest = it(opt);
                let key = rest.next_e(&self.goos.heap)?.symi_e()?;
                match key {
                    sym!(":methods")
                    | sym!(":private-methods")
                    | sym!(":state-methods")
                    | sym!(":states") => {
                        while let Some(m) = rest.next(&self.goos.heap) {
                            self.parse_method_declaration(ty, key, m?)?;
                        }
                    }
                    sym!(":pad-inline-arrays") => {
                        opts.pad_inline_arrays = rest.next_e(&self.goos.heap)?.bool_e()?
                    }
                    sym!(":align-inline") => {
                        opts.align_inline = rest.next_e(&self.goos.heap)?.bool_e()?
                    }
                    sym!(":runtime-type") => ty.runtime = rest.next_e(&self.goos.heap)?.bool_e()?,
                    sym!(":dynamic-size") => {
                        let TypeKind::Structure(s) = &mut ty.kind else {
                            return Err(opt.err("expected a structure"));
                        };
                        s.dynamic = rest.next_e(&self.goos.heap)?.bool_e()?;
                    }
                    sym!(":documentation") => {
                        rest.next_e(&self.goos.heap)?.str_e()?;
                    }
                    sym!(":inspector")
                    | sym!(":allow-array-access")
                    | sym!(":c-type")
                    | sym!(":inline-new") => {
                        // TODO: use these options during code generation.
                        rest.next_e(&self.goos.heap)?;
                    }
                    _ => return Err(opt.err("unknown deftype option")),
                }
                rest.ended_e()?;
            } else {
                let val = args.next_e(&self.goos.heap)?;
                let key = opt.symi_e()?;
                match key {
                    sym!(":method-count-assert") | sym!(":size-assert") | sym!(":flag-assert") => {
                        opts.assertions.push((key, val))
                    }
                    sym!(":heap-base") => opts.heap_base = Some(self.constant_u32(val)?),
                    _ => return Err(opt.err("unknown deftype option")),
                }
            }
        }
        Ok(())
    }

    fn parse_method_declaration(
        &mut self,
        ty: &mut Type,
        group: SymId,
        form: Object,
    ) -> Result<(), Error> {
        let mut args = Vec::new();
        let mut state = matches!(group, sym!(":state-methods") | sym!(":states"));
        let mut replace = false;
        let mut overlay = None;
        let mut assertion = None;
        let name;
        if state {
            name = if matches!(form.value, Value::Pair(_)) {
                let mut rest = it(form);
                let name = rest.next_e(&self.goos.heap)?.symi_e()?;
                while let Some(arg) = rest.next(&self.goos.heap) {
                    args.push(self.parse_typespec(arg?)?);
                }
                name
            } else {
                form.symi_e()?
            };
            args.push(self.specs.simple(ty.name));
        } else {
            let mut rest = it(form);
            if rest.next_e(&self.goos.heap)?.symi_e()? != sym!("defmethod") {
                return Err(form.err("expected defmethod"));
            }
            name = rest.next_e(&self.goos.heap)?.symi_e()?;
            let mut params = it(rest.next_e(&self.goos.heap)?);
            while let Some(arg) = params.next(&self.goos.heap) {
                let [param, spec] = it(arg?).collect_exact(&self.goos.heap)?;
                param.symi_e()?;
                args.push(self.parse_typespec(spec)?);
            }
            args.push(self.parse_typespec(rest.next_e(&self.goos.heap)?)?);
            while let Some(opt) = rest.next(&self.goos.heap) {
                let opt = opt?;
                let val = rest.next_e(&self.goos.heap)?;
                match opt.symi_e()? {
                    sym!(":id-assert") => assertion = Some(val),
                    sym!(":replace") => replace = val.bool_e()?,
                    sym!(":overlay-at") => overlay = Some(val.symi_e()?),
                    sym!(":state") => state = val.bool_e()?,
                    _ => return Err(opt.err("unknown method option")),
                }
            }
        }
        let base = self
            .goos
            .st
            .intern(if state { "state" } else { "function" });
        self.check_type_name(base, form)?;
        let spec = self.specs.intern(base, &args, None);
        if group == sym!(":states") {
            return self.defs.define_global(name, spec, form.span_e()?);
        }
        let slot = |name| ty.methods.iter().position(|m| m.name == name);
        let id = if let Some(other) = overlay {
            if slot(name).is_some() || replace {
                return Err(form.err("method overlay needs a new name"));
            }
            slot(other).ok_or_else(|| form.err("unknown method to overlay"))?
        } else if let Some(i) = slot(name) {
            if name != sym!("new") && !replace {
                return Err(form.err("method already declared"));
            }
            i
        } else {
            if replace {
                return Err(form.err("no method to replace"));
            }
            if ty.methods.len() == u16::MAX as usize {
                return Err(form.err("too many methods"));
            }
            ty.methods.len()
        };
        if let Some(val) = assertion {
            self.check_assertion(val, id as u64, sym!(":id-assert"))?;
        }
        let method = Method {
            name,
            ty: spec,
            private: group == sym!(":private-methods"),
        };
        if id == ty.methods.len() {
            ty.methods.push(method);
        } else {
            ty.methods[id] = method;
        }
        Ok(())
    }

    fn parse_field(&mut self, form: Object) -> Result<(SymId, TypeSpecId, FieldOptions), Error> {
        let mut rest = it(form);
        let name = rest.next_e(&self.goos.heap)?.symi_e()?;
        let ty = self.parse_typespec(rest.next_e(&self.goos.heap)?)?;
        let mut opts = FieldOptions::default();
        while let Some(opt) = rest.next(&self.goos.heap) {
            let opt = opt?;

            let (opt, val) = if opt.keyword(&self.goos.st).is_some() {
                (opt, rest.next_e(&self.goos.heap)?)
            } else if matches!(opt.value, Value::Pair(_))
                && it(opt)
                    .next_e(&self.goos.heap)?
                    .keyword(&self.goos.st)
                    .is_some()
            {
                let [k, v] = it(opt).collect_exact(&self.goos.heap)?;
                (k, v)
            } else {
                if opts.array.is_some() {
                    return Err(opt.err("unexpected field argument"));
                }
                opts.array = Some(match self.constant_u32(opt)? {
                    0 => Array::Dynamic,
                    n => Array::Constant(n),
                });
                continue;
            };
            match opt.symi_e()? {
                sym!(":offset") => opts.offset = Some(self.constant_u32(val)?),
                sym!(":size") => opts.size = Some(self.constant_u32(val)?),
                sym!(":offset-assert") => opts.assert_offset = Some(val),
                sym!(":overlay-at") => opts.overlay = Some(val),
                sym!(":replace") => opts.replace = val.bool_e()?,
                sym!(":inline") => opts.inline = val.bool_e()?,
                sym!(":align") => {
                    let bits = self.constant_u32(val)?;
                    if !bits.is_power_of_two() || !(8..=1024).contains(&bits) {
                        return Err(val.err("expected a power of two from 8 to 1024 bits"));
                    }
                    opts.align = Some((bits / 8) as u8);
                }
                sym!(":accessor") | sym!(":private") | sym!(":print-as") => (), // TODO: accessors and inspection.
                _ => return Err(opt.err("unknown field option")),
            }
        }
        if opts.replace && (opts.overlay.is_some() || opts.offset.is_some()) {
            return Err(form.err("cannot combine :replace with :offset or :overlay-at"));
        }
        if opts.overlay.is_some() && opts.offset.is_some() {
            return Err(form.err("cannot combine :offset and :overlay-at"));
        }
        Ok((name, ty, opts))
    }

    fn field_layout(
        &mut self,
        ty: TypeSpecId,
        inline: bool,
        form: Object,
    ) -> Result<FieldLayout, Error> {
        let name = self.specs.get(ty).base;
        let at = form.span_e()?;
        if inline {
            let t = self.defs.lookup_type(name, at)?;
            let TypeKind::Structure(s) = &t.kind else {
                return Err(form.err("only structures may be inline"));
            };
            return Ok(FieldLayout {
                size: s.size,
                align: s.align,
                stride: s.array_stride,
            });
        }

        if let Some(t) = self.defs.try_lookup_type_or_parent(name, at)? {
            if let Some(v) = t.kind.value_type() {
                return Ok(FieldLayout::scalar(v.size));
            }
            if matches!(t.kind, TypeKind::None) {
                return Err(form.err("none cannot be stored in a field"));
            }
        }
        Ok(FieldLayout::scalar(POINTER_SIZE))
    }

    fn structure_fields(&mut self, s: &mut StructureType, fields: Object) -> Result<(), Error> {
        let inherited = s.fields.len();
        let mut cursor = s.size;
        let mut rest = it(fields);
        while let Some(form) = rest.next(&self.goos.heap) {
            let form = form?;
            let (name, ty, opts) = self.parse_field(form)?;
            if opts.size.is_some() {
                return Err(form.err(":size is only valid in bit-fields"));
            }
            let layout = self.field_layout(ty, opts.inline, form)?;
            let align = opts.align.unwrap_or(layout.align);
            let size = layout.storage_size(opts.array, form)?;
            if opts.array == Some(Array::Dynamic) {
                s.dynamic = true;
            }
            let existing = s.fields.iter().position(|f| f.name == name);
            let offset = if opts.replace {
                let i = existing
                    .filter(|&i| i < inherited)
                    .ok_or_else(|| form.err("no inherited field to replace"))?;
                let old = &s.fields[i];
                let old_layout = self.field_layout(old.ty, old.inline, form)?;
                if old_layout.storage_size(old.array, form)? != size {
                    return Err(form.err("replacement changes the field size"));
                }
                s.fields[i].offset
            } else if existing.is_some() {
                return Err(form.err("duplicate field"));
            } else if let Some(spec) = opts.overlay {
                self.overlay(s, spec)?
            } else if let Some(offset) = opts.offset {
                offset
            } else {
                cursor
                    .checked_next_multiple_of(align.into())
                    .ok_or_else(|| form.err("field alignment overflow"))?
            };
            let end = offset
                .checked_add(size)
                .ok_or_else(|| form.err("field offset overflow"))?;
            if !opts.replace && opts.overlay.is_none() {
                cursor = cursor.max(end);
            }
            s.size = s.size.max(end);
            if let Some(val) = opts.assert_offset {
                self.check_assertion(val, offset.into(), sym!(":offset-assert"))?;
            }
            let field = Field {
                name,
                ty,
                offset,
                align_override: opts.align,
                inline: opts.inline,
                array: opts.array,
            };
            if let Some(i) = existing {
                s.fields[i] = field;
            } else {
                s.fields.push(field);
            }
        }
        Ok(())
    }

    fn overlay(&mut self, s: &StructureType, spec: Object) -> Result<u32, Error> {
        let mut path = it(spec);
        let first = match spec.value {
            Value::Symbol(_) => {
                path = it(Object::empty_list());
                spec
            }
            Value::Pair(_) => {
                if path.next_e(&self.goos.heap)?.symi_e()? != sym!("->") {
                    return Err(spec.err("expected -> in overlay"));
                }
                path.next_e(&self.goos.heap)?
            }
            _ => return self.constant_u32(spec),
        };
        let name = first.symi_e()?;
        let mut field = s
            .fields
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| first.err("unknown overlay field"))?
            .clone();
        let mut offset = field.offset;
        while let Some(step) = path.next(&self.goos.heap) {
            let step = step?;
            let delta = if let Some(array) = field.array.take() {
                let index = self.constant_u32(step)?;
                if matches!(array, Array::Constant(n) if index >= n) {
                    return Err(step.err("overlay array index out of bounds"));
                }
                index
                    .checked_mul(self.field_layout(field.ty, field.inline, step)?.stride)
                    .ok_or_else(|| step.err("array index overflow"))?
            } else if field.inline {
                let name = step.symi_e()?;
                let t = self
                    .defs
                    .lookup_type(self.specs.get(field.ty).base, step.span_e()?)?;
                let TypeKind::Structure(sub) = &t.kind else {
                    return Err(step.err("expected inline structure"));
                };
                field = sub
                    .fields
                    .iter()
                    .find(|f| f.name == name)
                    .ok_or_else(|| step.err("unknown subfield"))?
                    .clone();
                field.offset
            } else {
                return Err(step.err("expected array or inline field"));
            };
            offset = offset
                .checked_add(delta)
                .ok_or_else(|| step.err("overlay offset overflow"))?;
        }
        Ok(offset)
    }

    fn bit_fields(&mut self, bits: &mut BitFieldType, fields: Object) -> Result<(), Error> {
        let inherited = bits.fields.len();
        let mut cursor = bits.fields.last().map_or(0, |f| f.offset + f.size);
        let mut rest = it(fields);
        while let Some(form) = rest.next(&self.goos.heap) {
            let form = form?;
            let (name, ty, opts) = self.parse_field(form)?;
            if opts.inline || opts.array.is_some() || opts.align.is_some() {
                return Err(form.err("invalid bit-field option"));
            }
            let bytes = self.field_layout(ty, false, form)?.size;
            let size = opts.size.unwrap_or(bytes * 8);
            let existing = bits.fields.iter().position(|f| f.name == name);
            let offset = if opts.replace {
                let i = existing
                    .filter(|&i| i < inherited)
                    .ok_or_else(|| form.err("no inherited bit-field to replace"))?;
                if bits.fields[i].size != size {
                    return Err(form.err("replacement changes the field size"));
                }
                bits.fields[i].offset
            } else if existing.is_some() {
                return Err(form.err("duplicate bit-field"));
            } else if let Some(spec) = opts.overlay {
                if let Ok(other) = spec.symi_e() {
                    bits.fields
                        .iter()
                        .find(|f| f.name == other)
                        .ok_or_else(|| spec.err("unknown overlay field"))?
                        .offset
                } else {
                    self.constant_u32(spec)?
                }
            } else {
                opts.offset.unwrap_or(cursor)
            };
            let end = offset
                .checked_add(size)
                .ok_or_else(|| form.err("bit-field overflow"))?;
            if size == 0 || size > bytes * 8 || end > u32::from(bits.base.size) * 8 {
                return Err(form.err("bit-field does not fit"));
            }
            if opts.overlay.is_none() && !opts.replace {
                cursor = end;
            }
            if let Some(val) = opts.assert_offset {
                self.check_assertion(val, offset.into(), sym!(":offset-assert"))?;
            }
            let field = BitField {
                name,
                ty,
                offset,
                size,
            };
            if let Some(i) = existing {
                bits.fields[i] = field;
            } else {
                bits.fields.push(field);
            }
        }
        Ok(())
    }
}
