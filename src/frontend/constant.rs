//! Numeric constant evaluation and partial folding before IR generation.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Arithmetic {
    Math(MathOp),
    Log(Opcode),
}

impl Arithmetic {
    pub(super) fn lookup(op: SymId) -> Option<Self> {
        Some(match op {
            sym!("+") => Self::Math(MathOp::Add),
            sym!("-") => Self::Math(MathOp::Sub),
            sym!("*") => Self::Math(MathOp::Mul),
            sym!("/") => Self::Math(MathOp::Div),
            sym!("mod") | sym!("rem") => Self::Math(MathOp::Rem),
            sym!("min") => Self::Math(MathOp::Min),
            sym!("max") => Self::Math(MathOp::Max),
            sym!("logior") => Self::Log(Opcode::Or),
            sym!("logand") => Self::Log(Opcode::And),
            sym!("logxor") => Self::Log(Opcode::Xor),
            sym!("lognor") => Self::Log(Opcode::Nor),
            _ => return None,
        })
    }

    fn check_args(self, args: Object, heap: &crate::scheme_object::Heap) -> Result<(), Error> {
        if matches!(self, Self::Math(MathOp::Div | MathOp::Rem) | Self::Log(Opcode::Nor)) {
            it(args).collect_exact::<2>(heap)?;
        }
        Ok(())
    }

    fn combine(
        self,
        mode: MathMode,
        form: Object,
        arg: Object,
        x: &Constant,
        y: &Constant,
    ) -> Result<Constant, Error> {
        match self {
            Self::Math(op) => FileCompiler::fold_math(op, form, arg, x, y),
            Self::Log(op) => Ok(FileCompiler::fold_log(op, mode, x, y)),
        }
    }
}

pub(super) struct TypedConstant {
    pub ty: TypeSpecId,
    pub value: Constant,
}

impl TypedConstant {
    pub fn into_val(self) -> Val {
        Val::new(self.ty, ValKind::Constant(self.value))
    }
}

// Constants stay in source order. The remaining forms are consumed in reverse.
pub(super) struct Folded {
    pub constants: Vec<(Object, TypedConstant)>,
    pub remaining: Vec<Object>,
    pub first_constant: bool,
}

impl FileCompiler<'_> {
    // A failed probe must leave the function untouched. Macro expansion and
    // definition lookups still happen, just as they do during compilation.
    fn constant_eval(&mut self, form: Object) -> Result<Option<TypedConstant>, Error> {
        self.with_expanded_form(form, Self::constant_form)
    }

    pub(super) fn numeric_literal(&mut self, form: Object) -> Option<TypedConstant> {
        let (name, value) = match form.value {
            Value::SInteger(n) => ("int", Constant::Integer(n)),
            Value::UInteger(n) => ("uint", Constant::Unsigned(n)),
            Value::Float(n) => ("float", Constant::Float(n as f32)),
            _ => return None,
        };
        Some(TypedConstant {
            ty: self.specs.simple(self.goos.st.intern(name)),
            value,
        })
    }

    fn constant_form(&mut self, form: Object) -> Result<Option<TypedConstant>, Error> {
        match form.value {
            Value::Symbol(Symbol::Interned(name)) => {
                if self.lookup_local(Symbol::Interned(name)).is_some()
                    || self.special_symbol(name).is_some()
                {
                    return Ok(None);
                }
                let Some(value) = self.defs.try_lookup_constant(name, form.span_e()?) else {
                    return Ok(None);
                };
                self.constant_eval(value)
            }
            Value::Pair(_) => self.constant_pair(form),
            _ => Ok(self.numeric_literal(form)),
        }
    }

    fn constant_pair(&mut self, form: Object) -> Result<Option<TypedConstant>, Error> {
        let mut args = it(form);
        let head = args.next_e(&self.goos.heap)?;
        let Ok(op) = head.symi_e() else {
            return Ok(None);
        };
        let at = head.span.or(form.span).ok_or("missing source location")?;
        if let Some(op) = Arithmetic::lookup(op) {
            op.check_args(args.p, &self.goos.heap)?;
            let mut constants = Vec::new();
            while let Some(arg) = args.next(&self.goos.heap) {
                let arg = arg?;
                let Some(value) = self.constant_eval(arg)? else {
                    return Ok(None);
                };
                constants.push((arg, value));
            }
            let Some((first, c)) = constants.first() else {
                return Err(form.err("expected an argument"));
            };
            let ty = c.ty;
            let mode = self.math_mode(ty, *first)?;
            let negate = constants.len() == 1 && matches!(op, Arithmetic::Math(MathOp::Sub));
            let value = Self::combine_constants(op, form, mode, constants, negate)?;
            return Ok(Some(TypedConstant { ty, value }));
        }
        match op {
            sym!("size-of") | sym!("element-psize-of") => self.type_size(op, args, form).map(Some),
            sym!("the") => {
                let [spec, expr] = args.collect_exact(&self.goos.heap)?;
                let Some(mut c) = self.constant_eval(expr)? else {
                    return Ok(None);
                };
                let ty = self.parse_typespec(spec)?;
                if ty != c.ty {
                    if self.value_type(ty, form)?.is_some_and(|v| v.fpr)
                        || self.value_type(c.ty, form)?.is_some_and(|v| v.fpr)
                    {
                        return Ok(None);
                    }
                    let shift = self.cast_shift(c.ty, ty, form)?;
                    if shift != 0 {
                        c.value = Self::fold_shift(c.value, shift);
                    }
                    c.ty = ty;
                }
                Ok(Some(c))
            }
            sym!("ash") => {
                let [value, shift] = args.collect_exact(&self.goos.heap)?;
                let Some(mut c) = self.constant_eval(value)? else {
                    return Ok(None);
                };
                let Some(count) = self.constant_eval(shift)? else {
                    return Ok(None);
                };
                let mode = self.math_mode(c.ty, value)?;
                if mode == MathMode::Float {
                    return Err(value.err("ash requires an integer"));
                }
                let n = match count.value {
                    Constant::Integer(x) => x,
                    Constant::Unsigned(x) => x as i64,
                    Constant::Float(_) => return Err(shift.err("expected an integer shift count")),
                };
                c.value = Self::fold_shift(Self::fold_coerce(c.value, mode, value)?, n);
                Ok(Some(c))
            }
            sym!("lognot") | sym!("abs") => {
                let [arg] = args.collect_exact(&self.goos.heap)?;
                let Some(mut c) = self.constant_eval(arg)? else {
                    return Ok(None);
                };
                let mode = self.math_mode(c.ty, arg)?;
                c.value = match (op, Self::fold_coerce(c.value, mode, arg)?) {
                    (sym!("lognot"), Constant::Integer(n)) => Constant::Integer(!n),
                    (sym!("lognot"), Constant::Unsigned(n)) => Constant::Unsigned(!n),
                    (sym!("lognot"), _) => return Err(arg.err("expected an integer")),
                    (_, Constant::Integer(n)) => Constant::Integer(n.wrapping_abs()),
                    _ => return Err(arg.err("abs requires a signed integer")),
                };
                Ok(Some(c))
            }
            _ => {
                if asm::Asm::lookup(op).is_some()
                    || self.lookup_local(Symbol::Interned(op)).is_some()
                    || self.global_function(op, at).is_some()
                {
                    return Ok(None);
                }
                self.try_compile_enum(op, at, args)
            }
        }
    }

    pub(super) fn fold_args(
        &mut self,
        op: Arithmetic,
        mut args: ListIterator,
    ) -> Result<Option<Folded>, Error> {
        op.check_args(args.p, &self.goos.heap)?;
        if matches!(op, Arithmetic::Math(MathOp::Div | MathOp::Rem)) {
            return Ok(None);
        }
        let mut constants = Vec::new();
        let mut remaining = Vec::new();
        let mut first_constant = false;
        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            if let Some(c) = self.constant_eval(arg)? {
                if remaining.is_empty() {
                    first_constant = true;
                }
                constants.push((arg, c));
            } else {
                remaining.push(arg);
            }
        }
        if constants.is_empty() {
            return Ok(None);
        }
        // The original compiler kept source order without constants, but
        // consumed the other operands in reverse when it folded a constant.
        remaining.reverse();
        Ok(Some(Folded {
            constants,
            remaining,
            first_constant,
        }))
    }

    pub(super) fn combine_constants(
        op: Arithmetic,
        form: Object,
        mode: MathMode,
        constants: Vec<(Object, TypedConstant)>,
        negate_first: bool,
    ) -> Result<Constant, Error> {
        if matches!(op, Arithmetic::Log(_)) && mode == MathMode::Float {
            return Err(form.err("expected an integer"));
        }
        let mut constants = constants.into_iter();
        let (arg, c) = constants.next().unwrap();
        let mut value = Self::fold_coerce(c.value, mode, arg)?;
        if negate_first {
            value = Self::negate(value);
        }
        for (arg, c) in constants {
            let rhs = Self::fold_coerce(c.value, mode, arg)?;
            value = op.combine(mode, form, arg, &value, &rhs)?;
        }
        Ok(value)
    }

    pub(super) fn type_size(
        &mut self,
        op: SymId,
        mut args: ListIterator,
        form: Object,
    ) -> Result<TypedConstant, Error> {
        let [spec] = args.collect_exact(&self.goos.heap)?;
        let size = if op == sym!("element-psize-of") {
            let ty = self.parse_typespec(spec)?;
            let inline = self.value_type(ty, form)?.is_none();
            self.field_layout(ty, inline, form)?.stride
        } else {
            self.defs
                .lookup_type(&self.goos.st, spec.symi_e()?, spec.span.unwrap_or(form.span_e()?))?
                .flag_size()
        };
        Ok(TypedConstant {
            ty: self.specs.simple(sym!("int")),
            value: Constant::Integer(size.into()),
        })
    }

    pub(super) fn cast_shift(
        &mut self,
        src: TypeSpecId,
        ty: TypeSpecId,
        form: Object,
    ) -> Result<i64, Error> {
        let from = self.specs.get(src).base;
        let to = self.specs.get(ty).base;
        let shift = if to == sym!("binteger")
            && self.value_type(src, form)?.is_some_and(|v| v.integer)
        {
            3
        } else if from == sym!("binteger") && self.value_type(ty, form)?.is_some_and(|v| v.integer)
        {
            -3
        } else {
            0
        };
        Ok(shift)
    }

    pub(super) fn negate(c: Constant) -> Constant {
        match c {
            Constant::Integer(n) => Constant::Integer(n.wrapping_neg()),
            Constant::Unsigned(n) => Constant::Unsigned(n.wrapping_neg()),
            Constant::Float(n) => Constant::Float(-n),
        }
    }

    pub(super) fn fold_shift(c: Constant, count: i64) -> Constant {
        let right = count < 0;
        let amount = (count.unsigned_abs() & 63) as u8;
        match (c, right) {
            (Constant::Integer(x), false) => Constant::Integer(x << amount),
            (Constant::Integer(x), true) => Constant::Integer(x >> amount),
            (Constant::Unsigned(x), false) => Constant::Unsigned(x << amount),
            (Constant::Unsigned(x), true) => Constant::Unsigned(x >> amount),
            _ => unreachable!(),
        }
    }

    pub(super) fn fold_log(op: Opcode, mode: MathMode, x: &Constant, y: &Constant) -> Constant {
        let bits = |c: &Constant| match c {
            Constant::Integer(n) => *n as u64,
            Constant::Unsigned(n) => *n,
            Constant::Float(_) => unreachable!(),
        };
        let n = match op {
            Opcode::Or => bits(x) | bits(y),
            Opcode::And => bits(x) & bits(y),
            Opcode::Xor => bits(x) ^ bits(y),
            Opcode::Nor => !(bits(x) | bits(y)),
            _ => unreachable!(),
        };
        match mode {
            MathMode::Int => Constant::Integer(n as i64),
            MathMode::Uint => Constant::Unsigned(n),
            MathMode::Float => unreachable!(),
        }
    }

    pub(super) fn fold_coerce(
        value: Constant,
        mode: MathMode,
        form: Object,
    ) -> Result<Constant, Error> {
        match (&value, mode) {
            (Constant::Integer(_), MathMode::Int)
            | (Constant::Unsigned(_), MathMode::Uint)
            | (Constant::Float(_), MathMode::Float) => Ok(value),
            (Constant::Integer(n), MathMode::Uint) => Ok(Constant::Unsigned(*n as u64)),
            (Constant::Unsigned(n), MathMode::Int) => Ok(Constant::Integer(*n as i64)),
            _ => Err(form.err("constant numeric coercion is not implemented")),
        }
    }

    pub(super) fn fold_math(
        op: MathOp,
        form: Object,
        arg: Object,
        x: &Constant,
        y: &Constant,
    ) -> Result<Constant, Error> {
        let mul_overflow = || form.err("32-bit multiplication overflow");
        let div_overflow = || form.err("32-bit division overflow");
        let zero = || arg.err("division by zero");
        // MULTU and DIVU sign-extend the low word into the 64-bit result.
        let unsigned_result = |op: &str, n: u32| {
            if n > i32::MAX as u32 {
                return Err(form.err(format!("{op} result {n:#x} would be negative on the EE")));
            }
            Ok(u64::from(n))
        };
        let value = match (x, y) {
            (Constant::Integer(x), Constant::Integer(y)) => Constant::Integer(match op {
                MathOp::Min => (*x).min(*y),
                MathOp::Max => (*x).max(*y),
                MathOp::Add => x.wrapping_add(*y),
                MathOp::Sub => x.wrapping_sub(*y),
                MathOp::Mul => {
                    let x = i32::try_from(*x).map_err(|_| mul_overflow())?;
                    let y = i32::try_from(*y).map_err(|_| mul_overflow())?;
                    x.checked_mul(y).ok_or_else(mul_overflow)?.into()
                }
                MathOp::Div | MathOp::Rem => {
                    let x = i32::try_from(*x).map_err(|_| div_overflow())?;
                    let y = i32::try_from(*y).map_err(|_| div_overflow())?;
                    if y == 0 {
                        return Err(zero());
                    }
                    let result = if op == MathOp::Rem {
                        x.checked_rem(y)
                    } else {
                        x.checked_div(y)
                    };
                    result.ok_or_else(div_overflow)?.into()
                }
            }),
            (Constant::Unsigned(x), Constant::Unsigned(y)) => Constant::Unsigned(match op {
                MathOp::Min => (*x).min(*y),
                MathOp::Max => (*x).max(*y),
                MathOp::Add => x.wrapping_add(*y),
                MathOp::Sub => x.wrapping_sub(*y),
                MathOp::Mul => {
                    let x = u32::try_from(*x).map_err(|_| mul_overflow())?;
                    let y = u32::try_from(*y).map_err(|_| mul_overflow())?;
                    unsigned_result("multu", x.checked_mul(y).ok_or_else(mul_overflow)?)?
                }
                MathOp::Div | MathOp::Rem => {
                    let x = u32::try_from(*x).map_err(|_| div_overflow())?;
                    let y = u32::try_from(*y).map_err(|_| div_overflow())?;
                    let result = if op == MathOp::Rem {
                        x.checked_rem(y)
                    } else {
                        x.checked_div(y)
                    };
                    unsigned_result("divu", result.ok_or_else(zero)?)?
                }
            }),
            (Constant::Float(x), Constant::Float(y)) => Constant::Float(match op {
                MathOp::Min => x.min(*y),
                MathOp::Max => x.max(*y),
                MathOp::Add => x + y,
                MathOp::Sub => x - y,
                MathOp::Mul => x * y,
                MathOp::Rem => return Err(form.err("remainder requires integers")),
                MathOp::Div => {
                    if *y == 0.0 {
                        return Err(zero());
                    }
                    let result = x / y;
                    if !result.is_finite() {
                        return Err(div_overflow());
                    }
                    result
                }
            }),
            _ => return Err(arg.err("incompatible arithmetic operands")),
        };
        Ok(value)
    }

    pub(super) fn try_compile_enum(
        &mut self,
        op: SymId,
        at: SpanRef,
        mut args: ListIterator,
    ) -> Result<Option<TypedConstant>, Error> {
        let Some(ty) = self.defs.try_lookup_type(op, at) else {
            return Ok(None);
        };
        let TypeKind::Enum(e) = &ty.kind else {
            return Ok(None);
        };
        let member = |arg: Object| {
            e.entries
                .get(&arg.symi_e()?)
                .copied()
                .ok_or_else(|| arg.err("unknown enum member"))
        };
        let n = if e.bit_list {
            let mut mask = 0;
            while let Some(arg) = args.next(&self.goos.heap) {
                mask |= 1u64 << member(arg?)?;
            }
            if e.base.sign_extend {
                let shift = 64 - 8 * e.base.size;
                Constant::Integer(((mask << shift) as i64) >> shift)
            } else {
                Constant::Unsigned(mask)
            }
        } else {
            let [arg] = args.collect_exact(&self.goos.heap)?;
            let n = member(arg)?;
            if e.base.sign_extend {
                Constant::Integer(n as i64)
            } else {
                Constant::Unsigned(n)
            }
        };
        Ok(Some(TypedConstant {
            ty: self.specs.simple(op),
            value: n,
        }))
    }

    fn constant_integer<T: TryFrom<i64> + TryFrom<u64>>(
        &mut self,
        form: Object,
        expected: &str,
    ) -> Result<T, Error> {
        match self.constant_eval(form)?.map(|v| v.value) {
            Some(Constant::Integer(n)) => T::try_from(n).map_err(|_| form.err(expected)),
            Some(Constant::Unsigned(n)) => T::try_from(n).map_err(|_| form.err(expected)),
            _ => Err(form.err("expected a constant integer")),
        }
    }

    pub fn constant_i64(&mut self, form: Object) -> Result<i64, Error> {
        self.constant_integer(form, "expected a signed 64-bit integer")
    }

    pub fn constant_u64(&mut self, form: Object) -> Result<u64, Error> {
        self.constant_integer(form, "expected an unsigned 64-bit integer")
    }

    pub fn constant_u32(&mut self, form: Object) -> Result<u32, Error> {
        self.constant_u64(form)?
            .try_into()
            .map_err(|_| form.err("expected a nonnegative 32-bit integer"))
    }
}
