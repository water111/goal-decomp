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

    pub(super) fn check_mode(self, mode: MathMode, form: Object) -> Result<(), Error> {
        match (self, mode) {
            (Self::Log(_), MathMode::Float) => Err(form.err("expected an integer")),
            (Self::Math(MathOp::Mul | MathOp::Div | MathOp::Rem), MathMode::Bint) => {
                Err(form.err("boxed multiplication and division are not implemented"))
            }
            _ => Ok(()),
        }
    }

    /// Binary operators take exactly two operands, in order. The others take any
    /// number, and constants among them are folded together.
    pub(super) fn is_binary(self) -> bool {
        matches!(self, Self::Math(MathOp::Div | MathOp::Rem) | Self::Log(Opcode::Nor))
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

/// A form after constant folding: its macro expansion, which can be compiled
/// without expanding macros again, and its value if it is a constant.
pub(super) type Folding = (Object, Option<TypedConstant>);

impl FileCompiler<'_> {
    // A failed probe must leave the function untouched. Macro expansion and
    // definition lookups still happen, just as they do during compilation.
    pub(super) fn fold(&mut self, form: Object) -> Result<Folding, Error> {
        self.with_expanded_form(form, Self::fold_expanded)
    }

    fn numeric_literal(&mut self, form: Object) -> Option<TypedConstant> {
        let (name, value) = match form.value {
            Value::SInteger(n) => ("int", Constant::Int(n)),
            Value::UInteger(n) => ("uint", Constant::Int(n as i64)),
            Value::Float(n) => ("float", Constant::Float(n as f32)),
            _ => return None,
        };
        Some(TypedConstant {
            ty: self.specs.simple(self.goos.st.intern(name)),
            value,
        })
    }

    pub(super) fn fold_expanded(&mut self, form: Object) -> Result<Folding, Error> {
        match form.value {
            Value::Pair(_) => self.fold_pair(form),
            _ => Ok((form, self.numeric_literal(form))),
        }
    }

    /// Fold each operand on its own: its expanded code, and its value if constant.
    pub(super) fn fold_operands(&mut self, mut args: ListIterator) -> Result<Vec<Folding>, Error> {
        let mut folded = Vec::new();
        while let Some(arg) = args.next(&self.goos.heap) {
            folded.push(self.fold(arg?)?);
        }
        Ok(folded)
    }

    fn fold_pair(&mut self, form: Object) -> Result<Folding, Error> {
        let mut args = it(form);
        let head = args.next_e(&self.goos.heap)?;
        let Ok(op) = head.symi_e() else {
            return Ok((form, None));
        };
        let at = head.span.or(form.span).ok_or("missing source location")?;
        let arithmetic = Arithmetic::lookup(op);
        // Only these forms fold their operands; `None` takes any number.
        let arity = match op {
            sym!("the") | sym!("the-as") => return self.fold_the(head, args, form),
            sym!("offset-of") | sym!("size-of") | sym!("element-psize-of") => {
                let n = if op == sym!("offset-of") {
                    self.offset_of(args)?
                } else {
                    i64::from(self.type_size(op, args, form)?)
                };
                let ty = self.specs.simple(sym!("int"));
                return Ok((form, Some(TypedConstant { ty, value: Constant::Int(n) })));
            }
            sym!("ash") => Some(2),
            sym!("lognot") | sym!("abs") => Some(1),
            _ if arithmetic.is_some_and(Arithmetic::is_binary) => Some(2),
            _ if arithmetic.is_some() => None,
            _ if asm::Asm::lookup(op).is_some()
                || self.lookup_local(Symbol::Interned(op)).is_some()
                || self.global_function(op, at).is_some() =>
            {
                return Ok((form, None));
            }
            _ => return Ok((form, self.try_compile_enum(op, at, args)?)),
        };

        let folded = self.fold_operands(args)?;
        if let Some(n) = arity
            && folded.len() != n
        {
            return Err(form.err(format!("expected {n} arguments")));
        }
        let items: Vec<_> = std::iter::once(head).chain(folded.iter().map(|&(code, _)| code)).collect();
        let code = self.goos.heap.alloc_list(&items, form.span_e()?);
        let Some(constants) = folded
            .into_iter()
            .map(|(arg, c)| c.map(|c| (arg, c)))
            .collect::<Option<Vec<_>>>()
        else {
            return Ok((code, None));
        };
        let value = match arithmetic {
            Some(op) => {
                let negate = constants.len() == 1 && matches!(op, Arithmetic::Math(MathOp::Sub));
                self.fold_constants(op, form, constants, negate)?.0
            }
            None => self.fold_unary(op, constants)?,
        };
        Ok((code, Some(value)))
    }

    /// `the-as` preserves the bits. `the` converts the value.
    fn fold_the(&mut self, head: Object, mut args: ListIterator, form: Object) -> Result<Folding, Error> {
        let [spec, expr] = args.collect_exact(&self.goos.heap)?;
        let (expr, value) = self.fold(expr)?;
        let code = self.goos.heap.alloc_list(&[head, spec, expr], form.span_e()?);
        let Some(mut c) = value else {
            return Ok((code, None));
        };
        let ty = self.parse_typespec(spec)?;
        if head.symi_e()? == sym!("the-as") {
            let float = self.value_type(ty)?.is_some_and(|v| v.fpr);
            c.value = match (c.value, float) {
                (Constant::Float(x), false) if self.numeric_mode(ty)? == Some(MathMode::Uint) => {
                    Constant::Int(i64::from(x.to_bits()))
                }
                (Constant::Float(x), false) => Constant::Int(x.to_bits() as i32 as i64),
                (Constant::Int(x), true) => Constant::Float(f32::from_bits(x as u32)),
                (value, _) => value,
            };
        } else if ty != c.ty && self.numeric_mode(ty)? == Some(MathMode::Float) {
            let Constant::Int(n) = c.value else {
                return Ok((code, None));
            };
            // Leave inexact conversions to the EE and its rounding mode.
            if !matches!(self.numeric_mode(c.ty)?, Some(MathMode::Int | MathMode::Uint))
                || i32::try_from(n).is_err()
                || n as f32 as i64 != n
            {
                return Ok((code, None));
            }
            c.value = Constant::Float(n as f32);
        } else if ty != c.ty {
            if self.value_type(c.ty)?.is_some_and(|v| v.fpr) {
                return Ok((code, None));
            }
            let shift = self.cast_shift(c.ty, ty)?;
            if shift != 0 {
                // A binteger is signed.
                c.value = Self::fold_shift(c.value, shift, MathMode::Int);
            }
        }
        c.ty = ty;
        Ok((code, Some(c)))
    }

    /// `ash`, `lognot` and `abs` of constants.
    fn fold_unary(
        &mut self,
        op: SymId,
        mut constants: Vec<(Object, TypedConstant)>,
    ) -> Result<TypedConstant, Error> {
        let count = (op == sym!("ash")).then(|| constants.pop().unwrap());
        let (arg, mut c) = constants.pop().unwrap();
        let mode = self.math_mode(c.ty, arg)?;
        c.value = match (op, c.value) {
            (sym!("abs"), Constant::Float(x)) => Constant::Float(x.abs()),
            (sym!("abs"), Constant::Int(n)) if mode.is_signed() => Constant::Int(n.wrapping_abs()),
            (sym!("abs"), _) => return Err(arg.err("abs requires a signed integer or float")),
            (sym!("lognot"), Constant::Int(n)) => Constant::Int(!n),
            (sym!("lognot"), _) => return Err(arg.err("expected an integer")),
            (sym!("ash"), Constant::Int(_)) => {
                let (shift, count) = count.unwrap();
                let Constant::Int(count) = count.value else {
                    return Err(shift.err("expected an integer shift count"));
                };
                Self::fold_shift(c.value, count, mode)
            }
            (sym!("ash"), _) => return Err(arg.err("ash requires an integer")),
            _ => unreachable!(),
        };
        Ok(c)
    }

    /// Combine constant operands into one, negating the first for `-`. The
    /// first constant's type gives the result type and the math mode.
    pub(super) fn fold_constants(
        &mut self,
        op: Arithmetic,
        form: Object,
        constants: Vec<(Object, TypedConstant)>,
        negate_first: bool,
    ) -> Result<(TypedConstant, MathMode), Error> {
        let Some(&(first, TypedConstant { ty, .. })) = constants.first() else {
            return Err(form.err("expected an argument"));
        };
        let mode = self.math_mode(ty, first)?;
        op.check_mode(mode, first)?;
        let mut constants = constants.into_iter();
        let mut value = constants.next().unwrap().1.value;
        if negate_first {
            value = Self::negate(value);
        }
        for (arg, c) in constants {
            self.math_mode(c.ty, arg)?.check_implicit_noop_coercion(mode, arg)?;
            let rhs = c.value;
            value = match op {
                Arithmetic::Math(op) => Self::fold_math(op, mode, form, arg, value, rhs)?,
                Arithmetic::Log(op) => Self::fold_log(op, value, rhs),
            };
        }
        Ok((TypedConstant { ty, value }, mode))
    }

    fn type_size(&mut self, op: SymId, mut args: ListIterator, form: Object) -> Result<u32, Error> {
        let [spec] = args.collect_exact(&self.goos.heap)?;
        if op == sym!("element-psize-of") {
            let ty = self.parse_typespec(spec)?;
            let inline = self.value_type(ty)?.is_none();
            return Ok(self.field_layout(ty, inline, form)?.stride);
        }
        let at = spec.span.unwrap_or(form.span_e()?);
        Ok(self.defs.lookup_type(&self.goos.st, spec.symi_e()?, at)?.flag_size().into())
    }

    pub(super) fn cast_shift(&mut self, src: TypeSpecId, ty: TypeSpecId) -> Result<i64, Error> {
        let from = self.specs.get(src).base;
        let to = self.specs.get(ty).base;
        let shift = if to == sym!("binteger")
            && self.value_type(src)?.is_some_and(|v| v.integer)
        {
            3
        } else if from == sym!("binteger") && self.value_type(ty)?.is_some_and(|v| v.integer)
        {
            -3
        } else {
            0
        };
        Ok(shift)
    }

    pub(super) fn is_unsigned(&mut self, ty: TypeSpecId) -> Result<bool, Error> {
        Ok(self.value_type(ty)?.is_some_and(|v| v.integer && !v.sign_extend))
    }

    pub(super) fn negate(c: Constant) -> Constant {
        match c {
            Constant::Int(n) => Constant::Int(n.wrapping_neg()),
            Constant::Float(n) => Constant::Float(-n),
        }
    }

    pub(super) fn fold_shift(c: Constant, count: i64, mode: MathMode) -> Constant {
        let Constant::Int(x) = c else { unreachable!() };
        let amount = count.unsigned_abs() & 63;
        Constant::Int(if count >= 0 {
            x << amount
        } else if mode.is_signed() {
            x >> amount
        } else {
            ((x as u64) >> amount) as i64
        })
    }

    fn fold_log(op: Opcode, x: Constant, y: Constant) -> Constant {
        let (Constant::Int(x), Constant::Int(y)) = (x, y) else { unreachable!() };
        Constant::Int(match op {
            Opcode::Or => x | y,
            Opcode::And => x & y,
            Opcode::Xor => x ^ y,
            Opcode::Nor => !(x | y),
            _ => unreachable!(),
        })
    }

    /// Fold one step of `op` as the EE computes it. `mode` gives integers their signedness.
    pub(super) fn fold_math(
        op: MathOp,
        mode: MathMode,
        form: Object,
        arg: Object,
        x: Constant,
        y: Constant,
    ) -> Result<Constant, Error> {
        let zero = || arg.err("division by zero");
        let overflow = || {
            let what = if op == MathOp::Mul { "multiplication" } else { "division" };
            form.err(format!("32-bit {what} overflow"))
        };
        let (x, y) = match (x, y) {
            (Constant::Int(x), Constant::Int(y)) => (x, y),
            (Constant::Float(x), Constant::Float(y)) => {
                return Ok(Constant::Float(match op {
                    MathOp::Min => x.min(y),
                    MathOp::Max => x.max(y),
                    MathOp::Add => x + y,
                    MathOp::Sub => x - y,
                    MathOp::Mul => x * y,
                    MathOp::Div | MathOp::Rem if y == 0.0 => return Err(zero()),
                    MathOp::Rem => x - (x / y) as i32 as f32 * y,
                    MathOp::Div => Some(x / y).filter(|r| r.is_finite()).ok_or_else(overflow)?,
                }));
            }
            _ => return Err(arg.err("incompatible arithmetic operands")),
        };
        let unsigned = mode == MathMode::Uint;
        Ok(Constant::Int(match op {
            MathOp::Add => x.wrapping_add(y),
            MathOp::Sub => x.wrapping_sub(y),
            MathOp::Min | MathOp::Max => {
                let less = if unsigned { (x as u64) < (y as u64) } else { x < y };
                if less == (op == MathOp::Min) { x } else { y }
            }
            // The EE multiplies and divides 32-bit words.
            _ if unsigned => {
                let x = u32::try_from(x as u64).map_err(|_| overflow())?;
                let y = u32::try_from(y as u64).map_err(|_| overflow())?;
                let n = match op {
                    MathOp::Mul => x.checked_mul(y).ok_or_else(overflow)?,
                    MathOp::Div => x.checked_div(y).ok_or_else(zero)?,
                    _ => x.checked_rem(y).ok_or_else(zero)?,
                };
                // MULTU and DIVU sign-extend the low word into the 64-bit result.
                if n > i32::MAX as u32 {
                    let name = if op == MathOp::Mul { "multu" } else { "divu" };
                    return Err(form.err(format!("{name} result {n:#x} would be negative on the EE")));
                }
                n.into()
            }
            _ => {
                let x = i32::try_from(x).map_err(|_| overflow())?;
                let y = i32::try_from(y).map_err(|_| overflow())?;
                if y == 0 && op != MathOp::Mul {
                    return Err(zero());
                }
                let n = match op {
                    MathOp::Mul => x.checked_mul(y),
                    MathOp::Div => x.checked_div(y),
                    _ => x.checked_rem(y),
                };
                n.ok_or_else(overflow)?.into()
            }
        }))
    }

    pub(super) fn try_compile_enum(
        &mut self,
        op: SymId,
        at: SpanRef,
        mut args: ListIterator,
    ) -> Result<Option<TypedConstant>, Error> {
        let Some(ty) = self.defs.try_lookup_type(op, Some(at)) else {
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
                ((mask << shift) as i64) >> shift
            } else {
                mask as i64
            }
        } else {
            let [arg] = args.collect_exact(&self.goos.heap)?;
            member(arg)? as i64
        };
        Ok(Some(TypedConstant {
            ty: self.specs.simple(op),
            value: Constant::Int(n),
        }))
    }

    fn constant_integer<T: TryFrom<i64> + TryFrom<u64>>(
        &mut self,
        form: Object,
        expected: &str,
    ) -> Result<T, Error> {
        let Some(TypedConstant { ty, value: Constant::Int(n) }) = self.fold(form)?.1 else {
            return Err(form.err("expected a constant integer"));
        };
        let result = if self.is_unsigned(ty)? {
            T::try_from(n as u64).ok()
        } else {
            T::try_from(n).ok()
        };
        result.ok_or_else(|| form.err(expected))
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
