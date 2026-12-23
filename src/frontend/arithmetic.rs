use super::*;

impl FileCompiler<'_> {
    pub(super) fn numeric_mode(&mut self, ty: TypeSpecId) -> Result<Option<MathMode>, Error> {
        let Some(value) = self.value_type(ty)? else {
            return Ok(None);
        };
        Ok(if value.fpr {
            Some(MathMode::Float)
        } else if !value.integer {
            None
        } else if self.specs.get(ty).base == sym!("binteger") {
            Some(MathMode::Bint)
        } else if value.sign_extend {
            Some(MathMode::Int)
        } else {
            Some(MathMode::Uint)
        })
    }

    pub(super) fn math_mode(&mut self, ty: TypeSpecId, form: Object) -> Result<MathMode, Error> {
        self.numeric_mode(ty)?.ok_or_else(|| form.err("expected a number"))
    }

    /// Is this an address type? (pointer/structure)
    pub(super) fn is_address(&mut self, ty: TypeSpecId) -> Result<bool, Error> {
        let name = self.specs.get(ty).base;
        Ok(self.defs.is_subtype(name, sym!("pointer"))? || self.defs.is_subtype(name, sym!("structure"))?)
    }

    /// Coerce arguments to the appropriate type for math.
    pub(super) fn coerce_math(
        &mut self,
        val: Val,
        mode: MathMode,
        form: Object,
    ) -> Result<Val, Error> {
        // TODO: Generate conversion code for coercions that change the representation.
        self.math_mode(val.ty, form)?.check_implicit_noop_coercion(mode, form)?;
        Ok(val)
    }

    pub(super) fn math_arg(&mut self, arg: Object, mode: MathMode) -> Result<Val, Error> {
        let value = self.compile_form(arg, false)?;
        self.coerce_math(value, mode, arg)
    }

    /// Compile an integer operand into a register, failing with `message` otherwise.
    fn integer_operand(
        &mut self,
        arg: Object,
        message: &str,
    ) -> Result<(VRegId, TypeSpecId, MathMode), Error> {
        let input = self.compile_form(arg, false)?;
        let mode = self.math_mode(input.ty, arg)?;
        if mode == MathMode::Float {
            return Err(arg.err(message));
        }
        let ty = input.ty;
        Ok((self.to_vreg(&input, RegKind::Gpr, arg)?, ty, mode))
    }

    /// Compile an argument that should be an address.
    pub(super) fn address_arg(&mut self, arg: Object) -> Result<Val, Error> {
        let value = self.compile_form(arg, false)?;
        if !self.is_address(value.ty)? {
            return Err(arg.err("expected a pointer or structure"));
        }
        Ok(value)
    }

    /// The FPU has no remainder instruction. Compute x - trunc(x / y) * y.
    fn float_remainder(&mut self, x: Val, arg: Object, form: Object) -> Result<Val, Error> {
        // Read x once. The subtraction and division each need an FPR operand.
        // MATCH: could this be a macro instead?
        let x = Val::reg(x.ty, self.to_reg(&x, form)?);
        let minuend = self.to_vreg(&x, RegKind::Fpr, form)?;
        let dividend = self.to_vreg(&x, RegKind::Fpr, form)?;
        let y = self.math_arg(arg, MathMode::Float)?;
        let divisor = self.to_reg_of(&y, RegKind::Fpr, form)?;
        let quotient = self.new_reg(RegKind::Fpr);
        self.asm(Opcode::Divs, [VReg(quotient), VReg(dividend), divisor.operand()], form)?;
        self.asm(Opcode::Cvtws, [VReg(quotient), VReg(quotient)], form)?;
        self.asm(Opcode::Cvtsw, [VReg(quotient), VReg(quotient)], form)?;

        let factor = self.to_reg_of(&y, RegKind::Fpr, form)?;
        self.asm(Opcode::Muls, [VReg(quotient), VReg(quotient), factor.operand()], form)?;
        let dst = self.new_reg(RegKind::Fpr);
        self.asm(Opcode::Subs, [VReg(dst), VReg(minuend), VReg(quotient)], form)?;
        Ok(Val::reg(x.ty, dst))
    }

    fn emit_math(
        &mut self,
        op: MathOp,
        mode: MathMode,
        ty: TypeSpecId,
        lhs: VRegId,
        rhs: Val,
        form: Object,
    ) -> Result<Val, Error> {
        let opcode = match (op, mode) {
            (MathOp::Min, MathMode::Float) => Opcode::Mins,
            (MathOp::Max, MathMode::Float) => Opcode::Maxs,
            (MathOp::Min | MathOp::Max, _) => unreachable!(),
            (MathOp::Add, MathMode::Float) => Opcode::Adds,
            (MathOp::Sub, MathMode::Float) => Opcode::Subs,
            (MathOp::Mul, MathMode::Float) => Opcode::Muls,
            (MathOp::Div, MathMode::Float) => Opcode::Divs,
            (MathOp::Add, _) => Opcode::Daddu,
            (MathOp::Sub, _) => Opcode::Dsubu,
            (MathOp::Mul, MathMode::Int | MathMode::Bint) => Opcode::Mult,
            (MathOp::Mul, MathMode::Uint) => Opcode::Multu,
            (MathOp::Rem, MathMode::Float) => unreachable!(),
            (MathOp::Div | MathOp::Rem, MathMode::Int | MathMode::Bint) => Opcode::Div,
            (MathOp::Div | MathOp::Rem, MathMode::Uint) => Opcode::Divu,
        };
        let rhs = self.to_reg_of(&rhs, mode.reg_kind(), form)?;
        let dst = self.new_reg(mode.reg_kind());
        if matches!(opcode, Opcode::Div | Opcode::Divu) {
            self.asm(opcode, [VReg(lhs), rhs.operand()], form)?;
            let mov = if op == MathOp::Rem { Opcode::Mfhi } else { Opcode::Mflo };
            self.asm(mov, [VReg(dst)], form)?;
        } else {
            self.asm(opcode, [VReg(dst), VReg(lhs), rhs.operand()], form)?;
        }
        Ok(Val::reg(ty, dst))
    }

    /// Negate a float or integer value.
    fn compile_negate(&mut self, val: Val, mode: MathMode, form: Object) -> Result<Val, Error> {
        let ty = val.ty;
        let src = self.to_vreg(&val, mode.reg_kind(), form)?;
        let dst = self.new_reg(mode.reg_kind());
        let ir = match mode {
            MathMode::Float => Ir::Asm(Opcode::Negs, [VReg(dst), VReg(src)].into()),
            MathMode::Int | MathMode::Uint | MathMode::Bint => {
                Ir::Asm(Opcode::Dsubu, [VReg(dst), gpr(Gpr::R0), VReg(src)].into())
            }
        };
        self.emit(ir, form)?;
        Ok(Val::reg(ty, dst))
    }

    pub(super) fn shift_gpr(
        &mut self,
        src: VRegId,
        op: Opcode,
        amount: u8,
        form: Object,
    ) -> Result<VRegId, Error> {
        let (op, shift) = Self::shift_immediate(op, amount);
        self.gpr_op(op, [VReg(src), imm(shift)], form)
    }

    pub(super) fn shift_immediate(op: Opcode, amount: u8) -> (Opcode, Immediate) {
        let op = match (op, amount >= 32) {
            (Opcode::Dsll, true) => Opcode::Dsll32,
            (Opcode::Dsra, true) => Opcode::Dsra32,
            (Opcode::Dsrl, true) => Opcode::Dsrl32,
            (op, _) => op,
        };
        (op, Immediate::ShiftAmount(amount & 31))
    }

    pub(super) fn fixed_ash(
        &mut self,
        input: Val,
        mode: MathMode,
        count: i64,
        form: Object,
    ) -> Result<Val, Error> {
        let op = match (count < 0, mode) {
            (false, _) => Opcode::Dsll,
            (true, MathMode::Int | MathMode::Bint) => Opcode::Dsra,
            (true, _) => Opcode::Dsrl,
        };
        let ty = input.ty;
        let src = self.to_vreg(&input, RegKind::Gpr, form)?;
        let dst = self.shift_gpr(src, op, (count.unsigned_abs() & 63) as u8, form)?;
        Ok(Val::reg(ty, dst))
    }

    fn log_step(
        &mut self,
        op: Opcode,
        form: Object,
        first: Object,
        mode: MathMode,
        result: Val,
        arg: Object,
    ) -> Result<Val, Error> {
        let ty = result.ty;
        let immediate = match op {
            Opcode::And => Some(Opcode::Andi),
            Opcode::Or => Some(Opcode::Ori),
            Opcode::Xor => Some(Opcode::Xori),
            _ => None,
        };
        let (opcode, lhs, operand) = if let Some(op) = immediate
            && let Some(n) = result.integer()
            && let Ok(n) = u16::try_from(n)
        {
            let value = self.math_arg(arg, mode)?;
            let lhs = self.to_vreg(&value, RegKind::Gpr, arg)?;
            let imm = imm(Immediate::U16(n));
            (op, lhs, imm)
        } else {
            let lhs = self.to_vreg(&result, RegKind::Gpr, first)?;
            let rhs = self.math_arg(arg, mode)?;
            (op, lhs, VReg(self.to_vreg(&rhs, RegKind::Gpr, arg)?))
        };
        let dst = self.gpr_op(opcode, [VReg(lhs), operand], form)?;
        Ok(Val::reg(ty, dst))
    }

    /// Apply `op` to `result` and the next operand. With `address`, the operand
    /// is the base of `&+` and gives the sum its type.
    fn arithmetic_step(
        &mut self,
        op: Arithmetic,
        form: Object,
        first: Object,
        mode: MathMode,
        result: Val,
        arg: Object,
        address: bool,
    ) -> Result<Val, Error> {
        let op = match op {
            Arithmetic::Log(op) => return self.log_step(op, form, first, mode, result, arg),
            Arithmetic::Math(op) => op,
        };
        let kind = mode.reg_kind();
        let ty = result.ty;

        if op == MathOp::Rem && mode == MathMode::Float {
            return self.float_remainder(result, arg, form);
        }

        if matches!(op, MathOp::Min | MathOp::Max) && mode != MathMode::Float {
            // Preserve the accumulator before evaluating a possibly effectful RHS.
            let dst = self.new_gpr();
            self.move_to(IrReg::VReg(dst), &result, MovePolicy::Keep, first)?;
            let rhs = self.math_arg(arg, mode)?;
            let (other, _) = self.copy_to_gpr(&rhs, arg)?;
            let cmp = if mode.is_signed() { Opcode::Slt } else { Opcode::Sltu };
            let test = self.gpr_op(cmp, [VReg(dst), VReg(other)], form)?;
            let mov = if op == MathOp::Min { Opcode::Movz } else { Opcode::Movn };
            self.asm(mov, [VReg(dst), VReg(other), VReg(test)], form)?;
            return Ok(Val::reg(ty, dst));
        }

        let right = |c: &mut Self| {
            if address { c.address_arg(arg) } else { c.math_arg(arg, mode) }
        };

        if let Some(n) = result.integer() {
            match op {
                MathOp::Add if i32::try_from(n).is_ok() => {
                    let rhs = right(self)?;
                    let ty = rhs.ty;
                    if n == 0 && !address {
                        return Ok(Val::reg(ty, self.to_vreg(&rhs, kind, arg)?));
                    }
                    // &+ extends the address. Integer + starts a new sum.
                    let sum = if address {
                        rhs.displaced(n)
                    } else {
                        ValKind::Sum { terms: vec![rhs], constant: Some(n) }
                    };
                    return Ok(Val::new(ty, sum));
                }
                MathOp::Mul if (n as u64).is_power_of_two() => {
                    let rhs = right(self)?;
                    let src = self.to_vreg(&rhs, RegKind::Gpr, arg)?;
                    let shift = n.trailing_zeros() as u8;
                    let dst = if shift == 0 {
                        src
                    } else {
                        self.shift_gpr(src, Opcode::Dsll, shift, form)?
                    };
                    return Ok(Val::reg(ty, dst));
                }
                _ => (),
            }
        }
        // Finish an address that reads a hardware register before compiling
        // another operand, which may overwrite that register.
        if op == MathOp::Add
            && let ValKind::Sum { terms, .. } = &result.kind
            && self.is_address(ty)?
            && !terms.iter().any(|term| matches!(term.kind, ValKind::Hreg(_)))
        {
            return Ok(Val::new(ty, result.plus(right(self)?, None)));
        }

        let lhs = self.to_vreg(&result, kind, first)?;
        let rhs = right(self)?;
        let ty = if address { rhs.ty } else { ty };
        if let Some(n) = rhs.integer()
            && n > 0
            && (n as u64).is_power_of_two()
        {
            // DSRA rounds negative dividends down, unlike DIV which truncates toward zero.
            if op == MathOp::Div && mode != MathMode::Float {
                if n == 1 {
                    return Ok(Val::reg(ty, lhs));
                }
                return self.fixed_ash(Val::reg(ty, lhs), mode, -i64::from(n.trailing_zeros()), form);
            }
            // For signed dividends the remainder can be negative.
            if op == MathOp::Rem && mode == MathMode::Uint && n <= u32::MAX as i64 {
                let mask = n - 1;
                let dst = if let Ok(bits) = u16::try_from(mask) {
                    self.gpr_op(Opcode::Andi, [VReg(lhs), imm(Immediate::U16(bits))], form)?
                } else {
                    let bits = self.new_integer(mask, LoadKind::Operand, form)?;
                    self.gpr_op(Opcode::And, [VReg(lhs), VReg(bits)], form)?
                };
                return Ok(Val::reg(ty, dst));
            }
        }
        self.emit_math(op, mode, ty, lhs, rhs, form)
    }

    /// Apply an n-ary `op` across its operands. Without constants, the operands
    /// are applied left to right. Like the original, constants are instead
    /// folded into the starting value and the other operands applied in reverse,
    /// so a non-constant first operand comes last, and is added for `-`:
    /// (- a b 4) is -4 - b + a. With `pointer`, the first operand is the base of `&+`.
    fn compile_nary(
        &mut self,
        op: Arithmetic,
        form: Object,
        operands: Vec<constant::Folding>,
        pointer: bool,
    ) -> Result<Val, Error> {
        let sub = matches!(op, Arithmetic::Math(MathOp::Sub));
        let count = operands.len();
        let first_constant = operands.first().is_some_and(|(_, c)| c.is_some());
        let mut constants = Vec::new();
        let mut others = Vec::new();
        for (code, c) in operands {
            match c {
                Some(c) => constants.push((code, c)),
                None => others.push(code),
            }
        }

        if constants.is_empty() {
            let Some((&first, rest)) = others.split_first() else {
                return Err(form.err("expected an argument"));
            };
            let (mut result, mode) = if pointer {
                (self.address_arg(first)?, MathMode::Int)
            } else {
                let value = self.compile_form(first, false)?;
                let mode = self.math_mode(value.ty, first)?;
                (value, mode)
            };
            op.check_mode(mode, first)?;
            if rest.is_empty() {
                if sub {
                    return self.compile_negate(result, mode, form);
                }
                let ty = result.ty;
                let reg = self.to_vreg(&result, mode.reg_kind(), first)?;
                return Ok(Val::reg(ty, reg));
            }
            for &arg in rest {
                result = self.arithmetic_step(op, form, first, mode, result, arg, false)?;
            }
            return Ok(result);
        }

        let last = if first_constant { None } else { Some(others.remove(0)) };
        let first = constants[0].0;
        let negate = sub && (last.is_some() || count == 1);
        let (c, mode) = self.fold_constants(op, form, constants, negate)?;
        if pointer && mode == MathMode::Float {
            return Err(first.err("expected an integer byte offset"));
        }
        let mut result = c.into_val();
        for arg in others.into_iter().rev() {
            result = self.arithmetic_step(op, form, first, mode, result, arg, false)?;
        }
        if let Some(arg) = last {
            let op = if sub { Arithmetic::Math(MathOp::Add) } else { op };
            result = self.arithmetic_step(op, form, first, mode, result, arg, pointer)?;
        }
        Ok(result)
    }

    pub(super) fn compile_arithmetic(
        &mut self,
        op: Arithmetic,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        if op.is_binary() {
            let [a, b] = args.collect_exact(&self.goos.heap)?;
            let lhs = self.compile_form(a, false)?;
            let mode = self.math_mode(lhs.ty, a)?;
            op.check_mode(mode, a)?;
            return self.arithmetic_step(op, form, a, mode, lhs, b, false);
        }
        let operands = self.fold_operands(args)?;
        self.compile_nary(op, form, operands, false)
    }

    /// `(&+ base offsets...)` is `+` with an address as its first operand.
    pub(super) fn compile_pointer_add(
        &mut self,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let base = args.next_e(&self.goos.heap)?;
        if args.ended() {
            return Err(form.err("expected a byte offset"));
        }
        // The base is never folded.
        let mut operands = vec![(base, None)];
        operands.extend(self.fold_operands(args)?);
        self.compile_nary(Arithmetic::Math(MathOp::Add), form, operands, true)
    }

    pub(super) fn compile_lognot(
        &mut self,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let (src, ty, _) = self.integer_operand(arg, "expected an integer")?;
        Ok(Val::reg(ty, self.gpr_op(Opcode::Nor, [VReg(src), gpr(Gpr::R0)], form)?))
    }

    pub(super) fn compile_abs_or_sqrt(
        &mut self,
        op: SymId,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let value = self.compile_form(arg, false)?;
        let ty = value.ty;
        let mode = self.math_mode(ty, arg)?;
        if mode == MathMode::Float {
            let src = self.to_vreg(&value, RegKind::Fpr, arg)?;
            let dst = self.new_reg(RegKind::Fpr);
            let opcode = if op == sym!("abs") { Opcode::Abss } else { Opcode::Sqrts };
            self.asm(opcode, [VReg(dst), VReg(src)], form)?;
            return Ok(Val::reg(ty, dst));
        }
        if op == sym!("sqrtf") {
            return Err(arg.err("sqrtf requires a float"));
        }
        if !mode.is_signed() {
            return Err(arg.err("abs requires a signed integer or float"));
        }
        let src = self.to_vreg(&value, RegKind::Gpr, arg)?;
        let dst = self.gpr_copy(IrReg::VReg(src), form)?;
        let done = self.current.function.new_label();
        self.emit(Ir::branch(BranchCondition::LtZero(IrReg::VReg(dst)), done, true), form)?;
        self.asm(Opcode::Dsubu, [VReg(dst), gpr(Gpr::R0), VReg(dst)], form)?;
        self.current.function.bind_label(done);
        Ok(Val::reg(ty, dst))
    }

    pub(super) fn compile_ash(
        &mut self,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let [value, shift] = args.collect_exact(&self.goos.heap)?;
        let (src, ty, mode) = self.integer_operand(value, "ash requires an integer")?;
        let (shift, constant) = self.fold(shift)?;
        if let Some(count) = constant {
            let n = count
                .into_val()
                .integer()
                .ok_or_else(|| shift.err("expected an integer shift count"))?;
            return self.fixed_ash(Val::reg(ty, src), mode, n, form);
        }

        // Save the value before evaluating the variable shift count.
        let src = self.gpr_copy(IrReg::VReg(src), form)?;
        let (amount, _, _) = self.integer_operand(shift, "expected an integer shift count")?;
        let dst = self.new_gpr();
        let done = self.current.function.new_label();
        self.emit(Ir::branch(BranchCondition::GeZero(IrReg::VReg(amount)), done, true), form)?;
        self.asm(Opcode::Dsllv, [VReg(dst), VReg(src), VReg(amount)], form)?;
        let neg = self.gpr_op(Opcode::Dsubu, [gpr(Gpr::R0), VReg(amount)], form)?;
        let right = if mode.is_signed() { Opcode::Dsrav } else { Opcode::Dsrlv };
        self.asm(right, [VReg(dst), VReg(src), VReg(neg)], form)?;
        self.current.function.bind_label(done);
        Ok(Val::reg(ty, dst))
    }
}
