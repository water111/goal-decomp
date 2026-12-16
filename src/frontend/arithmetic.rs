use super::*;

impl FileCompiler<'_> {
    pub(super) fn math_mode(&mut self, ty: TypeSpecId, form: Object) -> Result<MathMode, Error> {
        let value = self
            .value_type(ty, form)?
            .ok_or_else(|| form.err("expected a number"))?;
        if value.fpr {
            Ok(MathMode::Float)
        } else if !value.integer {
            Err(form.err("expected a number"))
        } else if value.sign_extend {
            Ok(MathMode::Int)
        } else {
            Ok(MathMode::Uint)
        }
    }

    // Keep constants and offsets available for folding.
    fn first_math_arg(&mut self, form: Object) -> Result<(Val, MathMode), Error> {
        let val = self.compile_form(form, false)?;
        let mode = self.math_mode(val.ty, form)?;
        if let ValKind::Constant(c) = val.kind {
            let c = Self::fold_coerce(c, mode, form)?;
            return Ok((Val::new(val.ty, ValKind::Constant(c)), mode));
        }
        if matches!(val.kind, ValKind::Offset { .. } | ValKind::Hreg(_)) {
            return Ok((val, mode));
        }
        let ty = val.ty;
        let reg = self.to_reg_kind(val, mode.reg_kind(), form)?;
        Ok((Val::reg(ty, reg, false), mode))
    }

    pub(super) fn coerce_math(
        &mut self,
        val: Val,
        mode: MathMode,
        form: Object,
    ) -> Result<Val, Error> {
        if let ValKind::Constant(c) = val.kind {
            let c = Self::fold_coerce(c, mode, form)?;
            return Ok(Val::new(val.ty, ValKind::Constant(c)));
        }
        // Signed and unsigned integers share the same register representation.
        // Keep the source type for loads so they extend with the right sign.
        if self.math_mode(val.ty, form)?.reg_kind() != mode.reg_kind() {
            return Err(form.err("numeric coercion is not implemented"));
        }
        Ok(val)
    }

    fn compile_negate(&mut self, val: Val, mode: MathMode, form: Object) -> Result<Val, Error> {
        let ty = val.ty;
        if let ValKind::Constant(c) = val.kind {
            return Ok(Val::new(ty, ValKind::Constant(Self::negate(c))));
        }
        let (src, _) = self.to_reg(val, form)?;
        let dst = self.new_reg(mode.reg_kind());
        let ir = match mode {
            MathMode::Float => Ir::Asm(Opcode::Negs, [VReg(dst), VReg(src)].into()),
            MathMode::Int | MathMode::Uint => {
                Ir::Asm(Opcode::Dsubu, [VReg(dst), gpr(Gpr::R0), VReg(src)].into())
            }
        };
        self.emit(ir, form)?;
        Ok(Val::reg(ty, dst, false))
    }

    pub(super) fn is_address(&mut self, ty: TypeSpecId, form: Object) -> Result<bool, Error> {
        let name = self.specs.get(ty).base;
        let at = form
            .span
            .or(self.macro_site)
            .ok_or("missing source location")?;
        Ok(self.defs.is_subtype(name, sym!("pointer"), at)?
            || self.defs.is_subtype(name, sym!("structure"), at)?)
    }

    pub(super) fn is_offset(&mut self, ty: TypeSpecId, form: Object) -> Result<bool, Error> {
        Ok(self
            .value_type(ty, form)?
            .is_some_and(|v| v.integer && v.size <= 8))
    }

    fn byte_offset(&mut self, arg: Object) -> Result<Val, Error> {
        let value = self.compile_form(arg, false)?;
        if !self.is_offset(value.ty, arg)? {
            return Err(arg.err("expected an integer byte offset"));
        }
        Ok(value)
    }

    fn fold_byte_offsets(
        &mut self,
        args: ListIterator,
        form: Object,
    ) -> Result<Option<Val>, Error> {
        let add = Arithmetic::Math(MathOp::Add);
        let Some(fold) = self.fold_args(add, args)? else {
            return Ok(None);
        };
        for (arg, c) in &fold.constants {
            if !self.is_offset(c.ty, *arg)? {
                return Err(arg.err("expected an integer byte offset"));
            }
        }
        let delta = Self::combine_constants(add, form, MathMode::Int, fold.constants, false)?;
        let mut sum = self.simple_val("int", ValKind::Constant(delta));
        for arg in fold.remaining {
            let offset = self.byte_offset(arg)?;
            sum = self.add_offset(sum.ty, offset, sum, form)?;
        }
        Ok(Some(sum))
    }

    fn add_offset(
        &mut self,
        ty: TypeSpecId,
        base: Val,
        offset: Val,
        form: Object,
    ) -> Result<Val, Error> {
        if let Some(delta) = offset.integer().and_then(|n| i32::try_from(n).ok()) {
            return Ok(Val::new(ty, base.displaced(delta)));
        }
        let offset = self.to_gpr(offset, form)?.0;
        let ptr = self.gpr_source(base, form)?.0;
        let dst = self.add_gpr(offset.operand(), ptr.operand(), form)?;
        Ok(Val::reg(ty, dst, false))
    }

    pub(super) fn compile_pointer_add(
        &mut self,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let first = args.next_e(&self.goos.heap)?;
        if args.ended() {
            return Err(form.err("expected a byte offset"));
        }

        // Fold the offsets as a sum, keeping the pointer out of integer arithmetic.
        let offset = self.fold_byte_offsets(it(args.p), form)?;
        let mut base = self.compile_form(first, false)?;
        let ty = base.ty;
        if !self.is_address(ty, first)? {
            return Err(first.err("expected a pointer or structure"));
        }
        if let Some(offset) = offset {
            return self.add_offset(ty, base, offset, form);
        }

        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            let offset = self.byte_offset(arg)?;
            if matches!(base.kind, ValKind::Offset { .. }) {
                base = Val::new(ty, base.indexed(offset, 1, 0));
            } else {
                let ptr = self.gpr_source(base, first)?.0;
                let offset = self.to_gpr(offset, arg)?.0;
                let dst = self.add_gpr(ptr.operand(), offset.operand(), form)?;
                base = Val::reg(ty, dst, false);
            }
        }
        Ok(base)
    }

    pub(super) fn compile_arithmetic(
        &mut self,
        op: Arithmetic,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        if let Some(fold) = self.fold_args(op, it(args.p))? {
            return self.compile_folded(op, form, fold);
        }
        let first = args.next_e(&self.goos.heap)?;
        let sub = matches!(op, Arithmetic::Math(MathOp::Sub));
        let (mut result, mode) = self.first_math_arg(first)?;
        if sub && args.ended() {
            return self.compile_negate(result, mode, form);
        }
        if matches!(op, Arithmetic::Log(_)) && mode == MathMode::Float {
            return Err(first.err("expected an integer"));
        }
        while let Some(arg) = args.next(&self.goos.heap) {
            let arg = arg?;
            result = self.arithmetic_step(op, form, first, result, arg)?;
        }
        Ok(result)
    }

    fn compile_folded(
        &mut self,
        op: Arithmetic,
        form: Object,
        mut fold: constant::Folded,
    ) -> Result<Val, Error> {
        let sub = matches!(op, Arithmetic::Math(MathOp::Sub));
        let negate = sub
            && (!fold.first_constant || (fold.constants.len() == 1 && fold.remaining.is_empty()));
        let (first, c) = &fold.constants[0];
        let first = *first;
        // (- a b 4) starts at -4, subtracts b and finally adds a.
        let base = if !sub || fold.first_constant {
            None
        } else {
            fold.remaining.pop()
        };

        let ty = c.ty;
        let mode = self.math_mode(ty, first)?;
        let value = Self::combine_constants(op, form, mode, fold.constants, negate)?;
        let mut result = Val::new(ty, ValKind::Constant(value));
        for arg in fold.remaining {
            result = self.arithmetic_step(op, form, first, result, arg)?;
        }
        if let Some(arg) = base {
            let op = Arithmetic::Math(MathOp::Add);
            result = self.arithmetic_step(op, form, first, result, arg)?;
        }
        Ok(result)
    }

    fn math_arg(&mut self, arg: Object, mode: MathMode) -> Result<Val, Error> {
        let value = self.compile_form(arg, false)?;
        self.coerce_math(value, mode, arg)
    }

    fn arithmetic_step(
        &mut self,
        op: Arithmetic,
        form: Object,
        first: Object,
        result: Val,
        arg: Object,
    ) -> Result<Val, Error> {
        let op = match op {
            Arithmetic::Log(op) => return self.log_step(op, form, first, result, arg),
            Arithmetic::Math(op) => op,
        };
        let ty = result.ty;
        let mode = self.math_mode(ty, first)?;
        let kind = mode.reg_kind();

        // A folded integer is the displacement or scale of the next operand.
        if let Some(n) = result.integer() {
            match (op, i32::try_from(n)) {
                (MathOp::Add, Ok(delta)) => {
                    return Ok(Val::new(ty, self.math_arg(arg, mode)?.displaced(delta)));
                }
                (MathOp::Mul, Ok(scale)) => {
                    return Ok(Val::new(ty, self.math_arg(arg, mode)?.scaled(scale)));
                }
                (MathOp::Mul, _) if (n as u64).is_power_of_two() => {
                    let value = self.math_arg(arg, mode)?;
                    let mut shifted =
                        self.fixed_ash(value, mode, i64::from(n.trailing_zeros()), form)?;
                    shifted.ty = ty;
                    return Ok(shifted);
                }
                _ => (),
            }
        }

        let (lhs, rhs) = if matches!(op, MathOp::Div | MathOp::Rem) {
            // Division and remainder bypass fold_args and can still have two literals.
            let rhs = self.math_arg(arg, mode)?;
            if let (ValKind::Constant(x), ValKind::Constant(y)) = (&result.kind, &rhs.kind) {
                let value = Self::fold_math(op, form, arg, x, y)?;
                return Ok(Val::new(ty, ValKind::Constant(value)));
            }

            // DSRA rounds negative dividends down, unlike DIV which truncates toward zero.
            if op == MathOp::Div
                && mode != MathMode::Float
                && let Some(n) = rhs.integer()
                && n > 0
                && (n as u64).is_power_of_two()
            {
                if n == 1 {
                    let (reg, ty) = self.to_reg(result, first)?;
                    return Ok(Val::reg(ty, reg, false));
                }
                return self.fixed_ash(result, mode, -i64::from(n.trailing_zeros()), form);
            }

            (self.to_reg_kind(result, kind, first)?, rhs)
        } else {
            let lhs = self.to_reg_kind(result, kind, first)?;
            (lhs, self.math_arg(arg, mode)?)
        };
        let rhs = match rhs.kind {
            ValKind::Hreg(reg) if kind.matches(&reg) => IrReg::Hreg(reg),
            _ => IrReg::VReg(self.to_reg_kind(rhs, kind, arg)?),
        };
        self.emit_math(op, mode, ty, lhs, rhs, form)
    }

    fn emit_math(
        &mut self,
        op: MathOp,
        mode: MathMode,
        ty: TypeSpecId,
        lhs: VRegId,
        rhs: IrReg,
        form: Object,
    ) -> Result<Val, Error> {
        let opcode = match (op, mode) {
            (MathOp::Min, MathMode::Float) => Opcode::Mins,
            (MathOp::Max, MathMode::Float) => Opcode::Maxs,
            (MathOp::Min | MathOp::Max, MathMode::Int) => Opcode::Slt,
            (MathOp::Min | MathOp::Max, MathMode::Uint) => Opcode::Sltu,
            (MathOp::Add, MathMode::Float) => Opcode::Adds,
            (MathOp::Sub, MathMode::Float) => Opcode::Subs,
            (MathOp::Mul, MathMode::Float) => Opcode::Muls,
            (MathOp::Div, MathMode::Float) => Opcode::Divs,
            (MathOp::Add, _) => Opcode::Daddu,
            (MathOp::Sub, _) => Opcode::Dsubu,
            (MathOp::Mul, MathMode::Int) => Opcode::Mult,
            (MathOp::Mul, MathMode::Uint) => Opcode::Multu,
            (MathOp::Rem, MathMode::Float) => return Err(form.err("remainder requires integers")),
            (MathOp::Div | MathOp::Rem, MathMode::Int) => Opcode::Div,
            (MathOp::Div | MathOp::Rem, MathMode::Uint) => Opcode::Divu,
        };
        let dst = self.new_reg(mode.reg_kind());
        if matches!(opcode, Opcode::Slt | Opcode::Sltu) {
            let other = self.new_gpr();
            let test = self.new_gpr();
            // Preserve the initialization of the conditional move's destination.
            self.emit(
                Ir::Move {
                    dst: IrReg::VReg(dst),
                    src: IrReg::VReg(lhs),
                    width: MoveWidth::Infer,
                    policy: MovePolicy::NoCoalesce,
                },
                form,
            )?;
            self.emit(Ir::copy(IrReg::VReg(other), rhs), form)?;
            self.emit(Ir::Asm(opcode, [VReg(test), VReg(dst), VReg(other)].into()), form)?;
            let mov = if op == MathOp::Min {
                Opcode::Movz
            } else {
                Opcode::Movn
            };
            self.emit(Ir::Asm(mov, [VReg(dst), VReg(other), VReg(test)].into()), form)?;
        } else if matches!(opcode, Opcode::Div | Opcode::Divu) {
            self.emit(Ir::Asm(opcode, [VReg(lhs), rhs.operand()].into()), form)?;
            let mov = if op == MathOp::Rem {
                Opcode::Mfhi
            } else {
                Opcode::Mflo
            };
            self.emit(Ir::Asm(mov, [VReg(dst)].into()), form)?;
        } else {
            self.emit(Ir::Asm(opcode, [VReg(dst), VReg(lhs), rhs.operand()].into()), form)?;
        }
        Ok(Val::reg(ty, dst, false))
    }

    pub(super) fn compile_lognot(
        &mut self,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let (input, mode) = self.first_math_arg(arg)?;
        if mode == MathMode::Float {
            return Err(arg.err("expected an integer"));
        }
        let ty = input.ty;
        if let ValKind::Constant(c) = input.kind {
            let value = match c {
                Constant::Integer(n) => Constant::Integer(!n),
                Constant::Unsigned(n) => Constant::Unsigned(!n),
                Constant::Float(_) => unreachable!(),
            };
            return Ok(Val::new(ty, ValKind::Constant(value)));
        }
        let (src, _) = self.to_reg(input, arg)?;
        let dst = self.new_gpr();
        self.emit(Ir::Asm(Opcode::Nor, [VReg(dst), VReg(src), gpr(Gpr::R0)].into()), form)?;
        Ok(Val::reg(ty, dst, false))
    }

    fn log_step(
        &mut self,
        op: Opcode,
        form: Object,
        first: Object,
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
            let lhs = self.integer_arg(arg)?;
            let imm = Ee(Operand::Immediate(Immediate::U16(n)));
            (op, lhs, imm)
        } else {
            let (lhs, _) = self.to_reg(result, first)?;
            (op, lhs, VReg(self.integer_arg(arg)?))
        };
        let dst = self.new_gpr();
        self.emit(Ir::Asm(opcode, [VReg(dst), VReg(lhs), operand].into()), form)?;
        Ok(Val::reg(ty, dst, false))
    }

    fn integer_arg(&mut self, arg: Object) -> Result<VRegId, Error> {
        let value = self.compile_form(arg, false)?;
        if self.math_mode(value.ty, arg)? == MathMode::Float {
            return Err(arg.err("expected an integer"));
        }
        let (reg, _) = self.to_reg(value, arg)?;
        Ok(reg)
    }

    pub(super) fn compile_abs(
        &mut self,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let [arg] = args.collect_exact(&self.goos.heap)?;
        let (input, mode) = self.first_math_arg(arg)?;
        if mode != MathMode::Int {
            return Err(arg.err("abs requires a signed integer"));
        }
        let ty = input.ty;
        if let ValKind::Constant(Constant::Integer(n)) = input.kind {
            return Ok(Val::new(ty, ValKind::Constant(Constant::Integer(n.wrapping_abs()))));
        }

        let (src, _) = self.to_reg(input, arg)?;
        let dst = self.new_gpr();
        self.copy_reg(dst, src, form)?;
        let done = self.current.function.new_label();
        self.emit(
            Ir::Branch {
                condition: BranchCondition::LtZero(IrReg::VReg(dst)),
                target: done,
                likely: true,
            },
            form,
        )?;
        self.emit(Ir::Asm(Opcode::Dsubu, [VReg(dst), gpr(Gpr::R0), VReg(dst)].into()), form)?;
        self.current.function.bind_label(done);
        Ok(Val::reg(ty, dst, false))
    }

    pub(super) fn fixed_ash(
        &mut self,
        input: Val,
        mode: MathMode,
        count: i64,
        form: Object,
    ) -> Result<Val, Error> {
        let ty = input.ty;
        let right = count < 0;
        let amount = (count.unsigned_abs() & 63) as u8;
        if let ValKind::Constant(c) = input.kind {
            let result = Self::fold_shift(c, count);
            return Ok(Val::new(ty, ValKind::Constant(result)));
        }

        let (src, _) = self.to_reg(input, form)?;
        let op = if !right {
            Opcode::Dsll
        } else if mode == MathMode::Int {
            Opcode::Dsra
        } else {
            Opcode::Dsrl
        };
        let dst = self.shift_gpr(src, op, amount, form)?;
        Ok(Val::reg(ty, dst, false))
    }

    pub(super) fn shift_gpr(
        &mut self,
        src: VRegId,
        op: Opcode,
        amount: u8,
        form: Object,
    ) -> Result<VRegId, Error> {
        let op = match (op, amount) {
            (_, 0..=31) => op,
            (Opcode::Dsll, 32..=63) => Opcode::Dsll32,
            (Opcode::Dsra, 32..=63) => Opcode::Dsra32,
            (Opcode::Dsrl, 32..=63) => Opcode::Dsrl32,
            _ => unreachable!(),
        };
        let dst = self.new_gpr();
        let sa = Ee(Operand::Immediate(Immediate::ShiftAmount(amount & 31)));
        self.emit(Ir::Asm(op, [VReg(dst), VReg(src), sa].into()), form)?;
        Ok(dst)
    }

    pub(super) fn compile_ash(
        &mut self,
        form: Object,
        mut args: ListIterator,
    ) -> Result<Val, Error> {
        let [value, shift] = args.collect_exact(&self.goos.heap)?;
        let (input, mode) = self.first_math_arg(value)?;
        let ty = input.ty;
        let right = match mode {
            MathMode::Int => Opcode::Dsrav,
            MathMode::Uint => Opcode::Dsrlv,
            MathMode::Float => return Err(value.err("ash requires an integer")),
        };
        let count = self.compile_form(shift, false)?;
        if self.math_mode(count.ty, shift)? == MathMode::Float {
            return Err(shift.err("expected an integer shift count"));
        }

        if let ValKind::Constant(c) = count.kind {
            let n = match c {
                Constant::Integer(n) => n,
                Constant::Unsigned(n) => n as i64,
                Constant::Float(_) => unreachable!(),
            };
            return self.fixed_ash(input, mode, n, form);
        }

        let (src, _) = self.to_reg(input, value)?;
        let (amount, _) = self.to_reg(count, shift)?;
        let dst = self.new_gpr();
        self.copy_reg(dst, src, form)?;

        let done = self.current.function.new_label();
        self.emit(
            Ir::Branch {
                condition: BranchCondition::GeZero(IrReg::VReg(amount)),
                target: done,
                likely: true,
            },
            form,
        )?;
        self.emit(Ir::Asm(Opcode::Dsllv, [VReg(dst), VReg(dst), VReg(amount)].into()), form)?;

        let neg = self.new_gpr();
        self.emit(Ir::Asm(Opcode::Dsubu, [VReg(neg), gpr(Gpr::R0), VReg(amount)].into()), form)?;
        self.emit(Ir::Asm(right, [VReg(dst), VReg(dst), VReg(neg)].into()), form)?;
        self.current.function.bind_label(done);
        Ok(Val::reg(ty, dst, false))
    }
}
