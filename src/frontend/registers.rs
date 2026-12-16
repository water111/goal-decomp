use super::*;

impl FileCompiler<'_> {
    pub(super) fn copy_to_gpr(
        &mut self,
        value: Val,
        form: Object,
    ) -> Result<(VRegId, TypeSpecId), Error> {
        if matches!(value.kind, ValKind::None) {
            return Err(form.err("expected a value"));
        }
        let dst = self.new_gpr_for_type(value.ty, form)?;
        let ty = self.move_to(IrReg::VReg(dst), value, MovePolicy::Coalesce, form)?;
        Ok((dst, ty))
    }

    pub(super) fn to_gpr(
        &mut self,
        value: Val,
        form: Object,
    ) -> Result<(IrReg, TypeSpecId), Error> {
        if let ValKind::Hreg(reg @ Register::Gpr(_)) = value.kind {
            return Ok((IrReg::Hreg(reg), value.ty));
        }
        let (reg, ty) = self.to_reg(value, form)?;
        Ok((IrReg::VReg(self.move_reg(reg, RegKind::Gpr, form)?), ty))
    }

    pub(super) fn to_fpr(&mut self, value: Val, form: Object) -> Result<IrReg, Error> {
        if let ValKind::Hreg(reg @ Register::Fpr(_)) = value.kind {
            return Ok(IrReg::Hreg(reg));
        }
        Ok(IrReg::VReg(self.to_reg_kind(value, RegKind::Fpr, form)?))
    }

    pub(super) fn gpr_source(
        &mut self,
        value: Val,
        form: Object,
    ) -> Result<(IrReg, TypeSpecId), Error> {
        let reg = match value.kind {
            ValKind::Symbol(sym!("#f")) => Gpr::S7,
            _ if value.integer() == Some(0) => Gpr::R0,
            _ => return self.to_gpr(value, form),
        };
        Ok((IrReg::Hreg(gprr(reg)), value.ty))
    }

    pub(super) fn is_quadword(&mut self, ty: TypeSpecId, form: Object) -> Result<bool, Error> {
        Ok(self.value_type(ty, form)?.is_some_and(|v| v.size == 16))
    }

    pub(super) fn new_gpr_for_type(
        &mut self,
        ty: TypeSpecId,
        form: Object,
    ) -> Result<VRegId, Error> {
        let mut def = VRegDef::new(RegKind::Gpr);
        def.wide = self.is_quadword(ty, form)?;
        Ok(self.current.function.new_reg(def))
    }

    pub(super) fn new_gpr(&mut self) -> VRegId {
        self.new_reg(RegKind::Gpr)
    }

    pub(super) fn new_reg(&mut self, kind: RegKind) -> VRegId {
        self.current.function.new_reg(VRegDef::new(kind))
    }

    pub(super) fn move_to(
        &mut self,
        dst: IrReg,
        value: Val,
        policy: MovePolicy,
        form: Object,
    ) -> Result<TypeSpecId, Error> {
        // A load into a hardware register must stand on its own in a jump delay slot.
        if let IrReg::Hreg(reg) = &dst {
            match value.kind {
                ValKind::Global(name) if matches!(reg, Register::Gpr(_)) => {
                    self.emit(Ir::LoadGlobal(dst, name), form)?;
                    return Ok(value.ty);
                }
                ValKind::Deref { addr, element }
                    if let (op, kind) = self.load_op(element, form)?
                        && kind.matches(reg) =>
                {
                    self.load_memory(dst, op, *addr, form)?;
                    return Ok(value.ty);
                }
                _ => (),
            }
        }
        if let (IrReg::VReg(reg), ValKind::Constant(c)) = (&dst, &value.kind) {
            self.load_constant(*reg, c, form)?;
            return Ok(value.ty);
        }
        let (src, ty) = match value.kind {
            ValKind::None => (IrReg::Hreg(gprr(Gpr::R0)), value.ty),
            ValKind::Symbol(sym!("#f")) => (IrReg::Hreg(gprr(Gpr::S7)), value.ty),
            ValKind::Hreg(reg) => (IrReg::Hreg(reg), value.ty),
            _ => {
                let (reg, ty) = self.to_reg(value, form)?;
                (IrReg::VReg(reg), ty)
            }
        };
        self.emit(
            Ir::Move {
                dst,
                src,
                width: MoveWidth::Infer,
                policy,
            },
            form,
        )?;
        Ok(ty)
    }

    pub(super) fn copy_reg(&mut self, dst: VRegId, src: VRegId, form: Object) -> Result<(), Error> {
        self.emit(Ir::copy(IrReg::VReg(dst), IrReg::VReg(src)), form)
    }

    pub(super) fn move_reg(
        &mut self,
        src: VRegId,
        kind: RegKind,
        form: Object,
    ) -> Result<VRegId, Error> {
        if self.current.function.regs[src.index()].kind == kind {
            return Ok(src);
        }
        let dst = self.new_reg(kind);
        self.copy_reg(dst, src, form)?;
        Ok(dst)
    }

    pub(super) fn to_reg_kind(
        &mut self,
        val: Val,
        kind: RegKind,
        form: Object,
    ) -> Result<VRegId, Error> {
        let (src, _) = self.to_reg(val, form)?;
        self.move_reg(src, kind, form)
    }

    fn load_constant(&mut self, dst: VRegId, c: &Constant, form: Object) -> Result<(), Error> {
        match *c {
            Constant::Integer(n) => self.load_integer(dst, n, form),
            Constant::Unsigned(n) => self.load_integer(dst, n as i64, form),
            Constant::Float(n) => self.emit(Ir::Float(dst, n), form),
        }
    }

    pub(super) fn load_integer(&mut self, dst: VRegId, n: i64, form: Object) -> Result<(), Error> {
        let imm = |x| Ee(Operand::Immediate(x));
        let zero = gpr(Gpr::R0);
        let ir = if let Ok(x) = i16::try_from(n) {
            Ir::Asm(Opcode::Addiu, [VReg(dst), zero, imm(Immediate::I16(x))].into())
        } else if let Ok(x) = u16::try_from(n) {
            Ir::Asm(Opcode::Ori, [VReg(dst), zero, imm(Immediate::U16(x))].into())
        } else if let Ok(x) = i32::try_from(n) {
            let hi = imm(Immediate::I16((x >> 16) as i16));
            let lui = Ir::Asm(Opcode::Lui, [VReg(dst), hi].into());
            if x as u16 == 0 {
                return self.emit(lui, form);
            }
            self.emit(lui, form)?;
            let lo = imm(Immediate::U16(x as u16));
            Ir::Asm(Opcode::Ori, [VReg(dst), VReg(dst), lo].into())
        } else if u32::try_from(n).is_ok() && n as u16 == 0 {
            // LUI would sign-extend bit 31.
            let hi = imm(Immediate::U16((n >> 16) as u16));
            self.emit(Ir::Asm(Opcode::Ori, [VReg(dst), zero, hi].into()), form)?;
            let shift = imm(Immediate::ShiftAmount(16));
            Ir::Asm(Opcode::Dsll, [VReg(dst), VReg(dst), shift].into())
        } else if n as u32 == 0 && i16::try_from(n >> 32).is_ok() {
            let hi = imm(Immediate::I16((n >> 32) as i16));
            self.emit(Ir::Asm(Opcode::Addiu, [VReg(dst), zero, hi].into()), form)?;
            let shift = imm(Immediate::ShiftAmount(0));
            Ir::Asm(Opcode::Dsll32, [VReg(dst), VReg(dst), shift].into())
        } else {
            Ir::Integer(dst, n)
        };
        self.emit(ir, form)
    }

    pub(super) fn add_gpr(
        &mut self,
        a: AsmOperand,
        b: AsmOperand,
        form: Object,
    ) -> Result<VRegId, Error> {
        let dst = self.new_gpr();
        self.emit(Ir::Asm(Opcode::Daddu, [VReg(dst), a, b].into()), form)?;
        Ok(dst)
    }

    fn add_displacement(
        &mut self,
        base: AsmOperand,
        offset: i32,
        form: Object,
    ) -> Result<VRegId, Error> {
        if offset == 0 {
            return self.add_gpr(gpr(Gpr::R0), base, form);
        }
        if let Ok(n) = i16::try_from(offset) {
            let dst = self.new_gpr();
            let imm = Ee(Operand::Immediate(Immediate::I16(n)));
            self.emit(Ir::Asm(Opcode::Daddiu, [VReg(dst), base, imm].into()), form)?;
            return Ok(dst);
        }
        let reg = self.new_gpr();
        self.load_integer(reg, i64::from(offset), form)?;
        self.add_gpr(VReg(reg), base, form)
    }

    fn scaled_index(&mut self, index: Val, scale: i32, form: Object) -> Result<VRegId, Error> {
        let ty = index.ty;

        if scale == 1 {
            return self.to_reg_kind(index, RegKind::Gpr, form);
        }
        if (scale as u64).is_power_of_two() {
            let reg = self.to_reg_kind(index, RegKind::Gpr, form)?;
            return self.shift_gpr(reg, Opcode::Dsll, scale.trailing_zeros() as u8, form);
        }
        let op = match self.math_mode(ty, form)? {
            MathMode::Int => Opcode::Mult,
            MathMode::Uint => Opcode::Multu,
            MathMode::Float => unreachable!(),
        };
        let factor = self.new_gpr();
        self.load_integer(factor, i64::from(scale), form)?;
        let reg = self.to_reg_kind(index, RegKind::Gpr, form)?;
        let product = self.new_gpr();
        self.emit(Ir::Asm(op, [VReg(product), VReg(factor), VReg(reg)].into()), form)?;
        Ok(product)
    }

    fn load_memory(
        &mut self,
        dst: IrReg,
        op: Opcode,
        addr: Val,
        form: Object,
    ) -> Result<(), Error> {
        let (base, offset) = self.memory_address(addr, form)?;
        let offset = Ee(Operand::Immediate(Immediate::AddrOffsetI16(offset)));
        self.emit(Ir::Asm(op, [dst.operand(), offset, base.operand()].into()), form)
    }

    fn load_op(&mut self, ty: TypeSpecId, form: Object) -> Result<(Opcode, RegKind), Error> {
        Ok(match self.value_type(ty, form)? {
            None => (Opcode::Lwu, RegKind::Gpr),
            Some(v) if v.fpr => (Opcode::Lwc1, RegKind::Fpr),
            Some(v) => {
                let op = match (v.size, v.sign_extend) {
                    (1, true) => Opcode::Lb,
                    (1, false) => Opcode::Lbu,
                    (2, true) => Opcode::Lh,
                    (2, false) => Opcode::Lhu,
                    (4, true) => Opcode::Lw,
                    (4, false) => Opcode::Lwu,
                    (8, _) => Opcode::Ld,
                    (16, _) => Opcode::Lq,
                    _ => return Err(form.err("unsupported load size")),
                };
                (op, RegKind::Gpr)
            }
        })
    }

    pub(super) fn memory_address(
        &mut self,
        addr: Val,
        form: Object,
    ) -> Result<(IrReg, i16), Error> {
        if let ValKind::Offset {
            base: Some(base),
            index,
            scale,
            offset: offset @ -32768..=32767,
        } = addr.kind
        {
            let pointer = self.specs.get(base.ty).base == sym!("pointer");
            let mut reg = self.to_gpr(*base, form)?.0;
            if let Some(index) = index {
                let i = self.scaled_index(*index, scale, form)?;
                reg = IrReg::VReg(if pointer || !(scale as u32).is_power_of_two() {
                    self.add_gpr(reg.operand(), VReg(i), form)?
                } else {
                    self.add_gpr(VReg(i), reg.operand(), form)?
                });
            }
            return Ok((reg, offset as i16));
        }
        Ok((self.to_gpr(addr, form)?.0, 0))
    }

    fn load_address(&mut self, dst: VRegId, address: Address, form: Object) -> Result<Ir, Error> {
        let segment = match address {
            Address::Function(id) => self.functions[id].segment,
            Address::Data(id) => self.objects[id].segment,
        };
        if segment == self.current.function.segment {
            return Ok(Ir::Static(dst, address));
        }
        self.emit(Ir::AddressHi(dst, address), form)?;
        Ok(Ir::AddressLo(dst, dst))
    }

    pub(super) fn to_reg(&mut self, val: Val, form: Object) -> Result<(VRegId, TypeSpecId), Error> {
        let mut ty = val.ty;
        let dst;
        let ir = match val.kind {
            ValKind::Reg { reg, .. } => return Ok((reg, ty)),
            ValKind::None => return Err(form.err("expected a value")),
            ValKind::Hreg(reg) => {
                dst = match reg {
                    Register::Fpr(_) => self.new_reg(RegKind::Fpr),
                    _ => self.new_gpr_for_type(ty, form)?,
                };
                Ir::copy(IrReg::VReg(dst), IrReg::Hreg(reg))
            }
            ValKind::Constant(c) => {
                dst = match c {
                    Constant::Float(_) => self.new_reg(RegKind::Fpr),
                    _ => self.new_gpr(),
                };
                self.load_constant(dst, &c, form)?;
                return Ok((dst, ty));
            }
            ValKind::String(_) | ValKind::Static(_) => {
                let id = self.static_id(val, form)?;
                dst = self.new_gpr();
                self.load_address(dst, Address::Data(id), form)?
            }
            ValKind::Quadword(bits) => {
                let reg = self.pack_quadword(bits, [None, None], form)?;
                return Ok((reg, ty));
            }
            ValKind::EmptyList => {
                dst = self.new_gpr();
                let offset = Ee(Operand::Immediate(Immediate::I16(-10)));
                Ir::Asm(Opcode::Daddiu, [VReg(dst), gpr(Gpr::S7), offset].into())
            }
            ValKind::Symbol(sym!("#f")) => {
                dst = self.new_gpr();
                Ir::copy(IrReg::VReg(dst), IrReg::Hreg(gprr(Gpr::S7)))
            }
            ValKind::Symbol(name) => {
                dst = self.new_gpr();
                Ir::Symbol(dst, name)
            }
            ValKind::Offset {
                base,
                index,
                scale,
                offset,
            } => {
                let base = base
                    .map(|b| self.gpr_source(*b, form).map(|r| r.0.operand()))
                    .transpose()?;
                let address = match (base, index) {
                    // Observed order for hardware bases and integer sums. The original rule is uncertain.
                    (Some(base), Some(index))
                        if matches!(base, Ee(_)) || self.is_offset(ty, form)? =>
                    {
                        let base = self.add_displacement(base, offset, form)?;
                        let index = self.scaled_index(*index, scale, form)?;
                        self.add_gpr(VReg(base), VReg(index), form)?
                    }
                    (Some(base), Some(index)) => {
                        let index = self.scaled_index(*index, scale, form)?;
                        let delta = self.add_displacement(VReg(index), offset, form)?;
                        self.add_gpr(VReg(delta), base, form)?
                    }
                    (Some(base), None) => self.add_displacement(base, offset, form)?,
                    (None, Some(index)) => {
                        let index = self.scaled_index(*index, scale, form)?;
                        if offset == 0 {
                            index
                        } else {
                            self.add_displacement(VReg(index), offset, form)?
                        }
                    }
                    (None, None) => {
                        let reg = self.new_gpr();
                        self.load_integer(reg, i64::from(offset), form)?;
                        reg
                    }
                };
                return Ok((address, ty));
            }
            ValKind::Deref { addr, element } => {
                let (op, kind) = self.load_op(element, form)?;
                dst = self.current.function.new_reg(VRegDef {
                    wide: matches!(op, Opcode::Lq),
                    ..VRegDef::new(kind)
                });
                self.load_memory(IrReg::VReg(dst), op, *addr, form)?;
                return Ok((dst, ty));
            }
            ValKind::Global(name) => {
                dst = self.new_gpr();
                Ir::LoadGlobal(IrReg::VReg(dst), name)
            }
            ValKind::Method(value, _) => return self.to_reg(*value, form),
            ValKind::Lambda(lambda) => {
                dst = self.new_gpr();
                let (id, signature) = self.lower_lambda(*lambda, form)?;
                ty = signature;
                self.load_address(dst, Address::Function(id), form)?
            }
        };
        self.emit(ir, form)?;
        Ok((dst, ty))
    }
}
