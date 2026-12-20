use super::*;

#[derive(Clone, Copy)]
pub(super) enum Access {
    Load,
    Store,
}

impl FileCompiler<'_> {
    pub(super) fn copy_to_gpr(
        &mut self,
        value: Val,
        form: Object,
    ) -> Result<(VRegId, TypeSpecId), Error> {
        if matches!(value.kind, ValKind::None) {
            return Err(form.err("expected a value"));
        }
        let ty = value.ty;
        let dst = self.new_gpr_for_type(ty)?;
        self.move_to(IrReg::VReg(dst), value, MovePolicy::Coalesce, form)?;
        Ok((dst, ty))
    }

    /// A register that `value` can be read from. Fixed registers are read in place,
    /// and a GPR operand reads zero from r0 and #f from s7.
    pub(super) fn to_reg_of(
        &mut self,
        value: Val,
        kind: RegKind,
        form: Object,
    ) -> Result<IrReg, Error> {
        let gpr = kind == RegKind::Gpr;
        let fixed = match value.kind {
            ValKind::Hreg(reg) if kind.matches(&reg) => reg,
            ValKind::Symbol(sym!("#f")) if gpr => gprr(Gpr::S7),
            _ if gpr && value.integer() == Some(0) => gprr(Gpr::R0),
            _ => return Ok(IrReg::VReg(self.to_vreg(value, kind, form)?)),
        };
        Ok(IrReg::Hreg(fixed))
    }

    pub(super) fn to_gpr(&mut self, value: Val, form: Object) -> Result<IrReg, Error> {
        self.to_reg_of(value, RegKind::Gpr, form)
    }

    pub(super) fn new_gpr_for_type(&mut self, ty: TypeSpecId) -> Result<VRegId, Error> {
        let mut def = VRegDef::new(RegKind::Gpr);
        def.layout = self.memory_layout(ty)?;
        Ok(self.current.function.new_reg(def))
    }

    /// A new GPR holding `op` applied to `operands`.
    pub(super) fn gpr_op<const N: usize>(
        &mut self,
        op: Opcode,
        operands: [AsmOperand; N],
        form: Object,
    ) -> Result<VRegId, Error> {
        self.gpr_ir(|dst| Ir::Asm(op, std::iter::once(VReg(dst)).chain(operands).collect()), form)
    }

    /// A new GPR holding a copy of `src`.
    pub(super) fn gpr_copy(&mut self, src: IrReg, form: Object) -> Result<VRegId, Error> {
        self.gpr_ir(|dst| Ir::copy(IrReg::VReg(dst), src), form)
    }

    pub(super) fn new_gpr(&mut self) -> VRegId {
        self.new_reg(RegKind::Gpr)
    }

    pub(super) fn new_reg(&mut self, kind: RegKind) -> VRegId {
        self.current.function.new_reg(VRegDef::new(kind))
    }

    /// Write `value` into `dst`, like the `m` form. A constant is computed straight into a
    /// virtual destination. A load into a hardware register must stand on its own in a
    /// jump delay slot, so it also writes the destination directly.
    pub(super) fn move_to(
        &mut self,
        dst: IrReg,
        value: Val,
        policy: MovePolicy,
        form: Object,
    ) -> Result<(), Error> {
        let ty = value.ty;
        let src = match (&dst, value.kind) {
            (_, ValKind::Stack { slot, .. })
                if let Some(load) = slot.load_into(&dst, &self.current.function) =>
            {
                return self.emit(load, form);
            }
            (IrReg::Hreg(Register::Gpr(_)), ValKind::Global(name)) => {
                return self.emit(Ir::LoadGlobal(dst, name), form);
            }
            (IrReg::Hreg(reg), ValKind::Deref { addr, element })
                if let layout = self.memory_layout(element)?
                    && layout.reg_kind().matches(reg) =>
            {
                return self.load_memory(dst, layout, *addr, form);
            }
            (IrReg::VReg(reg), ValKind::Constant(Constant::Int(n)))
                if self.current.function.regs[reg.index()].kind == RegKind::Gpr =>
            {
                return self.load_integer(*reg, n, form);
            }
            (_, ValKind::Constant(Constant::Float(n)))
                if dst == IrReg::None || self.current.function.reg_kind(&dst).is_some() =>
            {
                return self.load_float(dst, n, form);
            }
            (_, ValKind::None) => IrReg::Hreg(gprr(Gpr::R0)),
            (_, ValKind::Symbol(sym!("#f"))) => IrReg::Hreg(gprr(Gpr::S7)),
            (_, ValKind::Hreg(reg)) => IrReg::Hreg(reg),
            (_, kind) => IrReg::VReg(self.to_reg(Val::new(ty, kind), form)?),
        };
        let width = MoveWidth::Infer;
        self.emit(Ir::Move { dst, src, width, policy }, form)
    }

    /// Materialize `val` in a virtual register of the given kind.
    pub(super) fn to_vreg(&mut self, val: Val, kind: RegKind, form: Object) -> Result<VRegId, Error> {
        let ty = val.ty;
        let src = self.to_reg(val, form)?;
        if self.current.function.regs[src.index()].kind == kind {
            return Ok(src);
        }
        // This transfer prepares an operand. Only a move to a destination
        // can be replaced by a direct load when its source spills.
        let (dst, op) = match kind {
            RegKind::Gpr => (self.new_gpr_for_type(ty)?, Opcode::Mfc1),
            RegKind::Fpr => (self.new_reg(kind), Opcode::Mtc1),
        };
        self.asm(op, [VReg(dst), VReg(src)], form)?;
        Ok(dst)
    }

    /// A new GPR written by `ir`.
    pub(super) fn gpr_ir(&mut self, ir: impl FnOnce(VRegId) -> Ir, form: Object) -> Result<VRegId, Error> {
        let dst = self.new_gpr();
        self.emit(ir(dst), form)?;
        Ok(dst)
    }

    fn load_float(&mut self, dst: IrReg, n: f32, form: Object) -> Result<(), Error> {
        if n.to_bits() == 0 && self.current.function.reg_kind(&dst) == Some(RegKind::Fpr) {
            self.emit(Ir::copy(dst, IrReg::Hreg(gprr(Gpr::R0))), form)
        } else {
            self.emit(Ir::Float(dst, n), form)
        }
    }

    pub(super) fn load_integer(&mut self, dst: VRegId, n: i64, form: Object) -> Result<(), Error> {
        use Immediate::{I16, ShiftAmount, U16};
        let zero = || gpr(Gpr::R0);
        if let Ok(x) = i16::try_from(n) {
            self.asm(Opcode::Addiu, [VReg(dst), zero(), imm(I16(x))], form)
        } else if let Ok(x) = u16::try_from(n) {
            self.asm(Opcode::Ori, [VReg(dst), zero(), imm(U16(x))], form)
        } else if let Ok(x) = i32::try_from(n) {
            self.asm(Opcode::Lui, [VReg(dst), imm(I16((x >> 16) as i16))], form)?;
            if x as u16 == 0 {
                return Ok(());
            }
            self.asm(Opcode::Ori, [VReg(dst), VReg(dst), imm(U16(x as u16))], form)
        } else if u32::try_from(n).is_ok() && n as u16 == 0 {
            // LUI would sign-extend bit 31.
            self.asm(Opcode::Ori, [VReg(dst), zero(), imm(U16((n >> 16) as u16))], form)?;
            self.asm(Opcode::Dsll, [VReg(dst), VReg(dst), imm(ShiftAmount(16))], form)
        } else if n as u32 == 0 && i16::try_from(n >> 32).is_ok() {
            self.asm(Opcode::Addiu, [VReg(dst), zero(), imm(I16((n >> 32) as i16))], form)?;
            self.asm(Opcode::Dsll32, [VReg(dst), VReg(dst), imm(ShiftAmount(0))], form)
        } else {
            self.emit(Ir::Integer(dst, n), form)
        }
    }

    pub(super) fn add_gpr(
        &mut self,
        a: AsmOperand,
        b: AsmOperand,
        form: Object,
    ) -> Result<VRegId, Error> {
        self.gpr_op(Opcode::Daddu, [a, b], form)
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
            return self.gpr_op(Opcode::Daddiu, [base, imm(Immediate::I16(n))], form);
        }
        let reg = self.new_integer(offset.into(), form)?;
        self.add_gpr(VReg(reg), base, form)
    }

    pub(super) fn scaled_index(&mut self, index: Val, scale: i32, form: Object) -> Result<VRegId, Error> {
        let ty = index.ty;

        if scale == 1 {
            return self.to_vreg(index, RegKind::Gpr, form);
        }
        if (scale as u64).is_power_of_two() {
            let reg = self.to_vreg(index, RegKind::Gpr, form)?;
            return self.shift_gpr(reg, Opcode::Dsll, scale.trailing_zeros() as u8, form);
        }
        let op = match self.math_mode(ty, form)? {
            MathMode::Int | MathMode::Bint => Opcode::Mult,
            MathMode::Uint => Opcode::Multu,
            MathMode::Float => unreachable!(),
        };
        let factor = self.new_integer(scale.into(), form)?;
        let reg = self.to_vreg(index, RegKind::Gpr, form)?;
        self.gpr_op(op, [VReg(factor), VReg(reg)], form)
    }

    fn load_memory(
        &mut self,
        dst: IrReg,
        layout: MemoryLayout,
        addr: Val,
        form: Object,
    ) -> Result<(), Error> {
        let op = layout.load_op(layout.reg_kind()).map_err(|e| form.err(e))?;
        let (base, offset) = self.memory_address(addr, Access::Load, form)?;
        let offset = imm(Immediate::AddrOffsetI16(offset));
        self.asm(op, [dst.operand(), offset, base.operand()], form)
    }

    fn index_sum(
        &mut self,
        indices: impl IntoIterator<Item = Index>,
        form: Object,
    ) -> Result<VRegId, Error> {
        let mut terms = indices.into_iter();
        let first = terms.next().unwrap();
        let mut sum = self.scaled_index(first.value, first.stride, form)?;
        for index in terms {
            let term = self.scaled_index(index.value, index.stride, form)?;
            sum = self.add_gpr(VReg(sum), VReg(term), form)?;
        }
        Ok(sum)
    }

    pub(super) fn memory_address(
        &mut self,
        addr: Val,
        access: Access,
        form: Object,
    ) -> Result<(IrReg, i16), Error> {
        let (base, indices, offset) = match addr.kind {
            ValKind::Offset { base, indices, offset }
                if let Ok(n) = i16::try_from(offset.unwrap_or(0)) => (*base, indices, n),
            _ => return Ok((self.to_gpr(addr, form)?, 0)),
        };
        let Some(index) = indices.last() else {
            return Ok((self.to_gpr(base, form)?, offset));
        };

        // Pointer arithmetic and inline elements form an address (base + index).
        let address = index.inline || self.specs.get(base.ty).base == sym!("pointer");

        // Loads work outwards from the element. Stores walk the destination
        // from the base down to the element.
        let delta = match access {
            Access::Load => self.index_sum(indices.into_iter().rev(), form)?,
            Access::Store => self.index_sum(indices, form)?,
        };
        let reg = self.to_gpr(base, form)?.operand();
        let sum = if address {
            self.add_gpr(reg, VReg(delta), form)?
        } else {
            self.add_gpr(VReg(delta), reg, form)?
        };
        Ok((IrReg::VReg(sum), offset))
    }

    /// A new GPR holding the address of a function or static object.
    fn load_address(&mut self, address: Address, form: Object) -> Result<VRegId, Error> {
        let dst = self.new_gpr();
        let segment = match address {
            Address::Function(id) => self.functions[id].segment,
            Address::Data(id) => self.objects[id].segment,
        };
        if segment == self.current.function.segment {
            self.emit(Ir::Static(dst, address), form)?;
        } else {
            self.emit(Ir::AddressHi(dst, address), form)?;
            self.emit(Ir::AddressLo(dst, dst), form)?;
        }
        Ok(dst)
    }

    pub(super) fn new_integer(&mut self, n: i64, form: Object) -> Result<VRegId, Error> {
        let dst = self.new_gpr();
        self.load_integer(dst, n, form)?;
        Ok(dst)
    }

    /// Materialize `val` in a virtual register of its own kind.
    pub(super) fn to_reg(&mut self, val: Val, form: Object) -> Result<VRegId, Error> {
        let ty = val.ty;
        Ok(match val.kind {
            ValKind::Local(reg) | ValKind::Reg(reg) => reg,
            ValKind::Stack { slot, .. } => {
                let dst = self.new_gpr_for_type(ty)?;
                let op = slot.layout.load_op(RegKind::Gpr).map_err(|e| form.err(e))?;
                self.emit(slot.access(op, IrReg::VReg(dst)), form)?;
                dst
            }
            ValKind::None => return Err(form.err("expected a value")),
            ValKind::Hreg(reg) => {
                let dst = match reg {
                    Register::Fpr(_) => self.new_reg(RegKind::Fpr),
                    _ => self.new_gpr_for_type(ty)?,
                };
                self.emit(Ir::copy(IrReg::VReg(dst), IrReg::Hreg(reg)), form)?;
                dst
            }
            ValKind::Constant(Constant::Int(n)) => self.new_integer(n, form)?,
            ValKind::Constant(Constant::Float(n)) => {
                let dst = self.new_reg(RegKind::Fpr);
                self.load_float(IrReg::VReg(dst), n, form)?;
                dst
            }
            ValKind::String(_) | ValKind::Static(_) => {
                let id = self.static_id(val, form)?;
                self.load_address(Address::Data(id), form)?
            }
            ValKind::Function { id, .. } => self.load_address(Address::Function(id), form)?,
            ValKind::Quadword(bits) => self.pack_quadword(bits, [None, None], form)?,
            ValKind::EmptyList => self.gpr_op(Opcode::Daddiu, [gpr(Gpr::S7), imm(Immediate::I16(-10))], form)?,
            ValKind::Symbol(sym!("#f")) => self.gpr_copy(IrReg::Hreg(gprr(Gpr::S7)), form)?,
            ValKind::Symbol(name) => self.gpr_ir(|dst| Ir::Symbol(dst, name), form)?,
            ValKind::Global(name) => self.gpr_ir(|dst| Ir::LoadGlobal(IrReg::VReg(dst), name), form)?,
            ValKind::Offset { base, indices, offset } => {
                let base = self.to_gpr(*base, form)?.operand();
                match offset {
                    None => {
                        let delta = self.index_sum(indices, form)?;
                        self.add_gpr(base, VReg(delta), form)?
                    }
                    Some(n) if indices.is_empty() => self.add_displacement(base, n, form)?,
                    Some(n) if matches!(base, Ee(_)) || !self.is_address(ty)? => {
                        let base = self.add_displacement(base, n, form)?;
                        let delta = self.index_sum(indices, form)?;
                        self.add_gpr(VReg(base), VReg(delta), form)?
                    }
                    Some(n) => {
                        let delta = self.index_sum(indices, form)?;
                        let delta = self.add_displacement(VReg(delta), n, form)?;
                        self.add_gpr(VReg(delta), base, form)?
                    }
                }
            }
            ValKind::Deref { addr, element } => {
                let layout = self.memory_layout(element)?;
                let dst = self.current.function.new_reg(VRegDef {
                    layout,
                    ..VRegDef::new(layout.reg_kind())
                });
                self.load_memory(IrReg::VReg(dst), layout, *addr, form)?;
                dst
            }
            ValKind::Method(value, _) => self.to_reg(*value, form)?,
            ValKind::Lambda(_) => unreachable!("lambdas are lowered or applied when compiled"),
        })
    }
}
