use super::*;

#[derive(Clone, Copy)]
pub(super) enum Access {
    Load,
    Store,
}

impl FileCompiler<'_> {
    pub(super) fn copy_to_gpr(
        &mut self,
        value: &Val,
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
        value: &Val,
        kind: RegKind,
        form: Object,
    ) -> Result<IrReg, Error> {
        let gpr = kind == RegKind::Gpr;
        let fixed = match value.kind {
            ValKind::Hreg(ref reg) if kind.matches(reg) => reg.clone(),
            ValKind::Symbol(sym!("#f")) if gpr => gprr(Gpr::S7),
            _ if gpr && value.integer() == Some(0) => gprr(Gpr::R0),
            _ => return Ok(IrReg::VReg(self.to_vreg(value, kind, form)?)),
        };
        Ok(IrReg::Hreg(fixed))
    }

    pub(super) fn to_gpr(&mut self, value: &Val, form: Object) -> Result<IrReg, Error> {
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

    pub(super) fn copy_parameter(
        &mut self,
        value: Val,
        arg: Object,
    ) -> Result<(VRegId, TypeSpecId), Error> {
        if matches!(value.kind, ValKind::None) {
            return Err(arg.err("expected a value"));
        }
        let dst = if self.value_type(value.ty)?.is_some_and(|v| v.fpr) {
            self.new_reg(RegKind::Fpr)
        } else {
            self.new_gpr_for_type(value.ty)?
        };
        if let ValKind::Constant(Constant::Float(n)) = value.kind {
            self.emit(Ir::MoveFloat(IrReg::VReg(dst), n), arg)?;
        } else {
            self.move_to(IrReg::VReg(dst), &value, MovePolicy::Coalesce, arg)?;
        }
        Ok((dst, value.ty))
    }

    /// Write directly to the destination when possible. A load in a delay slot
    /// cannot rely on a later move into a hardware register.
    pub(super) fn move_to(
        &mut self,
        dst: IrReg,
        value: &Val,
        policy: MovePolicy,
        form: Object,
    ) -> Result<(), Error> {
        let src = match (&dst, &value.kind) {
            (_, ValKind::Stack { slot, .. })
                if let Some(load) = slot.load_into(&dst, &self.current.function) =>
            {
                return self.emit(load, form);
            }
            (IrReg::Hreg(Register::Gpr(_)), ValKind::Global(name)) => {
                return self.emit(Ir::LoadGlobal(dst, *name), form);
            }
            (IrReg::Hreg(reg), ValKind::Deref { addr, element })
                if let Some(op) = self.memory_layout(*element)?.load_into(reg) =>
            {
                return self.load_memory(dst, op, addr, form);
            }
            (_, ValKind::Constant(Constant::Int(n)))
                if self.current.function.reg_kind(&dst) == Some(RegKind::Gpr) =>
            {
                return self.load_integer(dst, *n, LoadKind::Direct, form);
            }
            (IrReg::None, ValKind::Constant(Constant::Float(n))) => {
                return self.emit(Ir::MoveFloat(dst, *n), form);
            }
            (_, ValKind::Constant(c @ Constant::Float(_)))
                if self.current.function.reg_kind(&dst).is_some() =>
            {
                return self.load_constant(dst, *c, LoadKind::Direct, form);
            }
            (_, ValKind::None) => IrReg::Hreg(gprr(Gpr::R0)),
            (_, ValKind::Symbol(sym!("#f"))) => IrReg::Hreg(gprr(Gpr::S7)),
            (_, ValKind::Hreg(reg)) => IrReg::Hreg(reg.clone()),
            _ => IrReg::VReg(self.to_reg(value, form)?),
        };
        let width = MoveWidth::Infer;
        self.emit(Ir::Move { dst, src, width, policy }, form)
    }

    /// Materialize `val` in a virtual register of the given kind.
    pub(super) fn to_vreg(&mut self, val: &Val, kind: RegKind, form: Object) -> Result<VRegId, Error> {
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

    fn load_constant(
        &mut self,
        dst: IrReg,
        value: Constant,
        kind: LoadKind,
        form: Object,
    ) -> Result<(), Error> {
        let ir = self.current.function.load_constant(dst, value, kind);
        self.emit(ir, form)
    }

    fn load_integer(
        &mut self,
        dst: IrReg,
        n: i64,
        kind: LoadKind,
        form: Object,
    ) -> Result<(), Error> {
        use Immediate::{I16, ShiftAmount, U16};
        let out = || dst.clone().operand();
        // A full unsigned word takes three instructions. Use the pool for a
        // temporary, but build it in place for a hardware register.
        let inline_word = n as u16 == 0 || matches!(dst, IrReg::Hreg(_));
        if let Ok(x) = i16::try_from(n) {
            self.asm(Opcode::Addiu, [out(), gpr(Gpr::R0), imm(I16(x))], form)
        } else if let Ok(x) = u16::try_from(n) {
            self.asm(Opcode::Ori, [out(), gpr(Gpr::R0), imm(U16(x))], form)
        } else if i32::try_from(n).is_ok() || (inline_word && u32::try_from(n).is_ok()) {
            let hi = (n >> 16) as u16;
            let lo = n as u16;
            // BUG: Early GOAL zero-extended the upper half of negative constants
            // when loading both halves. A single lui still sign-extended correctly.
            if hi <= i16::MAX as u16 || (n < 0 && (lo == 0 || self.settings.bugfix_negative_constant)) {
                self.asm(Opcode::Lui, [out(), imm(I16(hi as i16))], form)?;
            } else {
                let upper = self.new_integer(i64::from(hi), kind, form)?;
                self.asm(Opcode::Dsll, [out(), VReg(upper), imm(ShiftAmount(16))], form)?;
            }
            if lo == 0 {
                return Ok(());
            }
            self.asm(Opcode::Ori, [out(), out(), imm(U16(lo))], form)
        } else if n as u32 == 0 {
            self.load_integer(dst.clone(), (n as u64 >> 32) as i64, kind, form)?;
            self.asm(Opcode::Dsll32, [out(), out(), imm(ShiftAmount(0))], form)
        } else {
            self.load_constant(dst, Constant::Int(n), kind, form)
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

    pub(super) fn scaled_index(&mut self, index: &Val, scale: i32, form: Object) -> Result<VRegId, Error> {
        if scale == 1 {
            return self.to_vreg(index, RegKind::Gpr, form);
        }
        if (scale as u64).is_power_of_two() {
            let reg = self.to_vreg(index, RegKind::Gpr, form)?;
            return self.shift_gpr(reg, Opcode::Dsll, scale.trailing_zeros() as u8, form);
        }
        let factor = self.new_integer(scale.into(), LoadKind::Operand, form)?;
        self.multiply_index(index, factor, form)
    }

    pub(super) fn multiply_index(
        &mut self,
        index: &Val,
        factor: VRegId,
        form: Object,
    ) -> Result<VRegId, Error> {
        let op = match self.math_mode(index.ty, form)? {
            MathMode::Int | MathMode::Bint => Opcode::Mult,
            MathMode::Uint => Opcode::Multu,
            MathMode::Float => return Err(form.err("expected an integer index")),
        };
        let reg = self.to_vreg(index, RegKind::Gpr, form)?;
        self.gpr_op(op, [VReg(factor), VReg(reg)], form)
    }

    fn load_memory(
        &mut self,
        dst: IrReg,
        op: Opcode,
        addr: &Val,
        form: Object,
    ) -> Result<(), Error> {
        let (base, offset) = self.memory_address(addr, Access::Load, form)?;
        let offset = imm(Immediate::AddrOffsetI16(offset));
        self.asm(op, [dst.operand(), offset, base.operand()], form)
    }

    fn sum<'a>(
        &mut self,
        mut terms: impl Iterator<Item = &'a Val>,
        constant: Option<i64>,
        form: Object,
    ) -> Result<IrReg, Error> {
        let first = terms.next().unwrap();
        let mut result = match constant {
            None => self.to_gpr(first, form)?,
            Some(0) => {
                let base = self.to_gpr(first, form)?;
                IrReg::VReg(self.add_gpr(gpr(Gpr::R0), base.operand(), form)?)
            }
            Some(n) if let Ok(offset) = i16::try_from(n) => {
                let base = self.to_gpr(first, form)?;
                let args = [base.operand(), imm(Immediate::I16(offset))];
                IrReg::VReg(self.gpr_op(Opcode::Daddiu, args, form)?)
            }
            Some(n) => {
                let reg = self.new_integer(n, LoadKind::Operand, form)?;
                let base = self.to_gpr(first, form)?;
                IrReg::VReg(self.add_gpr(VReg(reg), base.operand(), form)?)
            }
        };
        for term in terms {
            let rhs = self.to_gpr(term, form)?;
            result = IrReg::VReg(self.add_gpr(result.operand(), rhs.operand(), form)?);
        }
        Ok(result)
    }

    pub(super) fn memory_address(
        &mut self,
        addr: &Val,
        access: Access,
        form: Object,
    ) -> Result<(IrReg, i16), Error> {
        if let ValKind::Sum { terms, constant } = &addr.kind
            && let Ok(n) = i16::try_from(constant.unwrap_or(0))
        {
            // Use an already computed temporary as the accumulator when
            // the base still needs to be loaded. Lexicals may be live later.
            let reg = match access {
                _ if let [base, index] = terms.as_slice()
                    && matches!(index.kind, ValKind::Reg(_))
                    && !matches!(base.kind, ValKind::Reg(_) | ValKind::Local(_) | ValKind::Hreg(_)) =>
                {
                    self.sum(terms.iter().rev(), None, form)?
                }
                // Stores compute scaled indices from the base out.
                Access::Store if matches!(terms[0].kind, ValKind::Scale(..)) => {
                    let (base, indices) = terms.split_last().unwrap();
                    self.sum(indices.iter().rev().chain([base]), None, form)?
                }
                _ => self.sum(terms.iter(), None, form)?,
            };
            return Ok((reg, n));
        }
        Ok((self.to_gpr(addr, form)?, 0))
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

    pub(super) fn new_integer(
        &mut self,
        n: i64,
        kind: LoadKind,
        form: Object,
    ) -> Result<VRegId, Error> {
        let dst = self.new_gpr();
        self.load_integer(IrReg::VReg(dst), n, kind, form)?;
        Ok(dst)
    }

    /// Materialize `val` in a virtual register of its own kind.
    pub(super) fn to_reg(&mut self, val: &Val, form: Object) -> Result<VRegId, Error> {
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
            ValKind::Hreg(ref reg) => {
                let dst = match reg {
                    Register::Fpr(_) => self.new_reg(RegKind::Fpr),
                    _ => self.new_gpr_for_type(ty)?,
                };
                self.emit(Ir::copy(IrReg::VReg(dst), IrReg::Hreg(reg.clone())), form)?;
                dst
            }
            ValKind::Constant(Constant::Int(n)) => self.new_integer(n, LoadKind::Operand, form)?,
            ValKind::Constant(Constant::Float(n)) => {
                let dst = self.new_reg(RegKind::Fpr);
                self.load_constant(IrReg::VReg(dst), Constant::Float(n), LoadKind::Operand, form)?;
                dst
            }
            ValKind::Static(id) => self.load_address(Address::Data(id), form)?,
            ValKind::String(string) => {
                let id = self.string_id(string, form)?;
                self.load_address(Address::Data(id), form)?
            }
            ValKind::Function { id, .. } => self.load_address(Address::Function(id), form)?,
            ValKind::Quadword(bits) => self.pack_quadword(bits, [None, None], form)?,
            ValKind::EmptyList => self.gpr_op(Opcode::Daddiu, [gpr(Gpr::S7), imm(Immediate::I16(-10))], form)?,
            ValKind::Symbol(sym!("#f")) => self.gpr_copy(IrReg::Hreg(gprr(Gpr::S7)), form)?,
            ValKind::Symbol(name) => self.gpr_ir(|dst| Ir::Symbol(dst, name), form)?,
            ValKind::Global(name) => self.gpr_ir(|dst| Ir::LoadGlobal(IrReg::VReg(dst), name), form)?,
            ValKind::Scale(ref value, scale) => self.scaled_index(value, scale, form)?,
            ValKind::Sum { ref terms, constant } => {
                let IrReg::VReg(reg) = self.sum(terms.iter(), constant, form)? else {
                    unreachable!("a sum always emits at least one add")
                };
                reg
            }
            ValKind::Bits { ref base, ref field } => {
                let src = self.to_vreg(base, RegKind::Gpr, form)?;
                self.extract_bits(src, field, form)?
            }
            ValKind::Deref { ref addr, element } => {
                let layout = self.memory_layout(element)?;
                let dst = self.current.function.new_reg(VRegDef {
                    layout,
                    ..VRegDef::new(layout.reg_kind())
                });
                let op = layout.load_op(layout.reg_kind()).map_err(|e| form.err(e))?;
                self.load_memory(IrReg::VReg(dst), op, addr, form)?;
                dst
            }
            ValKind::Method(ref value, _) => self.to_reg(value, form)?,
            ValKind::Lambda(_) => unreachable!("lambdas are lowered or applied when compiled"),
        })
    }
}
