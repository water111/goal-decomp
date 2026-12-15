use super::*;

pub(super) enum Asm {
    Move,
    Binary(Opcode),
    RegisterBinary(Opcode),
    Memory(Opcode),
    BranchZero,
    BranchSign(fn(VRegId) -> BranchCondition),
    MoveToCop0,
}

impl Asm {
    pub(super) fn lookup(name: SymId) -> Option<Self> {
        Some(match name {
            sym!("m") => Self::Move,
            sym!("add") => Self::Binary(Opcode::Daddu),
            sym!("sub") => Self::Binary(Opcode::Dsubu),
            sym!("sub.w") => Self::RegisterBinary(Opcode::Subu),
            sym!("sl.w") => Self::RegisterBinary(Opcode::Sllv),
            sym!("l.b") => Self::Memory(Opcode::Lb),
            sym!("l.bu") => Self::Memory(Opcode::Lbu),
            sym!("l.h") => Self::Memory(Opcode::Lh),
            sym!("l.hu") => Self::Memory(Opcode::Lhu),
            sym!("l.w") => Self::Memory(Opcode::Lw),
            sym!("l.wu") => Self::Memory(Opcode::Lwu),
            sym!("l.l") => Self::Memory(Opcode::Ld),
            sym!("l.q") => Self::Memory(Opcode::Lq),
            sym!("s.b") => Self::Memory(Opcode::Sb),
            sym!("s.h") => Self::Memory(Opcode::Sh),
            sym!("s.w") => Self::Memory(Opcode::Sw),
            sym!("s.l") => Self::Memory(Opcode::Sd),
            sym!("s.q") => Self::Memory(Opcode::Sq),
            sym!("b.z") => Self::BranchZero,
            sym!("b.lt") => Self::BranchSign(BranchCondition::LtZero),
            sym!("b.ge") => Self::BranchSign(BranchCondition::GeZero),
            sym!("m.c0") => Self::MoveToCop0,
            _ => return None,
        })
    }
}

impl FileCompiler<'_> {
    pub(super) fn compile_rlet(
        &mut self,
        mut args: ListIterator,
        statement: bool,
    ) -> Result<Val, Error> {
        let mut bindings = it(args.next_e(&self.goos.heap)?);
        let mut scope = Scope::new();
        while let Some(binding) = bindings.next(&self.goos.heap) {
            let mut opts = it(binding?);
            let name = opts.next_e(&self.goos.heap)?;
            let mut ty = None;
            let mut alias = None;
            while let Some(key) = opts.next(&self.goos.heap) {
                let key = key?;
                let val = opts.next_e(&self.goos.heap)?;
                match key.symi_e()? {
                    sym!(":type") if ty.is_none() => {
                        let spec = if let Value::Pair(id) = val.value
                            && self.goos.heap.pairs.get(id).car.symi_e().ok() == Some(sym!("quote"))
                        {
                            let [_, spec] = it(val).collect_exact(&self.goos.heap)?;
                            spec
                        } else {
                            val
                        };
                        ty = Some(self.parse_typespec(spec)?);
                    }
                    sym!(":reg") if alias.is_none() => alias = Some(self.asm_reg(val)?),
                    _ => return Err(key.err("unknown or duplicate rlet option")),
                }
            }
            let (reg, ty) = if let Some((reg, old_ty)) = alias {
                (reg, ty.unwrap_or(old_ty))
            } else {
                let ty = ty.unwrap_or_else(|| self.specs.simple(self.goos.st.intern("int")));
                let reg = self.new_gpr_for_type(ty, name)?;
                self.current.function.regs[reg.index()].single_web = true;
                (reg, ty)
            };
            if self.value_type(ty, name)?.is_some_and(|v| v.fpr) {
                return Err(name.err("rlet only supports general-purpose registers"));
            }
            if scope.insert(name.sym_e()?, (reg, ty)).is_some() {
                return Err(name.err("duplicate rlet binding"));
            }
        }
        self.current.scopes.push(scope);
        let result = self.compile_body(args.p, statement);
        self.current.scopes.pop();
        result
    }

    fn asm_reg(&self, arg: Object) -> Result<(VRegId, TypeSpecId), Error> {
        let Some(Val {
            kind: ValKind::Reg { reg, .. },
            ty,
        }) = self.lookup_local(arg.sym_e()?)
        else {
            return Err(arg.err("expected a register variable"));
        };
        Ok((reg, ty))
    }

    fn asm_src(&self, arg: Object) -> Result<AsmOperand, Error> {
        let name = arg.sym_e()?;
        if let Some(local) = self.lookup_local(name)
            && let ValKind::Reg { reg, .. } = local.kind
        {
            return Ok(VReg(reg));
        }
        if let Symbol::Interned(id) = name
            && let Some(reg) = Gpr::from_name(self.goos.st.lookup(id))
        {
            return Ok(gpr(reg));
        }
        Err(arg.err("expected a register variable or GPR name"))
    }

    pub(super) fn compile_asm(
        &mut self,
        op: Asm,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let first = args.next_e(&self.goos.heap)?;
        let ir = match op {
            Asm::Move => {
                let [src] = args.collect_exact(&self.goos.heap)?;
                let (dst, _) = self.asm_reg(first)?;
                let value = self.compile_form(src, false)?;
                self.move_to(IrReg::VReg(dst), value, true, form)?;
                return Ok(self.none());
            }
            Asm::RegisterBinary(op) => {
                let [a, b] = args.collect_exact(&self.goos.heap)?;
                let dst = VReg(self.asm_reg(first)?.0);
                Ir::Asm(op, [dst, self.asm_src(a)?, self.asm_src(b)?].into())
            }
            Asm::Binary(op) => {
                let [a, b] = args.collect_exact(&self.goos.heap)?;
                let dst = VReg(self.asm_reg(first)?.0);
                let lhs = VReg(self.asm_reg(a)?.0);
                let rhs = self.compile_form(b, false)?;
                if let Some(n) = rhs.integer() {
                    let n = if matches!(op, Opcode::Dsubu) {
                        n.wrapping_neg()
                    } else {
                        n
                    };
                    let imm = i16::try_from(n).map_err(|_| b.err("immediate out of range"))?;
                    Ir::Asm(
                        Opcode::Daddiu,
                        [dst, lhs, Ee(Operand::Immediate(Immediate::I16(imm)))].into(),
                    )
                } else {
                    let reg = self.to_reg_kind(rhs, RegKind::Gpr, b)?;
                    Ir::Asm(op, [dst, lhs, VReg(reg)].into())
                }
            }
            Asm::Memory(op) => {
                let reg = self.asm_reg(first)?.0;
                let base = self.asm_reg(args.next_e(&self.goos.heap)?)?.0;
                let offset = if args.ended() {
                    0
                } else {
                    let [arg] = args.collect_exact(&self.goos.heap)?;
                    self.constant_i64(arg)?
                        .try_into()
                        .map_err(|_| arg.err("offset out of range"))?
                };
                let imm = Ee(Operand::Immediate(Immediate::AddrOffsetI16(offset)));
                Ir::Asm(op, [VReg(reg), imm, VReg(base)].into())
            }
            Asm::MoveToCop0 => {
                let [src] = args.collect_exact(&self.goos.heap)?;
                let op = match first.symi_e()? {
                    sym!("cop0") => Opcode::Mtbpc,
                    sym!("dab") => Opcode::Mtdab,
                    sym!("dabm") => Opcode::Mtdabm,
                    _ => return Err(first.err("unsupported cop0 register")),
                };
                Ir::Asm(op, [VReg(self.asm_reg(src)?.0)].into())
            }
            Asm::BranchZero | Asm::BranchSign(_) => {
                let reg = self.asm_reg(first)?.0;
                let condition = if let Asm::BranchSign(condition) = op {
                    let rhs = args.next_e(&self.goos.heap)?;
                    if self.constant_i64(rhs)? != 0 {
                        return Err(rhs.err("only comparisons with zero are implemented"));
                    }
                    condition(reg)
                } else {
                    BranchCondition::Zero(reg)
                };
                let name = args.next_e(&self.goos.heap)?;
                let target = self.label_reference(name, form.span_e()?)?;
                self.emit(
                    Ir::Branch {
                        condition,
                        target,
                        likely: false,
                    },
                    form,
                )?;
                if args.ended() {
                    Ir::nop()
                } else {
                    let [key, delay] = args.collect_exact(&self.goos.heap)?;
                    if key.symi_e()? != sym!(":delay") {
                        return Err(key.err("expected :delay"));
                    }
                    let start = self.current.function.code.len();
                    self.compile_form(delay, true)?;
                    if !matches!(
                        &self.current.function.code[start..],
                        [Ir::Asm(..) | Ir::Copy(..) | Ir::LoadGlobal(..)]
                    ) {
                        return Err(delay.err("expected one instruction in the delay slot"));
                    }
                    return Ok(self.none());
                }
            }
        };
        self.emit(ir, form)?;
        Ok(self.none())
    }
}
