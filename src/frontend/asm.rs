use super::*;
use crate::ee::{Cop0Reg, Fpr};

pub(super) enum Asm {
    Move,
    Jump,
    MoveQuad,
    Binary(Opcode),
    RegisterBinary(Opcode),
    Load(Opcode),
    Store(Opcode),
    NoArgs(Opcode),
    Syscall,
    BranchZero(fn(IrReg) -> BranchCondition),
    BranchSign(fn(IrReg) -> BranchCondition),
    MoveToCop0,
}

pub(super) fn gpr_by_name(name: &str) -> Option<Gpr> {
    Some(match name {
        "r0" | "zero" => Gpr::R0,
        "r1" | "at" => Gpr::AT,
        "r2" | "v0" => Gpr::V0,
        "r3" | "v1" => Gpr::V1,
        "r4" | "a0" => Gpr::A0,
        "r5" | "a1" => Gpr::A1,
        "r6" | "a2" => Gpr::A2,
        "r7" | "a3" => Gpr::A3,
        "r8" | "a4" => Gpr::T0,
        "r9" | "a5" => Gpr::T1,
        "r10" | "a6" => Gpr::T2,
        "r11" | "a7" => Gpr::T3,
        "r12" | "t0" => Gpr::T4,
        "r13" | "t1" => Gpr::T5,
        "r14" | "t2" => Gpr::T6,
        "r15" | "t3" => Gpr::T7,
        "r16" | "s0" => Gpr::S0,
        "r17" | "s1" => Gpr::S1,
        "r18" | "s2" => Gpr::S2,
        "r19" | "s3" => Gpr::S3,
        "r20" | "s4" => Gpr::S4,
        "r21" | "s5" => Gpr::S5,
        "r22" | "s6" | "pp" => Gpr::S6,
        "r23" | "s7" | "st" => Gpr::S7,
        "r24" | "t4" => Gpr::T8,
        "r25" | "t5" | "fp" => Gpr::T9,
        "r26" | "kt0" => Gpr::K0,
        "r27" | "kt1" => Gpr::K1,
        "r28" | "cgp" => Gpr::GP,
        "r29" | "sp" => Gpr::SP,
        "r30" | "s8" | "gp" => Gpr::FP,
        "r31" | "ra" => Gpr::RA,
        _ => return None,
    })
}

pub(super) fn fpr_by_name(name: &str) -> Option<Fpr> {
    const ALIASES: [&str; 6] = ["fs0", "fs1", "fs2", "fs3", "fs4", "fs5"];
    if let Some(i) = ALIASES.iter().position(|alias| *alias == name) {
        return Fpr::from_index(crate::ir::SAVED_FPRS[i] as usize).ok();
    }
    Fpr::from_name(name)
}

impl Asm {
    pub(super) fn lookup(name: SymId) -> Option<Self> {
        Some(match name {
            sym!("j") => Self::Jump,
            sym!("m.q") => Self::MoveQuad,
            sym!("m") => Self::Move,
            sym!("add") => Self::Binary(Opcode::Daddu),
            sym!("sub") => Self::Binary(Opcode::Dsubu),
            sym!("sub.w") => Self::RegisterBinary(Opcode::Subu),
            sym!("sl.w") => Self::RegisterBinary(Opcode::Sllv),
            sym!("l.b") => Self::Load(Opcode::Lb),
            sym!("l.bu") => Self::Load(Opcode::Lbu),
            sym!("l.h") => Self::Load(Opcode::Lh),
            sym!("l.hu") => Self::Load(Opcode::Lhu),
            sym!("l.w") => Self::Load(Opcode::Lw),
            sym!("l.wu") => Self::Load(Opcode::Lwu),
            sym!("l.l") => Self::Load(Opcode::Ld),
            sym!("l.q") => Self::Load(Opcode::Lq),
            sym!("s.b") => Self::Store(Opcode::Sb),
            sym!("s.h") => Self::Store(Opcode::Sh),
            sym!("s.w") => Self::Store(Opcode::Sw),
            sym!("s.l") => Self::Store(Opcode::Sd),
            sym!("s.q") => Self::Store(Opcode::Sq),
            sym!("sync.l") => Self::NoArgs(Opcode::Syncl),
            sym!("sync.p") => Self::NoArgs(Opcode::Syncp),
            sym!("eret") => Self::NoArgs(Opcode::Eret),
            sym!("syscall") => Self::Syscall,
            sym!("b.z") => Self::BranchZero(BranchCondition::Zero),
            sym!("b.nz") => Self::BranchZero(BranchCondition::Nonzero),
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
                    sym!(":reg") if alias.is_none() => {
                        let value = self.compile_form(val, false)?;
                        let reg = match value.kind {
                            ValKind::Reg { reg, .. } => IrReg::VReg(reg),
                            ValKind::Hreg(reg @ Register::Gpr(_)) => IrReg::Hreg(reg),
                            _ => return Err(val.err("expected a register variable")),
                        };
                        alias = Some((reg, value.ty));
                    }
                    _ => return Err(key.err("unknown or duplicate rlet option")),
                }
            }
            let (reg, ty) = if let Some((reg, old_ty)) = alias {
                (reg, ty.unwrap_or(old_ty))
            } else {
                let ty = ty.unwrap_or_else(|| self.specs.simple(self.goos.st.intern("int")));
                let reg = self.new_gpr_for_type(ty, name)?;
                self.current.function.regs[reg.index()].single_web = true;
                (IrReg::VReg(reg), ty)
            };
            if self.value_type(ty, name)?.is_some_and(|v| v.fpr) {
                return Err(name.err("rlet only supports general-purpose registers"));
            }
            if scope
                .insert(name.sym_e()?, (Binding::Register(reg), ty))
                .is_some()
            {
                return Err(name.err("duplicate rlet binding"));
            }
        }
        self.current.scopes.push(scope);
        let result = self.compile_body(args.p, statement);
        self.current.scopes.pop();
        result
    }

    fn asm_gpr_src(&mut self, arg: Object) -> Result<IrReg, Error> {
        let value = self.compile_form(arg, false)?;
        Ok(self.to_gpr(value, arg)?.0)
    }

    fn asm_gpr_dst(&mut self, arg: Object) -> Result<(IrReg, Val), Error> {
        let name = arg.sym_e()?;
        let value = self.lookup_local(name).or_else(|| match name {
            Symbol::Interned(id) => self.special_symbol(id),
            _ => None,
        });
        let error = || arg.err("expected a register variable or GPR name");
        let value = value.ok_or_else(error)?;
        let reg = match &value.kind {
            ValKind::Reg { reg, .. }
                if self.current.function.regs[reg.index()].kind == RegKind::Gpr =>
            {
                IrReg::VReg(*reg)
            }
            ValKind::Hreg(reg @ Register::Gpr(_)) => IrReg::Hreg(reg.clone()),
            _ => return Err(error()),
        };
        Ok((reg, value))
    }

    pub(super) fn compile_asm(
        &mut self,
        op: Asm,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        if let Asm::NoArgs(opcode) = op {
            args.ended_e()?;
            self.emit(Ir::Asm(opcode, [].into()), form)?;
            return Ok(self.none());
        }
        let first = args.next_e(&self.goos.heap)?;
        let ir = match op {
            Asm::NoArgs(_) => unreachable!(),
            Asm::Syscall => {
                args.ended_e()?;
                let code = self.constant_u32(first)?;
                if code >= 1 << 20 {
                    return Err(first.err("syscall code out of range"));
                }
                Ir::Asm(Opcode::Syscall, [Ee(Operand::Immediate(Immediate::U20(code)))].into())
            }
            Asm::Jump => {
                args.ended_e()?;
                Ir::Asm(Opcode::Jr, [self.asm_gpr_src(first)?.operand()].into())
            }
            Asm::MoveQuad => {
                let [src] = args.collect_exact(&self.goos.heap)?;
                Ir::Move {
                    dst: self.asm_gpr_dst(first)?.0,
                    src: self.asm_gpr_src(src)?,
                    width: MoveWidth::Quad,
                    policy: MovePolicy::Coalesce,
                }
            }
            Asm::Move => {
                let [src] = args.collect_exact(&self.goos.heap)?;
                let (dst, result) = self.asm_gpr_dst(first)?;
                let value = self.compile_form(src, false)?;
                let policy = if matches!(dst, IrReg::Hreg(_)) {
                    MovePolicy::Coalesce
                } else {
                    MovePolicy::Keep
                };
                self.move_to(dst, value, policy, form)?;
                return Ok(result);
            }
            Asm::RegisterBinary(op) => {
                let [a, b] = args.collect_exact(&self.goos.heap)?;
                let dst = self.asm_gpr_dst(first)?.0.operand();
                let lhs = self.asm_gpr_src(a)?.operand();
                let rhs = self.asm_gpr_src(b)?.operand();
                Ir::Asm(op, [dst, lhs, rhs].into())
            }
            Asm::Binary(op) => {
                let [a, b] = args.collect_exact(&self.goos.heap)?;
                let dst = self.asm_gpr_dst(first)?.0.operand();
                let lhs = self.asm_gpr_src(a)?.operand();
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
                    let rhs = self.to_gpr(rhs, b)?.0.operand();
                    Ir::Asm(op, [dst, lhs, rhs].into())
                }
            }
            Asm::Load(opcode) | Asm::Store(opcode) => {
                let reg = if matches!(op, Asm::Load(_)) {
                    self.asm_gpr_dst(first)?.0
                } else {
                    self.asm_gpr_src(first)?
                };
                let base = self.asm_gpr_src(args.next_e(&self.goos.heap)?)?;
                let offset = if args.ended() {
                    0
                } else {
                    let [arg] = args.collect_exact(&self.goos.heap)?;
                    self.constant_i64(arg)?
                        .try_into()
                        .map_err(|_| arg.err("offset out of range"))?
                };
                let imm = Ee(Operand::Immediate(Immediate::AddrOffsetI16(offset)));
                Ir::Asm(opcode, [reg.operand(), imm, base.operand()].into())
            }
            Asm::MoveToCop0 => {
                let [src] = args.collect_exact(&self.goos.heap)?;
                let src = self.asm_gpr_src(src)?.operand();
                match first.symi_e()? {
                    sym!("cop0") => Ir::Asm(Opcode::Mtbpc, [src].into()),
                    sym!("dab") => Ir::Asm(Opcode::Mtdab, [src].into()),
                    sym!("dabm") => Ir::Asm(Opcode::Mtdabm, [src].into()),
                    name => {
                        let name = self.goos.st.lookup(name);
                        let reg = Cop0Reg::from_name(name)
                            .ok_or_else(|| first.err("unknown cop0 register"))?;
                        let dst = Ee(Operand::Register(Register::Cop0(reg)));
                        Ir::Asm(Opcode::Mtc0, [src, dst].into())
                    }
                }
            }
            Asm::BranchZero(condition) | Asm::BranchSign(condition) => {
                let reg = self.asm_gpr_src(first)?;
                if matches!(op, Asm::BranchSign(_)) {
                    let rhs = args.next_e(&self.goos.heap)?;
                    if self.constant_i64(rhs)? != 0 {
                        return Err(rhs.err("only comparisons with zero are implemented"));
                    }
                }
                let condition = condition(reg);
                let [name] = args.collect_exact(&self.goos.heap)?;
                let target = self.label_reference(name, form.span_e()?)?;
                Ir::Branch {
                    condition,
                    target,
                    likely: false,
                }
            }
        };
        self.emit(ir, form)?;
        Ok(self.none())
    }
}
