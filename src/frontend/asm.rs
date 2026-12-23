pub(super) mod vu;

use super::*;
pub(super) use vu::vu_register;
use crate::ee::{Cop0Reg, Fpr, ImmediateKind, OperandInfo, OperandKind, PcReg, RegAccess, ViReg};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum AsmMath {
    Add,
    Sub,
    Mul,
    Madd,
    Msub,
    Min,
    Max,
}

pub(super) enum Asm {
    /// An instruction with its operands written in MIPS order.
    Generic(Opcode),
    Math(AsmMath),
    Unary { scalar: Opcode, vector: Opcode },
    Merge { lo: Opcode, hi: Opcode },
    RegOrImm { immediate: Opcode, variable: Opcode },
    Xor,
    WriteQ(Opcode),
    OpMul,
    OpMsub,
    Rnext,
    /// `(l.w dst base [offset])` and `(s.w src base [offset])`.
    Memory(Opcode),
    /// VU0 data memory, (l.q.post-inc vf [mask] vi) or (s.q.post-inc vf [mask] vi).
    VuPostInc(Opcode),
    /// `(m.c0 dst src)` between a GPR and a cop0 register.
    MoveCop0,
    CallVu,
    Move,
    MoveNoInterlock,
    MoveQuad,
    Branch { likely: bool },
    BranchCop1(bool),
    BranchAndLink,
    BranchZero(fn(IrReg) -> BranchCondition),
    BranchSign { condition: fn(IrReg) -> BranchCondition, likely: bool, link: bool },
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
            sym!("call.vu") => Self::CallVu,
            sym!("jalr") => Self::Generic(Opcode::Jalr),
            sym!("mtlo1") => Self::Generic(Opcode::Mtlo1),
            sym!("mflo1") => Self::Generic(Opcode::Mflo1),
            sym!("j") => Self::Generic(Opcode::Jr),
            sym!("add.w") => Self::RegOrImm { immediate: Opcode::Addiu, variable: Opcode::Addu },
            sym!("sub.w") => Self::Generic(Opcode::Subu),
            sym!("lui") => Self::Generic(Opcode::Lui),
            sym!("and.q") => Self::Generic(Opcode::Pand),
            sym!("or.q") => Self::Generic(Opcode::Por),
            sym!("nor.q") => Self::Generic(Opcode::Pnor),
            sym!("slt.l") => Self::RegOrImm { immediate: Opcode::Slti, variable: Opcode::Slt },
            sym!("slt.ul") => Self::RegOrImm { immediate: Opcode::Sltiu, variable: Opcode::Sltu },
            sym!("and.l") => Self::RegOrImm { immediate: Opcode::Andi, variable: Opcode::And },
            sym!("or.l") => Self::RegOrImm { immediate: Opcode::Ori, variable: Opcode::Or },
            sym!("xor.l") => Self::RegOrImm { immediate: Opcode::Xori, variable: Opcode::Xor },
            sym!("sl.l") => Self::RegOrImm { immediate: Opcode::Dsll, variable: Opcode::Dsllv },
            sym!("sr.l") => Self::RegOrImm { immediate: Opcode::Dsra, variable: Opcode::Dsrav },
            sym!("sr.ul") => Self::RegOrImm { immediate: Opcode::Dsrl, variable: Opcode::Dsrlv },
            sym!("plzc.w") => Self::Generic(Opcode::Plzcw),
            sym!("sl.w") => Self::RegOrImm { immediate: Opcode::Sll, variable: Opcode::Sllv },
            sym!("sr.w") => Self::RegOrImm { immediate: Opcode::Sra, variable: Opcode::Srav },
            sym!("sr.uw") => Self::RegOrImm { immediate: Opcode::Srl, variable: Opcode::Srlv },
            sym!("add.vh") => Self::Generic(Opcode::Paddh),
            sym!("add.vw") => Self::Generic(Opcode::Paddw),
            sym!("max.vw") => Self::Generic(Opcode::Pmaxw),
            sym!("min.vw") => Self::Generic(Opcode::Pminw),
            sym!("sl.vh") => Self::Generic(Opcode::Psllh),
            sym!("mfhl.lw") => Self::Generic(Opcode::PmfhlLw),
            sym!("mfhl.lh") => Self::Generic(Opcode::PmfhlLh),
            sym!("sl.vw") => Self::Generic(Opcode::Psllw),
            sym!("sr.vw") => Self::Generic(Opcode::Psraw),
            sym!("sub.vw") => Self::Generic(Opcode::Psubw),
            sym!("ceq.vb") => Self::Generic(Opcode::Pceqb),
            sym!("ceq.vw") => Self::Generic(Opcode::Pceqw),
            sym!("cgt.vw") => Self::Generic(Opcode::Pcgtw),
            sym!("mult.uw") => Self::Generic(Opcode::Multu),
            sym!("m.vh") => Self::Generic(Opcode::Pcpyh),
            sym!("mul.vh") => Self::Generic(Opcode::Pmulth),
            sym!("madd.vh") => Self::Generic(Opcode::Pmaddh),
            sym!("sr.vh") => Self::Generic(Opcode::Psrah),
            sym!("sr.vuh") => Self::Generic(Opcode::Psrlh),
            sym!("mfhl.uw") => Self::Generic(Opcode::PmfhlUw),
            sym!("inte.vh") => Self::Generic(Opcode::Pinteh),
            sym!("ex.even.vw") => Self::Generic(Opcode::Pexew),
            sym!("min.vh") => Self::Generic(Opcode::Pminh),
            sym!("max.vh") => Self::Generic(Opcode::Pmaxh),
            sym!("pack.vb") => Self::Generic(Opcode::Ppacb),
            sym!("pack.vw") => Self::Generic(Opcode::Ppacw),
            sym!("pack.vh") => Self::Generic(Opcode::Ppach),
            sym!("rot3.vw") => Self::Generic(Opcode::Prot3w),
            sym!("add.s") => Self::Generic(Opcode::Adds),
            sym!("c.eq.s") => Self::Generic(Opcode::Ceqs),
            sym!("c.lt.s") => Self::Generic(Opcode::Clts),
            sym!("sub.s") => Self::Generic(Opcode::Subs),
            sym!("max.s") => Self::Generic(Opcode::Maxs),
            sym!("mul.s") => Self::Generic(Opcode::Muls),
            sym!("div.s") => Self::Generic(Opcode::Divs),
            sym!("sqrt.s") => Self::Generic(Opcode::Sqrts),
            sym!("rsqrt.s") => Self::Generic(Opcode::Rsqrts),
            sym!("neg.s") => Self::Generic(Opcode::Negs),
            sym!("mov.s") => Self::Generic(Opcode::Movs),
            sym!("abs.s") => Self::Unary { scalar: Opcode::Abss, vector: Opcode::Vabs },
            sym!("adda.s") => Self::Generic(Opcode::Addas),
            sym!("mula.s") => Self::Generic(Opcode::Mulas),
            sym!("madda.s") => Self::Generic(Opcode::Maddas),
            sym!("msuba.s") => Self::Generic(Opcode::Msubas),
            sym!("madd.s") => Self::Generic(Opcode::Madds),
            sym!("msub.s") => Self::Generic(Opcode::Msubs),
            sym!("cvt.s.w") => Self::Unary { scalar: Opcode::Cvtsw, vector: Opcode::Vitof0 },
            sym!("cvt.w.s") => Self::Unary { scalar: Opcode::Cvtws, vector: Opcode::Vftoi0 },
            sym!("s.s") => Self::Memory(Opcode::Swc1),
            sym!("l.s") => Self::Memory(Opcode::Lwc1),
            sym!("mtps") => Self::Generic(Opcode::Mtps),
            sym!("mtpc") => Self::Generic(Opcode::Mtpc),
            sym!("mfpc") => Self::Generic(Opcode::Mfpc),
            sym!("cache.dxwbin") => Self::Generic(Opcode::CacheDxwbin),
            sym!("sync.l") => Self::Generic(Opcode::Syncl),
            sym!("sync.p") => Self::Generic(Opcode::Syncp),
            sym!("eret") => Self::Generic(Opcode::Eret),
            sym!("mult.w") => Self::Generic(Opcode::Mult),
            sym!("syscall") => Self::Generic(Opcode::Syscall),
            sym!("add") => Self::Math(AsmMath::Add),
            sym!("sub") => Self::Math(AsmMath::Sub),
            sym!("mul") => Self::Math(AsmMath::Mul),
            sym!("madd") => Self::Math(AsmMath::Madd),
            sym!("msub") => Self::Math(AsmMath::Msub),
            sym!("min.vf") => Self::Math(AsmMath::Min),
            sym!("max.vf") => Self::Math(AsmMath::Max),
            sym!("xor") => Self::Xor,
            sym!("sqrt") => Self::WriteQ(Opcode::Vsqrt),
            sym!("rsqrt") => Self::WriteQ(Opcode::Vrsqrt),
            sym!("div") => Self::WriteQ(Opcode::Vdiv),
            sym!("clip.vf") => Self::Generic(Opcode::Vclip),
            sym!("wait.q") => Self::Generic(Opcode::Vwaitq),
            sym!("nop.vf") => Self::Generic(Opcode::Vnop),
            sym!("opmul") => Self::OpMul,
            sym!("opmsub") => Self::OpMsub,
            sym!("mer.vh") => Self::Merge { lo: Opcode::Pextlh, hi: Opcode::Pextuh },
            sym!("mer.vb") => Self::Merge { lo: Opcode::Pextlb, hi: Opcode::Pextub },
            sym!("mer.vw") => Self::Merge { lo: Opcode::Pextlw, hi: Opcode::Pextuw },
            sym!("mer.vl") => Self::Merge { lo: Opcode::Pcpyld, hi: Opcode::Pcpyud },
            sym!("rnext") => Self::Rnext,
            sym!("l.b") => Self::Memory(Opcode::Lb),
            sym!("l.bu") => Self::Memory(Opcode::Lbu),
            sym!("l.h") => Self::Memory(Opcode::Lh),
            sym!("l.hu") => Self::Memory(Opcode::Lhu),
            sym!("l.w.left") => Self::Memory(Opcode::Lwl),
            sym!("l.w.right") => Self::Memory(Opcode::Lwr),
            sym!("l.w") => Self::Memory(Opcode::Lw),
            sym!("l.wu") => Self::Memory(Opcode::Lwu),
            sym!("l.l.left") => Self::Memory(Opcode::Ldl),
            sym!("l.l.right") => Self::Memory(Opcode::Ldr),
            sym!("l.l") => Self::Memory(Opcode::Ld),
            sym!("l.q") => Self::Memory(Opcode::Lq),
            sym!("s.b") => Self::Memory(Opcode::Sb),
            sym!("s.h") => Self::Memory(Opcode::Sh),
            sym!("s.w") => Self::Memory(Opcode::Sw),
            sym!("s.l") => Self::Memory(Opcode::Sd),
            sym!("s.q") => Self::Memory(Opcode::Sq),
            sym!("m") => Self::Move,
            sym!("l.q.post-inc") => Self::VuPostInc(Opcode::Vlqi),
            sym!("s.q.post-inc") => Self::VuPostInc(Opcode::Vsqi),
            sym!("m.nz") => Self::Generic(Opcode::Movn),
            sym!("m.z") => Self::Generic(Opcode::Movz),
            sym!("m.ni") => Self::MoveNoInterlock,
            sym!("m.q") => Self::MoveQuad,
            sym!("b") => Self::Branch { likely: false },
            sym!("b.likely") => Self::Branch { likely: true },
            sym!("bc1t") => Self::BranchCop1(true),
            sym!("bc1f") => Self::BranchCop1(false),
            sym!("bal") => Self::BranchAndLink,
            sym!("b.z") => Self::BranchZero(BranchCondition::Zero),
            sym!("b.nz") => Self::BranchZero(BranchCondition::Nonzero),
            sym!("b.lt") => Self::BranchSign { condition: BranchCondition::LtZero, likely: false, link: false },
            sym!("b.le") => Self::BranchSign { condition: BranchCondition::LeZero, likely: false, link: false },
            sym!("b.ge") => Self::BranchSign { condition: BranchCondition::GeZero, likely: false, link: false },
            sym!("b.gt") => Self::BranchSign { condition: BranchCondition::GtZero, likely: false, link: false },
            sym!("b.lt.likely") => Self::BranchSign { condition: BranchCondition::LtZero, likely: true, link: false },
            sym!("b.le.likely") => Self::BranchSign { condition: BranchCondition::LeZero, likely: true, link: false },
            sym!("b.ge.likely") => Self::BranchSign { condition: BranchCondition::GeZero, likely: true, link: false },
            sym!("bal.lt") => Self::BranchSign { condition: BranchCondition::LtZero, likely: false, link: true },
            sym!("bal.ge") => Self::BranchSign { condition: BranchCondition::GeZero, likely: false, link: true },
            sym!("bal.lt.likely") => Self::BranchSign { condition: BranchCondition::LtZero, likely: true, link: true },
            sym!("bal.ge.likely") => Self::BranchSign { condition: BranchCondition::GeZero, likely: true, link: true },
            sym!("m.c0") => Self::MoveCop0,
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
        let mut reserved = Vec::new();
        let mut scope = Scope::new();
        while let Some(binding) = bindings.next(&self.goos.heap) {
            let mut opts = it(binding?);
            let name = opts.next_e(&self.goos.heap)?;
            let mut ty = None;
            let mut class = None;
            let mut alias = None;
            let mut lexical = None;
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
                    sym!(":class") if class.is_none() => {
                        class = Some(match val.symi_e()? {
                            sym!("gpr") => RegKind::Gpr,
                            sym!("fpr") => RegKind::Fpr,
                            _ => return Err(val.err("expected gpr or fpr")),
                        });
                    }
                    sym!(":bind") if lexical.is_none() => {
                        lexical = Some(if val.symi_e().ok() == Some(sym!("#f")) {
                            false
                        } else if self.quoted_symbol(val) == Some(sym!("lexical")) {
                            true
                        } else {
                            return Err(val.err("expected #f or 'lexical for :bind"));
                        });
                    }
                    sym!(":reg") if alias.is_none() => {
                        let value = self.compile_form(val, false)?;
                        let reg = match value.kind {
                            ValKind::Local(reg) | ValKind::Reg(reg) => IrReg::VReg(reg),
                            ValKind::Hreg(reg) => IrReg::Hreg(reg),
                            _ => return Err(val.err("expected a register variable")),
                        };
                        alias = Some((reg, value.ty));
                    }
                    _ => return Err(key.err("unknown or duplicate rlet option")),
                }
            }
            let (reg, ty) = if let Some((reg, old_ty)) = alias {
                if class.is_some() {
                    return Err(name.err("an alias already has a register class"));
                }
                (reg, ty.unwrap_or(old_ty))
            } else {
                let ty = ty.unwrap_or_else(|| self.ty("int"));
                let layout = self.memory_layout(ty)?;
                let reg = self.current.function.new_reg(VRegDef {
                    kind: class.unwrap_or_else(|| layout.reg_kind()),
                    layout,
                    single_web: true,
                });
                (IrReg::VReg(reg), ty)
            };

            let lexical = lexical.unwrap_or(false);
            if lexical {
                if let IrReg::VReg(id) = reg {
                    self.current.function.regs[id.index()].single_web = true;
                }
                reserved.push(reg.clone());
            }
            if scope
                .insert(name.sym_e()?, (Binding::Register(reg), ty))
                .is_some()
            {
                return Err(name.err("duplicate rlet binding"));
            }
        }
        self.current.scopes.push(scope);
        let start = self.current.function.code.len();
        let result = self.compile_body(args.p, statement);
        self.current.scopes.pop();
        let function = &mut self.current.function;
        let end = function.code.len();
        for reg in reserved {
            function.reservations.push((reg, start..end));
        }
        result
    }

    fn asm_gpr_src(&mut self, arg: Object) -> Result<IrReg, Error> {
        let value = self.compile_form(arg, false)?;
        self.to_gpr(&value, arg)
    }

    fn asm_dst(&mut self, arg: Object) -> Result<(IrReg, Val), Error> {
        let error = || arg.err("expected a register variable or register name");
        let value = self.with_expanded_form(arg, |this, dst| {
            this.symbol_value(dst.sym_e()?).ok_or_else(error)
        })?;
        let reg = match &value.kind {
            ValKind::Local(reg) => IrReg::VReg(*reg),
            ValKind::Hreg(reg) => IrReg::Hreg(reg.clone()),
            _ => return Err(error()),
        };
        Ok((reg, value))
    }

    fn asm_reg_dst(&mut self, arg: Object, kind: RegKind) -> Result<IrReg, Error> {
        let (reg, _) = self.asm_dst(arg)?;
        if self.current.function.reg_kind(&reg) != Some(kind) {
            return Err(arg.err(match kind {
                RegKind::Gpr => "expected a general-purpose register",
                RegKind::Fpr => "expected a floating-point register",
            }));
        }
        Ok(reg)
    }

    fn asm_immediate(spec: &OperandInfo, arg: Object, n: i64) -> Result<AsmOperand, Error> {
        let OperandKind::Immediate(kind) = &spec.kind else {
            unreachable!("expected an immediate operand")
        };
        let range = || arg.err("immediate out of range");
        Ok(imm(match kind {
            ImmediateKind::I5 if (-16..16).contains(&n) => Immediate::I5(n as i8),
            ImmediateKind::I16 => Immediate::I16(n.try_into().map_err(|_| range())?),
            ImmediateKind::AddrOffsetI16 => Immediate::AddrOffsetI16(n.try_into().map_err(|_| range())?),
            ImmediateKind::U16 => Immediate::U16(n.try_into().map_err(|_| range())?),
            ImmediateKind::U20 if (0..1 << 20).contains(&n) => Immediate::U20(n as u32),
            ImmediateKind::ShiftAmount if (0..32).contains(&n) => Immediate::ShiftAmount(n as u8),
            ImmediateKind::I5 | ImmediateKind::U20 | ImmediateKind::ShiftAmount => {
                return Err(range());
            }
            _ => return Err(arg.err("unsupported immediate operand")),
        }))
    }

    /// Compile one operand of an instruction in the form `spec` requires.
    fn asm_operand(&mut self, spec: &OperandInfo, arg: Object) -> Result<AsmOperand, Error> {
        use crate::ee::RegKind as Kind;
        Ok(match &spec.kind {
            OperandKind::Register { kind: kind @ (Kind::Gpr | Kind::Fpr), access } => {
                let kind = if *kind == Kind::Fpr { RegKind::Fpr } else { RegKind::Gpr };
                if matches!(access, RegAccess::Read) {
                    let value = self.compile_form(arg, false)?;
                    self.to_reg_of(&value, kind, arg)?.operand()
                } else {
                    self.asm_reg_dst(arg, kind)?.operand()
                }
            }
            OperandKind::Register { kind: Kind::Pc, .. } => {
                let reg = PcReg::from_name(self.goos.st.lookup(arg.symi_e()?))
                    .ok_or_else(|| arg.err("unknown performance counter"))?;
                Ee(Operand::Register(Register::Pc(reg)))
            }
            OperandKind::Register { kind: Kind::Cop0, .. } => {
                let reg = Cop0Reg::from_name(self.goos.st.lookup(arg.symi_e()?))
                    .ok_or_else(|| arg.err("unknown cop0 register"))?;
                Ee(Operand::Register(Register::Cop0(reg)))
            }
            OperandKind::Register { kind: Kind::Vf, access: RegAccess::Read } => self.vu_src(arg)?,
            OperandKind::Register { kind: Kind::Vf, .. } => {
                let (IrReg::Hreg(Register::Vf(reg)), _) = self.asm_dst(arg)? else {
                    return Err(arg.err("expected a vector register"));
                };
                Ee(Operand::Register(Register::Vf(reg)))
            }
            OperandKind::Register { kind: Kind::Vi, .. } => match self.asm_dst(arg)?.0 {
                IrReg::Hreg(Register::Vi(reg)) if reg.index() < 16 => {
                    Ee(Operand::Register(Register::Vi(reg)))
                }
                _ => return Err(arg.err("expected vi0 through vi15")),
            },
            OperandKind::Immediate(ImmediateKind::Lane) => vu::lane(arg)?,
            OperandKind::Immediate(_) => Self::asm_immediate(spec, arg, self.constant_i64(arg)?)?,
            OperandKind::Fixed(_) | OperandKind::Register { .. } => {
                return Err(arg.err("unsupported operand"));
            }
        })
    }

    /// An instruction whose operands are `args`, in MIPS order.
    fn generic_asm(&mut self, opcode: Opcode, args: &[Object], form: Object) -> Result<Ir, Error> {
        let info = self.codegen.ops().info(opcode);
        let explicit = info.operands.iter().filter(|o| !matches!(o.kind, OperandKind::Fixed(_)));
        if explicit.count() != args.len() {
            return Err(form.err(format!("wrong number of operands for {}", info.mips_name)));
        }
        let mut args = args.iter();
        let mut operands = Vec::with_capacity(info.operands.len());
        for spec in &info.operands {
            operands.push(match spec.kind {
                OperandKind::Fixed(f) => Ee(Operand::Fixed(f)),
                _ => self.asm_operand(spec, *args.next().unwrap())?,
            });
        }
        Ok(Ir::Asm(opcode, operands.into()))
    }

    fn gpr_reg_or_imm(
        &mut self,
        immediate: Opcode,
        variable: Opcode,
        dst: Object,
        src: Object,
        rhs: Object,
    ) -> Result<Ir, Error> {
        let dst = self.asm_reg_dst(dst, RegKind::Gpr)?.operand();
        let src = self.asm_gpr_src(src)?.operand();
        let value = self.compile_form(rhs, false)?;
        let (op, operand) = if let Some(n) = value.integer() {
            // There is no subtract-immediate instruction. Use DADDIU with the opposite sign.
            let n = if matches!(variable, Opcode::Dsubu) { n.wrapping_neg() } else { n };
            if matches!(immediate, Opcode::Dsll | Opcode::Dsra | Opcode::Dsrl) {
                if !(0..64).contains(&n) {
                    return Err(rhs.err("shift amount out of range"));
                }
                let (op, shift) = Self::shift_immediate(immediate, n as u8);
                (op, imm(shift))
            } else {
                let info = self.codegen.ops().info(immediate);
                (immediate, Self::asm_immediate(&info.operands[2], rhs, n)?)
            }
        } else {
            (variable, self.to_gpr(&value, rhs)?.operand())
        };
        Ok(Ir::Asm(op, [dst, src, operand].into()))
    }

    pub(super) fn compile_asm(
        &mut self,
        op: Asm,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        let ir = match op {
            Asm::Generic(opcode) => self.generic_asm(opcode, &args.collect_vec(&self.goos.heap)?, form)?,
            Asm::Unary { scalar, vector } => {
                let dst = args.next_e(&self.goos.heap)?;
                if let (IrReg::Hreg(Register::Vf(reg)), _) = self.asm_dst(dst)? {
                    let mask = self.vu_mask(&mut args)?;
                    let src = args.next_e(&self.goos.heap)?;
                    let vector = if args.ended() {
                        vector
                    } else {
                        let [key, bits] = args.collect_exact(&self.goos.heap)?;
                        if key.symi_e()? != sym!(":fixed") {
                            return Err(key.err("expected :fixed"));
                        }
                        vu::fixed_conversion(vector, self.constant_i64(bits)?, bits)?
                    };
                    let dst = Ee(Operand::Register(Register::Vf(reg)));
                    Ir::Asm(vector, [imm(mask), dst, self.vu_src(src)?].into())
                } else {
                    let [src] = args.collect_exact(&self.goos.heap)?;
                    self.generic_asm(scalar, &[dst, src], form)?
                }
            }
            Asm::Math(op) => {
                let dst = args.next_e(&self.goos.heap)?;
                if self.is_vu_acc(dst) {
                    return self.vu_math(op, vu::Destination::Acc, args, form);
                }
                let target = self.asm_dst(dst)?.0;
                if let IrReg::Hreg(Register::Vf(reg)) = target {
                    return self.vu_math(op, vu::Destination::Vf(reg), args, form);
                }
                let [a, b] = args.collect_exact(&self.goos.heap)?;
                if !matches!(op, AsmMath::Add | AsmMath::Sub) {
                    return Err(dst.err("expected a vector register or acc"));
                }
                if let IrReg::Hreg(Register::Vi(_)) = target {
                    let (b, constant) = self.fold(b)?;
                    if let Some(n) = constant.and_then(|c| c.into_val().integer()) {
                        let n = if op == AsmMath::Sub { n.wrapping_neg() } else { n };
                        let specs = &self.codegen.ops().info(Opcode::Viaddi).operands;
                        let dst = self.asm_operand(&specs[0], dst)?;
                        let lhs = self.asm_operand(&specs[1], a)?;
                        let rhs = Self::asm_immediate(&specs[2], b, n)?;
                        Ir::Asm(Opcode::Viaddi, [dst, lhs, rhs].into())
                    } else {
                        let variable = if op == AsmMath::Sub { Opcode::Visub } else { Opcode::Viadd };
                        self.generic_asm(variable, &[dst, a, b], form)?
                    }
                } else {
                    let variable = if op == AsmMath::Sub { Opcode::Dsubu } else { Opcode::Daddu };
                    self.gpr_reg_or_imm(Opcode::Daddiu, variable, dst, a, b)?
                }
            }
            Asm::Merge { lo, hi } => {
                let [half, dst, a, b] = args.collect_exact(&self.goos.heap)?;
                let opcode = match half.symi_e()? {
                    sym!("lo") => lo,
                    sym!("hi") => hi,
                    _ => return Err(half.err("expected lo or hi")),
                };
                let dst = self.asm_reg_dst(dst, RegKind::Gpr)?.operand();
                let a = self.asm_gpr_src(a)?.operand();
                let b = self.asm_gpr_src(b)?.operand();
                // Only pcpyud puts its first source in the low lane.
                let operands = match opcode {
                    Opcode::Pcpyud => [dst, b, a],
                    _ => [dst, a, b],
                };
                Ir::Asm(opcode, operands.into())
            }
            Asm::RegOrImm { immediate, variable } => {
                let [dst, src, rhs] = args.collect_exact(&self.goos.heap)?;
                if let IrReg::Hreg(Register::Vi(_)) = self.asm_dst(dst)?.0 {
                    let opcode = match variable {
                        Opcode::And => Opcode::Viand,
                        Opcode::Or => Opcode::Vior,
                        _ => return Err(dst.err("expected a general-purpose register")),
                    };
                    self.generic_asm(opcode, &[dst, src, rhs], form)?
                } else {
                    self.gpr_reg_or_imm(immediate, variable, dst, src, rhs)?
                }
            }
            Asm::Xor => {
                let [dst, a, b] = args.collect_exact(&self.goos.heap)?;
                match self.asm_dst(dst)?.0 {
                    IrReg::Hreg(Register::Vi(ViReg::R)) => {
                        self.generic_asm(Opcode::Vrxor, &[a, b], form)?
                    }
                    _ => self.generic_asm(Opcode::Xor, &[dst, a, b], form)?,
                }
            }
            Asm::WriteQ(opcode) => {
                let dst = args.next_e(&self.goos.heap)?;
                if !matches!(self.asm_dst(dst)?.0, IrReg::Hreg(Register::Vi(ViReg::Q))) {
                    return Err(dst.err("expected Q as the destination"));
                }
                self.generic_asm(opcode, &args.collect_vec(&self.goos.heap)?, form)?
            }
            Asm::OpMul => {
                let [dst, a, b] = args.collect_exact(&self.goos.heap)?;
                if !self.is_vu_acc(dst) {
                    return Err(dst.err("opmul requires acc as the destination"));
                }
                self.generic_asm(Opcode::Vopmula, &[a, b], form)?
            }
            Asm::OpMsub => {
                let [dst, acc, a, b] = args.collect_exact(&self.goos.heap)?;
                if !self.is_vu_acc(acc) {
                    return Err(acc.err("opmsub requires acc as its first source"));
                }
                self.generic_asm(Opcode::Vopmsub, &[dst, a, b], form)?
            }
            Asm::Rnext => return self.vu_rnext(args, form),
            Asm::VuPostInc(opcode) => {
                let vector = args.next_e(&self.goos.heap)?;
                let mask = self.vu_mask(&mut args)?;
                let [base] = args.collect_exact(&self.goos.heap)?;
                let specs = &self.codegen.ops().info(opcode).operands;
                let data = self.asm_operand(&specs[1], vector)?;
                let address = self.asm_operand(&specs[2], base)?;
                Ir::Asm(opcode, [imm(mask), data, address].into())
            }
            Asm::Memory(opcode) => {
                // The operands of `lw reg offset(base)`, written as (l.w reg base [offset]).
                let args = args.collect_vec(&self.goos.heap)?;
                let (r, b, o) = match args[..] {
                    [r, b] => (r, b, None),
                    [r, b, o] => (r, b, Some(o)),
                    _ => return Err(form.err("expected a register, a base and an optional offset")),
                };
                let reg = &self.codegen.ops().info(opcode).operands[0];
                let access = match reg.kind {
                    OperandKind::Register { access: RegAccess::Read, .. } => Access::Store,
                    OperandKind::Register { access: RegAccess::Write | RegAccess::ReadWrite, .. } => Access::Load,
                    _ => unreachable!("expected a load or store register"),
                };
                let (opcode, r) = match opcode {
                    Opcode::Lq if let (dst @ IrReg::Hreg(Register::Vf(_)), _) = self.asm_dst(r)? => {
                        (Opcode::Lqc2, dst.operand())
                    }
                    Opcode::Sq => {
                        let value = self.compile_form(r, false)?;
                        let (op, src) = self.quad_store_source(value, r)?;
                        (op, src.operand())
                    }
                    _ => (opcode, self.asm_operand(reg, r)?),
                };
                let mut addr = self.compile_form(b, false)?;
                if let Some(offset) = o {
                    let delta = i16::try_from(self.constant_i64(offset)?)
                        .map_err(|_| offset.err("immediate out of range"))?;
                    addr = Val::new(addr.ty, addr.displaced(delta.into()));
                }
                let (base, offset) = self.memory_address(&addr, access, b)?;
                Ir::Asm(opcode, [r, imm(Immediate::AddrOffsetI16(offset)), base.operand()].into())
            }
            Asm::CallVu => {
                let [program, label] = args.collect_exact(&self.goos.heap)?;
                let labels = self.defs.vu_labels(program.symi_e()?, form.span_e()?)
                    .filter(|labels| labels.unit == crate::definition::VuUnit::Vu0)
                    .ok_or_else(|| program.err("expected a VU0 program"))?;
                let address = labels.address(label)?;
                Ir::Asm(Opcode::Vcallms, [imm(Immediate::U15(address as u16))].into())
            }
            Asm::MoveCop0 => {
                let [dst, src] = args.collect_exact(&self.goos.heap)?;
                match dst.symi_e()? {
                    sym!("cop0") => self.generic_asm(Opcode::Mtbpc, &[src], form)?,
                    sym!("dab") => self.generic_asm(Opcode::Mtdab, &[src], form)?,
                    sym!("dabm") => self.generic_asm(Opcode::Mtdabm, &[src], form)?,
                    name if Cop0Reg::from_name(self.goos.st.lookup(name)).is_some() => {
                        self.generic_asm(Opcode::Mtc0, &[src, dst], form)?
                    }
                    _ => self.generic_asm(Opcode::Mfc0, &[dst, src], form)?,
                }
            }
            Asm::MoveNoInterlock => {
                let [dst, src] = args.collect_exact(&self.goos.heap)?;
                match self.asm_dst(dst)?.0 {
                    IrReg::Hreg(Register::Vf(_)) => self.generic_asm(Opcode::Qmtc2ni, &[src, dst], form)?,
                    IrReg::Hreg(Register::Vi(_)) => self.generic_asm(Opcode::Ctc2ni, &[src, dst], form)?,
                    _ => {
                        let op = match self.asm_dst(src)?.0 {
                            IrReg::Hreg(Register::Vi(_)) => Opcode::Cfc2ni,
                            _ => Opcode::Qmfc2ni,
                        };
                        self.generic_asm(op, &[dst, src], form)?
                    }
                }
            }
            Asm::MoveQuad => {
                let [dst, src] = args.collect_exact(&self.goos.heap)?;
                Ir::Move {
                    dst: self.asm_reg_dst(dst, RegKind::Gpr)?,
                    src: self.asm_gpr_src(src)?,
                    width: MoveWidth::Quad,
                    policy: MovePolicy::Coalesce,
                }
            }
            Asm::Move => {
                let target = args.next_e(&self.goos.heap)?;
                let (dst, result) = self.asm_dst(target)?;
                if let IrReg::Hreg(Register::Vf(reg)) = dst {
                    self.vu_move(reg, args, form)?;
                    return Ok(result);
                }
                let src = args.next_e(&self.goos.heap)?;
                // A lane selector distinguishes VMTIR from a CPU transfer to VI.
                if matches!(dst, IrReg::Hreg(Register::Vi(_))) && !args.ended() {
                    let [lane] = args.collect_exact(&self.goos.heap)?;
                    let ir = self.generic_asm(Opcode::Vmtir, &[target, src, lane], form)?;
                    self.emit(ir, form)?;
                    return Ok(result);
                }
                args.ended_e()?;
                let value = self.compile_form(src, false)?;
                if let ValKind::Global(name) = value.kind
                    && self.current.function.reg_kind(&dst) == Some(RegKind::Gpr)
                {
                    self.emit(Ir::LoadGlobal(dst, name), form)?;
                    return Ok(result);
                }
                let policy = if matches!(dst, IrReg::Hreg(_)) {
                    MovePolicy::Coalesce
                } else {
                    MovePolicy::Keep
                };
                self.move_to(dst, &value, policy, form)?;
                return Ok(result);
            }
            Asm::BranchCop1(truth) => {
                let [name] = args.collect_exact(&self.goos.heap)?;
                let target = self.label_reference(name, form.span_e()?)?;
                Ir::branch(BranchCondition::Cop1(truth), target, false)
            }
            Asm::BranchAndLink => {
                let [name] = args.collect_exact(&self.goos.heap)?;
                let target = self.label_reference(name, form.span_e()?)?;
                Ir::Branch { condition: BranchCondition::Always, target, likely: false, link: true }
            }
            Asm::Branch { likely } => {
                let first = args.next_e(&self.goos.heap)?;
                let (condition, name) = if !likely && args.ended() {
                    (BranchCondition::Always, first)
                } else {
                    let [name] = args.collect_exact(&self.goos.heap)?;
                    (self.compile_branch_condition(first, false)?, name)
                };
                let target = self.label_reference(name, form.span_e()?)?;
                Ir::branch(condition, target, likely)
            }
            Asm::BranchZero(condition) => {
                let [src, name] = args.collect_exact(&self.goos.heap)?;
                let reg = self.asm_gpr_src(src)?;
                let target = self.label_reference(name, form.span_e()?)?;
                Ir::branch(condition(reg), target, false)
            }
            Asm::BranchSign { condition, likely, link } => {
                let [src, rhs, name] = args.collect_exact(&self.goos.heap)?;
                let reg = self.asm_gpr_src(src)?;
                if self.constant_i64(rhs)? != 0 {
                    return Err(rhs.err("only comparisons with zero are implemented"));
                }
                let target = self.label_reference(name, form.span_e()?)?;
                Ir::Branch { condition: condition(reg), target, likely, link }
            }
        };
        self.emit(ir, form)?;
        Ok(self.none())
    }
}
