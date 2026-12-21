use super::*;
use crate::ee::{FixedKind, Lane, VfReg, ViReg};

pub(crate) fn vu_register(name: &str) -> Option<Register> {
    match name {
        "Clipping" => Some(Register::Vi(ViReg::CLIPPING)),
        "R" => Some(Register::Vi(ViReg::R)),
        "Q" => Some(Register::Vi(ViReg::Q)),
        _ if name.starts_with("vf") => {
            let i = name[2..].parse().ok()?;
            Some(Register::Vf(VfReg::from_index(i).ok()?))
        }
        _ if name.starts_with("vi") => {
            let i = name[2..].parse().ok()?;
            if i >= 16 {
                return None;
            }
            Some(Register::Vi(ViReg::from_index(i).ok()?))
        }
        _ => None,
    }
}

pub(super) fn fixed_conversion(op: Opcode, bits: i64, at: Object) -> Result<Opcode, Error> {
    use Opcode::*;
    Ok(match (op, bits) {
        (Vitof0 | Vftoi0, 0) => op,
        (Vitof0, 4) => Vitof4,
        (Vitof0, 12) => Vitof12,
        (Vitof0, 15) => Vitof15,
        (Vftoi0, 4) => Vftoi4,
        (Vftoi0, 12) => Vftoi12,
        (Vftoi0, 15) => Vftoi15,
        (Vitof0 | Vftoi0, _) => return Err(at.err("expected 0, 4, 12 or 15 fractional bits")),
        _ => return Err(at.err(":fixed requires a conversion")),
    })
}

pub(super) enum Destination {
    Vf(VfReg),
    Acc,
}

fn vf(reg: VfReg) -> AsmOperand {
    Ee(Operand::Register(Register::Vf(reg)))
}

fn fixed(reg: FixedKind) -> AsmOperand {
    Ee(Operand::Fixed(reg))
}

pub(super) fn lane(selector: Object) -> Result<AsmOperand, Error> {
    Ok(imm(Immediate::Lane(match selector.symi_e()? {
        sym!(":x") => Lane::X,
        sym!(":y") => Lane::Y,
        sym!(":z") => Lane::Z,
        sym!(":w") => Lane::W,
        _ => return Err(selector.err("expected a single component (:x, :y, :z or :w)")),
    })))
}

impl FileCompiler<'_> {
    pub(super) fn vu_mask(&self, args: &mut ListIterator) -> Result<Immediate, Error> {
        let mut components = "xyzw";
        if let Value::Pair(id) = args.p.value
            && let arg = self.goos.heap.pairs.get(id).car
            && let Some(mask) = arg.keyword(&self.goos.st)
        {
            args.next_e(&self.goos.heap)?;
            let mut lanes = "xyzw".chars();
            if mask.is_empty() || !mask.chars().all(|c| lanes.any(|lane| lane == c)) {
                return Err(arg.err("expected components in xyzw order without repeats"));
            }
            components = mask;
        }
        Ok(Immediate::LaneMask {
            x: components.contains('x'),
            y: components.contains('y'),
            z: components.contains('z'),
            w: components.contains('w'),
        })
    }

    pub(super) fn vu_src(&mut self, arg: Object) -> Result<AsmOperand, Error> {
        match self.compile_form(arg, false)?.kind {
            ValKind::Hreg(Register::Vf(reg)) => Ok(vf(reg)),
            _ => Err(arg.err("expected a vector register")),
        }
    }

    pub(super) fn vu_move(
        &mut self,
        dst: VfReg,
        mut args: ListIterator,
        form: Object,
    ) -> Result<(), Error> {
        let mask = self.vu_mask(&mut args)?;
        let [src] = args.collect_exact(&self.goos.heap)?;
        let value = self.compile_form(src, false)?;
        match value.kind {
            ValKind::Hreg(Register::Vi(ViReg::R)) => {
                self.asm(Opcode::Vrget, [imm(mask), vf(dst), fixed(FixedKind::R)], form)
            }
            ValKind::Hreg(Register::Vi(ViReg::Q)) => {
                // VF0 is (0, 0, 0, 1), so adding Q only copies it to X, Y and Z.
                if matches!(mask, Immediate::LaneMask { w: true, .. }) {
                    return Err(src.err("cannot copy Q to the w component"));
                }
                self.asm(
                    Opcode::Vaddq,
                    [imm(mask), vf(dst), vf(VfReg::ZERO), fixed(FixedKind::Q)],
                    form,
                )
            }
            ValKind::Hreg(Register::Vf(reg)) => {
                self.asm(Opcode::Vmove, [imm(mask), vf(dst), vf(reg)], form)
            }
            _ => {
                if !matches!(
                    mask,
                    Immediate::LaneMask {
                        x: true,
                        y: true,
                        z: true,
                        w: true
                    }
                ) {
                    return Err(src.err("a CPU to VU move writes all four components"));
                }
                let src = self.to_gpr(&value, src)?;
                self.emit(Ir::copy(IrReg::Hreg(Register::Vf(dst)), src), form)
            }
        }
    }

    pub(super) fn is_vu_acc(&mut self, arg: Object) -> bool {
        let acc = Symbol::Interned(sym!("acc"));
        matches!(arg.value, Value::Symbol(name) if name == acc) && self.lookup_local(acc).is_none()
    }

    pub(super) fn vu_math(
        &mut self,
        op: AsmMath,
        dst: Destination,
        mut args: ListIterator,
        form: Object,
    ) -> Result<Val, Error> {
        use AsmMath::*;
        use Destination::*;

        let (vector, broadcast, scalar_q) = match (op, &dst) {
            (Add, Vf(_)) => (Opcode::Vadd, Opcode::Vaddbc, Some(Opcode::Vaddq)),
            (Sub, Vf(_)) => (Opcode::Vsub, Opcode::Vsubbc, Some(Opcode::Vsubq)),
            (Mul, Vf(_)) => (Opcode::Vmul, Opcode::Vmulbc, Some(Opcode::Vmulq)),
            (Madd, Vf(_)) => (Opcode::Vmadd, Opcode::Vmaddbc, Some(Opcode::Vmaddq)),
            (Msub, Vf(_)) => (Opcode::Vmsub, Opcode::Vmsubbc, Some(Opcode::Vmsubq)),
            (Min, Vf(_)) => (Opcode::Vmini, Opcode::Vminibc, None),
            (Max, Vf(_)) => (Opcode::Vmax, Opcode::Vmaxbc, None),
            (Add, Acc) => (Opcode::Vadda, Opcode::Vaddabc, Some(Opcode::Vaddaq)),
            (Sub, Acc) => (Opcode::Vsuba, Opcode::Vsubabc, Some(Opcode::Vsubaq)),
            (Mul, Acc) => (Opcode::Vmula, Opcode::Vmulabc, Some(Opcode::Vmulaq)),
            (Madd, Acc) => (Opcode::Vmadda, Opcode::Vmaddabc, Some(Opcode::Vmaddaq)),
            (Msub, Acc) => (Opcode::Vmsuba, Opcode::Vmsubabc, Some(Opcode::Vmsubaq)),
            (Min | Max, Acc) => return Err(form.err("min.vf and max.vf cannot write acc")),
        };
        let dst = match dst {
            Vf(reg) => vf(reg),
            Acc => fixed(FixedKind::Acc),
        };
        let mask = imm(self.vu_mask(&mut args)?);
        if matches!(op, Madd | Msub) {
            let addend = args.next_e(&self.goos.heap)?;
            if !self.is_vu_acc(addend) {
                return Err(addend.err("expected acc as the first source"));
            }
        }
        let a = args.next_e(&self.goos.heap)?;
        let b = args.next_e(&self.goos.heap)?;
        let lhs = self.vu_src(a)?;
        let rhs = self.compile_form(b, false)?;
        if let ValKind::Hreg(Register::Vi(ViReg::Q)) = rhs.kind {
            let scalar_q = scalar_q.ok_or_else(|| b.err("expected a vector register"))?;
            args.ended_e()?;
            self.asm(scalar_q, [mask, dst, lhs, fixed(FixedKind::Q)], form)?;
            return Ok(self.none());
        }
        let ValKind::Hreg(Register::Vf(reg)) = rhs.kind else {
            return Err(b.err("invalid VU arithmetic operand"));
        };
        let rhs = vf(reg);
        if args.ended() {
            self.asm(vector, [mask, dst, lhs, rhs], form)?;
        } else {
            let [selector] = args.collect_exact(&self.goos.heap)?;
            self.asm(broadcast, [lane(selector)?, mask, dst, lhs, rhs], form)?;
        }
        Ok(self.none())
    }

    pub(super) fn vu_rnext(&mut self, mut args: ListIterator, form: Object) -> Result<Val, Error> {
        let state = args.next_e(&self.goos.heap)?;
        if !matches!(self.asm_dst(state)?.0, IrReg::Hreg(Register::Vi(ViReg::R))) {
            return Err(state.err("rnext requires R as the first operand"));
        }
        let dst = args.next_e(&self.goos.heap)?;
        let (IrReg::Hreg(Register::Vf(reg)), _) = self.asm_dst(dst)? else {
            return Err(dst.err("expected a vector register"));
        };
        let mask = imm(self.vu_mask(&mut args)?);
        args.ended_e()?;
        self.asm(Opcode::Vrnext, [mask, vf(reg), fixed(FixedKind::R)], form)?;
        Ok(self.none())
    }
}
