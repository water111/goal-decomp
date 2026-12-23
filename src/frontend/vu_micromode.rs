//! VU microprograms are written in issue order, lower word first.
//! Nothing is scheduled or allocated here. One pair occupies one micro PC.

use super::asm::{Asm, AsmMath, vu};
use super::*;
use crate::definition::{VuLabels, VuUnit};
use crate::ee::{FixedKind, Operand::Immediate as Imm, ViReg};

impl VuUnit {
    fn capacity(self) -> u32 {
        match self {
            Self::Vu0 => 512,
            Self::Vu1 => 2048,
        }
    }
}

enum LabelRef {
    Branch,
    Address,
}

struct Program {
    origin: u32,
    unit: VuUnit,
    words: Vec<u32>,
    registers: BTreeMap<Symbol, Register>,
    labels: BTreeMap<Symbol, u32>,
    fixups: Vec<(usize, Object, LabelRef)>,
    immediate: bool,
}

impl FileCompiler<'_> {
    pub(super) fn defvu(
        &mut self,
        mut args: ListIterator,
        form: Object,
        statement: bool,
    ) -> Result<Val, Error> {
        let name = args.next_e(&self.goos.heap)?;
        let id = name.symi_e()?;
        let unit = args.next_e(&self.goos.heap)?;
        let unit = match unit.symi_e()? {
            sym!(":vu0") => VuUnit::Vu0,
            sym!(":vu1") => VuUnit::Vu1,
            _ => return Err(unit.err("expected :vu0 or :vu1")),
        };
        let mut origin = 0;
        if let Value::Pair(p) = args.p.value
            && self.goos.heap.pairs.get(p).car.symi_e().ok() == Some(sym!(":origin"))
        {
            args.next_e(&self.goos.heap)?;
            let value = args.next_e(&self.goos.heap)?;
            origin = self.constant_u32(value)?;
            if origin >= unit.capacity() {
                return Err(value.err("origin outside VU instruction memory"));
            }
        }
        let mut program = Program {
            origin,
            unit,
            words: Vec::new(),
            registers: BTreeMap::new(),
            labels: BTreeMap::new(),
            fixups: Vec::new(),
            immediate: false,
        };
        program.body(self, args)?;
        let bytes = program.finish(form)?;
        let addresses = program
            .labels
            .into_iter()
            .filter_map(|(name, pc)| match name {
                Symbol::Interned(id) => Some((id, pc)),
                Symbol::Gensym(_) => None,
            })
            .collect();
        let at = name.span.unwrap_or(form.span_e()?);
        self.defs.define_vu_labels(id, VuLabels { unit, addresses }, at)?;
        let ty = self.ty("vu-function");
        self.defs.define_global(id, ty, at)?;
        let value = self.add_static(
            ty,
            StaticData {
                segment: self.default_segment,
                tag: 0,
                bytes,
                links: Vec::new(),
            },
        );
        let result = self.store_global(id, value, form)?;
        Ok(if statement { self.none() } else { result })
    }
}

impl Program {
    fn body(&mut self, c: &mut FileCompiler, mut forms: ListIterator) -> Result<(), Error> {
        while let Some(form) = forms.next(&c.goos.heap) {
            c.with_expanded_form(form?, |c, form| {
                let mut args = it(form);
                let op = args.next_e(&c.goos.heap)?;
                match op.symi_e()? {
                    sym!("begin") => self.body(c, args),
                    sym!("rlet") => self.rlet(c, args),
                    sym!("label") => {
                        let [label] = args.collect_exact(&c.goos.heap)?;
                        if self.words.len() % 2 != 0 {
                            return Err(label.err("VU labels must precede the lower instruction"));
                        }
                        let pc = self.origin + self.words.len() as u32 / 2;
                        if self.labels.insert(label.sym_e()?, pc).is_some() {
                            return Err(label.err("duplicate VU label"));
                        }
                        Ok(())
                    }
                    _ => {
                        let word = if self.words.len() % 2 == 0 {
                            self.lower(c, op, args)?
                        } else {
                            let upper = self.upper(c, op, args)?;
                            // Loading I occupies the lower slot and sets bit 31 of the upper word.
                            upper | (u32::from(std::mem::take(&mut self.immediate)) << 31)
                        };
                        self.words.push(word);
                        Ok(())
                    }
                }
            })?;
        }
        Ok(())
    }

    fn rlet(&mut self, c: &mut FileCompiler, mut args: ListIterator) -> Result<(), Error> {
        let mut bindings = it(args.next_e(&c.goos.heap)?);
        let outer = self.registers.clone();
        while let Some(binding) = bindings.next(&c.goos.heap) {
            let [name, key, reg] = it(binding?).collect_exact(&c.goos.heap)?;
            if key.symi_e()? != sym!(":reg") {
                return Err(key.err("VU rlet requires an explicit :reg"));
            }
            let reg = self.register(c, reg)?;
            self.registers.insert(name.sym_e()?, reg);
        }
        self.body(c, args)?;
        self.registers = outer;
        Ok(())
    }

    fn finish(&mut self, form: Object) -> Result<Vec<u8>, Error> {
        if self.words.len() % 2 != 0 {
            return Err(form.err("missing upper instruction at end of VU program"));
        }
        let length = self.words.len() as u32 / 2;
        let qlength = length.div_ceil(2);
        if length == 0 || self.origin + qlength * 2 > self.unit.capacity() {
            return Err(form.err("invalid VU program size or origin"));
        }
        for (index, target, kind) in &self.fixups {
            let index = *index;
            let pc = self
                .labels
                .get(&target.sym_e()?)
                .ok_or_else(|| target.err("unknown VU label"))?;
            self.words[index] |= match kind {
                LabelRef::Address => *pc,
                LabelRef::Branch => {
                    // Branch offsets are relative to the next pair. The micro PC wraps.
                    let next = self.origin + index as u32 / 2 + 1;
                    pc.wrapping_sub(next) & 0x7ff
                }
            };
        }
        // Only the DMA count rounds up. Constants can follow an odd number of pairs.
        let mut bytes = Vec::new();
        for word in [length, self.origin, qlength, 0].iter().chain(&self.words) {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        Ok(bytes)
    }

    fn register(&self, c: &mut FileCompiler, arg: Object) -> Result<Register, Error> {
        if let Some(reg) = self.registers.get(&arg.sym_e()?) {
            return Ok(reg.clone());
        }
        c.with_expanded_form(arg, |c, reg| {
            asm::vu_register(c.goos.st.lookup(reg.symi_e()?))
                .ok_or_else(|| arg.err("expected a VU register"))
        })
    }

    fn vi(&self, c: &mut FileCompiler, arg: Object) -> Result<u32, Error> {
        match self.register(c, arg)? {
            Register::Vi(r) if r.index() < 16 => Ok(u32::from(r.index())),
            _ => Err(arg.err("expected vi0 through vi15")),
        }
    }

    fn vf(&self, c: &mut FileCompiler, arg: Object) -> Result<u32, Error> {
        match self.register(c, arg)? {
            Register::Vf(r) => Ok(u32::from(r.index())),
            _ => Err(arg.err("expected vf0 through vf31")),
        }
    }

    fn branch(&mut self, target: Object, bits: u32) -> Result<u32, Error> {
        target.sym_e()?;
        self.fixups
            .push((self.words.len(), target, LabelRef::Branch));
        Ok(bits)
    }

    fn lower(
        &mut self,
        c: &mut FileCompiler,
        op: Object,
        mut args: ListIterator,
    ) -> Result<u32, Error> {
        let name = op.symi_e()?;
        match name {
            sym!("nop") | sym!("wait.q") => {
                args.ended_e()?;
                Ok(if name == sym!("nop") {
                    0x80000030
                } else {
                    0x800003bf
                })
            }
            sym!("xtop") | sym!("xgkick") => {
                let [reg] = args.collect_exact(&c.goos.heap)?;
                if self.unit == VuUnit::Vu0 {
                    return Err(op.err("instruction requires VU1"));
                }
                Ok(if name == sym!("xtop") {
                    0x800006bc | self.vi(c, reg)? << 16
                } else {
                    0x800006fc | self.vi(c, reg)? << 11
                })
            }
            sym!("iaddi") | sym!("iaddiu") | sym!("isubiu") => {
                let [dst, src, value] = args.collect_exact(&c.goos.heap)?;
                let regs = self.vi(c, dst)? << 16 | self.vi(c, src)? << 11;
                if name == sym!("iaddi") {
                    Ok(0x80000032 | regs | signed(c, value, 5)? << 6)
                } else {
                    let code = if name == sym!("isubiu") { 0x12000000 } else { 0x10000000 };
                    if let Value::Pair(p) = value.value
                        && c.goos.heap.pairs.get(p).car.symi_e().ok() == Some(sym!("label&"))
                    {
                        let [_, target] = it(value).collect_exact(&c.goos.heap)?;
                        self.fixups
                            .push((self.words.len(), target, LabelRef::Address));
                        return Ok(code | regs);
                    }
                    let n = unsigned(c, value, 15)?;
                    Ok(code | regs | (n & 0x7800) << 10 | (n & 0x7ff))
                }
            }
            sym!("or.l") | sym!("sub") | sym!("add") | sym!("and.l") => {
                let [dst, a, b] = args.collect_exact(&c.goos.heap)?;
                let code = match name {
                    sym!("add") => 0x30,
                    sym!("sub") => 0x31,
                    sym!("and.l") => 0x34,
                    _ => 0x35,
                };
                Ok(0x80000000 | code | self.vi(c, dst)? << 6 | self.vi(c, a)? << 11 | self.vi(c, b)? << 16)
            }
            sym!("b") => {
                let first = args.next_e(&c.goos.heap)?;
                if args.ended() {
                    return self.branch(first, 0x40000000);
                }
                let [target] = args.collect_exact(&c.goos.heap)?;
                let [test, a, b] = it(first).collect_exact(&c.goos.heap)?;
                let code = match test.symi_e()? {
                    sym!("=") => 0x50000000,
                    sym!("!=") => 0x52000000,
                    sym!("<") => 0x58000000,
                    sym!(">") => 0x5a000000,
                    sym!("<=") => 0x5c000000,
                    sym!(">=") => 0x5e000000,
                    _ => return Err(test.err("invalid VU branch condition")),
                };
                if matches!(test.symi_e()?, sym!("=") | sym!("!=")) {
                    return self.branch(target, code | self.vi(c, a)? << 16 | self.vi(c, b)? << 11);
                }
                let src = self.vi(c, a)?;
                if c.constant_i64(b)? != 0 {
                    return Err(b.err("VU ordered branches compare against zero"));
                }
                self.branch(target, code | src << 11)
            }
            sym!("bal") => {
                let [link, target] = args.collect_exact(&c.goos.heap)?;
                self.branch(target, 0x42000000 | self.vi(c, link)? << 16)
            }
            sym!("j") => {
                let [reg] = args.collect_exact(&c.goos.heap)?;
                Ok(0x48000000 | self.vi(c, reg)? << 11)
            }
            sym!("jalr") => {
                let [link, target] = args.collect_exact(&c.goos.heap)?;
                Ok(0x4a000000 | self.vi(c, link)? << 16 | self.vi(c, target)? << 11)
            }
            sym!("fcset") => {
                let [flags] = args.collect_exact(&c.goos.heap)?;
                Ok(0x22000000 | unsigned(c, flags, 24)?)
            }
            sym!("fcget") => {
                let [dst] = args.collect_exact(&c.goos.heap)?;
                Ok(0x38000000 | self.vi(c, dst)? << 16)
            }
            sym!("fsand") => {
                let [dst, mask] = args.collect_exact(&c.goos.heap)?;
                let dst = self.vi(c, dst)?;
                let n = unsigned(c, mask, 12)?;
                Ok(0x2c000000 | dst << 16 | (n & 0x800) << 10 | (n & 0x7ff))
            }
            sym!("fcand") | sym!("fcor") => {
                let [dst, mask] = args.collect_exact(&c.goos.heap)?;
                if self.vi(c, dst)? != 1 {
                    return Err(dst.err("clip flag tests write vi1"));
                }
                let code = if name == sym!("fcand") {
                    0x24000000
                } else {
                    0x26000000
                };
                Ok(code | unsigned(c, mask, 24)?)
            }
            sym!("fmand") => {
                let [dst, mask] = args.collect_exact(&c.goos.heap)?;
                Ok(0x34000000 | self.vi(c, dst)? << 16 | self.vi(c, mask)? << 11)
            }
            sym!("erleng") => {
                let [p, src] = args.collect_exact(&c.goos.heap)?;
                if self.unit != VuUnit::Vu1 || p.symi_e()? != sym!("P") {
                    return Err(op.err("erleng requires VU1 and writes P"));
                }
                Ok(0x81c0073f | self.vf(c, src)? << 11)
            }
            sym!("sqrt") | sym!("div") | sym!("rsqrt") => {
                let q = args.next_e(&c.goos.heap)?;
                if self.register(c, q)? != Register::Vi(ViReg::Q) {
                    return Err(q.err("expected Q"));
                }
                let mut word = 0x800003bd;
                if name != sym!("sqrt") {
                    let src = args.next_e(&c.goos.heap)?;
                    let lane = args.next_e(&c.goos.heap)?;
                    let opcode = if name == sym!("div") { 0x800003bc } else { 0x800003be };
                    word = opcode | self.vf(c, src)? << 11 | (vu::component(lane)? as u32) << 21;
                }
                let [src, lane] = args.collect_exact(&c.goos.heap)?;
                Ok(word | self.vf(c, src)? << 16 | (vu::component(lane)? as u32) << 23)
            }
            sym!("l.w") | sym!("l.wr") | sym!("s.wr") | sym!("s.w") => {
                let reg = args.next_e(&c.goos.heap)?;
                let lane = args.next_e(&c.goos.heap)?;
                let base = args.next_e(&c.goos.heap)?;
                let mask = (8 >> vu::component(lane)? as u32) << 21;
                let regs = mask | self.vi(c, reg)? << 16 | self.vi(c, base)? << 11;
                if matches!(name, sym!("l.wr") | sym!("s.wr")) {
                    args.ended_e()?;
                    return Ok(regs
                        | if name == sym!("l.wr") {
                            0x800003fe
                        } else {
                            0x800003ff
                        });
                }
                let [offset] = args.collect_exact(&c.goos.heap)?;
                let code = if name == sym!("l.w") {
                    0x08000000
                } else {
                    0x0a000000
                };
                Ok(code | regs | signed(c, offset, 11)?)
            }
            sym!("m") => self.move_reg(c, args),
            sym!("mr32") => {
                let dst = self.vf(c, args.next_e(&c.goos.heap)?)?;
                let mask = lower_mask(c, &mut args)?;
                let [src] = args.collect_exact(&c.goos.heap)?;
                Ok(0x8000033d | mask | dst << 16 | self.vf(c, src)? << 11)
            }
            sym!("l.q")
            | sym!("s.q")
            | sym!("l.q.post-inc")
            | sym!("s.q.post-inc")
            | sym!("l.q.pre-dec")
            | sym!("s.q.pre-dec") => {
                let reg = self.vf(c, args.next_e(&c.goos.heap)?)?;
                let mask = lower_mask(c, &mut args)?;
                let base = args.next_e(&c.goos.heap)?;
                let base = self.vi(c, base)?;
                let regs =
                    if matches!(name, sym!("l.q") | sym!("l.q.post-inc") | sym!("l.q.pre-dec")) {
                        reg << 16 | base << 11
                    } else {
                        reg << 11 | base << 16
                    };
                let code = match name {
                    sym!("l.q.post-inc") => 0x8000037c,
                    sym!("s.q.post-inc") => 0x8000037d,
                    sym!("l.q.pre-dec") => 0x8000037e,
                    sym!("s.q.pre-dec") => 0x8000037f,
                    _ => {
                        let offset = args.next(&c.goos.heap).transpose()?;
                        let imm = match offset {
                            Some(value) => signed(c, value, 11)?,
                            None => 0,
                        };
                        if name == sym!("l.q") {
                            imm
                        } else {
                            0x02000000 | imm
                        }
                    }
                };
                args.ended_e()?;
                Ok(code | mask | regs)
            }
            _ => Err(op.err("expected a lower VU instruction")),
        }
    }

    fn move_reg(&mut self, c: &mut FileCompiler, mut args: ListIterator) -> Result<u32, Error> {
        let dst = args.next_e(&c.goos.heap)?;
        if dst.symi_e()? == sym!("I") {
            let [arg] = args.collect_exact(&c.goos.heap)?;
            let Some(Constant::Float(n)) = c.fold(arg)?.1.map(|v| v.value) else {
                return Err(arg.err("expected a float constant for I"));
            };
            self.immediate = true;
            return Ok(n.to_bits());
        }

        if let Register::Vi(_) = self.register(c, dst)? {
            let [src, lane] = args.collect_exact(&c.goos.heap)?;
            let field = vu::component(lane)? as u32;
            return Ok(0x800003fc | field << 21 | self.vi(c, dst)? << 16 | self.vf(c, src)? << 11);
        }

        let mask = lower_mask(c, &mut args)?;
        let [src] = args.collect_exact(&c.goos.heap)?;
        let code = if src.symi_e()? == sym!("P") {
            if self.unit != VuUnit::Vu1 {
                return Err(src.err("reading P requires VU1"));
            }
            0x8000067c
        } else {
            match self.register(c, src)? {
                Register::Vi(_) => 0x800003fd | self.vi(c, src)? << 11,
                _ => 0x8000033c | self.vf(c, src)? << 11,
            }
        };
        Ok(code | mask | self.vf(c, dst)? << 16)
    }

    fn upper(
        &self,
        c: &mut FileCompiler,
        op: Object,
        mut args: ListIterator,
    ) -> Result<u32, Error> {
        let name = op.symi_e()?;
        let reg = |c: &mut FileCompiler, arg| self.register(c, arg).map(Operand::Register);
        let ops = c.codegen.ops();
        let acc = Operand::Fixed(FixedKind::Acc);
        let encode = |opcode, operands: &[Operand]| {
            // The low 25 bits of an EE COP2 arithmetic instruction are the upper word.
            ops.encode(opcode, operands)
                .map(|bits| bits & 0x01ff_ffff)
                .map_err(|e| op.err(e))
        };
        let word = match name {
            sym!("nop") => encode(Opcode::Vnop, &[])?,
            sym!("clip.vf") => {
                let a = args.next_e(&c.goos.heap)?;
                let b = args.next_e(&c.goos.heap)?;
                encode(Opcode::Vclip, &[reg(c, a)?, reg(c, b)?])?
            }
            sym!("opmul") | sym!("opmsub") => {
                let dst = if name == sym!("opmsub") {
                    reg(c, args.next_e(&c.goos.heap)?)?
                } else {
                    acc
                };
                expect_acc(args.next_e(&c.goos.heap)?)?;
                let a = args.next_e(&c.goos.heap)?;
                let b = args.next_e(&c.goos.heap)?;
                let code = if name == sym!("opmsub") {
                    Opcode::Vopmsub
                } else {
                    Opcode::Vopmula
                };
                encode(code, &[dst, reg(c, a)?, reg(c, b)?])?
            }
            sym!("cvt.s.w") | sym!("cvt.w.s") => {
                let dst = reg(c, args.next_e(&c.goos.heap)?)?;
                let mask = Imm(c.vu_mask(&mut args)?);
                let src = reg(c, args.next_e(&c.goos.heap)?)?;
                let mut code = if name == sym!("cvt.s.w") {
                    Opcode::Vitof0
                } else {
                    Opcode::Vftoi0
                };
                if let Value::Pair(p) = args.p.value
                    && c.goos.heap.pairs.get(p).car.symi_e().ok() == Some(sym!(":fixed"))
                {
                    args.next_e(&c.goos.heap)?;
                    let bits = args.next_e(&c.goos.heap)?;
                    code = vu::fixed_conversion(code, c.constant_i64(bits)?, bits)?;
                }
                encode(code, &[mask, dst, src])?
            }
            _ => {
                let Some(Asm::Math(math)) = Asm::lookup(name) else {
                    return Err(op.err("expected an upper VU instruction"));
                };
                let d = args.next_e(&c.goos.heap)?;
                let to_acc = d.symi_e().ok() == Some(sym!("acc"));
                let dst = if to_acc { acc } else { reg(c, d)? };
                let (vector, broadcast, scalar, immediate) = math.vu_opcodes(to_acc, op)?;
                let mask = Imm(c.vu_mask(&mut args)?);
                if matches!(math, AsmMath::Madd | AsmMath::Msub) {
                    expect_acc(args.next_e(&c.goos.heap)?)?;
                }
                let lhs = reg(c, args.next_e(&c.goos.heap)?)?;
                let rhs = args.next_e(&c.goos.heap)?;
                if rhs.symi_e()? == sym!("I") {
                    encode(immediate, &[mask, dst, lhs, Operand::Fixed(FixedKind::I)])?
                } else if self.register(c, rhs)? == Register::Vi(ViReg::Q) {
                    let code = scalar.ok_or_else(|| op.err("instruction cannot use Q"))?;
                    encode(code, &[mask, dst, lhs, Operand::Fixed(FixedKind::Q)])?
                } else if let Value::Pair(p) = args.p.value
                    && let Ok(lane) = vu::component(c.goos.heap.pairs.get(p).car)
                {
                    args.next_e(&c.goos.heap)?;
                    encode(broadcast, &[Imm(Immediate::Lane(lane)), mask, dst, lhs, reg(c, rhs)?])?
                } else {
                    encode(vector, &[mask, dst, lhs, reg(c, rhs)?])?
                }
            }
        };
        let mut flags = 0;
        while let Some(flag) = args.next(&c.goos.heap) {
            let flag = flag?;
            let bit = match flag.symi_e()? {
                sym!(":e") => 30,
                sym!(":m") => 29,
                sym!(":d") => 28,
                sym!(":t") => 27,
                _ => return Err(flag.err("expected a VU control flag")),
            };
            if flags & (1 << bit) != 0 {
                return Err(flag.err("duplicate VU control flag"));
            }
            flags |= 1 << bit;
        }
        Ok(word | flags)
    }
}

fn lower_mask(c: &FileCompiler, args: &mut ListIterator) -> Result<u32, Error> {
    let Immediate::LaneMask { x, y, z, w } = c.vu_mask(args)? else {
        unreachable!()
    };
    let mask = u32::from(x) << 3 | u32::from(y) << 2 | u32::from(z) << 1 | u32::from(w);
    Ok(mask << 21)
}

fn expect_acc(arg: Object) -> Result<(), Error> {
    if arg.symi_e()? != sym!("acc") {
        return Err(arg.err("expected acc"));
    }
    Ok(())
}

fn signed(c: &mut FileCompiler, arg: Object, width: u32) -> Result<u32, Error> {
    let n = c.constant_i64(arg)?;
    let limit = 1 << (width - 1);
    if !(-limit..limit).contains(&n) {
        return Err(arg.err(format!("expected a signed {width}-bit immediate")));
    }
    Ok(n as u32 & ((1 << width) - 1))
}

fn unsigned(c: &mut FileCompiler, arg: Object, width: u32) -> Result<u32, Error> {
    let n = c.constant_u32(arg)?;
    if n >= 1 << width {
        return Err(arg.err(format!("expected an unsigned {width}-bit immediate")));
    }
    Ok(n)
}
