//! VU microprograms are written in issue order, lower word first.
//! Nothing is scheduled or allocated here. One pair occupies one micro PC.

use super::asm::{Asm, AsmMath, vu};
use super::*;
use crate::ee::{FixedKind, Operand::Immediate as Imm, ViReg};

#[derive(Clone, Copy, PartialEq)]
enum Unit {
    Vu0,
    Vu1,
}

impl Unit {
    fn capacity(self) -> u32 {
        match self {
            Self::Vu0 => 512,
            Self::Vu1 => 2048,
        }
    }
}

struct Program {
    origin: u32,
    unit: Unit,
    words: Vec<u32>,
    registers: BTreeMap<Symbol, Register>,
    labels: BTreeMap<Symbol, u32>,
    branches: Vec<(usize, Object)>,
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
            sym!(":vu0") => Unit::Vu0,
            sym!(":vu1") => Unit::Vu1,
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
            branches: Vec::new(),
        };
        program.body(self, args)?;
        let bytes = program.finish(form)?;
        let labels = program
            .labels
            .into_iter()
            .filter_map(|(name, pc)| match name {
                Symbol::Interned(id) => Some((id, pc)),
                Symbol::Gensym(_) => None,
            })
            .collect();
        let at = name.span.unwrap_or(form.span_e()?);
        self.defs.define_vu_labels(id, labels, at)?;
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
                            self.upper(c, op, args)?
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
        for &(index, target) in &self.branches {
            let pc = self
                .labels
                .get(&target.sym_e()?)
                .ok_or_else(|| target.err("unknown VU label"))?;
            let next = self.origin + index as u32 / 2 + 1;
            // Branch offsets are relative to the next pair. The micro PC wraps.
            self.words[index] |= pc.wrapping_sub(next) & 0x7ff;
        }
        // Only the DMA count rounds up. Constants can follow an odd number of pairs.
        let mut bytes = Vec::new();
        for word in [length, self.origin, qlength, 0].iter().chain(&self.words) {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        Ok(bytes)
    }

    fn register(&self, c: &FileCompiler, arg: Object) -> Result<Register, Error> {
        if let Some(reg) = self.registers.get(&arg.sym_e()?) {
            return Ok(reg.clone());
        }
        asm::vu_register(c.goos.st.lookup(arg.symi_e()?))
            .ok_or_else(|| arg.err("expected a VU register"))
    }

    fn vi(&self, c: &FileCompiler, arg: Object) -> Result<u32, Error> {
        match self.register(c, arg)? {
            Register::Vi(r) if r.index() < 16 => Ok(u32::from(r.index())),
            _ => Err(arg.err("expected vi0 through vi15")),
        }
    }

    fn vf(&self, c: &FileCompiler, arg: Object) -> Result<u32, Error> {
        match self.register(c, arg)? {
            Register::Vf(r) => Ok(u32::from(r.index())),
            _ => Err(arg.err("expected vf0 through vf31")),
        }
    }

    fn branch(&mut self, target: Object, bits: u32) -> Result<u32, Error> {
        target.sym_e()?;
        self.branches.push((self.words.len(), target));
        Ok(bits)
    }

    fn lower(
        &mut self,
        c: &mut FileCompiler,
        op: Object,
        mut args: ListIterator,
    ) -> Result<u32, Error> {
        let name = op.symi_e()?;
        let vi = |arg| self.vi(c, arg);
        let vf = |arg| self.vf(c, arg);
        let heap = &c.goos.heap;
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
                let [reg] = args.collect_exact(heap)?;
                if self.unit == Unit::Vu0 {
                    return Err(op.err("instruction requires VU1"));
                }
                Ok(if name == sym!("xtop") {
                    0x800006bc | vi(reg)? << 16
                } else {
                    0x800006fc | vi(reg)? << 11
                })
            }
            sym!("iaddi") | sym!("iaddiu") => {
                let [dst, src, value] = args.collect_exact(heap)?;
                let regs = vi(dst)? << 16 | vi(src)? << 11;
                if name == sym!("iaddi") {
                    Ok(0x80000032 | regs | signed(c, value, 5)? << 6)
                } else {
                    let n = unsigned(c, value, 15)?;
                    Ok(0x10000000 | regs | (n & 0x7800) << 10 | (n & 0x7ff))
                }
            }
            sym!("or.l") | sym!("sub") | sym!("add") | sym!("and.l") => {
                let [dst, a, b] = args.collect_exact(heap)?;
                let code = match name {
                    sym!("add") => 0x30,
                    sym!("sub") => 0x31,
                    sym!("and.l") => 0x34,
                    _ => 0x35,
                };
                Ok(0x80000000 | code | vi(dst)? << 6 | vi(a)? << 11 | vi(b)? << 16)
            }
            sym!("b") => {
                let first = args.next_e(heap)?;
                if args.ended() {
                    return self.branch(first, 0x40000000);
                }
                let [target] = args.collect_exact(heap)?;
                let [test, a, b] = it(first).collect_exact(heap)?;
                let code = match test.symi_e()? {
                    sym!("=") => 0x50000000,
                    sym!("!=") => 0x52000000,
                    _ => return Err(test.err("expected = or != in VU branch")),
                };
                self.branch(target, code | vi(a)? << 16 | vi(b)? << 11)
            }
            sym!("bal") => {
                let [link, target] = args.collect_exact(heap)?;
                self.branch(target, 0x42000000 | vi(link)? << 16)
            }
            sym!("j") => {
                let [reg] = args.collect_exact(heap)?;
                Ok(0x48000000 | vi(reg)? << 11)
            }
            sym!("fcand") | sym!("fcor") => {
                let [dst, mask] = args.collect_exact(heap)?;
                if vi(dst)? != 1 {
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
                let [dst, mask] = args.collect_exact(heap)?;
                Ok(0x34000000 | vi(dst)? << 16 | vi(mask)? << 11)
            }
            sym!("sqrt") | sym!("div") => {
                let q = args.next_e(heap)?;
                if self.register(c, q)? != Register::Vi(ViReg::Q) {
                    return Err(q.err("expected Q"));
                }
                let mut word = 0x800003bd;
                if name == sym!("div") {
                    let src = args.next_e(heap)?;
                    let lane = args.next_e(heap)?;
                    word = 0x800003bc | vf(src)? << 11 | (vu::component(lane)? as u32) << 21;
                }
                let [src, lane] = args.collect_exact(heap)?;
                Ok(word | vf(src)? << 16 | (vu::component(lane)? as u32) << 23)
            }
            sym!("l.w") | sym!("l.wr") | sym!("s.wr") | sym!("s.w") => {
                let reg = args.next_e(heap)?;
                let lane = args.next_e(heap)?;
                let base = args.next_e(heap)?;
                let mask = (8 >> vu::component(lane)? as u32) << 21;
                let regs = mask | vi(reg)? << 16 | vi(base)? << 11;
                if matches!(name, sym!("l.wr") | sym!("s.wr")) {
                    args.ended_e()?;
                    return Ok(regs
                        | if name == sym!("l.wr") {
                            0x800003fe
                        } else {
                            0x800003ff
                        });
                }
                let [offset] = args.collect_exact(heap)?;
                let code = if name == sym!("l.w") {
                    0x08000000
                } else {
                    0x0a000000
                };
                Ok(code | regs | signed(c, offset, 11)?)
            }
            sym!("l.q")
            | sym!("s.q")
            | sym!("l.q.post-inc")
            | sym!("s.q.post-inc")
            | sym!("l.q.pre-dec")
            | sym!("s.q.pre-dec")
            | sym!("m") => {
                let reg = vf(args.next_e(heap)?)?;
                let Immediate::LaneMask { x, y, z, w } = c.vu_mask(&mut args)? else {
                    unreachable!()
                };
                let mask =
                    (u32::from(x) << 3 | u32::from(y) << 2 | u32::from(z) << 1 | u32::from(w))
                        << 21;
                let base = args.next_e(heap)?;
                if name == sym!("m") {
                    args.ended_e()?;
                    return Ok(0x8000033c | mask | reg << 16 | vf(base)? << 11);
                }
                let base = vi(base)?;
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
                        let offset = args.next(heap).transpose()?;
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

    fn upper(
        &self,
        c: &mut FileCompiler,
        op: Object,
        mut args: ListIterator,
    ) -> Result<u32, Error> {
        let name = op.symi_e()?;
        let reg = |arg| self.register(c, arg).map(Operand::Register);
        let acc = Operand::Fixed(FixedKind::Acc);
        let encode = |opcode, operands: &[Operand]| {
            // The low 25 bits of an EE COP2 arithmetic instruction are the upper word.
            c.codegen
                .ops()
                .encode(opcode, operands)
                .map(|bits| bits & 0x01ff_ffff)
                .map_err(|e| op.err(e))
        };
        let heap = &c.goos.heap;
        let word = match name {
            sym!("nop") => encode(Opcode::Vnop, &[])?,
            sym!("clip.vf") => {
                let a = args.next_e(heap)?;
                let b = args.next_e(heap)?;
                encode(Opcode::Vclip, &[reg(a)?, reg(b)?])?
            }
            sym!("opmul") | sym!("opmsub") => {
                let dst = if name == sym!("opmsub") {
                    reg(args.next_e(heap)?)?
                } else {
                    acc
                };
                expect_acc(args.next_e(heap)?)?;
                let a = args.next_e(heap)?;
                let b = args.next_e(heap)?;
                let code = if name == sym!("opmsub") {
                    Opcode::Vopmsub
                } else {
                    Opcode::Vopmula
                };
                encode(code, &[dst, reg(a)?, reg(b)?])?
            }
            sym!("cvt.s.w") | sym!("cvt.w.s") => {
                let dst = reg(args.next_e(heap)?)?;
                let mask = Imm(c.vu_mask(&mut args)?);
                let src = reg(args.next_e(heap)?)?;
                let mut code = if name == sym!("cvt.s.w") {
                    Opcode::Vitof0
                } else {
                    Opcode::Vftoi0
                };
                if let Value::Pair(p) = args.p.value
                    && heap.pairs.get(p).car.symi_e().ok() == Some(sym!(":fixed"))
                {
                    args.next_e(heap)?;
                    let bits = args.next_e(heap)?;
                    code = vu::fixed_conversion(code, c.constant_i64(bits)?, bits)?;
                }
                encode(code, &[mask, dst, src])?
            }
            _ => {
                let Some(Asm::Math(math)) = Asm::lookup(name) else {
                    return Err(op.err("expected an upper VU instruction"));
                };
                let d = args.next_e(heap)?;
                let to_acc = d.symi_e().ok() == Some(sym!("acc"));
                let dst = if to_acc { acc } else { reg(d)? };
                let (vector, broadcast, scalar) = math.vu_opcodes(to_acc, op)?;
                let mask = Imm(c.vu_mask(&mut args)?);
                if matches!(math, AsmMath::Madd | AsmMath::Msub) {
                    expect_acc(args.next_e(heap)?)?;
                }
                let lhs = reg(args.next_e(heap)?)?;
                let rhs = reg(args.next_e(heap)?)?;
                if matches!(rhs, Operand::Register(Register::Vi(ViReg::Q))) {
                    let code = scalar.ok_or_else(|| op.err("instruction cannot use Q"))?;
                    encode(code, &[mask, dst, lhs, Operand::Fixed(FixedKind::Q)])?
                } else if let Value::Pair(p) = args.p.value
                    && let Ok(lane) = vu::component(heap.pairs.get(p).car)
                {
                    args.next_e(heap)?;
                    encode(broadcast, &[Imm(Immediate::Lane(lane)), mask, dst, lhs, rhs])?
                } else {
                    encode(vector, &[mask, dst, lhs, rhs])?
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
