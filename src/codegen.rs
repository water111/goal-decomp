//! Register allocation and EE code generation.
use crate::allegro_hash_table::{AllegroHash, AllegroHashTable};
use crate::containers::ArrayVec;
use crate::ee::{
    Gpr, Immediate, Opcode, OpcodeInfo, OpcodeTable, Operand, OperandKind, RegAccess, Register,
    fprr, gprr,
};
use crate::intern::{SymId, SymbolTable};
use crate::ir::{
    Address, AsmOperand, BranchCondition, Constant, DataLink, Function, Ir, IrReg, MemoryLayout,
    MovePolicy, MoveWidth, RegKind, STACK_ALIGNMENT, STACK_HEADER_SIZE, StaticData, VRegDef,
};
use crate::objectfile::*;
use crate::regalloc::*;
use crate::type_system::{BASIC_ALIGNMENT, BASIC_TAG_OFFSET, OBJECT_METHOD_COUNT, PAIR_TAG_OFFSET};
use std::collections::BTreeMap;

impl Ir {
    fn reg_info(&self, ops: &OpcodeTable, in_delay_slot: bool) -> Result<RaInstruction, String> {
        use IrReg::VReg;
        let mut src = ArrayVec::new();
        let mut kind = RaInstructionKind::Normal;
        let dst = match self {
            Ir::Align(_) => None,
            Ir::Move {
                dst,
                src: from,
                policy,
                ..
            } => {
                // A delay slot must stay filled even for a move to the same register.
                kind = RaInstructionKind::Move(if in_delay_slot {
                    MovePolicy::Keep
                } else {
                    *policy
                });
                src.push(from.clone());
                Some(dst.clone())
            }
            Ir::Asm(op, args) => {
                if self.is_call() {
                    // Inline calls have explicit register operands and no GOAL argument list.
                    kind = RaInstructionKind::Call { args: 0 };
                }
                let info = ops.info(*op);
                if args.len() != info.operands.len() {
                    return Err(format!("wrong operand count for {}", info.mips_name));
                }
                let mut dst = None;
                for (arg, spec) in args.iter().zip(&info.operands) {
                    let (reg, access) = match (arg, &spec.kind) {
                        (AsmOperand::VReg(id), OperandKind::Register { access, .. }) => {
                            (VReg(*id), access)
                        }
                        (
                            AsmOperand::Ee(Operand::Register(r)),
                            OperandKind::Register { access, .. },
                        ) => (IrReg::Hreg(r.clone()), access),
                        (AsmOperand::StackOffset(_), OperandKind::Immediate(_))
                        | (AsmOperand::Ee(Operand::Immediate(_)), OperandKind::Immediate(_))
                        | (AsmOperand::Ee(Operand::Fixed(_)), OperandKind::Fixed(_)) => continue,
                        _ => return Err(format!("invalid operand for {}", info.mips_name)),
                    };
                    match access {
                        // A conditional move updates its first source in place.
                        RegAccess::Read | RegAccess::ReadWrite if src.iter().len() < 3 => {
                            src.push(reg)
                        }
                        RegAccess::Write if dst.is_none() => dst = Some(reg),
                        _ => {
                            return Err(format!(
                                "unsupported register access for {}",
                                info.mips_name
                            ));
                        }
                    }
                }
                dst
            }
            Ir::Call(args) => {
                kind = RaInstructionKind::Call { args: *args };
                src.push(IrReg::Hreg(gprr(Gpr::T9)));
                Some(IrReg::Hreg(gprr(Gpr::RA)))
            }
            Ir::LoadGlobal(dst, _) => {
                src.push(IrReg::Hreg(gprr(Gpr::S7)));
                Some(dst.clone())
            }
            Ir::MoveFloat(..) => unreachable!("unlowered float move"),
            Ir::LoadConstant(dst, _) => {
                src.push(IrReg::Hreg(gprr(Gpr::FP)));
                Some(dst.clone())
            }
            Ir::Static(dst, _) => {
                src.push(IrReg::Hreg(gprr(Gpr::FP)));
                Some(VReg(*dst))
            }
            Ir::Symbol(dst, _) => {
                src.push(IrReg::Hreg(gprr(Gpr::S7)));
                Some(VReg(*dst))
            }
            Ir::LabelOffset(dst, ..) | Ir::AddressHi(dst, _) => Some(VReg(*dst)),
            Ir::Branch { condition, link, .. } => {
                match condition {
                    BranchCondition::Always | BranchCondition::Cop1(_) => (),
                    BranchCondition::Truthy(reg) | BranchCondition::Falsy(reg) => {
                        src.push(IrReg::Hreg(gprr(Gpr::S7)));
                        src.push(reg.clone());
                    }
                    BranchCondition::Zero(reg) | BranchCondition::Nonzero(reg) => {
                        src.push(reg.clone());
                        src.push(IrReg::Hreg(gprr(Gpr::R0)));
                    }
                    BranchCondition::Eq(a, b) | BranchCondition::Ne(a, b) => {
                        src.push(a.clone());
                        src.push(b.clone());
                    }
                    BranchCondition::GtZero(test)
                    | BranchCondition::LeZero(test)
                    | BranchCondition::GeZero(test)
                    | BranchCondition::LtZero(test) => {
                        src.push(test.clone());
                    }
                }
                link.then(|| IrReg::Hreg(gprr(Gpr::RA)))
            }
            Ir::StoreGlobal(_, value) => {
                src.push(value.clone());
                src.push(IrReg::Hreg(gprr(Gpr::S7)));
                None
            }
            Ir::AddressLo(dst, hi) => {
                src.push(VReg(*hi));
                Some(VReg(*dst))
            }
        };
        Ok(RaInstruction { src, dst, kind })
    }
}

fn find_basic_blocks(function: &Function) -> Vec<BasicBlock> {
    let code = &function.code;
    let mut starts = vec![0];
    for (i, ir) in code.iter().enumerate() {
        if let Ir::Branch { target, likely, .. } = ir {
            starts.push(function.label_pos(*target));
            starts.push(i + 2);
            if *likely {
                starts.push(i + 1);
            }
        } else if matches!(ir, Ir::Asm(Opcode::J, _)) {
            // Only direct jumps end a block. GOAL appears to allocate through
            // an inline JR and its delay slot as straight-line code.
            starts.push(i + 2);
        }
    }
    starts.sort_unstable();
    starts.dedup();

    let mut blocks = Vec::with_capacity(starts.len());
    for (i, &start) in starts.iter().enumerate() {
        let end = starts.get(i + 1).copied().unwrap_or(code.len());
        let mut successors = ArrayVec::new();
        match &code[..end] {
            // Only the taken path executes the slot of a likely branch.
            [.., Ir::Branch { likely: true, .. }] => {
                successors.push(i + 1);
                successors.push(i + 2);
            }
            [
                ..,
                Ir::Branch { target, likely, condition, link },
                _,
            ] if start < end => {
                let target = starts.binary_search(&function.label_pos(*target)).unwrap();
                successors.push(target);
                // A linked branch can return to the instruction after the delay slot.
                let falls_through = !likely && !matches!(condition, BranchCondition::Always);
                if (*link || falls_through) && target != i + 1 {
                    successors.push(i + 1);
                }
            }
            [.., Ir::Asm(Opcode::J, _), _] => (),
            _ if i + 1 < starts.len() => successors.push(i + 1),
            _ => (),
        }
        blocks.push(BasicBlock {
            instructions: start..end,
            successors,
        });
    }
    blocks
}

impl RaInstructionOut {
    fn asm_operands(
        &self,
        function: &Function,
        info: &OpcodeInfo,
        args: &[AsmOperand],
        out: &mut Vec<Operand>,
    ) {
        out.clear();
        let mut src = 0;
        for (arg, spec) in args.iter().zip(&info.operands) {
            // reg_info validated the operands and collected reads in this same order.
            let operand = match &spec.kind {
                OperandKind::Register { access, .. } => match access {
                    RegAccess::Read | RegAccess::ReadWrite => {
                        let reg = self.src(src);
                        src += 1;
                        reg
                    }
                    RegAccess::Write => self.dst(),
                },
                _ => match arg {
                    AsmOperand::Ee(value) => value.clone(),
                    AsmOperand::StackOffset(slot) => {
                        Operand::Immediate(Immediate::AddrOffsetI16(function.stack_offset(*slot)))
                    }
                    AsmOperand::VReg(_) => unreachable!(),
                },
            };
            out.push(operand);
        }
    }

    fn src(&self, i: usize) -> Operand {
        Operand::Register(self.src[i].clone().expect("missing source register"))
    }

    fn dst(&self) -> Operand {
        Operand::Register(self.dst.clone().expect("missing destination register"))
    }
}

fn reg(r: Gpr) -> Operand {
    Operand::Register(gprr(r))
}

struct ConstantLoad {
    instruction: u32,
    function: u32,
}

impl ConstantLoad {
    fn record<T: AllegroHash + PartialEq + Clone>(
        self,
        pool: &mut AllegroHashTable<T, Vec<Self>>,
        value: &T,
    ) {
        if let Some(loads) = pool.lookup(value) {
            loads.push(self);
        } else {
            pool.insert(value, vec![self]);
        }
    }

    fn write(data: &mut Vec<u8>, loads: &[Self], bytes: &[u8]) -> Result<(), String> {
        data.resize(data.len().next_multiple_of(bytes.len()), 0);
        let target = data.len() as u32;
        for load in loads {
            load.patch(data, target)?;
        }
        data.extend_from_slice(bytes);
        Ok(())
    }

    fn patch(&self, data: &mut [u8], target: u32) -> Result<(), String> {
        let offset = i16::try_from(i64::from(target) - i64::from(self.function))
            .map_err(|_| "constant out of range of fp-relative load")?;
        let pos = self.instruction as usize;
        data[pos..pos + 2].copy_from_slice(&offset.to_le_bytes());
        Ok(())
    }
}

struct SegmentBuilder<'a> {
    segment: &'a mut Segment,
    st: &'a SymbolTable,
    label_loads: Vec<(u32, SymId, SymId)>,
    address_links: Vec<(u32, Address)>,
    static_loads: Vec<(Address, ConstantLoad)>,
    pointers: Vec<(u32, Address)>,
    floats: AllegroHashTable<f32, Vec<ConstantLoad>>,
    integers: AllegroHashTable<i64, Vec<ConstantLoad>>,
    types: AllegroHashTable<&'a str, TypeLinks>,
    symbols: AllegroHashTable<&'a str, Vec<SymbolLink>>,
}

impl<'a> SegmentBuilder<'a> {
    fn new(seg: &'a mut Segment, st: &'a SymbolTable) -> Self {
        Self {
            segment: seg,
            st,
            label_loads: Vec::new(),
            address_links: Vec::new(),
            static_loads: Vec::new(),
            pointers: Vec::new(),
            floats: AllegroHashTable::new(),
            integers: AllegroHashTable::new(),
            types: AllegroHashTable::new(),
            symbols: AllegroHashTable::new(),
        }
    }

    fn offset(&self) -> u32 {
        self.segment.data.len() as u32
    }

    fn type_at(&mut self, name: &'a str, methods: u8, offset: u32) {
        if let Some(group) = self.types.lookup(&name) {
            assert_eq!(group.num_methods, methods);
            group.offsets.push(offset);
        } else {
            let group = TypeLinks {
                name: name.into(),
                offsets: vec![offset],
                num_methods: methods,
            };
            self.types.insert(&name, group);
        }
    }

    fn symbol_link(&mut self, id: SymId, offset_from_st: bool) -> Result<(), String> {
        self.symbol_at(self.offset(), id, offset_from_st)
    }

    fn symbol_at(&mut self, offset: u32, id: SymId, offset_from_st: bool) -> Result<(), String> {
        let name = self.st.lookup(id);
        if name.is_empty() || !name.is_ascii() || name.contains('\0') {
            return Err(format!("invalid link symbol: {name}"));
        }
        let link = SymbolLink {
            offset,
            offset_from_st,
        };
        if let Some(links) = self.symbols.lookup(&name) {
            links.push(link);
        } else {
            self.symbols.insert(&name, vec![link]);
        }
        Ok(())
    }

    fn static_data(&mut self, obj: &StaticData) -> Result<u32, String> {
        let data = &mut self.segment.data;
        let alignment = if obj.tag == PAIR_TAG_OFFSET { 8 } else { 16 };
        let start = data.len().next_multiple_of(alignment);
        let size = obj.bytes.len().max(usize::from(obj.tag) + 1);
        if start + size > 1 << 24 {
            return Err("static data exceeds the 24-bit segment offset limit".into());
        }
        data.resize(start, 0);
        data.extend_from_slice(&obj.bytes);
        data.resize(start + size, 0);

        for &(offset, ref link) in &obj.links {
            let pos = start as u32 + offset;
            if !pos.is_multiple_of(4) {
                return Err("unaligned static object link".into());
            }
            match *link {
                DataLink::Type(name, methods) => self.type_at(self.st.lookup(name), methods, pos),
                DataLink::Symbol(name) => self.symbol_at(pos, name, false)?,
                DataLink::Pointer(target) => self.pointers.push((pos, target)),
            }
        }
        Ok(start as u32 + u32::from(obj.tag))
    }

    fn finish(
        self,
        segment: usize,
        functions: &[(usize, u32)],
        objects: &[(usize, u32)],
        labels: &BTreeMap<(SymId, SymId), i32>,
    ) -> Result<(), String> {
        let address = |target| match target {
            Address::Function(id) => functions[id],
            Address::Data(id) => objects[id],
        };
        // Functions are emitted in reverse order. The target of label& may
        // only have acquired its final instruction offsets after this load.
        for (pos, function, label) in self.label_loads {
            let offset = labels.get(&(function, label)).ok_or_else(|| {
                format!("unknown label {} in {}", self.st.lookup(label), self.st.lookup(function))
            })?;
            let value = i16::try_from(*offset)
                .map_err(|_| "label offset does not fit in a signed immediate")?;
            let pos = pos as usize;
            self.segment.data[pos..pos + 2].copy_from_slice(&value.to_le_bytes());
        }
        for (id, load) in self.static_loads {
            load.patch(&mut self.segment.data, address(id).1)?;
        }
        for (src_offset, target) in self.pointers {
            let (dst_seg, dst_offset) = address(target);
            if dst_seg != segment {
                return Err("static data pointer cannot cross segments".into());
            }
            self.segment.pointers.push(PointerLink {
                src_offset,
                dst_offset,
            });
        }
        // The object writer requires the last run of pointer links to fit in one byte.
        let links = &mut self.segment.pointers;
        if links.len() >= 255 {
            links.sort_unstable_by_key(|p| p.src_offset);
            let last = &links[links.len() - 255..];
            if last[254].src_offset - last[0].src_offset == 254 * 4 {
                return Err("too many consecutive static pointers at end of segment".into());
            }
        }
        for (src_offset, target) in self.address_links {
            let (dst_seg, dst_offset) = address(target);
            self.segment.split_pointers.push(SplitPointerLink {
                src_offset,
                dst_offset,
                dst_seg: dst_seg as u8,
                lo_hi_word_offset: 1,
            });
        }
        // Symbol groups follow Allegro iteration order, constant pools use the reverse.
        for (_, group) in self.types.into_entries() {
            self.segment.types.push(group);
        }
        for (name, links) in self.symbols.into_entries() {
            self.segment.symbols.push(SymbolLinks {
                name: name.into(),
                links,
            });
        }
        let data = &mut self.segment.data;
        for (value, loads) in self.floats.iter().rev() {
            ConstantLoad::write(data, loads, &value.to_le_bytes())?;
        }
        for (value, loads) in self.integers.iter().rev() {
            ConstantLoad::write(data, loads, &value.to_le_bytes())?;
        }
        Ok(())
    }
}

#[derive(Default)]
struct StackFrame {
    storage: crate::ir::Storage,
    size: i16,
    save_ra: bool,
    save_fp: bool,
    s7_slot: Option<i16>,
    saved: u64,
    gpr_base: i16,
    fpr_base: i16,
}

impl StackFrame {
    const GPR_SIZE: u32 = 16;
    const FPR_SIZE: u32 = 4;

    fn new(function: &Function, allocated: &RegisterAllocation) -> Result<Self, String> {
        if function.asm {
            return Ok(Self::default());
        }
        let saved = allocated.saved;
        let save_ra = function.interrupt || allocated.writes(gprr(Gpr::RA));
        let save_fp = function
            .code
            .iter()
            .any(|ir| matches!(ir, Ir::LoadConstant(..) | Ir::Static(..)));
        let mut gpr_base = if function.local_bytes > 0 || save_ra || save_fp || saved != 0 {
            (STACK_HEADER_SIZE + function.local_bytes).next_multiple_of(STACK_ALIGNMENT)
        } else {
            0
        };
        let s7_slot = function.interrupt.then_some(gpr_base);
        if function.interrupt {
            gpr_base += Self::GPR_SIZE;
        }
        let fpr_base = gpr_base + (saved as u32).count_ones() * Self::GPR_SIZE;
        let size = fpr_base + (saved >> 32).count_ones() * Self::FPR_SIZE;
        // Both stack adjustments and all frame offsets must fit signed immediates.
        let size = i16::try_from(size.next_multiple_of(STACK_ALIGNMENT))
            .map_err(|_| "stack frame too large")?;
        let storage = function.storage;
        if let Some(limit) = storage.limit && size as u32 > limit {
            return Err(format!("frame uses {size} bytes, storage limit is {limit}"));
        }
        Ok(Self {
            storage,
            size,
            save_ra,
            save_fp,
            s7_slot: s7_slot.map(|offset| offset as i16),
            saved,
            gpr_base: gpr_base as i16,
            fpr_base: fpr_base as i16,
        })
    }

    fn address(&self, offset: i16) -> Result<Operand, String> {
        let offset = self.storage.offset.checked_add(offset).ok_or("storage offset too large")?;
        Ok(Operand::Immediate(Immediate::AddrOffsetI16(offset)))
    }

    fn slots(mask: u32, base: i16, stride: i16) -> impl DoubleEndedIterator<Item = (u8, i16)> {
        (0..32).filter_map(move |i| {
            let bit = 1u32 << i;
            if mask & bit == 0 {
                return None;
            }
            // Count lower saved registers so reverse iteration uses the same slots.
            let slot = (mask & (bit - 1)).count_ones() as i16;
            Some((i, base + slot * stride))
        })
    }

    fn gprs(&self) -> impl DoubleEndedIterator<Item = (Gpr, i16)> {
        Self::slots(self.saved as u32, self.gpr_base, Self::GPR_SIZE as i16)
            .map(|(i, offset)| (Gpr::from_index(i as usize).unwrap(), offset))
    }

    fn fprs(&self) -> impl DoubleEndedIterator<Item = (u8, i16)> {
        Self::slots((self.saved >> 32) as u32, self.fpr_base, Self::FPR_SIZE as i16)
    }
}

pub struct Codegen {
    alloc: RegisterAllocator,
    ops: OpcodeTable,
}

impl Codegen {
    pub fn new() -> Self {
        Self {
            alloc: RegisterAllocator::new(&default_regmap()),
            ops: OpcodeTable::new(),
        }
    }

    pub fn ops(&self) -> &OpcodeTable {
        &self.ops
    }

    fn emit(&self, seg: &mut SegmentBuilder, op: Opcode, args: &[Operand]) -> Result<(), String> {
        let word = self.ops.encode(op, args)?;
        seg.segment.data.extend_from_slice(&word.to_le_bytes());
        Ok(())
    }

    fn start_function(&self, seg: &mut SegmentBuilder, alignment: usize) -> u32 {
        let data = &mut seg.segment.data;
        data.resize(data.len().next_multiple_of(alignment), 0);
        let offset = seg.offset();
        seg.type_at("function", OBJECT_METHOD_COUNT, offset);
        seg.segment.data.extend_from_slice(&0u32.to_le_bytes());
        seg.offset()
    }

    fn copy(
        &self,
        seg: &mut SegmentBuilder,
        inst: &RaInstructionOut,
        wide: bool,
    ) -> Result<(), String> {
        match (&inst.dst, &inst.src[0]) {
            (Some(Register::Gpr(_)), Some(Register::Gpr(_))) => {
                let op = if wide { Opcode::Por } else { Opcode::Or };
                self.emit(seg, op, &[inst.dst(), inst.src(0), reg(Gpr::R0)])
            }
            (Some(Register::Gpr(_)), Some(Register::Hi)) => self.emit(seg, Opcode::Mfhi, &[inst.dst()]),
            (Some(Register::Gpr(_)), Some(Register::Lo)) => self.emit(seg, Opcode::Mflo, &[inst.dst()]),
            (Some(Register::Hi), Some(Register::Gpr(_))) => self.emit(seg, Opcode::Mthi, &[inst.src(0)]),
            (Some(Register::Lo), Some(Register::Gpr(_))) => self.emit(seg, Opcode::Mtlo, &[inst.src(0)]),
            (Some(Register::Fpr(_)), Some(Register::Gpr(_))) => {
                self.emit(seg, Opcode::Mtc1, &[inst.dst(), inst.src(0)])
            }
            (Some(Register::Gpr(_)), Some(Register::Fpr(_))) => {
                self.emit(seg, Opcode::Mfc1, &[inst.dst(), inst.src(0)])
            }
            (Some(Register::Fpr(_)), Some(Register::Fpr(_))) => {
                self.emit(seg, Opcode::Movs, &[inst.dst(), inst.src(0)])
            }
            (Some(Register::Gpr(_)), Some(Register::Vi(_))) => {
                self.emit(seg, Opcode::Cfc2i, &[inst.dst(), inst.src(0)])
            }
            (Some(Register::Vi(_)), Some(Register::Gpr(_))) => {
                self.emit(seg, Opcode::Ctc2i, &[inst.src(0), inst.dst()])
            }
            (Some(Register::Gpr(_)), Some(Register::Vf(_))) => {
                self.emit(seg, Opcode::Qmfc2i, &[inst.dst(), inst.src(0)])
            }
            (Some(Register::Vf(_)), Some(Register::Gpr(_))) => {
                self.emit(seg, Opcode::Qmtc2i, &[inst.src(0), inst.dst()])
            }
            _ => Err("unsupported register kinds for copy".into()),
        }
    }

    fn prologue(&self, seg: &mut SegmentBuilder, frame: &StackFrame) -> Result<(), String> {
        use Operand::Immediate as Imm;
        let entry = seg.offset();
        if frame.size != 0 {
            self.emit(seg, Opcode::Daddiu, &[reg(Gpr::SP), reg(Gpr::SP), Imm(Immediate::I16(-frame.size))])?;
        }
        if frame.save_ra {
            self.emit(seg, Opcode::Sd, &[reg(Gpr::RA), frame.address(0)?, reg(frame.storage.reg)])?;
        }
        if frame.save_fp {
            self.emit(seg, Opcode::Sd, &[reg(Gpr::FP), frame.address(8)?, reg(frame.storage.reg)])?;
        }
        if let Some(offset) = frame.s7_slot {
            // Interrupts enter without t9 or the GOAL symbol table. Get the PC
            // from bal and follow function -> type -> symbol to recover s7.
            let slot = frame.address(offset)?;
            self.emit(seg, Opcode::Sd, &[reg(Gpr::S7), slot, reg(frame.storage.reg)])?;
            self.emit(seg, Opcode::Bgezal, &[reg(Gpr::R0), Imm(Immediate::BranchTarget(1))])?;
            seg.segment.data.extend_from_slice(&[0; 4]); // nop in the delay slot
            let delta = (seg.offset() - entry) as i16;
            self.emit(seg, Opcode::Daddiu, &[reg(Gpr::FP), reg(Gpr::RA), Imm(Immediate::I16(-delta))])?;
            let type_tag = Imm(Immediate::AddrOffsetI16(-i16::from(BASIC_TAG_OFFSET)));
            self.emit(seg, Opcode::Lw, &[reg(Gpr::S7), type_tag, reg(Gpr::FP)])?;
            self.emit(seg, Opcode::Lw, &[reg(Gpr::S7), frame.address(0)?, reg(Gpr::S7)])?;
            // The function symbol is two symbols past #f.
            self.emit(seg, Opcode::Daddiu, &[reg(Gpr::S7), reg(Gpr::S7), Imm(Immediate::I16(-16))])?;
        } else if frame.save_fp {
            self.emit(seg, Opcode::Or, &[reg(Gpr::FP), reg(Gpr::T9), reg(Gpr::R0)])?;
        }
        for (r, offset) in frame.gprs() {
            self.emit(seg, Opcode::Sq, &[reg(r), frame.address(offset)?, reg(frame.storage.reg)])?;
        }
        for (r, offset) in frame.fprs() {
            self.emit(seg, Opcode::Swc1, &[Operand::Register(fprr(r)), frame.address(offset)?, reg(frame.storage.reg)])?;
        }
        Ok(())
    }

    fn epilogue(&self, seg: &mut SegmentBuilder, frame: &StackFrame) -> Result<(), String> {
        use Operand::Immediate as Imm;
        if frame.save_ra {
            self.emit(seg, Opcode::Ld, &[reg(Gpr::RA), frame.address(0)?, reg(frame.storage.reg)])?;
        }
        if frame.save_fp {
            self.emit(seg, Opcode::Ld, &[reg(Gpr::FP), frame.address(8)?, reg(frame.storage.reg)])?;
        }
        for (r, offset) in frame.fprs().rev() {
            self.emit(seg, Opcode::Lwc1, &[Operand::Register(fprr(r)), frame.address(offset)?, reg(frame.storage.reg)])?;
        }
        for (r, offset) in frame.gprs().rev() {
            self.emit(seg, Opcode::Lq, &[reg(r), frame.address(offset)?, reg(frame.storage.reg)])?;
        }
        if let Some(offset) = frame.s7_slot {
            let slot = frame.address(offset)?;
            self.emit(seg, Opcode::Ld, &[reg(Gpr::S7), slot, reg(frame.storage.reg)])?;
            self.emit(seg, Opcode::Syncl, &[])?;
            self.emit(seg, Opcode::Ei, &[])?;
        }
        self.emit(seg, Opcode::Jr, &[reg(Gpr::RA)])?;
        if frame.size != 0 {
            self.emit(seg, Opcode::Daddiu, &[reg(Gpr::SP), reg(Gpr::SP), Imm(Immediate::I16(frame.size))])?;
        } else {
            self.emit(seg, Opcode::Daddu, &[reg(Gpr::SP), reg(Gpr::SP), reg(Gpr::R0)])?;
        }
        seg.segment.data.extend_from_slice(&[0; 8]);
        Ok(())
    }

    /// Allocate registers, printing each attempt in the regression test format
    /// when dump is set.
    fn allocate(&self, function: &mut Function, dump: bool) -> Result<RegisterAllocation, String> {
        const MAX_SPILL_ROUNDS: usize = 3;
        let mut instructions = self.ra_instructions(function)?;
        for round in 0..=MAX_SPILL_ROUNDS {
            let blocks = find_basic_blocks(function);
            let input = RegisterAllocationInput {
                instructions: &instructions,
                vregs: &function.regs,
                reservations: &function.reservations,
                blocks: &blocks,
            };
            let result = allocate_registers(&input, &self.alloc)?;
            if dump {
                eprintln!("; attempt {round}\n{}", crate::regalloc::text::dump(&input, &result));
            }
            match result {
                Allocation::Done(alloc) => return Ok(alloc),
                Allocation::Spill(..) if round == MAX_SPILL_ROUNDS => break,
                // Spill the instructions as coalescing renamed them.
                Allocation::Spill(spills, renamed) => {
                    instructions = self.spill(function, spills, renamed)?
                }
            }
        }
        Err("failed to allocate after spilling".into())
    }

    fn ra_instructions(&self, function: &Function) -> Result<Vec<RaInstruction>, String> {
        let mut instructions = Vec::with_capacity(function.code.len());
        let mut in_delay_slot = false;
        for ir in &function.code {
            let has_delay_slot = ir.has_delay_slot();
            if in_delay_slot && (has_delay_slot || matches!(ir, Ir::Align(_))) {
                return Err("expected an instruction in the delay slot".into());
            }
            instructions.push(ir.reg_info(&self.ops, in_delay_slot)?);
            in_delay_slot = has_delay_slot;
        }
        if in_delay_slot {
            return Err("missing instruction in the delay slot".into());
        }
        Ok(instructions)
    }

    /// Insert stack accesses into the code, returning the matching register info.
    fn spill(
        &self,
        function: &mut Function,
        spills: SpillPlan,
        renamed: Vec<RaInstruction>,
    ) -> Result<Vec<RaInstruction>, String> {
        if function.asm {
            return Err("cannot spill registers in an asm-func".into());
        }
        let mut slots = Vec::new();
        for reg in &spills.slots {
            if reg.single_web {
                return Err("cannot spill a fixed web".into());
            }
            // Integer spills save the full EE register, including its upper half.
            let layout = match reg.layout {
                MemoryLayout::Integer { .. } => MemoryLayout::QUADWORD,
                MemoryLayout::Float => MemoryLayout::Float,
            };
            let slot = function.new_stack_slot(layout);
            // Each spill occupies a quadword, even when SWC1 only writes one word.
            function.place_stack_slot_as(slot, MemoryLayout::QUADWORD)?;
            slots.push(slot);
        }
        let mut positions = Vec::with_capacity(function.code.len() + 1);
        let mut in_slot = false;
        let code = std::mem::take(&mut function.code);
        assert_eq!(code.len(), spills.accesses.len());
        let mut instructions = Vec::with_capacity(code.len());
        let emit = |function: &mut Function, instructions: &mut Vec<_>, ir: Ir| -> Result<(), String> {
            instructions.push(ir.reg_info(&self.ops, false)?);
            function.code.push(ir);
            Ok(())
        };
        for ((mut ir, spill), mut info) in code.into_iter().zip(spills.accesses).zip(renamed) {
            positions.push(function.code.len());
            if spill.eliminate {
                continue;
            }
            if in_slot && spill.store.is_some() {
                return Err("cannot spill in a delay slot".into());
            }
            if let Ir::Asm(op, _) = &ir
                && !spill.loads.is_empty()
                && self.ops.info(*op).operands.iter().any(|spec| {
                    matches!(spec.kind, OperandKind::Register { access: RegAccess::ReadWrite, .. })
                })
            {
                return Err("cannot spill a read-write instruction".into());
            }
            for (src, slot) in spill.loads {
                let def = spills.slots[slot];
                let mut place = slots[slot];
                // A direct move to a hardware GPR reloads the whole spill slot.
                // A typed temporary keeps its width even if coalesced with that GPR.
                if def.kind == RegKind::Gpr
                    && matches!(ir, Ir::Move { dst: IrReg::Hreg(Register::Gpr(_)), .. })
                {
                    place.layout = MemoryLayout::QUADWORD;
                }
                if matches!(ir, Ir::Move { .. })
                    && let Some(dst) = &info.dst
                    && let Some(load) = place.load_into(dst, function)
                {
                    info = load.reg_info(&self.ops, false)?;
                    ir = load;
                    continue;
                }

                // A move above can be replaced by one load in the slot.
                // Inserting a load before another instruction would displace it.
                if in_slot {
                    return Err("cannot insert a reload in a delay slot".into());
                }
                let reg = function.new_reg(def);
                let load = place.access(place.layout.load_op(def.kind)?, IrReg::VReg(reg));
                emit(function, &mut instructions, load)?;
                for operand in info.src.iter_mut() {
                    if *operand == IrReg::VReg(src) {
                        *operand = IrReg::VReg(reg);
                    }
                }
            }

            in_slot = ir.has_delay_slot();
            // A copy into a spilled register can store its source directly
            // when neither the move nor the store changes register class.
            let output = spill.store.map(|(reg, slot)| (reg, slots[slot]));
            if let Some((dst, place)) = output
                && matches!(info.kind, RaInstructionKind::Move(MovePolicy::Coalesce))
                && function.regs[dst.index()].kind == place.layout.reg_kind()
                && function.reg_kind(&info.src[0]) == Some(place.layout.reg_kind())
            {
                let store = place.access(place.layout.store_op()?, info.src[0].clone());
                emit(function, &mut instructions, store)?;
                continue;
            }
            function.code.push(ir);
            instructions.push(info);
            if let Some((mut src, place)) = output {
                let kind = place.layout.reg_kind();
                if function.regs[src.index()].kind != kind {
                    let tmp = function.new_reg(VRegDef::new(kind));
                    let copy = Ir::copy(IrReg::VReg(tmp), IrReg::VReg(src));
                    emit(function, &mut instructions, copy)?;
                    src = tmp;
                }
                let store = place.access(place.layout.store_op()?, IrReg::VReg(src));
                emit(function, &mut instructions, store)?;
            }
        }
        positions.push(function.code.len());
        function.remap_positions(&positions);
        Ok(instructions)
    }

    /// Return the byte offset of the function's first instruction in its segment.
    fn function(
        &self,
        seg: &mut SegmentBuilder,
        function: &mut Function,
        labels: &mut BTreeMap<(SymId, SymId), i32>,
    ) -> Result<u32, String> {
        use Operand::Immediate as Imm;
        // GOALC_DUMP_RA=name prints the allocation of a function, or of all with *.
        let dump = std::env::var("GOALC_DUMP_RA").is_ok_and(|want| {
            want == "*" || function.name.is_some_and(|name| seg.st.lookup(name) == want)
        });
        if dump {
            eprintln!("; {}", function.name.map_or("(top level)", |name| seg.st.lookup(name)));
        }
        let allocated = self.allocate(function, dump)?;
        let frame = StackFrame::new(function, &allocated)?;

        // GOAL gp is the MIPS fp register.
        if function.no_gp {
            let writes_gp = allocated.writes(gprr(Gpr::FP));
            if frame.save_fp || frame.s7_slot.is_some() || writes_gp {
                return Err("function declared no-gp would overwrite gp".into());
            }
        }

        let alignment = function.alignment.unwrap_or(usize::from(BASIC_ALIGNMENT));
        let entry = self.start_function(seg, alignment);
        self.prologue(seg, &frame)?;
        assert_eq!(function.code.len(), allocated.instructions.len());
        // Labels refer to IR positions, some of which may be removed.
        let mut positions = Vec::with_capacity(function.code.len() + 1);
        let mut word = seg.offset() / 4;
        for (ir, inst) in function.code.iter().zip(&allocated.instructions) {
            // A label on an alignment directive targets the aligned instruction.
            if let Ir::Align(words) = ir {
                word = word.next_multiple_of(*words);
            }
            positions.push(word as i32);
            if !matches!(ir, Ir::Align(_)) && !inst.eliminated {
                word += 1;
            }
        }
        positions.push(word as i32);

        if let Some(name) = function.name {
            for &(id, label) in &function.exported_labels {
                let offset = positions[function.label_pos(label)] - (entry / 4) as i32;
                if labels.insert((name, id), offset).is_some() {
                    return Err(format!("ambiguous exported label {}", seg.st.lookup(id)));
                }
            }
        }

        let mut operands = Vec::new();
        for (i, (ir, inst)) in function
            .code
            .iter()
            .zip(&allocated.instructions)
            .enumerate()
        {
            if inst.eliminated {
                continue;
            }
            match ir {
                Ir::Align(_) => seg.segment.data.resize(positions[i + 1] as usize * 4, 0),
                Ir::Move {
                    dst, src, width, ..
                } => {
                    let is_wide = |r: &IrReg| {
                        matches!(r, IrReg::VReg(id) if function.regs[id.index()].layout.size() == 16)
                    };
                    let wide = match width {
                        MoveWidth::Infer => is_wide(dst) || is_wide(src),
                        MoveWidth::Quad => true,
                    };
                    self.copy(seg, inst, wide)?;
                }
                Ir::Asm(op, args) => {
                    inst.asm_operands(function, self.ops.info(*op), args, &mut operands);
                    self.emit(seg, *op, &operands)?;
                }
                Ir::Branch { condition, target, likely, link } => {
                    use BranchCondition::*;
                    let (normal, branch_likely) = match (condition, link) {
                        (Always | GeZero(_), true) => (Opcode::Bgezal, Opcode::Bgezall),
                        (LtZero(_), true) => (Opcode::Bltzal, Opcode::Bltzall),
                        (_, true) => return Err("unsupported branch-and-link condition".into()),
                        (Always | Eq(..) | Zero(_) | Falsy(_), false) => (Opcode::Beq, Opcode::Beql),
                        (Ne(..) | Nonzero(_) | Truthy(_), false) => (Opcode::Bne, Opcode::Bnel),
                        (GtZero(_), false) => (Opcode::Bgtz, Opcode::Bgtzl),
                        (LeZero(_), false) => (Opcode::Blez, Opcode::Blezl),
                        (GeZero(_), false) => (Opcode::Bgez, Opcode::Bgezl),
                        (LtZero(_), false) => (Opcode::Bltz, Opcode::Bltzl),
                        (Cop1(false), false) => (Opcode::Bc1f, Opcode::Bc1fl),
                        (Cop1(true), false) => (Opcode::Bc1t, Opcode::Bc1tl),
                    };
                    let opcode = if *likely { branch_likely } else { normal };
                    let delta = positions[function.label_pos(*target)] - (positions[i] + 1);
                    let offset = i16::try_from(delta).map_err(|_| "branch target out of range")?;
                    let target = Imm(Immediate::BranchTarget(offset));
                    match condition {
                        Always if *link => self.emit(seg, opcode, &[reg(Gpr::R0), target])?,
                        Always => {
                            self.emit(seg, opcode, &[reg(Gpr::R0), reg(Gpr::R0), target])?;
                        }
                        Eq(..) | Ne(..) | Zero(_) | Nonzero(_) | Truthy(_) | Falsy(_) => {
                            self.emit(seg, opcode, &[inst.src(0), inst.src(1), target])?;
                        }
                        Cop1(_) => self.emit(seg, opcode, &[target])?,
                        _ => self.emit(seg, opcode, &[inst.src(0), target])?,
                    }
                }
                Ir::Call(_) => self.emit(seg, Opcode::Jalr, &[inst.dst(), inst.src(0)])?,
                Ir::MoveFloat(..) => unreachable!("unlowered float move"),
                Ir::LoadConstant(_, constant) => {
                    let load = ConstantLoad {
                        instruction: seg.offset(),
                        function: entry,
                    };
                    let op = match constant {
                        Constant::Float(value) => {
                            load.record(&mut seg.floats, value);
                            match inst.dst {
                                Some(Register::Gpr(_)) => Opcode::Lw,
                                _ => Opcode::Lwc1,
                            }
                        }
                        Constant::Int(value) => {
                            load.record(&mut seg.integers, value);
                            Opcode::Ld
                        }
                    };
                    self.emit(
                        seg,
                        op,
                        &[inst.dst(), Imm(Immediate::AddrOffsetI16(0)), reg(Gpr::FP)],
                    )?;
                }
                Ir::Static(_, id) => {
                    let load = ConstantLoad {
                        instruction: seg.offset(),
                        function: entry,
                    };
                    seg.static_loads.push((*id, load));
                    self.emit(
                        seg,
                        Opcode::Daddiu,
                        &[inst.dst(), reg(Gpr::FP), Imm(Immediate::I16(0))],
                    )?;
                }
                Ir::Symbol(_, name) => {
                    seg.symbol_link(*name, true)?;
                    self.emit(
                        seg,
                        Opcode::Daddiu,
                        &[inst.dst(), reg(Gpr::S7), Imm(Immediate::I16(0))],
                    )?;
                }
                Ir::LoadGlobal(_, name) => {
                    seg.symbol_link(*name, true)?;
                    self.emit(
                        seg,
                        Opcode::Lw,
                        &[inst.dst(), Imm(Immediate::AddrOffsetI16(0)), reg(Gpr::S7)],
                    )?;
                }
                Ir::StoreGlobal(name, _) => {
                    seg.symbol_link(*name, true)?;
                    self.emit(
                        seg,
                        Opcode::Sw,
                        &[inst.src(0), Imm(Immediate::AddrOffsetI16(0)), reg(Gpr::S7)],
                    )?;
                }
                Ir::LabelOffset(_, function, label) => {
                    seg.label_loads.push((seg.offset(), *function, *label));
                    self.emit(seg, Opcode::Addiu, &[inst.dst(), reg(Gpr::R0), Imm(Immediate::I16(0))])?;
                }
                Ir::AddressHi(_, id) => {
                    seg.address_links.push((seg.offset(), *id));
                    self.emit(seg, Opcode::Lui, &[inst.dst(), Imm(Immediate::I16(0))])?;
                }
                Ir::AddressLo(..) => {
                    self.emit(
                        seg,
                        Opcode::Ori,
                        &[inst.dst(), inst.src(0), Imm(Immediate::U16(0))],
                    )?;
                }
            }
        }
        self.epilogue(seg, &frame)?;
        Ok(entry)
    }

    pub fn generate(
        &self,
        name: &str,
        st: &SymbolTable,
        functions: &mut [Function],
        objects: &[StaticData],
    ) -> Result<Vec<u8>, String> {
        if name.len() >= 64 {
            return Err("object name too long".into());
        }
        let mut object = ObjectFile::new(name);
        let mut entries = vec![(0, 0); functions.len()];
        let mut segments: Vec<_> = object
            .segments
            .iter_mut()
            .map(|s| SegmentBuilder::new(s, st))
            .collect();
        // MATCH: this isn't 100% proven and is quite odd.
        for function in functions.iter_mut() {
            function.lower_float_moves();
            let segment = &mut segments[function.segment];
            for constant in &function.constants {
                match constant {
                    Constant::Int(value) => segment.integers.insert(value, Vec::new()),
                    Constant::Float(value) => segment.floats.insert(value, Vec::new()),
                };
            }
        }
        let mut labels = BTreeMap::new();
        for (i, function) in functions.iter_mut().enumerate().rev() {
            let segment = function.segment;
            entries[i] = (segment, self.function(&mut segments[segment], function, &mut labels)?);
        }
        // Lay out all segments before resolving references between them.
        let mut addresses = vec![(0, 0); objects.len()];
        for (id, obj) in objects.iter().enumerate().rev() {
            addresses[id] = (obj.segment, segments[obj.segment].static_data(obj)?);
        }
        for (id, segment) in segments.into_iter().enumerate() {
            segment.finish(id, &entries, &addresses, &labels)?;
        }
        Ok(object.write())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::imm;
    use IrReg::{Hreg, VReg};

    #[test]
    fn delay_slot_reload_must_replace_the_instruction() {
        let codegen = Codegen::new();
        for is_move in [true, false] {
            let mut f = Function::default();
            let def = VRegDef::new(RegKind::Gpr);
            let src = f.new_reg(def);
            let end = f.new_label();
            f.code.push(Ir::branch(BranchCondition::Always, end, false));
            f.code.push(if is_move {
                Ir::copy(Hreg(gprr(Gpr::A0)), VReg(src))
            } else {
                Ir::Asm(Opcode::Daddiu, [
                    crate::ir::gpr(Gpr::A0),
                    AsmOperand::VReg(src),
                    imm(Immediate::I16(1)),
                ].into())
            });
            f.bind_label(end);
            let instructions = codegen.ra_instructions(&f).unwrap();
            let plan = SpillPlan {
                slots: vec![def],
                accesses: vec![Spill::default(), Spill { loads: vec![(src, 0)], ..Spill::default() }],
            };
            let result = codegen.spill(&mut f, plan, instructions);
            if is_move {
                let rewritten = result.unwrap();
                assert_eq!(rewritten.len(), 2);
                assert!(matches!(f.code[1], Ir::Asm(Opcode::Lq, _)));
                assert!(rewritten[1].dst == Some(Hreg(gprr(Gpr::A0))));
                assert_eq!(f.label_pos(end), 2);
            } else {
                assert!(matches!(result, Err(msg) if msg.contains("delay slot")));
            }
        }
    }

    #[test]
    fn result_after_jump() {
        let codegen = Codegen::new();
        for paths in [1, 2] {
            for explicit_branch in [false, true] {
                let mut f = Function::default();
                let result = f.new_reg(VRegDef::new(RegKind::Gpr));
                let end = f.new_label();
                for n in 0..paths {
                    f.code.push(Ir::LoadConstant(VReg(result), Constant::Int(n)));
                    let arg = if n == 0 { Gpr::A0 } else { Gpr::A1 };
                    let test = BranchCondition::Zero(Hreg(gprr(arg)));
                    f.code.push(Ir::branch(test, end, false));
                    f.code.push(Ir::nop());
                }
                f.code.push(Ir::Asm(Opcode::J, [imm(Immediate::JumpAddress(0))].into()));
                f.code.push(Ir::nop());

                // This definition has an edge to the return, but the jump
                // above has no edge to this definition.
                let dead = f.code.len();
                f.code.push(Ir::LoadConstant(VReg(result), Constant::Int(3)));
                if explicit_branch {
                    f.code.push(Ir::branch(BranchCondition::Always, end, false));
                    f.code.push(Ir::nop());
                }
                f.bind_label(end);
                f.code.push(Ir::copy(Hreg(gprr(Gpr::V0)), VReg(result)));

                let blocks = find_basic_blocks(&f);
                let jump = blocks.iter().find(|b| b.instructions.end == dead).unwrap();
                assert_eq!(jump.successors.iter().len(), 0);
                let alloc = codegen.allocate(&mut f, false).unwrap();
                // The unreachable definition never joins the return value.
                assert_eq!(alloc.instructions[dead].dst, Some(gprr(Gpr::V1)));
            }
        }
    }
}
