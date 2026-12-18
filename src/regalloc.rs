//! This file implements register allocation, mapping virtual registers
//! in the IR to physical registers on hardware.
//! The user provides the set of registers that can be used for allocation
//! (since I suspect this was a per-function option in some cases),
//! and metadata about the register use of each instruction.

use crate::{
    containers::{ArrayVec, BitSet, Idx},
    ee::{self, fprr, gprr},
    ir::{self, IrReg, MovePolicy, VRegDef, VRegId},
};
use std::ops::Range;

/// User-provided register allocation preference order.
pub struct RegBank {
    gpr_temp: Vec<ee::Register>,
    gpr_saved: Vec<ee::Register>,
    fpr_temp: Vec<ee::Register>,
    fpr_saved: Vec<ee::Register>,
}

/// Instruction kinds
pub enum RaInstructionKind {
    Normal,
    Move(MovePolicy),
    /// Function call with given argument count.
    Call {
        args: u8,
    },
}

/// The metadata about an instruction needed for register allocation
pub struct RaInstruction {
    pub src: ArrayVec<IrReg, 3>,
    pub dst: Option<IrReg>,
    pub kind: RaInstructionKind,
}

pub struct RaInstructionOut {
    pub src: ArrayVec<Option<ee::Register>, 3>,
    pub dst: Option<ee::Register>,
    pub eliminated: bool,
}

#[derive(Default)]
pub struct RegisterAllocation {
    pub instructions: Vec<RaInstructionOut>,
    pub saved: u64,
}

/// Basic block of instructions - a "straight line" of instructions without
/// any entering/exiting branches, excluding the start/end of the block.
pub struct BasicBlock {
    pub instructions: Range<usize>,
    pub successors: ArrayVec<usize, 2>,
}

/// User-provided input for register allocation. Include every block and
/// its control-flow successors, with the function entry first.
pub struct RegisterAllocationInput<'a> {
    pub instructions: &'a [RaInstruction],
    pub vregs: &'a [VRegDef],
    pub blocks: &'a [BasicBlock],
}

/// Precomputed register metadata usable across different functions.
pub struct RegisterAllocator {
    gpr_alloc_order: Vec<HWRegId>,
    fpr_alloc_order: Vec<HWRegId>,
    gpr_pool: u64,
    fpr_pool: u64,
    call_clobbers: u64,
    saved: u64,
    exit_live: u64,
    call_inputs: Vec<u64>,
}

impl RegisterAllocator {
    fn pool(&self, kind: ir::RegKind) -> u64 {
        match kind {
            ir::RegKind::Fpr => self.fpr_pool,
            ir::RegKind::Gpr => self.gpr_pool,
        }
    }

    fn order(&self, kind: ir::RegKind) -> &Vec<HWRegId> {
        match kind {
            ir::RegKind::Fpr => &self.fpr_alloc_order,
            ir::RegKind::Gpr => &self.gpr_alloc_order,
        }
    }
}

// Internal register allocator types below.

/// ID of a hardware register (FPR and GPR combined),
/// First 32 are gprs, next 32 are fprs.
/// Designed so we can use a u64 as hardware regsiter mask.
#[derive(Clone, Copy)]
struct HWRegId(u8);

const HW_REG_COUNT: usize = ee::Fpr::COUNT + ee::Gpr::COUNT;

/// Get a mask with bits set for each register in the list.
fn regs_mask(regs: &[HWRegId]) -> u64 {
    regs.iter().fold(0u64, |a, b| a | b.mask())
}

/// Get the HWRegId of a GPR.
fn hwgpr(reg: ee::Gpr) -> HWRegId {
    HWRegId(reg.index())
}

/// Get the HWRegId of an FPR index.
fn hwfpr(reg: u8) -> HWRegId {
    assert!(reg < ee::Fpr::COUNT as u8);
    HWRegId(reg + ee::Gpr::COUNT as u8)
}

/// Convert ee register to hw register ID or None if this register isn't
/// in a register file involved in coloring.
fn hw(reg: &ee::Register) -> Option<HWRegId> {
    match reg {
        ee::Register::Gpr(x) => Some(HWRegId(x.index())),
        ee::Register::Fpr(x) => Some(HWRegId(x.index() + 32)),
        _ => None,
    }
}

impl RegisterAllocator {
    /// Create an allocator for the given register selection.
    pub fn new(bank: &RegBank) -> Self {
        fn to_hw(a: &[ee::Register]) -> Vec<HWRegId> {
            a.iter().map(|x| hw(x).unwrap()).collect()
        }

        let gpr_temp = to_hw(&bank.gpr_temp);
        let gpr_saved = to_hw(&bank.gpr_saved);
        let fpr_temp = to_hw(&bank.fpr_temp);
        let fpr_saved = to_hw(&bank.fpr_saved);

        // allocate temps before saved always
        let gpr_alloc_order = [gpr_temp.as_slice(), gpr_saved.as_slice()].concat();
        let fpr_alloc_order = [fpr_temp.as_slice(), fpr_saved.as_slice()].concat();
        let gpr_pool = regs_mask(gpr_alloc_order.as_slice());
        let fpr_pool = regs_mask(fpr_alloc_order.as_slice());

        // The epilogue is emitted after allocation. Conservatively keep ra
        // and fp live even for frames that will restore them from the stack.
        use ee::Gpr as G;
        let exit_live = regs_mask(&[G::S6, G::S7, G::SP, G::FP, G::RA].map(hwgpr));
        let call_clobbers = default_call_clobbers();
        let mut inputs = exit_live & !call_clobbers;
        let mut call_inputs = vec![inputs];
        for reg in ir::ARG_REGS {
            inputs |= hwgpr(reg).mask();
            call_inputs.push(inputs);
        }

        Self {
            gpr_alloc_order,
            fpr_alloc_order,
            gpr_pool,
            fpr_pool,
            call_clobbers,
            saved: regs_mask(&gpr_saved) | regs_mask(&fpr_saved),
            exit_live,
            call_inputs,
        }
    }
}

impl HWRegId {
    fn index(&self) -> usize {
        self.0 as usize
    }

    fn mask(&self) -> u64 {
        1u64 << self.0
    }

    /// Convert a hw reg id back to the EE register.
    fn ee(&self) -> ee::Register {
        assert!((self.0 as usize) < HW_REG_COUNT);
        if self.0 < 32 {
            ee::Register::Gpr(ee::Gpr::from_index(self.index()).unwrap())
        } else {
            ee::Register::Fpr(ee::Fpr::from_index(self.index() - 32).unwrap())
        }
    }
}

// GOAL uses the argument registers as temporaries between calls.
fn gpr_temps() -> impl Iterator<Item = ee::Gpr> {
    use ee::Gpr as G;
    [G::V1]
        .into_iter()
        .chain(ir::ARG_REGS)
        .chain([G::T4, G::T5, G::T6, G::T7, G::T8, G::T9, G::V0])
}

fn default_call_clobbers() -> u64 {
    let gprs = gpr_temps()
        .chain([ee::Gpr::RA])
        .fold(0u64, |mask, reg| mask | hwgpr(reg).mask());
    let saved = ir::SAVED_FPRS
        .into_iter()
        .fold(0u32, |mask, i| mask | (1u32 << i));
    gprs | (u64::from(!saved) << 32)
}

/// Get the default allocation preferences.
pub fn default_regmap() -> RegBank {
    use ee::Gpr as G;
    const GPR_SAVED: [G; 7] = [G::GP, G::S5, G::S4, G::S3, G::S2, G::S1, G::S0];

    RegBank {
        gpr_temp: gpr_temps().map(gprr).collect(),
        gpr_saved: GPR_SAVED.map(gprr).to_vec(),
        fpr_temp: (0..20).map(|x| fprr(x as u8)).collect(),
        fpr_saved: ir::SAVED_FPRS.into_iter().rev().map(fprr).collect(),
    }
}

// We use several indexing systems. RegIndex is an index over
// the registers in the input: this contains both hardware and virtual registers.
// The first 64 are HW registers and the rest are vregs.
#[derive(Clone, Copy, PartialEq, Eq)]
struct RegIndex(usize);

impl RegIndex {
    /// Get the combined hw + virtual register index from Ir register.
    fn from_ir(reg: &IrReg) -> Option<Self> {
        match reg {
            IrReg::Hreg(r) => hw(r).map(Self::from),
            IrReg::VReg(v) => Some(RegIndex::from(*v)),
            IrReg::None => None,
        }
    }

    fn virt(&self) -> Option<VRegId> {
        if self.0 >= HW_REG_COUNT {
            Some(VRegId(self.0 as u32 - HW_REG_COUNT as u32))
        } else {
            None
        }
    }
}

impl From<HWRegId> for RegIndex {
    fn from(value: HWRegId) -> Self {
        Self(value.index())
    }
}

impl From<VRegId> for RegIndex {
    fn from(value: VRegId) -> Self {
        Self(value.index() + HW_REG_COUNT)
    }
}

impl Idx for RegIndex {
    fn index(self) -> usize {
        self.0
    }

    fn new(index: usize) -> Self {
        Self(index)
    }
}

// This first section is determining which registers are alive at each point.
// To avoid storing bitmasks per instruction, we store this information per block.
// The per-instruction values can be built when needed.

#[derive(Clone, Copy)]
enum BlockEntry {
    Unreachable,
    Start,
    Single(usize),
    Join,
}

/// Liveness information for a block, indexed by register indexing.
struct BlockFlow {
    entry: BlockEntry,
    /// live-in registers used by the block
    uses: BitSet<RegIndex>,
    /// registers defined by the block
    defs: BitSet<RegIndex>,
    /// registers live at the start of the block
    input: BitSet<RegIndex>,
    /// registers live at the end of the block
    output: BitSet<RegIndex>,
}

impl BlockFlow {
    fn live_successors<'a>(&self, block: &'a BasicBlock) -> &'a [usize] {
        match self.entry {
            BlockEntry::Unreachable => &[],
            _ => block.successors.iter().as_slice(),
        }
    }
}

/// Given an updated set of live-out registers, update both output and input,
/// returning if the input changed or not.
fn update_live_out(block: &mut BlockFlow, new_out: &BitSet<RegIndex>) -> bool {
    let mut changed = false;

    // loop over words in the bitset. A register is live-in if either the block
    // uses it, or the register is live-out without the block defining it.
    // in = uses | (out & !def)
    for i in 0..new_out.data.len() {
        let new_in = block.uses.data[i] | (new_out.data[i] & !block.defs.data[i]);
        if block.input.data[i] != new_in {
            changed = true;
            block.input.data[i] = new_in;
        }
    }
    block.output.copy_from(new_out);
    changed
}

/// Visit a block after its sole predecessor. Joins can be visited before
/// all incoming paths are known, including loop back edges.
fn block_order(blocks: &[BasicBlock], flows: &mut [BlockFlow]) -> Vec<usize> {
    let mut order = Vec::with_capacity(blocks.len());
    order.push(0);
    let mut pos = 0;
    flows[0].entry = BlockEntry::Start;
    while pos < order.len() {
        let i = order[pos];
        pos += 1;
        for &s in blocks[i].successors.iter() {
            flows[s].entry = match flows[s].entry {
                BlockEntry::Unreachable => {
                    order.push(s);
                    BlockEntry::Single(i)
                }
                BlockEntry::Single(p) if p == i => continue,
                _ => BlockEntry::Join,
            };
        }
    }

    // All instructions need registers, even in blocks outside the traversal.
    for (i, flow) in flows.iter().enumerate() {
        if matches!(flow.entry, BlockEntry::Unreachable) {
            order.push(i);
        }
    }
    order
}

/// Compute liveness information per block.
fn block_liveness(
    input: &RegisterAllocationInput,
    alloc: &RegisterAllocator,
) -> Result<(Vec<BlockFlow>, Vec<usize>), String> {
    let reg_count = input.vregs.len() + HW_REG_COUNT;

    // Start with empty liveness sets for every block.
    let mut result: Vec<BlockFlow> = Vec::from_fn(input.blocks.len(), |_| BlockFlow {
        entry: BlockEntry::Unreachable,
        uses: BitSet::new(reg_count),
        defs: BitSet::new(reg_count),
        input: BitSet::new(reg_count),
        output: BitSet::new(reg_count),
    });

    let order = block_order(input.blocks, &mut result);

    // Set per-block use and def.
    // a block "uses" a register if the register's value from outside
    // the block is read.
    // use is set for registers read before definition,
    // def is set for all registers written.
    for (block, flow) in input.blocks.iter().zip(result.iter_mut()) {
        for instr_idx in block.instructions.clone() {
            let instr = &input.instructions[instr_idx];

            // if we read register that hasn't been written by this block,
            // the block uses the register
            for reg in instr.src.iter().filter_map(RegIndex::from_ir) {
                if !flow.defs.get(reg) {
                    flow.uses.set(reg);
                }
            }

            if let RaInstructionKind::Call { args } = instr.kind {
                flow.uses.data[0] |= alloc.call_inputs[args as usize] & !flow.defs.data[0];
                flow.defs.data[0] |= alloc.call_clobbers;
            }

            // define the destination, after checking reads.
            if let Some(reg) = instr.dst.as_ref().and_then(RegIndex::from_ir) {
                flow.defs.set(reg);
            }
        }
    }

    // propagate live-in backward, updating input/output, re-checking until
    // it reaches a fixed point.
    let mut out = BitSet::new(reg_count);
    loop {
        let mut changed = false;

        // propagate information backward
        for (i, block) in input.blocks.iter().enumerate().rev() {
            // Live-out is the union of successor live-ins.
            out.clear_all();
            let successors = result[i].live_successors(block);
            if successors.is_empty() {
                out.data[0] = alloc.exit_live;
            }
            for &s in successors {
                out.set_bits(&result[s].input);
            }

            // update our live in and live out
            if update_live_out(&mut result[i], &out) {
                changed = true;
            }
        }

        if !changed {
            break;
        }
    }

    // later code doesn't handle undefined vregs correctly.
    for i in 0..input.vregs.len() {
        if result[0].input.get(RegIndex::from(VRegId(i as u32))) {
            return Err(format!("use of uninitialized virtual register {i}"));
        }
    }

    Ok((result, order))
}

// The allocator can assign multiple hardware registers to the same virtual register.
// In order to do this safely, we need to split apart virtual registers into isolated
// "webs" -- effectively places where we could split the virtual register into different
// program variables.

// For the actual interference graph, we'll use both webs and hardware registers
// as nodes. The Node type below uses the first 64 indices as hardware registers,
// and web indices for the rest.

/// Index of interference graph vertex. Can be a web or a hardware register.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Node(u32);

impl Node {
    fn representative(mut self, merges: &[Node]) -> Node {
        while merges[self.index()] != self {
            self = merges[self.index()];
        }
        self
    }

    fn index(&self) -> usize {
        self.0 as usize
    }

    fn is_web(&self) -> bool {
        self.index() >= HW_REG_COUNT
    }

    fn from_web(id: usize) -> Self {
        Self((id + HW_REG_COUNT) as u32)
    }

    fn from_reg(reg: HWRegId) -> Self {
        Self(reg.index() as u32)
    }

    fn web(&self) -> Option<usize> {
        if self.is_web() {
            Some(self.index() - HW_REG_COUNT)
        } else {
            None
        }
    }

    fn hw(&self) -> Option<HWRegId> {
        if self.is_web() {
            None
        } else {
            Some(HWRegId(self.0 as u8))
        }
    }
}

impl Idx for Node {
    fn index(self) -> usize {
        self.0 as usize
    }

    fn new(index: usize) -> Self {
        Self(index as u32)
    }
}

/// The nodes that an instruction operates on.
struct InstrNodes {
    src: [Option<Node>; 3],
    dst: Option<Node>,
    fixed_source: u64,
}

// A segment starts at a definition, a root, or a join. It can extend
// through any number of blocks with a single predecessor.
#[derive(Clone, Copy)]
enum Origin {
    Entry,
    Definition(usize),
}

enum SegmentUse {
    LiveIn(usize),
    Read(usize, usize),
}

struct Segment {
    origin: Origin,
    uses: Vec<SegmentUse>,
    successors: Vec<usize>,
}

impl Segment {
    fn new(origin: Origin) -> Self {
        Self {
            origin,
            uses: Vec::new(),
            successors: Vec::new(),
        }
    }
}

fn build_segments(
    input: &RegisterAllocationInput,
    flows: &[BlockFlow],
    order: &[usize],
    alloc: &RegisterAllocator,
) -> Vec<Vec<Segment>> {
    // Argument and result registers already participate in ordinary coalescing.
    // Calls have implicit clobbers, not value definitions for these registers.
    let skip = alloc.gpr_pool | alloc.fpr_pool | alloc.call_clobbers | hwgpr(ee::Gpr::R0).mask();
    let track = |r: &RegIndex| r.index() >= HW_REG_COUNT || skip & (1 << r.index()) == 0;
    let count = input.vregs.len() + HW_REG_COUNT;
    let mut segments: Vec<Vec<Segment>> = Vec::from_fn(count, |_| Vec::new());

    // Keep definition numbering in block layout order, independent of traversal.
    let mut defs = vec![0; input.instructions.len()];
    for i in input.blocks.iter().flat_map(|b| b.instructions.clone()) {
        let op = &input.instructions[i];
        if let Some(reg) = op.dst.as_ref().and_then(RegIndex::from_ir).filter(track) {
            let list = &mut segments[reg.index()];
            defs[i] = list.len();
            list.push(Segment::new(Origin::Definition(i)));
        }
    }

    // Roots and joins need their own entry values. With one predecessor
    // we can just reuse its outgoing segments.
    let mut entries = Vec::from_fn(flows.len(), |_| Vec::new());
    for (i, flow) in flows.iter().enumerate() {
        if matches!(flow.entry, BlockEntry::Single(_)) {
            continue;
        }
        for reg in flow.input.iter_ones().filter(track) {
            let list = &mut segments[reg.index()];
            entries[i].push((reg, list.len()));
            list.push(Segment::new(Origin::Entry));
        }
    }

    let mut current = vec![0; count];
    for &i in order {
        let block = &input.blocks[i];
        for &(reg, segment) in &entries[i] {
            current[reg.index()] = segment;
            if reg.virt().is_some() {
                segments[reg.index()][segment]
                    .uses
                    .push(SegmentUse::LiveIn(i));
            }
        }
        for j in block.instructions.clone() {
            let op = &input.instructions[j];
            for (slot, src) in op.src.iter().enumerate() {
                if let Some(reg) = RegIndex::from_ir(src).filter(track) {
                    let segment = current[reg.index()];
                    segments[reg.index()][segment]
                        .uses
                        .push(SegmentUse::Read(j, slot));
                }
            }
            if let Some(reg) = op.dst.as_ref().and_then(RegIndex::from_ir).filter(track) {
                current[reg.index()] = defs[j];
            }
        }
        for &s in block.successors.iter() {
            match flows[s].entry {
                BlockEntry::Single(parent) if parent == i => {
                    for reg in flows[s].input.iter_ones().filter(track) {
                        entries[s].push((reg, current[reg.index()]));
                    }
                }
                BlockEntry::Join => {
                    // A join has a shared entry segment. Link all definitions
                    // arriving on its incoming edges, even from outside the
                    // traversal. Other slots in current belong to earlier blocks.
                    for &(reg, target) in &entries[s] {
                        if flows[i].input.get(reg) || flows[i].defs.get(reg) {
                            let segment = current[reg.index()];
                            segments[reg.index()][segment].successors.push(target);
                        }
                    }
                }
                _ => (),
            }
        }
    }
    segments
}

fn root(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

/// Start at real definitions. A join unites definitions that reach it,
/// but doesn't make a definition reach backwards into an incoming path.
fn webs(segments: &[Segment]) -> Vec<usize> {
    let mut parent: Vec<_> = (0..segments.len()).collect();
    let mut stack = Vec::new();
    for (i, segment) in segments.iter().enumerate() {
        if matches!(segment.origin, Origin::Definition(_)) {
            stack.push(i);
        }
    }
    while let Some(i) = stack.pop() {
        for &j in &segments[i].successors {
            let a = root(&mut parent, i);
            // Every successor is a block entry. Once reached, its
            // representative is always a definition.
            if parent[j] == j {
                parent[j] = a;
                stack.push(j);
            } else {
                let b = root(&mut parent, j);
                parent[b] = a;
            }
        }
    }
    for i in 0..parent.len() {
        parent[i] = root(&mut parent, i);
    }
    parent
}

struct NodeInfo {
    instructions: Vec<InstrNodes>,
    web_kinds: Vec<ir::RegKind>,
    entries: Vec<Vec<Node>>,
}

fn build_nodes(
    input: &RegisterAllocationInput,
    flows: &[BlockFlow],
    order: &[usize],
    alloc: &RegisterAllocator,
) -> NodeInfo {
    let segments = build_segments(input, flows, order, alloc);
    let mut instructions: Vec<_> = input
        .instructions
        .iter()
        .map(InstrNodes::from_hw_only)
        .collect();
    let mut entries: Vec<Vec<Node>> = Vec::from_fn(input.blocks.len(), |_| Vec::new());
    let mut web_kinds = Vec::new();

    for (r, list) in segments.iter().enumerate() {
        if list.is_empty() {
            continue;
        }
        let info = RegIndex(r).virt().map(|v| &input.vregs[v.index()]);
        let roots = if info.is_some_and(|v| v.single_web) {
            vec![0; list.len()]
        } else {
            webs(list)
        };

        let Some(info) = info else {
            for (i, segment) in list.iter().enumerate() {
                if matches!(list[roots[i]].origin, Origin::Entry) {
                    continue;
                }
                for usage in &segment.uses {
                    let &SegmentUse::Read(j, _) = usage else {
                        continue;
                    };
                    if matches!(
                        input.instructions[j].kind,
                        RaInstructionKind::Move(MovePolicy::Coalesce)
                    ) {
                        instructions[j].fixed_source = 1 << r;
                    }
                }
            }
            continue;
        };

        // Definitions precede entry segments in the list, so webs are
        // numbered in definition order even when traversal order differs.
        let mut nodes: Vec<Option<Node>> = vec![None; list.len()];
        for (i, segment) in list.iter().enumerate() {
            let slot = &mut nodes[roots[i]];
            let node = *slot.get_or_insert_with(|| {
                let node = Node::from_web(web_kinds.len());
                web_kinds.push(info.kind);
                node
            });
            if let Origin::Definition(j) = segment.origin {
                instructions[j].dst = Some(node);
            }
            for usage in &segment.uses {
                match *usage {
                    SegmentUse::LiveIn(block) => entries[block].push(node),
                    SegmentUse::Read(j, slot) => instructions[j].src[slot] = Some(node),
                }
            }
        }
    }
    NodeInfo {
        instructions,
        web_kinds,
        entries,
    }
}
impl InstrNodes {
    fn from_hw_only(op: &RaInstruction) -> Self {
        fn hardware_node(reg: &IrReg) -> Option<Node> {
            match reg {
                IrReg::Hreg(reg) => hw(reg).map(Node::from_reg),
                _ => None,
            }
        }
        let mut src = [None; 3];
        for (slot, reg) in op.src.iter().enumerate() {
            src[slot] = hardware_node(reg);
        }
        Self {
            src,
            dst: op.dst.as_ref().and_then(hardware_node),
            fixed_source: 0,
        }
    }
}

// One row per web. The first word holds forbidden hardware registers.
// The remaining words are symmetric edges between webs.
struct InterferenceGraph {
    rows: Vec<BitSet<Node>>,
}

impl InterferenceGraph {
    fn new(webs: usize) -> Self {
        Self {
            rows: Vec::from_fn(webs, |_| BitSet::new(HW_REG_COUNT + webs)),
        }
    }

    fn len(&self) -> usize {
        HW_REG_COUNT + self.rows.len()
    }

    fn add_def(&mut self, dst: Node, live: &BitSet<Node>, fixed_source: u64) {
        if let Some(w) = dst.web() {
            // A copy of a locally defined fixed register can share its
            // source, even while live. Other definitions still constrain it.
            self.rows[w].data[0] |= live.data[0] & !fixed_source;
        }
        for other in live.iter_ones() {
            if let Some(w) = other.web()
                && other != dst
            {
                self.rows[w].set(dst);
                if let Some(d) = dst.web() {
                    self.rows[d].set(other);
                }
            }
        }
    }
}

fn build_graph(
    alloc: &RegisterAllocator,
    nodes: &NodeInfo,
    input: &RegisterAllocationInput,
    block_flows: &[BlockFlow],
) -> InterferenceGraph {
    let mut graph = InterferenceGraph::new(nodes.web_kinds.len());
    let mut live = BitSet::<Node>::new(graph.len());

    for (i, block) in input.blocks.iter().enumerate() {
        let block_flow = &block_flows[i];
        live.clear_all();

        // iterate backward through instructions in the block to determine per-instruction
        // liveness.

        // hardware registers at the end are simple
        live.data[0] = block_flow.output.data[0];

        // union of successor live-in is our live-out
        for &s in block_flow.live_successors(block) {
            for &node in &nodes.entries[s] {
                live.set(node);
            }
        }

        for instr_idx in block.instructions.clone().rev() {
            let instr = &nodes.instructions[instr_idx];
            if let Some(dst) = instr.dst {
                graph.add_def(dst, &live, instr.fixed_source);
            }

            if let RaInstructionKind::Call { .. } = input.instructions[instr_idx].kind {
                for w in live.iter_ones().filter_map(|n| n.web()) {
                    graph.rows[w].data[0] |= alloc.call_clobbers;
                }
                live.data[0] &= !alloc.call_clobbers;
            }

            if let Some(dst) = instr.dst {
                live.clear(dst);
            }

            for src in instr.src.into_iter().flatten() {
                live.set(src);
            }
            if let RaInstructionKind::Call { args } = input.instructions[instr_idx].kind {
                live.data[0] |= alloc.call_inputs[args as usize];
            }
        }
    }

    graph
}

fn active_web(node: Node, merges: &[Node]) -> bool {
    node.is_web() && merges[node.index()] == node
}

fn kind(node: Node, web_kinds: &[ir::RegKind]) -> ir::RegKind {
    if let Some(web) = node.web() {
        web_kinds[web]
    } else {
        if node.index() < ee::Gpr::COUNT {
            ir::RegKind::Gpr
        } else {
            ir::RegKind::Fpr
        }
    }
}

/// Try to replace src with dst.
fn try_merge(
    src: Node,
    dst: Node,
    graph: &mut InterferenceGraph,
    merges: &mut [Node],
    web_kinds: &[ir::RegKind],
) -> bool {
    if !active_web(src, merges)
        || dst == Node::from_reg(hwgpr(ee::Gpr::R0))
        || src == dst
        || merges[dst.index()] != dst
        || kind(src, web_kinds) != kind(dst, web_kinds)
    {
        return false;
    }

    let w = src.web().unwrap();
    if graph.rows[w].get(dst) {
        return false;
    }

    let mut edges = std::mem::replace(&mut graph.rows[w], BitSet::new(0));
    if let Some(d) = dst.web() {
        graph.rows[d].set_bits(&edges);
    }
    edges.data[0] = 0;
    for n in edges.iter_ones() {
        let row = &mut graph.rows[n.web().unwrap()];
        row.clear(src);
        row.set(dst);
    }
    merges[src.index()] = dst;

    true
}

fn coalesce(
    input: &RegisterAllocationInput,
    nodes: &NodeInfo,
    graph: &mut InterferenceGraph,
    retry: bool,
) -> Vec<Node> {
    let mut merges: Vec<_> = (0..graph.len()).map(Node::new).collect();
    // After spilling, give moves simplified by the first pass another chance.
    let passes = if retry { 2 } else { 1 };
    for pass in 0..passes {
        let previous = (pass > 0).then(|| merges.clone());
        let resolve = |n: Node| previous.as_ref().map_or(n, |m| m[n.index()]);
        for (instr, node_instr) in input.instructions.iter().zip(nodes.instructions.iter()) {
            if !matches!(instr.kind, RaInstructionKind::Move(MovePolicy::Coalesce)) {
                continue;
            }

            // Registers outside the allocator's register files have no graph node.
            let (Some(src), Some(dst)) = (node_instr.src[0], node_instr.dst) else {
                continue;
            };
            let s = resolve(src);
            let d = resolve(dst);

            let (src, dst) = if s.is_web() { (s, d) } else { (d, s) };
            try_merge(src, dst, graph, &mut merges, &nodes.web_kinds);
        }
    }
    merges
}

fn degree(
    node: Node,
    graph: &InterferenceGraph,
    nodes: &NodeInfo,
    alloc: &RegisterAllocator,
) -> u32 {
    let words = &graph.rows[node.web().unwrap()].data;
    let physical: u32 = (words[0] & alloc.pool(kind(node, &nodes.web_kinds))).count_ones();
    physical + words[1..].iter().map(|x| x.count_ones()).sum::<u32>()
}

pub enum Allocation {
    Done(RegisterAllocation),
    Spill(Vec<Spill>),
}

/// Stack accesses for one instruction, in operand order.
#[derive(Default)]
pub struct Spill {
    pub loads: Vec<(VRegId, u32)>,
    pub store: Option<(VRegId, u32)>,
    pub eliminate: bool,
}

fn plan_spills(input: &RegisterAllocationInput, nodes: &NodeInfo, merges: &[Node]) -> Vec<Spill> {
    // Assign slots to uncolored webs in order of first use.
    let mut slots = vec![None; nodes.web_kinds.len()];
    let mut next_slot = 0;
    let mut access = |reg: &IrReg, node: Option<Node>| {
        let IrReg::VReg(id) = reg else { return None };
        let web = node?.representative(merges).web()?;
        let slot = slots[web].get_or_insert_with(|| {
            let slot = next_slot;
            next_slot += 1;
            slot
        });
        Some((*id, *slot))
    };

    let mut plan = Vec::with_capacity(input.instructions.len());
    for (op, info) in input.instructions.iter().zip(&nodes.instructions) {
        let mut spill = Spill::default();
        for (src, node) in op.src.iter().zip(info.src) {
            if let Some(load) = access(src, node)
                && !spill.loads.contains(&load)
            {
                spill.loads.push(load);
            }
        }
        spill.store = op.dst.as_ref().and_then(|dst| access(dst, info.dst));
        // A coalesced copy within a spilled web already shares its stack slot.
        if matches!(op.kind, RaInstructionKind::Move(MovePolicy::Coalesce))
            && let Some((_, dst)) = spill.store
            && spill.loads.first().is_some_and(|&(_, src)| src == dst)
        {
            spill.eliminate = true;
        }
        plan.push(spill);
    }
    plan
}

fn color(
    graph: &mut InterferenceGraph,
    merges: &mut [Node],
    nodes: &NodeInfo,
    alloc: &RegisterAllocator,
) -> bool {
    let mut success = true;
    let mut web_order = Vec::new();

    // coloring order
    for w in HW_REG_COUNT..graph.len() {
        let node = Node(w as u32);
        if active_web(node, merges) {
            web_order.push((std::cmp::Reverse(degree(node, graph, nodes, alloc)), node));
        }
    }
    web_order.sort();

    for (_, node) in web_order {
        let k = kind(node, &nodes.web_kinds);
        let pool = alloc.pool(k);
        let blocked = graph.rows[node.web().unwrap()].data[0] & pool;
        let free = pool & !blocked;
        if free == 0 {
            success = false;
            continue;
        }
        let reg = alloc
            .order(k)
            .iter()
            .find(|r| (free & r.mask()) != 0)
            .unwrap();
        let assigned = try_merge(node, Node::from_reg(*reg), graph, merges, &nodes.web_kinds);
        assert!(assigned);
    }

    success
}

fn web_to_reg(mut web: Node, merges: &mut [Node]) -> HWRegId {
    let p = web.representative(merges);
    let reg = p.hw().expect("uncolored web");

    while web.is_web() {
        let old = merges[web.index()];
        merges[web.index()] = p;
        web = old;
    }

    reg
}

fn ir_to_final(ir: &IrReg, node: Option<Node>, merges: &mut [Node]) -> Option<ee::Register> {
    match ir {
        IrReg::Hreg(reg) => Some(reg.clone()),
        IrReg::VReg(_) => Some(web_to_reg(node.unwrap(), merges).ee()),
        IrReg::None => None,
    }
}

pub fn allocate_registers(
    input: &RegisterAllocationInput,
    alloc: &RegisterAllocator,
    retry: bool,
) -> Result<Allocation, String> {
    if input.instructions.is_empty() && input.blocks.is_empty() {
        return Ok(Allocation::Done(RegisterAllocation::default()));
    }
    let (block_flow, order) = block_liveness(input, alloc)?;
    let nodes = build_nodes(input, &block_flow, &order, alloc);
    let mut graph = build_graph(alloc, &nodes, input, &block_flow);
    let mut merges = coalesce(input, &nodes, &mut graph, retry);
    if !color(&mut graph, &mut merges, &nodes, alloc) {
        return Ok(Allocation::Spill(plan_spills(input, &nodes, &merges)));
    }

    let mut used = 0;
    let mut output = Vec::with_capacity(input.instructions.len());
    for (instr, slots) in input.instructions.iter().zip(&nodes.instructions) {
        let mut src = ArrayVec::new();
        for (operand, node) in instr.src.iter().zip(slots.src) {
            src.push(ir_to_final(operand, node, &mut merges));
        }
        let dst = instr
            .dst
            .as_ref()
            .and_then(|x| ir_to_final(x, slots.dst, &mut merges));
        let eliminated = matches!(
            instr.kind,
            RaInstructionKind::Move(MovePolicy::Coalesce | MovePolicy::NoCoalesce)
        ) && src[0] == dst;
        // only writes to saved registers count -- some function snapshot them and don't
        // have them backed up.
        if !eliminated && let Some(reg) = dst.as_ref().and_then(hw) {
            used |= reg.mask();
        }
        output.push(RaInstructionOut {
            src,
            dst,
            eliminated,
        });
    }
    Ok(Allocation::Done(RegisterAllocation {
        instructions: output,
        saved: used & alloc.saved,
    }))
}
