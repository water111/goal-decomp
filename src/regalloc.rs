//! This file implements register allocation, mapping virtual registers
//! in the IR to physical registers on hardware.
//! The user provides the set of registers that can be used for allocation
//! (since I suspect this was a per-function option in some cases),
//! and metadata about the register use of each instruction.

use crate::{
    containers::{ArrayVec, BitSet, Idx},
    ee::{self, fprr, gprr},
    ir::{self, IrReg, VRegDef, VRegId},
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
    /// Even without coalescing, omit a move if both registers end up the same.
    Copy { coalesce: bool },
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

/// User-provided input for register allocation.
/// Unreachable blocks should still be in the block list,
/// but should have no successors.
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
    arg_masks: Vec<u64>,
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
    // note: currently includes registers like r0, sp, fp, which don't participate
    // in coloring. I believe it's harmless though.
    match reg {
        ee::Register::Gpr(x) => Some(HWRegId(x.index())),
        ee::Register::Fpr(x) => Some(HWRegId(x.index() + 32)),
        _ => None,
    }
}

impl RegisterAllocator {
    /// Create an allocator for the given register selection.
    pub fn new(bank: &RegBank) -> Self {
        fn to_hw(a: &Vec<ee::Register>) -> Vec<HWRegId> {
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

        let mut arg_mask: u64 = 0;
        let mut arg_masks: Vec<u64> = vec![0u64];
        for reg in ir::ARG_REGS {
            arg_mask |= hwgpr(reg).mask();
            arg_masks.push(arg_mask);
        }

        Self {
            gpr_alloc_order,
            fpr_alloc_order,
            gpr_pool,
            fpr_pool,
            call_clobbers: default_call_clobbers(),
            saved: regs_mask(&gpr_saved) | regs_mask(&fpr_saved),
            arg_masks,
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

/// Get the mask of call clobbers.
fn default_call_clobbers() -> u64 {
    use ee::Gpr as G;

    // TODO: missing at??
    #[rustfmt::skip]
    const GPR_CLOBBER: [G; 9] = [
        G::V0, G::V1,
        G::T4, G::T5, G::T6, G::T7, G::T8, G::T9, G::RA,
    ];

    let gpr_clobber = GPR_CLOBBER
        .into_iter()
        .chain(ir::ARG_REGS)
        .fold(0u64, |mask, reg| mask | hwgpr(reg).mask());
    let fpr_clobber = ![20, 22, 24, 26, 28, 30]
        .into_iter()
        .fold(0u32, |mask, i| mask | (1u32 << i));

    gpr_clobber | ((fpr_clobber as u64) << 32)
}

/// Get the default allocation preferences.
pub fn default_regmap() -> RegBank {
    use ee::Gpr as G;

    #[rustfmt::skip]
    const GPR_TEMP: [G; 16] = [
        G::V1,
        G::A0, G::A1, G::A2, G::A3, G::T0, G::T1, G::T2, G::T3,
        G::T4, G::T5, G::T6, G::T7, G::T8, G::T9, G::V0,
    ];

    const GPR_SAVED: [G; 7] = [G::GP, G::S5, G::S4, G::S3, G::S2, G::S1, G::S0];

    RegBank {
        gpr_temp: GPR_TEMP.map(gprr).to_vec(),
        gpr_saved: GPR_SAVED.map(gprr).to_vec(),
        fpr_temp: (0..20).map(|x| fprr(x as u8)).collect(),
        fpr_saved: (20..=30).rev().step_by(2).map(|x| fprr(x as u8)).collect(),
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
        self.0 as usize
    }

    fn new(index: usize) -> Self {
        Self(index)
    }
}

// This first section is determining which registers are alive at each point.
// To avoid storing bitmasks per instruction, we store this information per block.
// The per-instruction values can be built when needed.

/// Liveness information for a block, indexed by register indexing.
struct BlockFlow {
    /// live-in registers used by the block
    uses: BitSet<RegIndex>,
    /// registers defined by the block
    defs: BitSet<RegIndex>,
    /// registers live at the start of the block
    input: BitSet<RegIndex>,
    /// registers live at the end of the block
    output: BitSet<RegIndex>,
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

/// Compute liveness information per block.
fn block_liveness(
    input: &RegisterAllocationInput,
    alloc: &RegisterAllocator,
) -> Result<Vec<BlockFlow>, String> {
    let reg_count = input.vregs.len() + HW_REG_COUNT;

    // Start with empty liveness sets for every block.
    let mut result: Vec<BlockFlow> = Vec::from_fn(input.blocks.len(), |_| BlockFlow {
        uses: BitSet::new(reg_count),
        defs: BitSet::new(reg_count),
        input: BitSet::new(reg_count),
        output: BitSet::new(reg_count),
    });

    // first pass, set per-block use and def.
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

            match instr.kind {
                RaInstructionKind::Call { args } => {
                    // use args, define clobbers
                    flow.uses.data[0] |= alloc.arg_masks[args as usize] & !flow.defs.data[0];
                    flow.defs.data[0] |= alloc.call_clobbers;
                }
                _ => (),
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
            // this block's new live out is its successor's live-in:
            out.clear_all();
            for &s in block.successors.iter() {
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
    for (i, vreg) in input.vregs.iter().enumerate() {
        if result[0].input.get(RegIndex::from(VRegId(i as u32))) {
            return Err(format!(
                "Use of unitialized variable {} - {}",
                i, vreg.debug_name
            ));
        }
    }

    Ok(result)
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
    fn index(&self) -> usize {
        self.0 as usize
    }

    fn is_web(&self) -> bool {
        return self.0 as usize >= HW_REG_COUNT;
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
}

// Segments to find webs.
// We'll build a graph of segments.
// Each vertex is a segment: a group of uses of the same value
// within the same block, and the definition (a defining instruction, or live-in to the block)
// Edges follow these values across control flow.
// Finding connected components of this segment graph will give us webs.
// The algorithm here is chosen to be both sane and produce web
// ordering consistent with the compile code.

/// Reference to a specific vreg read: the instruction and src slot
struct RegisterRead {
    instr_idx: usize,
    slot: usize,
}

/// A segment is a fragment of a vreg's def-use chain within a block
/// It contains the definition, and all uses within the block.
struct Segment {
    /// instruction index of definition, or None if defined outside the block.
    definition: Option<usize>,
    /// reads within the block
    reads: Vec<RegisterRead>,
    /// indices of connected segments in this vreg's graph, in other blocks
    /// (or this block, if there's a self-loop)
    neighbors: Vec<usize>,
}

/// The segment associated with vreg on entry to a block
struct BlockEntry {
    vreg: VRegId,
    /// local index in this vreg's segment graph
    segment: usize,
}

struct SegmentGraph {
    /// Per-vreg segment graphs. All segment indices are local to that vreg.
    segments: Vec<Vec<Segment>>,
    /// per-instruction, local segment index within the destination vreg.
    definitions: Vec<Option<usize>>,
    /// live-in vregs/segments
    block_entries: Vec<Vec<BlockEntry>>,
}

/// Create the graph without adding any edges or reads yet.
fn build_segments(input: &RegisterAllocationInput, flows: &[BlockFlow]) -> SegmentGraph {
    let mut block_entries: Vec<Vec<BlockEntry>> = Vec::new();
    block_entries.resize_with(input.blocks.len(), Vec::new);

    let mut segments: Vec<Vec<Segment>> = Vec::new();
    segments.resize_with(input.vregs.len(), Vec::new);
    let mut graph = SegmentGraph {
        segments,
        definitions: vec![None; input.instructions.len()],
        block_entries,
    };

    // insert segments for each definition, in instruction order.
    for (instr_idx, op) in input.instructions.iter().enumerate() {
        if let Some(IrReg::VReg(vreg)) = op.dst {
            let segments = &mut graph.segments[vreg.index()];
            let segment = segments.len();
            segments.push(Segment {
                definition: Some(instr_idx),
                reads: Vec::new(),
                neighbors: Vec::new(),
            });
            graph.definitions[instr_idx] = Some(segment);
        }
    }

    // insert segments for block entries.
    for (block, flow) in flows.iter().enumerate() {
        for vreg in flow.input.iter_ones().filter_map(|reg| reg.virt()) {
            let segments = &mut graph.segments[vreg.index()];
            let segment = segments.len();
            graph.block_entries[block].push(BlockEntry { vreg, segment });
            segments.push(Segment {
                definition: None,
                reads: Vec::new(),
                neighbors: Vec::new(),
            });
        }
    }

    graph
}

/// Mark segment a and b as connected.
fn connect_segments(segments: &mut [Segment], a: usize, b: usize) {
    if a != b {
        segments[a].neighbors.push(b);
        segments[b].neighbors.push(a);
    }
}

/// Add edges to graph to represent definitions/uses crossing control flow,
/// add reads to segments
fn connect_def_uses(graph: &mut SegmentGraph, input: &RegisterAllocationInput) {
    // Iterate through instructions, propagating which segment is held by each
    // vreg at each point.

    let mut current: Vec<Option<usize>> = vec![None; input.vregs.len()];

    // loop over blocks
    for (block_index, block) in input.blocks.iter().enumerate() {
        // initialize to block entry segments
        for entry in &graph.block_entries[block_index] {
            current[entry.vreg.index()] = Some(entry.segment);
        }
        // loop over instructions, filling out reads, updating current.
        for instr_idx in block.instructions.clone() {
            let op = &input.instructions[instr_idx];
            for (slot, reg) in op.src.iter().enumerate() {
                if let IrReg::VReg(vreg) = reg {
                    let segment = current[vreg.index()].unwrap();
                    graph.segments[vreg.index()][segment]
                        .reads
                        .push(RegisterRead { instr_idx, slot });
                }
            }
            if let Some(IrReg::VReg(vreg)) = op.dst {
                current[vreg.index()] = graph.definitions[instr_idx];
            }
        }

        // connect to successors
        for &successor in block.successors.iter() {
            for entry in &graph.block_entries[successor] {
                connect_segments(
                    &mut graph.segments[entry.vreg.index()],
                    current[entry.vreg.index()].unwrap(),
                    entry.segment,
                );
            }
        }
    }
}

/// Output of assign_nodes - instructions in terms of nodes and web info
struct NodeInfo {
    instructions: Vec<InstrNodes>,
    web_kinds: Vec<ir::RegKind>,
    entries: Vec<Vec<Node>>,
}

/// Assign instructions using this segment to the given node.
fn assign_segment(segment: &Segment, node: Node, instructions: &mut [InstrNodes]) {
    if let Some(instr_idx) = segment.definition {
        instructions[instr_idx].dst = Some(node);
    }
    for read in &segment.reads {
        instructions[read.instr_idx].src[read.slot] = Some(node);
    }
}

/// Construct webs, create instructions in terms of nodes.
fn assign_nodes(graph: &SegmentGraph, input: &RegisterAllocationInput) -> NodeInfo {
    let mut result = NodeInfo {
        // start with only hw regs filled out.
        instructions: input
            .instructions
            .iter()
            .map(InstrNodes::from_hw_only)
            .collect(),
        web_kinds: Vec::new(),
        entries: Vec::with_capacity(input.blocks.len()),
    };

    // Per-vreg segment -> node mapping, also used to fill out block entries.
    let mut assigned: Vec<Vec<Option<Node>>> = graph
        .segments
        .iter()
        .map(|segments| vec![None; segments.len()])
        .collect();

    // dfs stack - holds vreg-local segment index.
    let mut stack: Vec<usize> = Vec::new();

    // loop over each vreg, then segments within the vreg
    for (vreg, segments) in graph.segments.iter().enumerate() {
        let assigned = &mut assigned[vreg];
        if segments.is_empty() {
            continue;
        }

        // If the user requested a single web, just create one web
        // and assign to all segments for the vreg.
        if input.vregs[vreg].single_web {
            let node = Node::from_web(result.web_kinds.len());
            result.web_kinds.push(input.vregs[vreg].kind);
            assigned.fill(Some(node));
            for segment in segments {
                assign_segment(segment, node, &mut result.instructions);
            }
            continue;
        }

        // loop over all segments, if we haven't seen this yet do DFS
        // to find connected components and assign them all a new web.
        for seed in 0..segments.len() {
            if assigned[seed].is_some() {
                // already assigned during DFS.
                continue;
            }
            let node = Node::from_web(result.web_kinds.len());
            result.web_kinds.push(input.vregs[vreg].kind);
            assigned[seed] = Some(node);
            stack.push(seed);

            // follow graph to assign webs
            while let Some(segment) = stack.pop() {
                let segment = &segments[segment];
                assign_segment(segment, node, &mut result.instructions);
                for &neighbor in &segment.neighbors {
                    if assigned[neighbor].is_none() {
                        assigned[neighbor] = Some(node);
                        stack.push(neighbor);
                    }
                }
            }
        }
    }
    for entries in &graph.block_entries {
        result.entries.push(
            entries
                .iter()
                .map(|entry| assigned[entry.vreg.index()][entry.segment].unwrap())
                .collect(),
        );
    }
    result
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
        }
    }
}

/// Discover connected def/use components and assign their final graph IDs.
fn build_nodes(input: &RegisterAllocationInput, flows: &[BlockFlow]) -> NodeInfo {
    let mut graph = build_segments(input, flows);
    connect_def_uses(&mut graph, input);
    assign_nodes(&graph, input)
}

struct InterferenceGraph {
    rows: Vec<BitSet<Node>>,
}

impl InterferenceGraph {
    fn new(count: usize) -> Self {
        let mut rows: Vec<BitSet<Node>> = Vec::new();
        rows.resize_with(count, || BitSet::new(count));
        InterferenceGraph { rows }
    }

    fn add_edge(&mut self, a: Node, b: Node) {
        if a != b {
            self.rows[a.index()].set(b);
            self.rows[b.index()].set(a);
        }
    }

    fn len(&self) -> usize {
        self.rows.len()
    }
}

fn add_call_clobbers(graph: &mut InterferenceGraph, clobbers: u64, live: &mut BitSet<Node>) {
    // first part, adding the edges
    for x in live.iter_ones() {
        for i in 0..64 {
            if (clobbers & (1u64 << i)) != 0 {
                graph.add_edge(x, Node::from_reg(HWRegId(i as u8)));
            }
        }
    }

    // remove call clobbers
    live.data[0] &= !clobbers;
}

fn build_graph(
    alloc: &RegisterAllocator,
    nodes: &NodeInfo,
    input: &RegisterAllocationInput,
    block_flows: &[BlockFlow],
) -> InterferenceGraph {
    let mut graph = InterferenceGraph::new(nodes.web_kinds.len() + HW_REG_COUNT);
    let mut live = BitSet::<Node>::new(graph.len());

    for (i, block) in input.blocks.iter().enumerate() {
        let block_flow = &block_flows[i];
        live.clear_all();

        // iterate backward through instructions in the block to determine per-instruction
        // liveness.

        // hardware registers at the end are simple
        live.data[0] = block_flow.output.data[0];

        // union of successor live-in is our live-out
        for &s in block.successors.iter() {
            for &node in &nodes.entries[s] {
                live.set(node);
            }
        }

        for instr_idx in block.instructions.clone().rev() {
            let instr = &nodes.instructions[instr_idx];
            if let Some(dst) = instr.dst {
                for live_node in live.iter_ones() {
                    graph.add_edge(dst, live_node);
                }
            }

            // call clobbers
            match input.instructions[instr_idx].kind {
                RaInstructionKind::Call { .. } => {
                    add_call_clobbers(&mut graph, alloc.call_clobbers, &mut live);
                }
                _ => (),
            }

            if let Some(dst) = instr.dst {
                live.clear(dst);
            }

            for src in instr.src {
                if let Some(src) = src {
                    live.set(src);
                }
            }

            match input.instructions[instr_idx].kind {
                RaInstructionKind::Call { args } => {
                    live.data[0] |= alloc.arg_masks[args as usize];
                }
                _ => (),
            }
        }
    }

    graph
}

fn active_web(node: Node, merges: &Vec<Node>) -> bool {
    node.is_web() && merges[node.index()] == node
}

fn kind(node: Node, web_kinds: &Vec<ir::RegKind>) -> ir::RegKind {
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
    merges: &mut Vec<Node>,
    web_kinds: &Vec<ir::RegKind>,
    alloc: &RegisterAllocator,
    scratch: &mut BitSet<Node>,
) -> bool {
    let src_kind = kind(src, web_kinds);
    let dst_kind = kind(dst, web_kinds);
    if !active_web(src, merges)  // src must be virtual reg.
    || src == dst  // already the same
    || merges[dst.index()] != dst
    || src_kind != dst_kind
    // same register file.
    {
        return false;
    }

    if let Some(dst_hw) = dst.hw() {
        if alloc.pool(src_kind) & dst_hw.mask() == 0 {
            return false;
        }
    }

    if graph.rows[src.index()].get(dst) {
        return false;
    }

    // update the graph
    scratch.copy_from(&graph.rows[src.index()]);
    graph.rows[src.index()].clear_all();

    for n in scratch.iter_ones() {
        graph.rows[n.index()].clear(src);
        graph.rows[n.index()].set(dst);
    }

    graph.rows[dst.index()].set_bits(&scratch);
    merges[src.index()] = dst;

    true
}

fn coalesce(
    input: &RegisterAllocationInput,
    nodes: &NodeInfo,
    graph: &mut InterferenceGraph,
    alloc: &RegisterAllocator,
) -> Vec<Node> {
    let mut merges: Vec<Node> = Vec::new();
    for i in 0..(64 + nodes.web_kinds.len()) {
        merges.push(Node(i as u32));
    }

    let mut scratch = BitSet::<Node>::new(merges.len());

    for (instr, node_instr) in input.instructions.iter().zip(nodes.instructions.iter()) {
        if !matches!(instr.kind, RaInstructionKind::Copy { coalesce: true }) {
            continue;
        }

        let s = node_instr.src[0].unwrap();
        let d = node_instr.dst.unwrap();

        if s.is_web() {
            try_merge(
                s,
                d,
                graph,
                &mut merges,
                &nodes.web_kinds,
                alloc,
                &mut scratch,
            );
        } else {
            try_merge(
                d,
                s,
                graph,
                &mut merges,
                &nodes.web_kinds,
                alloc,
                &mut scratch,
            );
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
    let words = &graph.rows[node.index()].data;
    let physical: u32 = (words[0] & alloc.pool(kind(node, &nodes.web_kinds))).count_ones();
    physical + words[1..].iter().map(|x| x.count_ones()).sum::<u32>()
}

fn color(
    graph: &mut InterferenceGraph,
    merges: &mut Vec<Node>,
    nodes: &NodeInfo,
    alloc: &RegisterAllocator,
) -> Result<(), String> {
    let mut web_order = Vec::new();
    let mut scratch = BitSet::<Node>::new(merges.len());

    // coloring order
    for w in HW_REG_COUNT..graph.len() {
        let node = Node(w as u32);
        if active_web(node, &merges) {
            web_order.push((std::cmp::Reverse(degree(node, graph, nodes, alloc)), node));
        }
    }
    web_order.sort();

    for (_, node) in web_order {
        let k = kind(node, &nodes.web_kinds);
        let pool = alloc.pool(k);
        let blocked = graph.rows[node.index()].data[0] & pool;
        let free = pool & !blocked;
        if free == 0 {
            return Err("failed".to_owned());
        }
        let reg = alloc
            .order(k)
            .iter()
            .find(|r| (free & r.mask()) != 0)
            .unwrap();
        let assigned = try_merge(
            node,
            Node::from_reg(*reg),
            graph,
            merges,
            &nodes.web_kinds,
            alloc,
            &mut scratch,
        );
        assert!(assigned);
    }

    Ok(())
}

fn web_to_reg(mut web: Node, merges: &mut [Node]) -> HWRegId {
    let mut p = web;
    let reg = loop {
        match p.hw() {
            Some(reg) => break reg,
            None => (),
        }
        let next = merges[p.index()];
        assert!(next != p);
        p = next;
    };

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
) -> Result<RegisterAllocation, String> {
    if input.instructions.is_empty() && input.blocks.is_empty() {
        return Ok(RegisterAllocation::default());
    }
    let block_flow = block_liveness(input, alloc)?;
    let nodes = build_nodes(input, &block_flow);
    let mut graph = build_graph(alloc, &nodes, input, &block_flow);
    let mut merges = coalesce(input, &nodes, &mut graph, alloc);
    color(&mut graph, &mut merges, &nodes, alloc)?;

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
        let eliminated = matches!(instr.kind, RaInstructionKind::Copy { .. }) && (src[0] == dst);
        if !eliminated {
            for reg in src.iter().chain([&dst]).flatten().filter_map(hw) {
                used |= reg.mask();
            }
        }
        output.push(RaInstructionOut {
            src,
            dst,
            eliminated,
        });
    }
    Ok(RegisterAllocation {
        instructions: output,
        saved: used & alloc.saved,
    })
}
