//! This file implements register allocation, mapping virtual registers
//! in the IR to physical registers on hardware.
//! The user provides the set of registers that can be used for allocation
//! (since I suspect this was a per-function option in some cases),
//! and metadata about the register use of each instruction.

use crate::{
    RegKind,
    containers::{ArrayVec, BitSet, Idx, UnionFind},
    ee::{self, fprr, gprr},
    ir::{self, IrReg, VRegDef, VRegId},
};
use std::ops::Range;

/// User-provided register allocation preference order.
struct RegBank {
    gpr_temp: Vec<ee::Register>,
    gpr_saved: Vec<ee::Register>,
    fpr_temp: Vec<ee::Register>,
    fpr_saved: Vec<ee::Register>,
}

/// Instruction kinds
enum RaInstructionKind {
    Normal,
    /// Move between register of the same class, can be omitted if
    /// the source and destination are the same.
    Copy,
    /// Function call with given argument count.
    Call {
        args: u8,
    },
}

/// The metadata about an instruction needed for register allocation
struct RaInstruction {
    src: ArrayVec<IrReg, 3>,
    dst: Option<IrReg>,
    kind: RaInstructionKind,
}

struct RaInstructionOut {
    src: ArrayVec<ee::Register, 3>,
    dst: Option<ee::Register>,
    eliminated: bool,
}

/// Basic block of instructions - a "straight line" of instructions without
/// any entering/exiting branches, excluding the start/end of the block.
struct BasicBlock {
    instructions: Range<usize>,
    successors: ArrayVec<usize, 2>,
}

/// User-provided input for register allocation.
struct RegisterAllocationInput<'a> {
    instructions: &'a [RaInstruction],
    vregs: &'a [VRegDef],
    blocks: &'a [BasicBlock],
}

/// Precomputed register metadata usable across different functions.
struct RegisterAllocator {
    gpr_alloc_order: Vec<HWRegId>,
    fpr_alloc_order: Vec<HWRegId>,
    gpr_pool: u64,
    fpr_pool: u64,
    call_clobbers: u64,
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
        for i in 0..8 {
            arg_mask |= hwgpr(ee::Gpr::A0).mask() << i;
            arg_masks.push(arg_mask);
        }

        Self {
            gpr_alloc_order,
            fpr_alloc_order,
            gpr_pool,
            fpr_pool,
            call_clobbers: default_call_clobbers(),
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
    const GPR_CLOBBER: [G; 17] = [
        G::V0, G::V1,
        G::A0, G::A1, G::A2, G::A3, G::T0, G::T1, G::T2, G::T3,
        G::T4, G::T5, G::T6, G::T7, G::T8, G::T9, G::RA,
    ];

    let gpr_clobber = GPR_CLOBBER
        .into_iter()
        .fold(0u64, |mask, reg| mask | hwgpr(reg).mask());
    let fpr_clobber = ![20, 22, 24, 26, 28, 30]
        .into_iter()
        .fold(0u32, |mask, i| mask | (1u32 << i));

    gpr_clobber | ((fpr_clobber as u64) << 32)
}

/// Get the default allocation preferences.
fn default_regmap() -> RegBank {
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

// The first section is determining which registers are alive at each point.
// To avoid storing bitmasks per instruction, we store sets per block.
// The per-instruction values can be built when needed.

// The current implementation here is a little odd in how it handles
// unreachable blocks. I believe there could be a simpler way to handle
// unreachable code.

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
    /// If the block can be reached by normal control flow.
    reachable: bool,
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

    // initialize all as unreachable and empty
    let mut result: Vec<BlockFlow> = Vec::from_fn(input.blocks.len(), |_| BlockFlow {
        uses: BitSet::new(reg_count),
        defs: BitSet::new(reg_count),
        input: BitSet::new(reg_count),
        output: BitSet::new(reg_count),
        reachable: false,
    });

    // DFS from the first block to find all reachable blocks.
    assert!(!input.blocks.is_empty());
    result[0].reachable = true;
    let mut stack: Vec<usize> = vec![0];
    while let Some(i) = stack.pop() {
        for &s in input.blocks[i].successors.iter() {
            if !result[s].reachable {
                result[s].reachable = true;
                stack.push(s);
            }
        }
    }

    // first pass, set per-block use and def.
    // a block "uses" a register if the register's value from outside
    // the block is read.
    // use is set for registers read before definition,
    // def is set for all registers written.
    // TODO: I suspect this can run on all blocks, not just reachable.
    for (block, flow) in input.blocks.iter().zip(result.iter_mut()) {
        if !flow.reachable {
            continue;
        }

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
            if !result[i].reachable {
                continue;
            }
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

// The register allocator detects when a virtual register can
// be split into separate "webs", which might get separate physical register
// assignments.

// To compute webs, we create a "piece" each time a register
// is written, and for live-in registers,
// then follow def-use chains to merge pieces together where values must be shared, using
// union-find.

// While this approach is standard, I am not sure what the original compiler did here.
// The original result seems to have webs ordered by vregs first, then by instruction position,
// which implies that it might have run a web-finding algorithm per vreg, rather than union-find.
// Union-find might have left ordering in a weirder order. (I'm glad they didn't do this!!)

// The Piece index is for each piece in the union-find. This is not web index,
// multiple pieces will map to the same web.

#[derive(Clone, Copy, PartialEq, Eq)]
struct Piece(u32);

impl Idx for Piece {
    fn index(self) -> usize {
        self.0 as usize
    }

    fn new(index: usize) -> Self {
        Self(index as u32)
    }
}

/// Per-instruction src/dst for pieces.
#[derive(Default)]
struct InstrPieces {
    src: [Option<Piece>; 3],
    dst: Option<Piece>,
}

/// Piece created by setting a vreg at instr_idx
struct DefPiece {
    piece: Piece,
    vreg: VRegId,
    instr_idx: usize,
}

/// Piece created by a vreg being live-in to a block.
struct BlockEntryPiece {
    piece: Piece,
    vreg: VRegId,
}

/// Representation of the function using pieces
struct PieceInfo {
    instructions: Vec<InstrPieces>,
    defs: Vec<DefPiece>,
    // single vector for all blocks, entry_ranges stores the range
    // of entry for each basic block.
    entries: Vec<BlockEntryPiece>,
    entry_ranges: Vec<Range<usize>>,
    uf: UnionFind<Piece>,
}

/// First part of webs - re-write in terms of pieces and add to union-find.
fn build_pieces(input: &RegisterAllocationInput, block_flow: &[BlockFlow]) -> PieceInfo {
    let mut instr_pieces: Vec<InstrPieces> = Vec::new();
    instr_pieces.resize_with(input.instructions.len(), InstrPieces::default);

    let mut defs: Vec<DefPiece> = Vec::new();
    let mut uf = UnionFind::<Piece>::new();

    // create pieces for each virtual register write, filling out instr.dst's
    for (instr_idx, instr) in input.instructions.iter().enumerate() {
        if let Some(IrReg::VReg(dst)) = instr.dst {
            let piece = uf.new_piece();
            instr_pieces[instr_idx].dst = Some(piece);
            defs.push(DefPiece {
                piece,
                vreg: dst,
                instr_idx,
            });
        }
    }

    let mut entry_ranges: Vec<Range<usize>> = vec![0..0; input.blocks.len()];
    let mut entries: Vec<BlockEntryPiece> = Vec::new();

    // also create a piece for virtual registers live-in to each block,
    // fill out entries
    for (i, block_flow) in block_flow.iter().enumerate() {
        if !block_flow.reachable {
            continue;
        }
        let start = entries.len();
        for x in block_flow.input.iter_ones() {
            if let Some(vreg) = x.virt() {
                entries.push(BlockEntryPiece {
                    vreg,
                    piece: uf.new_piece(),
                });
            }
        }
        entry_ranges[i] = start..entries.len();
    }

    // iterate through blocks, filling out their instructions and
    // joining across blocks
    // The current piece stores the piece in reach vreg.
    let mut current: Vec<Option<Piece>> = vec![None; input.vregs.len()];
    for ((block, block_flow), entry_range) in input
        .blocks
        .iter()
        .zip(block_flow.iter())
        .zip(entry_ranges.iter())
    {
        if !block_flow.reachable {
            continue;
        }
        // initialize with live-in pieces.
        for entry in &entries[entry_range.clone()] {
            current[entry.vreg.index()] = Some(entry.piece);
        }

        // iterate over instructions, setting its src pieces by
        // from current[vreg] and updating current[vreg] to the piece written to.
        for instr_idx in block.instructions.clone() {
            let instr = &input.instructions[instr_idx];

            // handle reads
            for (slot, src) in instr.src.iter().enumerate() {
                if let IrReg::VReg(vreg) = src {
                    // if our block liveness is right, this unwrap shouldn't panic.
                    instr_pieces[instr_idx].src[slot] = Some(current[vreg.index()].unwrap());
                }
            }

            // and update current from write
            if let Some(IrReg::VReg(vreg)) = instr.dst {
                current[vreg.index()] = Some(instr_pieces[instr_idx].dst.unwrap());
            }
        }

        // propagate to successors: live-out current merge with live-in of successor
        // of the same vreg.
        for s in block.successors.iter() {
            for entry in &entries[entry_ranges[*s].clone()] {
                uf.union(current[entry.vreg.index()].unwrap(), entry.piece);
            }
        }
    }

    // awkward case for unreachable - there's probably an easier way...
    // also kinda inefficient...
    // and we have so little examples of this that I'm not certain it's right.
    let mut unreachable_pieces: Vec<Option<Piece>> = vec![None; input.vregs.len()];
    for (block, block_flow) in input.blocks.iter().zip(block_flow.iter()) {
        if block_flow.reachable {
            continue;
        }

        for instr_idx in block.instructions.clone() {
            let instr = &input.instructions[instr_idx];
            for (slot, src) in instr.src.iter().enumerate() {
                if let IrReg::VReg(vreg) = src {
                    if unreachable_pieces[vreg.index()].is_none() {
                        let piece = uf.new_piece();
                        unreachable_pieces[vreg.index()] = Some(piece);
                        defs.push(DefPiece {
                            piece,
                            vreg: *vreg,
                            // sort after all other uses of this vreg.
                            instr_idx: input.instructions.len(),
                        });
                    }
                    instr_pieces[instr_idx].src[slot] =
                        Some(unreachable_pieces[vreg.index()].unwrap());
                }
            }
        }
    }

    // TODO - here is a spot we could merge some webs into a single one.

    // We'll later iterate through defs to assign node IDs.
    // Sort by vreg first, to keep nodes in vreg order,
    // then instruction index to break ties (unreachable last)
    // The evidence for the tie-break here isn't definitive.
    // (this is probably evidence that we have the implementation slight and
    // that webs were found per-vreg.)
    defs.sort_by_key(|def| (def.vreg.index(), def.instr_idx));

    PieceInfo {
        instructions: instr_pieces,
        defs,
        entries,
        entry_ranges,
        uf,
    }
}

// Next up are the interference graph nodes.
// The first 64 are physical registers, the rest are webs.
// This will be the final representation for the program, we'll use it
// to construct graphs.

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

struct InstrNodes {
    src: [Option<Node>; 3],
    dst: Option<Node>,
}

struct BlockEntryNode {
    node: Node,
    vreg: VRegId,
}

/// Mostly a mirror of PieceInfo
struct NodeInfo {
    instructions: Vec<InstrNodes>,
    // per web kind!!
    web_kinds: Vec<ir::RegKind>,
    entries: Vec<BlockEntryNode>,
}

/// Second part of building nodes: assign Node Ids and map pieces to nodes.
/// PieceInfo only mutable for union find path compression.
fn build_nodes(input: &RegisterAllocationInput, pieces: &mut PieceInfo) -> NodeInfo {
    let mut web_kinds: Vec<ir::RegKind> = Vec::new();
    let mut piece_to_node: Vec<Option<Node>> = vec![None; pieces.uf.len()];

    // assign web indices in (vreg then instr) order.
    // (note that this might be wrong for never-defined pieces)
    for def in pieces.defs.iter() {
        // union find will assign an arbitrary but consistent piece as the root
        // for the connected component
        let root = pieces.uf.find(def.piece);

        if piece_to_node[root.index()].is_none() {
            let node = Node::from_web(web_kinds.len());
            web_kinds.push(input.vregs[def.vreg.index()].kind);
            piece_to_node[root.index()] = Some(node);
        }
    }

    let mut piece_to_node =
        |piece: Piece| -> Node { piece_to_node[pieces.uf.find(piece).index()].unwrap() };

    let mut to_node = |reg: &IrReg, piece: Option<Piece>| -> Option<Node> {
        match reg {
            IrReg::Hreg(r) => hw(r).map(Node::from_reg),
            IrReg::VReg(_) => Some(piece_to_node(piece.unwrap())),
            IrReg::None => None,
        }
    };

    // map instr and entries
    // TODO i now think that hardware registers now went through the web/piece stuff too,
    // could avoid all this awkwardness.
    let instructions: Vec<InstrNodes> = input
        .instructions
        .iter()
        .zip(&pieces.instructions)
        .map(|(op, slots)| {
            let mut src = [None; 3];
            for (i, reg) in op.src.iter().enumerate() {
                src[i] = to_node(reg, slots.src[i]);
            }

            let dst = op.dst.as_ref().and_then(|reg| to_node(reg, slots.dst));
            InstrNodes { src, dst }
        })
        .collect();

    let entries: Vec<BlockEntryNode> = pieces
        .entries
        .iter()
        .map(|entry| BlockEntryNode {
            node: piece_to_node(entry.piece),
            vreg: entry.vreg,
        })
        .collect();

    NodeInfo {
        instructions,
        web_kinds,
        entries,
    }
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
    pieces: &PieceInfo,
) -> InterferenceGraph {
    let mut graph = InterferenceGraph::new(nodes.web_kinds.len() + HW_REG_COUNT);
    let mut live = BitSet::<Node>::new(graph.len());

    for (i, block) in input.blocks.iter().enumerate() {
        let block_flow = &block_flows[i];
        if !block_flow.reachable {
            continue;
        }
        live.clear_all();

        // iterate backward through instructions in the block to determine per-instruction
        // liveness.

        // hardware registers at the end are simple
        live.data[0] = block_flow.output.data[0];

        // union of successor live-in is our live-out
        for &s in block.successors.iter() {
            for entry in nodes.entries[pieces.entry_ranges[s].clone()].iter() {
                live.set(entry.node);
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
        if !matches!(instr.kind, RaInstructionKind::Copy) {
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

fn web_to_reg(web: Node, merges: &Vec<Node>) -> HWRegId {
    let mut p = web;

    // follow chain back to register
    loop {
        if let Some(reg) = p.hw() {
            return reg;
        } else {
            p = merges[p.index()];
        }
    }
}

//fn ir_to_final(ir: &IrReg, merges: &Vec<Node>) -> Option<ee::Register> {
//    match ir {
//        IrReg::Hreg(x) => Some(*x),
//        IrReg::VReg(v)
//    }
//}

fn allocate_registers(
    input: &RegisterAllocationInput,
    alloc: &RegisterAllocator,
) -> Result<(), String> {
    let block_flow = block_liveness(input, alloc)?;
    let mut pieces = build_pieces(input, block_flow.as_slice());
    let nodes = build_nodes(input, &mut pieces);
    let mut graph = build_graph(alloc, &nodes, input, block_flow.as_slice(), &pieces);
    let mut merges = coalesce(input, &nodes, &mut graph, alloc);
    color(&mut graph, &mut merges, &nodes, alloc)?;

    Ok(())
}
/*


fn coalesce(instructions: &[RaInstruction], info: &WebInfo) {
    for instr_idx in 0..instructions.len() {
        let instr = &instructions[instr_idx];
        if !matches!(instr.kind, RaInstructionKind::Copy) {
            continue;
        }

        // TODO...
    }
}

// reachable
// liveness
// connect webs
// number webs
// build graph
// coalese
// color
*/
