//! GOAL Internal Representation.
use crate::ee::{self, Gpr, Opcode};
use crate::intern::SymId;

#[rustfmt::skip]
pub const ARG_REGS: [Gpr; 8] = [
    Gpr::A0, Gpr::A1, Gpr::A2, Gpr::A3, Gpr::T0, Gpr::T1, Gpr::T2, Gpr::T3,
];

pub const SAVED_FPRS: [u8; 6] = [20, 22, 24, 26, 28, 30];

/// Virtual register ID used in the IR.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VRegId(pub u32);

impl VRegId {
    pub fn index(&self) -> usize {
        self.0 as usize
    }
}

/// The register allocator handles only GPR/FPRs, and appears to
/// work over both of them at the same time.
#[derive(Clone, Copy, PartialEq)]
pub enum RegKind {
    Gpr,
    Fpr,
}

impl RegKind {
    pub fn matches(self, reg: &ee::Register) -> bool {
        matches!((self, reg), (Self::Gpr, ee::Register::Gpr(_)) | (Self::Fpr, ee::Register::Fpr(_)))
    }
}

/// How a value is stored in memory, independent of its current register.
#[derive(Clone, Copy, PartialEq)]
pub enum MemoryLayout {
    Integer { size: u8, sign_extend: bool },
    Float,
}

impl MemoryLayout {
    pub const QUADWORD: Self = Self::Integer { size: 16, sign_extend: false };

    pub fn size(self) -> u8 {
        match self {
            Self::Integer { size, .. } => size,
            Self::Float => 4,
        }
    }

    pub fn reg_kind(self) -> RegKind {
        match self {
            Self::Integer { .. } => RegKind::Gpr,
            Self::Float => RegKind::Fpr,
        }
    }

    pub fn load_into(self, reg: &ee::Register) -> Option<Opcode> {
        match reg {
            ee::Register::Vf(_) if self.size() == 16 => Some(Opcode::Lqc2),
            _ if self.reg_kind().matches(reg) => self.load_op(self.reg_kind()).ok(),
            _ => None,
        }
    }

    pub fn load_op(self, dst: RegKind) -> Result<Opcode, &'static str> {
        let signed = match self {
            Self::Integer { sign_extend, .. } => sign_extend,
            Self::Float => true, // LW sign-extends a float loaded into a GPR.
        };
        Ok(match (dst, self.size(), signed) {
            (RegKind::Fpr, 4, _) => Opcode::Lwc1,
            (RegKind::Gpr, 1, true) => Opcode::Lb,
            (RegKind::Gpr, 1, false) => Opcode::Lbu,
            (RegKind::Gpr, 2, true) => Opcode::Lh,
            (RegKind::Gpr, 2, false) => Opcode::Lhu,
            (RegKind::Gpr, 4, true) => Opcode::Lw,
            (RegKind::Gpr, 4, false) => Opcode::Lwu,
            (RegKind::Gpr, 8, _) => Opcode::Ld,
            (RegKind::Gpr, 16, _) => Opcode::Lq,
            _ => return Err("unsupported load size for register"),
        })
    }

    pub fn store_op(self) -> Result<Opcode, &'static str> {
        Ok(match self {
            Self::Float => Opcode::Swc1,
            Self::Integer { size: 1, .. } => Opcode::Sb,
            Self::Integer { size: 2, .. } => Opcode::Sh,
            Self::Integer { size: 4, .. } => Opcode::Sw,
            Self::Integer { size: 8, .. } => Opcode::Sd,
            Self::Integer { size: 16, .. } => Opcode::Sq,
            _ => return Err("unsupported store size for register"),
        })
    }
}

/// Definition of a virtual register.
#[derive(Clone, Copy)]
pub struct VRegDef {
    pub kind: RegKind,
    pub layout: MemoryLayout,
    /// by default, the allocator may assign different
    /// registers to the same vreg, but the user can
    /// disable this feature if desired.
    pub single_web: bool,
}

impl VRegDef {
    pub fn new(kind: RegKind) -> Self {
        Self {
            kind,
            layout: match kind {
                RegKind::Gpr => MemoryLayout::Integer { size: 8, sign_extend: true },
                RegKind::Fpr => MemoryLayout::Float,
            },
            single_web: false,
        }
    }
}

/// Register identifier for IR.
#[derive(Default, Clone, PartialEq)]
pub enum IrReg {
    VReg(VRegId),
    Hreg(ee::Register),
    #[default]
    None,
}

#[derive(Clone, Copy)]
pub struct LabelId(usize);

pub enum BranchCondition {
    Always,
    Truthy(IrReg),
    Falsy(IrReg),
    Zero(IrReg),
    Nonzero(IrReg),
    Eq(IrReg, IrReg),
    Ne(IrReg, IrReg),
    GtZero(IrReg),
    LeZero(IrReg),
    GeZero(IrReg),
    LtZero(IrReg),
    Cop1(bool),
}

impl BranchCondition {
    /// Branch if `reg` is zero, or nonzero.
    pub fn zero(reg: IrReg, zero: bool) -> Self {
        if zero { Self::Zero(reg) } else { Self::Nonzero(reg) }
    }

    pub fn inverted_if(self, invert: bool) -> Self {
        use BranchCondition::*;
        if !invert {
            return self;
        }
        match self {
            Truthy(reg) => Falsy(reg),
            Falsy(reg) => Truthy(reg),
            Zero(reg) => Nonzero(reg),
            Nonzero(reg) => Zero(reg),
            Eq(a, b) => Ne(a, b),
            Ne(a, b) => Eq(a, b),
            Cop1(test) => Cop1(!test),
            _ => unreachable!(),
        }
    }
}

#[derive(Clone, Copy)]
pub struct StackSlot {
    base: Gpr,
    index: usize,
    pub layout: MemoryLayout,
}

impl StackSlot {
    pub fn access(self, op: Opcode, reg: IrReg) -> Ir {
        let offset = AsmOperand::StackOffset(self);
        Ir::Asm(op, [reg.operand(), offset, gpr(self.base)].into())
    }

    pub fn load_into(self, dst: &IrReg, function: &Function) -> Option<Ir> {
        let kind = function.reg_kind(dst)?;
        Some(self.access(self.layout.load_op(kind).ok()?, dst.clone()))
    }
}

/// Space for ra and gp below the function's stack locals.
pub const STACK_HEADER_SIZE: u32 = 16;
pub const STACK_ALIGNMENT: u32 = 16;

/// Frame addresses are relative to reg + offset. The default is sp + 0.
#[derive(Clone, Copy)]
pub struct Storage {
    pub reg: Gpr,
    pub offset: i16,
    pub limit: Option<u32>,
}

impl Default for Storage {
    fn default() -> Self {
        Self { reg: Gpr::SP, offset: 0, limit: None }
    }
}

#[derive(Default)]
pub struct Function {
    pub storage: Storage,
    pub alignment: Option<usize>,
    pub asm: bool,
    pub interrupt: bool,
    pub no_gp: bool,
    pub local_bytes: u32,
    stack_offsets: Vec<Option<i16>>,
    pub segment: usize,
    pub name: Option<SymId>,
    pub regs: Vec<VRegDef>,
    pub code: Vec<Ir>,
    /// Constants requested before machine code emission, in allocation order.
    pub constants: Vec<Constant>,
    /// Registers reserved by rlet over a range of IR instructions.
    pub reservations: Vec<(IrReg, std::ops::Range<usize>)>,
    labels: Vec<Option<usize>>,
    pub exported_labels: Vec<(SymId, LabelId)>,
}

impl Function {
    /// Resolve the moves left by parameter binding and cond once all destinations are known.
    pub fn lower_float_moves(&mut self) {
        for i in 0..self.code.len() {
            if let Ir::MoveFloat(dst, n) = &self.code[i] {
                self.code[i] = self.load_constant(dst.clone(), Constant::Float(*n), LoadKind::Direct);
            }
        }
    }

    pub fn load_constant(&mut self, dst: IrReg, value: Constant, kind: LoadKind) -> Ir {
        if let Constant::Float(n) = value
            && n.to_bits() == 0
            && self.reg_kind(&dst) == Some(RegKind::Fpr)
        {
            return Ir::copy(dst, IrReg::Hreg(ee::gprr(Gpr::R0)));
        }
        // Operand constants enter the pool when their instruction is emitted.
        if kind == LoadKind::Direct {
            self.constants.push(value);
        }
        Ir::LoadConstant(dst, value)
    }

    pub fn reg_kind(&self, reg: &IrReg) -> Option<RegKind> {
        match reg {
            IrReg::VReg(id) => Some(self.regs[id.index()].kind),
            IrReg::Hreg(ee::Register::Gpr(_)) => Some(RegKind::Gpr),
            IrReg::Hreg(ee::Register::Fpr(_)) => Some(RegKind::Fpr),
            _ => None,
        }
    }

    pub fn new_reg(&mut self, def: VRegDef) -> VRegId {
        let id = VRegId(self.regs.len() as u32);
        self.regs.push(def);
        id
    }

    /// Reserve a stack local or spill and return its byte offset from the storage register.
    pub fn reserve_stack(&mut self, bytes: u32, align: u32) -> Result<i16, &'static str> {
        if self.asm {
            return Err("asm-func manages its own stack frame");
        }
        let start = self.local_bytes.next_multiple_of(align);
        self.local_bytes = start
            .checked_add(bytes)
            .filter(|&n| n <= i16::MAX as u32 - STACK_HEADER_SIZE)
            .ok_or("stack frame too large")?;
        self.storage
            .offset
            .checked_add((STACK_HEADER_SIZE + start) as i16)
            .ok_or("stack offset too large")
    }

    /// Create a slot that IR can reference before its frame offset is known.
    pub fn new_stack_slot(&mut self, layout: MemoryLayout) -> StackSlot {
        let index = self.stack_offsets.len();
        self.stack_offsets.push(None);
        StackSlot { index, layout, base: self.storage.reg }
    }

    pub fn place_stack_slot(&mut self, slot: StackSlot) -> Result<(), &'static str> {
        self.place_stack_slot_as(slot, slot.layout)
    }

    pub fn place_stack_slot_as(
        &mut self,
        slot: StackSlot,
        storage: MemoryLayout,
    ) -> Result<(), &'static str> {
        let size = u32::from(storage.size());
        let offset = self.reserve_stack(size, size)?;
        self.stack_offsets[slot.index] = Some(offset);
        Ok(())
    }

    pub fn stack_offset(&self, slot: StackSlot) -> i16 {
        self.stack_offsets[slot.index].expect("unplaced stack slot")
    }

    pub fn remap_positions(&mut self, positions: &[usize]) {
        for (_, scope) in &mut self.reservations {
            *scope = positions[scope.start]..positions[scope.end];
        }
        for pos in self.labels.iter_mut().flatten() {
            *pos = positions[*pos];
        }
    }

    pub fn new_label(&mut self) -> LabelId {
        let id = LabelId(self.labels.len());
        self.labels.push(None);
        id
    }

    pub fn bind_label(&mut self, label: LabelId) {
        self.bind_label_at(label, self.code.len());
    }

    pub fn bind_label_at(&mut self, label: LabelId, pos: usize) {
        assert!(self.labels[label.0].is_none());
        self.labels[label.0] = Some(pos);
    }

    pub fn label_pos(&self, label: LabelId) -> usize {
        self.labels[label.0].expect("unbound label")
    }
}

pub enum AsmOperand {
    StackOffset(StackSlot),
    VReg(VRegId),
    Ee(ee::Operand),
}

impl IrReg {
    pub fn operand(self) -> AsmOperand {
        match self {
            Self::VReg(reg) => AsmOperand::VReg(reg),
            Self::Hreg(reg) => AsmOperand::Ee(ee::Operand::Register(reg)),
            Self::None => unreachable!(),
        }
    }
}

pub fn imm(x: ee::Immediate) -> AsmOperand {
    AsmOperand::Ee(ee::Operand::Immediate(x))
}

pub fn gpr(reg: Gpr) -> AsmOperand {
    AsmOperand::Ee(ee::Operand::Register(ee::gprr(reg)))
}

#[derive(Clone, Copy)]
pub enum Address {
    Function(usize),
    Data(usize),
}

pub enum DataLink {
    Type(SymId, u8),
    Symbol(SymId),
    Pointer(Address),
}

pub struct StaticData {
    pub segment: usize,
    pub tag: u8,
    pub bytes: Vec<u8>,
    pub links: Vec<(u32, DataLink)>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum MoveWidth {
    Infer,
    Quad,
}

#[derive(Clone, Copy, PartialEq)]
pub enum MovePolicy {
    Coalesce,
    NoCoalesce,
    Keep, // also disables coalescing
}

/// A compile-time number. Integers are 64-bit patterns: the type says if they are signed.
#[derive(Clone, Copy)]
pub enum Constant {
    Int(i64),
    Float(f32),
}

#[derive(Clone, Copy, PartialEq)]
pub enum LoadKind {
    Direct,
    Operand,
}

pub enum Ir {
    Align(u32),
    Move {
        dst: IrReg,
        src: IrReg,
        width: MoveWidth,
        policy: MovePolicy,
    },
    Asm(ee::Opcode, Box<[AsmOperand]>),
    Branch {
        condition: BranchCondition,
        target: LabelId,
        likely: bool,
        link: bool,
    },
    Call(u8),
    MoveFloat(IrReg, f32),
    LoadConstant(IrReg, Constant),
    Symbol(VRegId, SymId),
    Static(VRegId, Address),
    LoadGlobal(IrReg, SymId),
    StoreGlobal(SymId, IrReg),
    LabelOffset(VRegId, SymId, SymId),
    AddressHi(VRegId, Address),
    AddressLo(VRegId, VRegId),
    // TODO: consider if this can be consolidated with other loads?
}

impl Ir {
    /// Jumps that transfer control without a return address.
    pub fn is_jump(&self) -> bool {
        matches!(self, Ir::Asm(ee::Opcode::J | ee::Opcode::Jr, _))
    }

    pub fn is_call(&self) -> bool {
        matches!(self, Ir::Call(_) | Ir::Asm(ee::Opcode::Jal | ee::Opcode::Jalr, _))
    }

    pub fn has_delay_slot(&self) -> bool {
        self.is_call() || self.is_jump() || matches!(self, Ir::Branch { .. })
    }

    pub fn copy(dst: IrReg, src: IrReg) -> Self {
        Ir::Move {
            dst,
            src,
            width: MoveWidth::Infer,
            policy: MovePolicy::Coalesce,
        }
    }

    pub fn branch(condition: BranchCondition, target: LabelId, likely: bool) -> Self {
        Ir::Branch { condition, target, likely, link: false }
    }

    pub fn nop() -> Self {
        let zero = imm(ee::Immediate::ShiftAmount(0));
        Ir::Asm(ee::Opcode::Sll, [gpr(Gpr::R0), gpr(Gpr::R0), zero].into())
    }
}
