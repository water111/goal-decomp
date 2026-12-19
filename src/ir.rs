//! GOAL Internal Representation.
use crate::ee::{self, Gpr};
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

/// Definition of a virtual register.
#[derive(Clone, Copy)]
pub struct VRegDef {
    pub kind: RegKind,
    pub wide: bool,
    /// by default, the allocator may assign different
    /// registers to the same vreg, but the user can
    /// disable this feature if desired.
    pub single_web: bool,
}

impl VRegDef {
    pub fn new(kind: RegKind) -> Self {
        Self {
            kind,
            wide: false,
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

/// Space for ra and gp below the function's stack locals.
pub const STACK_HEADER_SIZE: u32 = 16;
pub const STACK_ALIGNMENT: u32 = 16;

#[derive(Default)]
pub struct Function {
    pub asm: bool,
    pub no_gp: bool,
    pub local_bytes: u32,
    pub segment: usize,
    pub name: Option<SymId>,
    pub regs: Vec<VRegDef>,
    pub code: Vec<Ir>,
    labels: Vec<Option<usize>>,
}

impl Function {
    pub fn new_reg(&mut self, def: VRegDef) -> VRegId {
        let id = VRegId(self.regs.len() as u32);
        self.regs.push(def);
        id
    }

    pub fn remap_labels(&mut self, positions: &[usize]) {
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
    },
    Call(u8),
    Integer(VRegId, i64),
    Float(VRegId, f32),
    Symbol(VRegId, SymId),
    Static(VRegId, Address),
    LoadGlobal(IrReg, SymId),
    StoreGlobal(SymId, IrReg),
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
        Ir::Branch { condition, target, likely }
    }

    pub fn nop() -> Self {
        let zero = imm(ee::Immediate::ShiftAmount(0));
        Ir::Asm(ee::Opcode::Sll, [gpr(Gpr::R0), gpr(Gpr::R0), zero].into())
    }
}
