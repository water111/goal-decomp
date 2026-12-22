//! Values produced by the GOAL frontend.
use crate::ee::Register;
use crate::intern::SymId;
use crate::ir::{IrReg, StackSlot, VRegId};
use crate::scheme_object::{KeywordParam, Object, StringId, Symbol};
use crate::type_system::{BitField, TypeSpecId};

pub struct Val {
    pub ty: TypeSpecId,
    pub kind: ValKind,
}

pub enum ValKind {
    None,
    Constant(Constant),
    /// A lexical place, assignable with set!. A temporary is just a value.
    Local(VRegId),
    Stack { slot: StackSlot, element: TypeSpecId },
    Reg(VRegId),
    Hreg(Register),
    EmptyList,
    Symbol(SymId),
    String(StringId),
    Global(SymId),
    /// A lambda that has not been compiled yet: it is either applied in place or lowered.
    Lambda(Box<Lambda>),
    /// A compiled function, with the keyword parameters its callers need.
    Function {
        id: usize,
        keywords: Vec<KeywordParam>,
        inline: Option<Box<InlineFunction>>,
    },
    Method(Box<Val>, Vec<KeywordParam>),
    // An integer sum in evaluation order. A load or store can use the
    // constant as its displacement instead of emitting an add.
    Sum { terms: Vec<Val>, constant: Option<i64> },
    Scale(Box<Val>, i32),
    // The element type determines memory width. Val.ty is the type after loading.
    Deref { addr: Box<Val>, element: TypeSpecId },
    Bits { base: Box<Val>, field: BitField },
    Static(usize),
    Quadword(u128),
}

/// A compile-time number. Integers are 64-bit patterns: the type says if they are signed.
#[derive(Clone, Copy)]
pub enum Constant {
    Int(i64),
    Float(f32),
}

#[derive(Default)]
pub struct LambdaParameters {
    /// All parameters in register order, including the trailing keyword parameters.
    pub all: Vec<(Symbol, Option<TypeSpecId>)>,
    pub keywords: Vec<KeywordParam>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum InlineMode {
    Preferred,
    Allowed,
}

#[derive(Clone)]
pub struct InlineFunction {
    pub mode: InlineMode,
    pub owner: Option<SymId>,
    pub ty: TypeSpecId,
    pub params: Vec<Symbol>,
    pub body: Object,
}

#[derive(Default)]
pub struct LambdaDeclarations {
    pub segment: usize,
    pub inline: Option<InlineMode>,
    pub asm_func: bool,
    pub extern_labels: bool,
    pub interrupt: bool,
    pub no_gp: bool,
    pub stack_reg: bool,
}

pub struct Lambda {
    pub declarations: LambdaDeclarations,
    pub name: Option<SymId>,
    pub behavior: Option<SymId>,
    pub method_type: Option<SymId>,
    pub params: LambdaParameters,
    pub body: Object,
}

impl Val {
    pub fn new(ty: TypeSpecId, kind: ValKind) -> Self {
        Self { ty, kind }
    }

    pub fn reg(ty: TypeSpecId, reg: VRegId) -> Self {
        Self::new(ty, ValKind::Reg(reg))
    }

    pub fn is_settable(&self) -> bool {
        match &self.kind {
            ValKind::Local(_)
            | ValKind::Stack { .. }
            | ValKind::Hreg(_)
            | ValKind::Global(_)
            | ValKind::Deref { .. } => true,
            ValKind::Bits { base, .. } => base.is_settable(),
            _ => false,
        }
    }

    pub fn in_reg(ty: TypeSpecId, reg: IrReg) -> Self {
        match reg {
            IrReg::VReg(reg) => Self::reg(ty, reg),
            IrReg::Hreg(reg) => Self::new(ty, ValKind::Hreg(reg)),
            IrReg::None => unreachable!(),
        }
    }

    fn sum_parts(self, offset: Option<i64>) -> (Vec<Val>, Option<i64>) {
        match self.kind {
            ValKind::Sum { terms, constant } => {
                let total = match (constant, offset) {
                    (Some(a), Some(b)) => Some(a.wrapping_add(b)),
                    _ => constant.or(offset),
                };
                (terms, total)
            }
            _ => (vec![self], offset),
        }
    }

    /// Like n-ary addition, fold constants first and take the remaining
    /// operands in reverse order. An embedded array contributes its field
    /// offset even when that offset is zero.
    pub fn plus(self, rhs: Val, offset: Option<i64>) -> ValKind {
        let (mut terms, constant) = self.sum_parts(offset);
        if constant.is_some() {
            terms.insert(0, rhs);
        } else {
            terms.push(rhs);
        }
        ValKind::Sum { terms, constant }
    }

    pub fn displaced(self, delta: i64) -> ValKind {
        let (mut terms, constant) = self.sum_parts(Some(delta));
        terms.reverse();
        ValKind::Sum { terms, constant }
    }

    pub fn integer(&self) -> Option<i64> {
        match self.kind {
            ValKind::Constant(Constant::Int(n)) => Some(n),
            _ => None,
        }
    }
}
