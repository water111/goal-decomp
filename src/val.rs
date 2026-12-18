//! Values produced by the GOAL frontend.
use crate::ee::Register;
use crate::intern::SymId;
use crate::ir::{IrReg, StaticData, VRegId};
use crate::scheme_object::{KeywordParam, Object, StringId, Symbol};
use crate::type_system::TypeSpecId;

pub struct Val {
    pub ty: TypeSpecId,
    pub kind: ValKind,
}

pub enum ValKind {
    None,
    Constant(Constant),
    /// A lexical place, assignable with set!. A temporary is just a value.
    Local(VRegId),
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
    Offset {
        base: Option<Box<Val>>,
        index: Option<Box<Val>>,
        scale: i32,
        offset: i32,
    },
    // The element type determines memory width. Val.ty is the type after loading.
    Deref { addr: Box<Val>, element: TypeSpecId },
    Static(Box<StaticData>),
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
        matches!(
            self.kind,
            ValKind::Local(_) | ValKind::Hreg(_) | ValKind::Global(_) | ValKind::Deref { .. }
        )
    }

    pub fn in_reg(ty: TypeSpecId, reg: IrReg) -> Self {
        match reg {
            IrReg::VReg(reg) => Self::reg(ty, reg),
            IrReg::Hreg(reg) => Self::new(ty, ValKind::Hreg(reg)),
            IrReg::None => unreachable!(),
        }
    }

    pub fn scaled(mut self, factor: i32) -> ValKind {
        if let ValKind::Offset { base, index, scale, offset } = &mut self.kind
            && (base.is_none() || index.is_none())
            && let Some(product) = scale.checked_mul(factor)
            && let Some(delta) = offset.checked_mul(factor)
        {
            if base.is_some() {
                *index = base.take();
            }
            *scale = product;
            *offset = delta;
            return self.kind;
        }
        ValKind::Offset {
            base: None,
            index: Some(Box::new(self)),
            scale: factor,
            offset: 0,
        }
    }

    pub fn indexed(mut self, index: Val, scale: i32, offset: i32) -> ValKind {
        if let ValKind::Offset {
            index: slot @ None,
            scale: stride,
            offset: displacement,
            ..
        } = &mut self.kind
            && let Some(sum) = displacement.checked_add(offset)
        {
            *slot = Some(Box::new(index));
            *stride = scale;
            *displacement = sum;
            return self.kind;
        }
        ValKind::Offset {
            base: Some(Box::new(self)),
            index: Some(Box::new(index)),
            scale,
            offset,
        }
    }

    pub fn displaced(mut self, delta: i32) -> ValKind {
        if let ValKind::Offset { offset, .. } = &mut self.kind
            && let Some(sum) = offset.checked_add(delta)
        {
            *offset = sum;
            return self.kind;
        }
        ValKind::Offset {
            base: Some(Box::new(self)),
            index: None,
            scale: 1,
            offset: delta,
        }
    }

    pub fn integer(&self) -> Option<i64> {
        match self.kind {
            ValKind::Constant(Constant::Int(n)) => Some(n),
            _ => None,
        }
    }
}
