//! Type system.
//! There are both Types and TypeSpecs. A Type is a plain type like integer, string, function, etc.
//! A TypeSpec contains more detail, like (pointer string) or (array function) or (function string integer).

use crate::intern::SymId;
use crate::intern::{fnv64, fnv64_continue};
use std::collections::BTreeMap;

pub const POINTER_SIZE: u8 = 4;
pub const BASIC_ALIGNMENT: u8 = 8;
pub const BASIC_TAG_OFFSET: u8 = 4;
pub const PAIR_TAG_OFFSET: u8 = 2;
pub const STRUCTURE_ALIGNMENT: u8 = 16;
pub const INLINE_ARRAY_STRIDE_ALIGNMENT: u8 = STRUCTURE_ALIGNMENT;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TypeSpecId(u32);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct TypeSpec {
    pub base: SymId,
    pub args: Box<[TypeSpecId]>,
    pub behavior: Option<SymId>,
}

#[derive(Default)]
pub struct TypeSpecTable {
    specs: Vec<TypeSpec>,
    ids: BTreeMap<u64, TypeSpecId>,
}

fn hash_typespec(base: SymId, args: &[TypeSpecId], behavior: Option<SymId>) -> u64 {
    let mut hash = fnv64(&base.hash().to_le_bytes());
    hash = fnv64_continue(hash, &[behavior.is_some() as u8]);
    if let Some(name) = behavior {
        hash = fnv64_continue(hash, &name.hash().to_le_bytes());
    }
    for arg in args {
        hash = fnv64_continue(hash, &arg.0.to_le_bytes());
    }
    hash
}

impl TypeSpecTable {
    pub fn intern(
        &mut self,
        base: SymId,
        args: &[TypeSpecId],
        behavior: Option<SymId>,
    ) -> TypeSpecId {
        let hash = hash_typespec(base, args, behavior);

        if let Some(&id) = self.ids.get(&hash) {
            let spec = self.get(id);
            assert_eq!(spec.base, base);
            assert_eq!(&*spec.args, args);
            assert_eq!(spec.behavior, behavior);
            return id;
        }

        let id = TypeSpecId(self.specs.len().try_into().unwrap());
        self.specs.push(TypeSpec {
            base,
            args: args.into(),
            behavior,
        });
        self.ids.insert(hash, id);
        id
    }

    pub fn simple(&mut self, base: SymId) -> TypeSpecId {
        self.intern(base, &[], None)
    }

    pub fn get(&self, id: TypeSpecId) -> &TypeSpec {
        &self.specs[id.0 as usize]
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ValueType {
    pub size: u8,
    pub integer: bool,
    pub sign_extend: bool,
    pub fpr: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Array {
    Constant(u32),
    Dynamic,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Field {
    pub name: SymId,
    pub ty: TypeSpecId,
    pub offset: u32,
    pub align_override: Option<u8>,
    pub inline: bool,
    pub array: Option<Array>,
}

#[derive(Clone, Default, PartialEq, Eq)]
pub struct StructureType {
    pub size: u32,
    pub align: u8,
    pub array_stride: u32,
    pub tag_offset: u8,
    pub dynamic: bool,
    pub fields: Vec<Field>,
    pub process_size: Option<u32>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct BitField {
    pub name: SymId,
    pub ty: TypeSpecId,
    pub offset: u32,
    pub size: u32,
}

#[derive(Clone, PartialEq, Eq)]
pub struct BitFieldType {
    pub base: ValueType,
    pub fields: Vec<BitField>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct EnumType {
    pub base: ValueType,
    pub bit_list: bool,
    pub entries: BTreeMap<SymId, u64>,
}

#[derive(Clone, PartialEq, Eq)]
pub enum TypeKind {
    None,
    Value(ValueType),
    Structure(StructureType),
    BitField(BitFieldType),
    Enum(EnumType),
}

impl TypeKind {
    pub fn value_type(&self) -> Option<ValueType> {
        match self {
            Self::Value(v) => Some(*v),
            Self::BitField(b) => Some(b.base),
            Self::Enum(e) => Some(e.base),
            _ => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct Method {
    pub name: SymId,
    pub ty: TypeSpecId,
    pub private: bool,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Type {
    pub name: SymId,
    pub parent: Option<SymId>,
    pub kind: TypeKind,
    pub methods: Vec<Method>,
    pub heap_base: u16,
    pub runtime: bool,
}

impl Type {
    /// Size recorded in the type flags, before padding.
    pub fn flag_size(&self) -> u32 {
        match &self.kind {
            TypeKind::None => 0,
            TypeKind::Structure(s) => s.size,
            TypeKind::Value(v) => v.size.into(),
            TypeKind::BitField(b) => b.base.size.into(),
            TypeKind::Enum(e) => e.base.size.into(),
        }
    }

    pub fn flags(&self) -> u64 {
        u64::from(self.flag_size() as u16)
            | (u64::from(self.heap_base) << 16)
            | ((self.methods.len() as u64) << 32)
    }
}
