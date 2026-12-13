//! Type system.
//! There are both Types and TypeSpecs. A Type is a plain type like integer, string, function, etc.
//! A TypeSpec contains more detail, like (pointer string) or (array function) or (function string integer).

use crate::intern::SymId;
use crate::intern::{fnv64, fnv64_continue};
use std::collections::BTreeMap;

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

#[derive(PartialEq, Eq)]
pub struct ValueType {
    pub size: u8,
    pub sign_extend: bool,
    pub fpr: bool,
}

#[derive(PartialEq, Eq)]
pub enum Array {
    Constant(u32),
    Dynamic,
}

#[derive(PartialEq, Eq)]
pub struct Field {
    pub name: SymId,
    pub ty: TypeSpecId,
    pub offset: usize,
    pub inline: bool,
    pub array: Option<Array>,
}

#[derive(PartialEq, Eq)]
pub struct StructureType {
    // TODO: can these sizes be simplified
    pub size: u32,
    pub align: u8,
    pub array_align: u8,
    pub array_stride: u32,

    pub tag_offset: u8,
    pub dynamic: bool,
    pub field: Vec<Field>,
}

#[derive(PartialEq, Eq)]
pub struct BitFieldType {}

#[derive(PartialEq, Eq)]
pub struct EnumType {}

#[derive(PartialEq, Eq)]
pub enum TypeKind {
    None,
    Value(ValueType),
    Structure(StructureType),
    BitField(BitFieldType),
    Enum(EnumType),
}

#[derive(PartialEq, Eq)]
pub struct Method {
    pub name: SymId,
    pub ty: TypeSpecId,
}

#[derive(PartialEq, Eq)]
pub struct Type {
    pub name: SymId,
    pub parent: Option<SymId>,
    pub kind: TypeKind,
    pub methods: Vec<Method>,
}
