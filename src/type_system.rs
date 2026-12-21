//! Type system.
//! There are both Types and TypeSpecs. A Type is a plain type like integer, string, function, etc.
//! A TypeSpec contains more detail, like (pointer string) or (array function) or (function string integer).

use crate::intern::{SymId, SymbolTable, fnv64, fnv64_continue, sym};
use crate::scheme_object::{Heap, KeywordParam};
use std::collections::BTreeMap;

pub const OBJECT_METHOD_COUNT: u8 = 9;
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

    pub fn substitute_type(&mut self, id: TypeSpecId, receiver: SymId) -> TypeSpecId {
        let spec = self.get(id);
        if spec.base == sym!("_type_") {
            return self.simple(receiver);
        }
        if spec.args.is_empty() && spec.behavior.is_none() {
            return id;
        }
        let TypeSpec {
            base,
            mut args,
            mut behavior,
        } = spec.clone();
        for arg in &mut args {
            *arg = self.substitute_type(*arg, receiver);
        }
        if behavior == Some(sym!("_type_")) {
            behavior = Some(receiver);
        }
        self.intern(base, &args, behavior)
    }

    pub fn simple(&mut self, base: SymId) -> TypeSpecId {
        self.intern(base, &[], None)
    }

    pub fn format(&self, id: TypeSpecId, st: &SymbolTable) -> String {
        let spec = self.get(id);
        let name = st.lookup(spec.base);
        if spec.args.is_empty() && spec.behavior.is_none() {
            return name.to_owned();
        }
        let mut result = format!("({name}");
        for &arg in &spec.args {
            result.push(' ');
            result.push_str(&self.format(arg, st));
        }
        if let Some(behavior) = spec.behavior {
            result.push_str(" :behavior ");
            result.push_str(st.lookup(behavior));
        }
        result.push(')');
        result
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
    pub print_as: Option<SymId>,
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
    pub allow_array_access: bool,
    pub final_type: bool,
    pub fields: Vec<Field>,
    pub process_size: Option<u32>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct BitField {
    pub name: SymId,
    pub print_as: Option<SymId>,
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

#[derive(Clone)]
pub struct Method {
    pub keywords: Vec<KeywordParam>,
    pub name: SymId,
    pub ty: TypeSpecId,
    pub private: bool,
}

#[derive(Clone)]
pub struct Type {
    pub name: SymId,
    pub parent: Option<SymId>,
    pub kind: TypeKind,
    pub methods: Vec<Method>,
    pub heap_base: u16,
    pub runtime: bool,
}

impl Type {
    pub fn is_final(&self) -> bool {
        matches!(&self.kind, TypeKind::Structure(s) if s.final_type)
    }

    // needed for checking the pairs in keyword params... TODO clean this up??
    pub fn scheme_equal(&self, other: &Self, heap: &Heap) -> bool {
        self.name == other.name
            && self.parent == other.parent
            && self.kind == other.kind
            && self.heap_base == other.heap_base
            && self.runtime == other.runtime
            && self.methods.len() == other.methods.len()
            && self.methods.iter().zip(&other.methods).all(|(a, b)| {
                a.name == b.name
                    && a.ty == b.ty
                    && a.private == b.private
                    && KeywordParam::equal(&a.keywords, &b.keywords, heap)
            })
    }

    /// Try to see if this a root type (none/object) and create it.
    /// This is a special case to let us define object in GOAL source code,
    /// and write its methods there instead of baking them into the compiler.
    pub fn new_root(name: SymId) -> Option<Self> {
        let kind = match name {
            sym!("none") => TypeKind::None,
            sym!("object") => TypeKind::Value(ValueType {
                size: POINTER_SIZE,
                integer: false,
                sign_extend: true,
                fpr: false,
            }),
            _ => return None,
        };
        Some(Self {
            name,
            parent: None,
            kind,
            methods: Vec::new(),
            heap_base: 0,
            runtime: name != sym!("none"),
        })
    }

    /// Create a new type that is a child of parent.
    /// This is a bit gross for bootstrapping integer types, but we have to do this
    /// if we want to bootstrap object's methods.
    pub fn new_child(name: SymId, parent: &Type, has_field_list: bool) -> Option<Self> {
        let mut kind = match name {
            sym!("structure") | sym!("pair") => TypeKind::Structure(StructureType::default()),
            _ => parent.kind.clone(),
        };
        match &mut kind {
            TypeKind::Structure(s) => match name {
                sym!("basic") => s.tag_offset = BASIC_TAG_OFFSET,
                sym!("pair") => s.tag_offset = PAIR_TAG_OFFSET,
                _ => (),
            },
            _ if has_field_list => {
                if !matches!(kind, TypeKind::BitField(_)) {
                    let base = kind.value_type().filter(|v| v.integer)?;
                    kind = TypeKind::BitField(BitFieldType {
                        base,
                        fields: Vec::new(),
                    });
                }
            }
            TypeKind::Value(v) => {
                v.size = match name {
                    sym!("int8") | sym!("uint8") => 1,
                    sym!("int16") | sym!("uint16") => 2,
                    sym!("int32") | sym!("uint32") | sym!("float") => 4,
                    sym!("number") | sym!("object64") | sym!("int64") | sym!("uint64") => 8,
                    sym!("int128") | sym!("uint128") => 16,
                    _ => v.size,
                };
                match name {
                    sym!("integer") => {
                        v.integer = true;
                        v.sign_extend = true;
                    }
                    sym!("pointer") | sym!("inline-array") | sym!("uinteger") => v.sign_extend = false,
                    sym!("float") => v.fpr = true,
                    _ => (),
                }
            }
            _ => (),
        }
        Some(Self {
            name,
            parent: Some(parent.name),
            kind,
            methods: parent.methods.clone(),
            heap_base: 0,
            runtime: true,
        })
    }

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
        // GOAL lets sizes of 64 KiB and above carry into heap-base.
        u64::from(self.flag_size())
            | (u64::from(self.heap_base) << 16)
            | ((self.methods.len() as u64) << 32)
    }
}
