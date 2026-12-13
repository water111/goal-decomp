//! Tracking of definitions for incremental compilation,
//! go-to-definition, go-to-use.

use crate::containers::{BitSet, Idx};
use crate::intern::SymId;
use crate::read::{FileId, SpanRef};
use crate::scheme_object::{ClosureId, Error, Heap, Object, Value};

use std::collections::BTreeMap;

/// Key to look up a definition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DefKey {
    Constant(SymId),
    Macro(SymId),
    Global(SymId),
    Type(SymId),
    InlineFunction(SymId),
    Function(SymId),
}

impl DefKey {
    fn kind(self) -> &'static str {
        match self {
            Self::Constant(_) => "constant",
            Self::Macro(_) => "macro",
            Self::Global(_) => "global",
            Self::Type(_) => "type",
            Self::InlineFunction(_) => "inline function",
            Self::Function(_) => "function",
        }
    }
}

/// The value contained in a definition.
enum DefValue {
    Constant(Object),
    Macro(ClosureId),
    // TODO global, type, inline function, function
}

impl DefValue {
    fn key(&self, name: SymId) -> DefKey {
        match self {
            Self::Constant(_) => DefKey::Constant(name),
            Self::Macro(_) => DefKey::Macro(name),
        }
    }

    /// Is the current value equivalent to other?
    fn equivalent(&self, other: &Self, heap: &Heap) -> bool {
        match (self, other) {
            (Self::Constant(a), Self::Constant(b)) => a.value.scheme_equal(&b.value, heap),
            (Self::Macro(a), Self::Macro(b)) => {
                let a = heap.closures.get(*a);
                let b = heap.closures.get(*b);
                a.func == b.func
                    && a.params.scheme_equal(&b.params, heap)
                    && a.body.value.scheme_equal(&b.body.value, heap)
            }
            _ => unreachable!(),
        }
    }
}

struct Definition<M> {
    location: SpanRef,
    value: DefValue,
    meta: M,
}

struct DefMeta {
    definer: FileId,
    users: BitSet<FileId>,
}

type Definitions<M> = BTreeMap<DefKey, Definition<M>>;

struct Usage {
    key: DefKey,
    loc: SpanRef,
}

/// Definitions and metadata from an in-progress compilation.
pub struct PendingFile {
    file: FileId,
    build_id: u32,
    definitions: Definitions<()>,
    uses: Vec<Usage>,
}

/// Definitions and uses belonging to a single, compiled file.
struct FileDefs {
    name: String,
    dirty: bool,
    last_build_id: u32,
    defs: Vec<DefKey>,
    uses: Vec<Usage>,
}

/// All definitions/uses tracked by the compiler for compiled files.
pub struct CompilerDefs {
    definitions: Definitions<DefMeta>,
    files: Vec<FileDefs>,
}

/// Definitions available to a currently compiling file.
pub struct DefinitionContext<'a> {
    defs: &'a CompilerDefs,
    visible: &'a BitSet<FileId>,
    pending: PendingFile,
}

impl DefinitionContext<'_> {
    /// Look up a definition by key from a currently compiling file and record the use.
    fn lookup(&mut self, key: DefKey, at: SpanRef) -> Result<&DefValue, Error> {
        // If it's defined in the currently compiling file, use that
        if let Some(def) = self.pending.definitions.get(&key) {
            return Ok(&def.value);
        }

        let kind = key.kind();
        let def = self
            .defs
            .definitions
            .get(&key)
            .ok_or_else(|| at.err(format!("undefined {kind}")))?;
        let owner = def.meta.definer;

        // used in the previous version of this file -- give a generic error.
        if owner == self.pending.file {
            return Err(at.err(format!("{kind} used before definition")));
        }

        // used in another file known to the compiler, give an error.
        // note that this error names the file even if it's dirty and might be removed, which
        // might be confusing.
        if !self.visible.get(owner) {
            return Err(at.err(format!(
                "undefined {kind}. It may be defined in {}, which isn't a dependency of this file",
                self.defs.files[owner.index()].name
            )));
        }

        self.pending.uses.push(Usage { key, loc: at });
        Ok(&def.value)
    }

    /// Create a new definition from the currently compiling file.
    fn define(&mut self, name: SymId, value: DefValue, at: SpanRef) -> Result<(), Error> {
        let key = value.key(name);

        // duplicate in this file, easy error.
        if self.pending.definitions.contains_key(&key) {
            return Err(at.err(format!("duplicate {} definition", key.kind())));
        }

        if let Some(old) = self.defs.definitions.get(&key) {
            let owner = old.meta.definer;
            let info = &self.defs.files[owner.index()];
            // ignore duplicates from the previous version of this file.
            // create an error if the definition already exists in our dependency (since it's not dirty)
            // or, if the definition exists in a file we've built during this round.
            // (if the duplicate exists in a file we haven't built yet, it will trigger there)
            // if the duplicate exists in a file that we don't depend on and haven't built yet,
            // we'll trigger the error there instead.
            if owner != self.pending.file
                && (self.visible.get(owner) || info.last_build_id == self.pending.build_id)
            {
                return Err(at.err(format!("{} already defined in {}", key.kind(), info.name)));
            }
        }

        self.pending.definitions.insert(
            key,
            Definition {
                location: at,
                value,
                meta: (),
            },
        );
        Ok(())
    }

    pub fn lookup_constant(&mut self, name: SymId, at: SpanRef) -> Result<Object, Error> {
        match self.lookup(DefKey::Constant(name), at)? {
            DefValue::Constant(value) => Ok(*value),
            _ => unreachable!(),
        }
    }

    pub fn define_constant(
        &mut self,
        name: SymId,
        value: Object,
        at: SpanRef,
    ) -> Result<(), Error> {
        self.define(name, DefValue::Constant(value), at)
    }

    pub fn lookup_macro(&mut self, name: SymId, at: SpanRef) -> Result<ClosureId, Error> {
        match self.lookup(DefKey::Macro(name), at)? {
            DefValue::Macro(value) => Ok(*value),
            _ => unreachable!(),
        }
    }

    pub fn define_macro(
        &mut self,
        name: SymId,
        value: ClosureId,
        at: SpanRef,
    ) -> Result<(), Error> {
        self.define(name, DefValue::Macro(value), at)
    }

    pub fn finish(self) -> PendingFile {
        self.pending
    }
}

impl CompilerDefs {
    pub fn new(num_files: usize) -> Self {
        let files = (0..num_files)
            .map(|_| FileDefs {
                name: String::new(),
                dirty: true,
                last_build_id: 0,
                defs: Vec::new(),
                uses: Vec::new(),
            })
            .collect();
        Self {
            definitions: BTreeMap::new(),
            files,
        }
    }

    pub fn set_file_name(&mut self, file: FileId, name: &str) {
        self.files[file.index()].name = name.to_owned();
    }

    pub fn is_dirty(&self, file: FileId) -> bool {
        self.files[file.index()].dirty
    }

    pub fn mark_visited(&mut self, file: FileId, build_id: u32) {
        self.files[file.index()].last_build_id = build_id;
    }

    pub fn begin_file<'a>(
        &'a mut self,
        file: FileId,
        build_id: u32,
        visible: &'a BitSet<FileId>,
    ) -> DefinitionContext<'a> {
        self.files[file.index()].dirty = true;
        DefinitionContext {
            defs: self,
            visible,
            pending: PendingFile {
                file,
                build_id,
                definitions: BTreeMap::new(),
                uses: Vec::new(),
            },
        }
    }

    /// Flag users of this definition as dirty.
    fn invalidate_users(&mut self, key: DefKey, meta: DefMeta, build_id: u32) {
        for user in meta.users.iter_ones() {
            let info = &mut self.files[user.index()];
            assert_ne!(info.last_build_id, build_id, "invalidated an already-built file");
            info.dirty = true;
            info.uses.retain(|usage| usage.key != key);
        }
    }

    /// Commit the definitions from a successfuly used compilation.
    /// Note: this operation is atomic and can't fail or generate errors.
    pub fn commit(&mut self, pending: PendingFile, heap: &Heap) {
        let PendingFile {
            file,
            build_id,
            definitions,
            uses,
        } = pending;
        let info = &mut self.files[file.index()];

        // Repopulate uses in case they come from somewhere else.
        for usage in info.uses.drain(..) {
            self.definitions
                .get_mut(&usage.key)
                .unwrap()
                .meta
                .users
                .clear(file);
        }

        // Invalidate users of definitions that disappeared.
        for key in std::mem::take(&mut info.defs) {
            if !definitions.contains_key(&key) {
                let old = self.definitions.remove(&key).unwrap();
                self.invalidate_users(key, old.meta, build_id);
            }
        }

        for (key, def) in definitions {
            let old = self.definitions.remove(&key);
            let meta = match old {
                Some(old) if old.meta.definer == file && old.value.equivalent(&def.value, heap) => {
                    // Keep the users, but replace the value and source location.
                    old.meta
                }
                other => {
                    if let Some(old) = other {
                        // if the previous definition is a different file, invalidate that.
                        // either the user removed it from there (good!) or not (compiler error!)
                        // note: the compiler only accepts definitions if this file is not yet
                        // compiled and may be dirty (eg: moving a definition down the dep graph)
                        if old.meta.definer != file {
                            let previous = &mut self.files[old.meta.definer.index()];
                            previous.dirty = true;
                            previous.defs.retain(|&k| k != key);
                        }
                        self.invalidate_users(key, old.meta, build_id);
                    }
                    DefMeta {
                        definer: file,
                        users: BitSet::new(self.files.len()),
                    }
                }
            };

            // update definitions
            self.definitions.insert(
                key,
                Definition {
                    location: def.location,
                    value: def.value,
                    meta,
                },
            );
            self.files[file.index()].defs.push(key);
        }

        // update uses
        for usage in &uses {
            self.definitions
                .get_mut(&usage.key)
                .unwrap()
                .meta
                .users
                .set(file);
        }
        let info = &mut self.files[file.index()];
        info.uses = uses;
        info.dirty = false;
        info.last_build_id = build_id;
    }

    pub fn gc_roots(&self) -> impl Iterator<Item = Value> + '_ {
        self.definitions.values().map(|def| match def.value {
            DefValue::Constant(obj) => obj.value,
            DefValue::Macro(id) => Value::Closure(id),
        })
    }
}
