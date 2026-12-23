//! Tracking of definitions for incremental compilation,
//! go-to-definition, go-to-use.

use crate::containers::{BitSet, Idx};
use crate::intern::{SymId, SymbolTable};
use crate::project::Project;
use crate::read::{FileId, SpanRef};
use crate::scheme_object::{ClosureId, Error, Heap, KeywordParam, Object, Value};
use crate::type_system::{Type, TypeSpecId};
use crate::val::InlineFunction;

use std::collections::BTreeMap;

/// Key to look up a definition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DefKey {
    Constant(SymId),
    StateHandlers(SymId),
    VuLabels(SymId),
    Macro(SymId),
    Global(SymId),
    TypeParent(SymId),
    Type(SymId),
    InlineFunction(Option<SymId>, SymId),
    Function(SymId),
}

impl DefKey {
    fn name(self) -> SymId {
        match self {
            Self::Constant(name)
            | Self::StateHandlers(name)
            | Self::VuLabels(name)
            | Self::Macro(name)
            | Self::Global(name)
            | Self::TypeParent(name)
            | Self::Type(name)
            | Self::InlineFunction(_, name)
            | Self::Function(name) => name,
        }
    }

    fn kind(self) -> &'static str {
        match self {
            Self::Constant(_) => "constant",
            Self::StateHandlers(_) => "default state handlers",
            Self::VuLabels(_) => "VU labels",
            Self::Macro(_) => "macro",
            Self::Global(_) => "global",
            Self::TypeParent(_) => "type parent",
            Self::Type(_) => "type",
            Self::InlineFunction(..) => "inline function",
            Self::Function(_) => "function",
        }
    }
}

pub struct FunctionDef {
    pub external: bool,
    pub ty: TypeSpecId,
    pub keywords: Vec<KeywordParam>,
}

#[derive(Clone, Copy, PartialEq)]
pub enum VuUnit {
    Vu0,
    Vu1,
}

#[derive(PartialEq)]
pub struct VuLabels {
    pub unit: VuUnit,
    pub addresses: BTreeMap<SymId, u32>,
}

impl VuLabels {
    pub fn address(&self, label: Object) -> Result<u32, Error> {
        self.addresses
            .get(&label.symi_e()?)
            .copied()
            .ok_or_else(|| label.err("unknown VU label"))
    }
}

/// The value contained in a definition.
enum DefValue {
    Constant(Object),
    StateHandlers(Object),
    VuLabels(VuLabels),
    Macro(ClosureId),
    Global(TypeSpecId),
    TypeParent(Option<SymId>),
    Type(Box<Type>),
    Function(FunctionDef),
    InlineFunction(Box<InlineFunction>),
}

impl DefValue {
    fn key(&self, name: SymId) -> DefKey {
        match self {
            Self::Constant(_) => DefKey::Constant(name),
            Self::StateHandlers(_) => DefKey::StateHandlers(name),
            Self::VuLabels(_) => DefKey::VuLabels(name),
            Self::Macro(_) => DefKey::Macro(name),
            Self::Global(_) => DefKey::Global(name),
            Self::TypeParent(_) => DefKey::TypeParent(name),
            Self::Type(_) => DefKey::Type(name),
            Self::Function(_) => DefKey::Function(name),
            Self::InlineFunction(f) => DefKey::InlineFunction(f.owner, name),
        }
    }

    /// Can this definition and another co-exist?
    fn compatible(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Function(a), Self::Function(b)) => {
                (a.external || b.external)
                    && a.ty == b.ty
                    && a.keywords
                        .iter()
                        .map(|k| k.name)
                        .eq(b.keywords.iter().map(|k| k.name))
            }
            (Self::Global(a), Self::Global(b)) => a == b,
            (Self::TypeParent(a), Self::TypeParent(b)) => a == b,
            _ => false,
        }
    }

    /// Is the current value equivalent to other?
    fn equivalent(&self, other: &Self, heap: &Heap) -> bool {
        match (self, other) {
            (Self::VuLabels(a), Self::VuLabels(b)) => a == b,
            (Self::StateHandlers(a), Self::StateHandlers(b))
            | (Self::Constant(a), Self::Constant(b)) => a.value.scheme_equal(&b.value, heap),
            (Self::Macro(a), Self::Macro(b)) => {
                let a = heap.closures.get(*a);
                let b = heap.closures.get(*b);
                a.func == b.func
                    && a.params.scheme_equal(&b.params, heap)
                    && a.body.value.scheme_equal(&b.body.value, heap)
            }
            (Self::Type(a), Self::Type(b)) => a.scheme_equal(b, heap),
            (Self::Function(a), Self::Function(b)) => {
                a.ty == b.ty && KeywordParam::equal(&a.keywords, &b.keywords, heap)
            }
            (Self::InlineFunction(a), Self::InlineFunction(b)) => {
                a.ty == b.ty && a.mode == b.mode && a.params == b.params
                    && a.body.value.scheme_equal(&b.body.value, heap)
            }
            _ => self.compatible(other),
        }
    }
}

struct Provider {
    file: FileId,
    documentation: Option<String>,
    location: SpanRef,
}

struct Definition {
    value: Option<DefValue>,
    providers: Vec<Provider>,
    users: BitSet<FileId>,
}

impl Definition {
    fn new(num_files: usize) -> Self {
        Self {
            value: None,
            providers: Vec::new(),
            users: BitSet::new(num_files),
        }
    }

    fn visible(&self, visible: &BitSet<FileId>) -> bool {
        self.providers.iter().any(|p| visible.get(p.file))
    }
}

struct PendingDefinition {
    location: SpanRef,
    documentation: Option<String>,
    value: DefValue,
}

/// A dependency on a definition. `loc` is where the source names it;
/// lookups the compiler derives (a value's type, a parent type) have none.
struct Usage {
    key: DefKey,
    loc: Option<SpanRef>,
}

/// Definitions and metadata from an in-progress compilation.
pub struct PendingFile {
    file: FileId,
    build_id: u32,
    definitions: BTreeMap<DefKey, PendingDefinition>,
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
    definitions: BTreeMap<DefKey, Definition>,
    files: Vec<FileDefs>,
}

/// Definitions available to a currently compiling file.
pub struct DefinitionContext<'a> {
    defs: &'a CompilerDefs,
    visible: &'a BitSet<FileId>,
    pending: PendingFile,
}

impl DefinitionContext<'_> {
    fn try_lookup(&mut self, key: DefKey, loc: Option<SpanRef>) -> Option<&DefValue> {
        // Even a miss can affect the generated code.
        if !self.pending.definitions.contains_key(&key) {
            self.pending.uses.push(Usage { key, loc });
        }
        self.find(key)
    }

    fn find(&self, key: DefKey) -> Option<&DefValue> {
        if let Some(def) = self.pending.definitions.get(&key) {
            return Some(&def.value);
        }

        let def = self.defs.definitions.get(&key)?;
        if def.visible(self.visible) {
            def.value.as_ref()
        } else {
            None
        }
    }

    fn lookup(&mut self, st: &SymbolTable, key: DefKey, at: SpanRef) -> Result<&DefValue, Error> {
        let defs = self.defs;
        let file = self.pending.file;
        self.try_lookup(key, Some(at)).ok_or_else(|| {
            let kind = key.kind();
            let name = st.lookup(key.name());
            if let Some(def) = defs.definitions.get(&key) {
                if def.providers.iter().any(|p| p.file == file) {
                    return at.err(format!("{kind} {name} used before definition"));
                }
                if let Some(owner) = def.providers.first() {
                    return at.err(format!(
                        "{kind} {name} is undefined. It may be defined in {}, which isn't a dependency of this file.",
                        defs.files[owner.file.index()].name
                    ));
                }
            }
            at.err(format!("{kind} {name} is undefined."))
        })
    }

    fn define(&mut self, name: SymId, value: DefValue, at: SpanRef) -> Result<(), Error> {
        let key = value.key(name);
        if let Some(old) = self.pending.definitions.get(&key) {
            if !old.value.compatible(&value) {
                return Err(at.err(format!("duplicate {} definition", key.kind())));
            }
        }

        if let Some(old) = self.defs.definitions.get(&key) {
            if old.value.as_ref().is_some_and(|v| !v.compatible(&value)) {
                for provider in &old.providers {
                    let owner = provider.file;
                    let info = &self.defs.files[owner.index()];
                    if owner != self.pending.file
                        && (self.visible.get(owner) || info.last_build_id == self.pending.build_id)
                    {
                        return Err(at.err(format!(
                            "{} already defined in {}",
                            key.kind(),
                            info.name
                        )));
                    }
                }
            }
        }

        self.pending.definitions.insert(
            key,
            PendingDefinition {
                location: at,
                documentation: None,
                value,
            },
        );
        Ok(())
    }

    pub fn define_vu_labels(
        &mut self,
        name: SymId,
        labels: VuLabels,
        at: SpanRef,
    ) -> Result<(), Error> {
        self.define(name, DefValue::VuLabels(labels), at)
    }

    pub fn vu_labels(&mut self, name: SymId, at: SpanRef) -> Option<&VuLabels> {
        match self.try_lookup(DefKey::VuLabels(name), Some(at))? {
            DefValue::VuLabels(labels) => Some(labels),
            _ => unreachable!(),
        }
    }

    pub fn try_lookup_constant(&mut self, name: SymId, at: SpanRef) -> Option<Object> {
        match self.try_lookup(DefKey::Constant(name), Some(at))? {
            DefValue::Constant(value) => Some(*value),
            _ => unreachable!(),
        }
    }

    pub fn lookup_constant(&mut self, st: &SymbolTable, name: SymId, at: SpanRef) -> Result<Object, Error> {
        match self.lookup(st, DefKey::Constant(name), at)? {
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

    pub fn define_state_handlers(&mut self, owner: SymId, handlers: Object, at: SpanRef) -> Result<(), Error> {
        self.define(owner, DefValue::StateHandlers(handlers), at)
    }

    pub fn state_handlers(&mut self, owner: SymId, at: SpanRef) -> Option<Object> {
        match self.try_lookup(DefKey::StateHandlers(owner), Some(at))? {
            DefValue::StateHandlers(handlers) => Some(*handlers),
            _ => unreachable!(),
        }
    }

    pub fn try_lookup_macro(&mut self, name: SymId, at: SpanRef) -> Option<ClosureId> {
        match self.try_lookup(DefKey::Macro(name), Some(at))? {
            DefValue::Macro(value) => Some(*value),
            _ => unreachable!(),
        }
    }

    pub fn lookup_macro(&mut self, st: &SymbolTable, name: SymId, at: SpanRef) -> Result<ClosureId, Error> {
        match self.lookup(st, DefKey::Macro(name), at)? {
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

    pub fn try_lookup_global(&mut self, name: SymId, at: SpanRef) -> Option<TypeSpecId> {
        match self.try_lookup(DefKey::Global(name), Some(at))? {
            DefValue::Global(ty) => Some(*ty),
            _ => unreachable!(),
        }
    }

    pub fn lookup_global(&mut self, st: &SymbolTable, name: SymId, at: SpanRef) -> Result<TypeSpecId, Error> {
        match self.lookup(st, DefKey::Global(name), at)? {
            DefValue::Global(ty) => Ok(*ty),
            _ => unreachable!(),
        }
    }

    pub fn define_global(&mut self, name: SymId, ty: TypeSpecId, at: SpanRef) -> Result<(), Error> {
        self.define(name, DefValue::Global(ty), at)
    }

    /// Some(None) means the type is known and has no parent.
    pub fn try_lookup_type_parent(&mut self, name: SymId, loc: Option<SpanRef>) -> Option<Option<SymId>> {
        match self.try_lookup(DefKey::TypeParent(name), loc)? {
            DefValue::TypeParent(parent) => Some(*parent),
            _ => unreachable!(),
        }
    }

    pub fn lookup_type_parent(&mut self, st: &SymbolTable, name: SymId, at: SpanRef) -> Result<Option<SymId>, Error> {
        match self.lookup(st, DefKey::TypeParent(name), at)? {
            DefValue::TypeParent(parent) => Ok(*parent),
            _ => unreachable!(),
        }
    }

    pub fn declare_type(&mut self, name: SymId, parent: SymId, at: SpanRef) -> Result<(), Error> {
        self.define(name, DefValue::TypeParent(Some(parent)), at)
    }

    /// Walk up from `name` to the first type that `matches`. Only `name` itself is
    /// named in the source at `loc`; its ancestors are the compiler's own lookups.
    ///
    /// Files that cannot see each other can each declare half of a cycle, so
    /// cycles are only detected here. Without one, the chain cannot be longer
    /// than the number of definitions.
    fn find_in_type_chain(
        &mut self,
        mut name: SymId,
        mut loc: Option<SpanRef>,
        mut matches: impl FnMut(&mut Self, SymId, Option<SpanRef>) -> bool,
    ) -> Result<Option<SymId>, Error> {
        for _ in 0..=self.defs.definitions.len() + self.pending.definitions.len() {
            if matches(self, name, loc) {
                return Ok(Some(name));
            }
            let Some(Some(parent)) = self.try_lookup_type_parent(name, loc.take()) else {
                return Ok(None);
            };
            name = parent;
        }
        Err("cyclic type declaration".into())
    }

    pub fn common_ancestor(&mut self, a: SymId, b: SymId) -> Result<Option<SymId>, Error> {
        if a == b {
            return Ok(Some(a));
        }
        let mut ancestors = Vec::new();
        self.find_in_type_chain(a, None, |_, ty, _| {
            ancestors.push(ty);
            ty == b
        })?;
        self.find_in_type_chain(b, None, |_, ty, _| ancestors.contains(&ty))
    }

    pub fn is_subtype(&mut self, name: SymId, parent: SymId) -> Result<bool, Error> {
        Ok(self.find_in_type_chain(name, None, |_, ty, _| ty == parent)?.is_some())
    }

    /// Find the nearest visible, complete definition, starting with the type itself.
    pub fn try_lookup_type_or_parent(
        &mut self,
        name: SymId,
        loc: Option<SpanRef>,
    ) -> Result<Option<&Type>, Error> {
        let found =
            self.find_in_type_chain(name, loc, |defs, ty, loc| defs.try_lookup_type(ty, loc).is_some())?;
        let Some(name) = found else {
            return Ok(None);
        };
        // The loop already recorded this use.
        // TODO: we can probably find a way to avoid the double-lookup.
        match self.find(DefKey::Type(name)) {
            Some(DefValue::Type(ty)) => Ok(Some(ty)),
            _ => unreachable!(),
        }
    }

    pub fn try_lookup_type(&mut self, name: SymId, loc: Option<SpanRef>) -> Option<&Type> {
        match self.try_lookup(DefKey::Type(name), loc)? {
            DefValue::Type(ty) => Some(ty),
            _ => unreachable!(),
        }
    }

    pub fn lookup_type(&mut self, st: &SymbolTable, name: SymId, at: SpanRef) -> Result<&Type, Error> {
        match self.lookup(st, DefKey::Type(name), at)? {
            DefValue::Type(ty) => Ok(ty),
            _ => unreachable!(),
        }
    }

    /// A second deftype in this file replaces the layout for subsequent forms.
    /// Definitions imported from another file must still agree.
    pub fn define_deftype(
        &mut self,
        ty: Type,
        at: SpanRef,
        heap: &Heap,
        documentation: Option<String>,
    ) -> Result<(), Error> {
        let key = DefKey::Type(ty.name);
        let local = self.pending.definitions.remove(&key);
        if local.is_none()
            && let Some(previous) = self.try_lookup_type(ty.name, Some(at))
        {
            if !previous.scheme_equal(&ty, heap) {
                return Err(at.err("type differs from its previous definition"));
            }
            return Ok(());
        }
        self.define_type(ty, at)?;
        if let Some(doc) = documentation {
            self.document(key, doc);
        }
        Ok(())
    }

    pub fn define_type(&mut self, ty: Type, at: SpanRef) -> Result<(), Error> {
        self.define(ty.name, DefValue::TypeParent(ty.parent), at)?;
        self.define(ty.name, DefValue::Type(Box::new(ty)), at)
    }

    pub fn try_lookup_function(&mut self, name: SymId, at: SpanRef) -> Option<&FunctionDef> {
        match self.try_lookup(DefKey::Function(name), Some(at))? {
            DefValue::Function(f) => Some(f),
            _ => unreachable!(),
        }
    }

    pub fn lookup_function(
        &mut self,
        st: &SymbolTable,
        name: SymId,
        at: SpanRef,
    ) -> Result<&FunctionDef, Error> {
        match self.lookup(st, DefKey::Function(name), at)? {
            DefValue::Function(f) => Ok(f),
            _ => unreachable!(),
        }
    }

    pub fn try_lookup_inline_function(
        &mut self,
        owner: Option<SymId>,
        name: SymId,
        at: SpanRef,
    ) -> Option<&InlineFunction> {
        match self.try_lookup(DefKey::InlineFunction(owner, name), Some(at))? {
            DefValue::InlineFunction(f) => Some(f),
            _ => unreachable!(),
        }
    }

    pub fn define_inline_function(
        &mut self,
        name: SymId,
        function: Box<InlineFunction>,
        at: SpanRef,
    ) -> Result<(), Error> {
        self.define(name, DefValue::InlineFunction(function), at)
    }

    pub fn define_function(
        &mut self,
        name: SymId,
        ty: TypeSpecId,
        keywords: Vec<KeywordParam>,
        external: bool,
        inline: Option<Box<InlineFunction>>,
        at: SpanRef,
    ) -> Result<(), Error> {
        self.define_global(name, ty, at)?;
        self.define(
            name,
            DefValue::Function(FunctionDef {
                ty,
                keywords,
                external,
            }),
            at,
        )?;
        if let Some(f) = inline {
            self.define_inline_function(name, f, at)?;
        }
        Ok(())
    }

    pub fn document(&mut self, key: DefKey, documentation: String) {
        let def = self.pending.definitions.get_mut(&key).expect("missing definition");
        def.documentation = Some(documentation);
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

    fn invalidate_users(
        &mut self,
        def: &mut Definition,
        key: DefKey,
        build_id: u32,
        changed: impl Fn(&Definition, FileId) -> bool,
    ) {
        let mut invalidated = Vec::new();
        for user in def.users.iter_ones() {
            if changed(def, user) {
                let info = &mut self.files[user.index()];
                assert_ne!(info.last_build_id, build_id, "invalidated an already-built file");
                info.dirty = true;
                info.uses.retain(|usage| usage.key != key);
                invalidated.push(user);
            }
        }
        for user in invalidated {
            def.users.clear(user);
        }
    }

    fn withdraw(&mut self, file: FileId, key: DefKey, build_id: u32, project: &Project) {
        let mut def = self.definitions.remove(&key).unwrap();
        def.providers.retain(|p| p.file != file);
        self.invalidate_users(&mut def, key, build_id, |def, user| {
            let visible = project.visibility(user);
            visible.get(file) && !def.visible(visible)
        });
        if def.providers.is_empty() {
            def.value = None;
            if def.users.iter_ones().next().is_none() {
                return;
            }
        }
        self.definitions.insert(key, def);
    }

    fn install(
        &mut self,
        file: FileId,
        key: DefKey,
        pending: PendingDefinition,
        build_id: u32,
        heap: &Heap,
        project: &Project,
    ) {
        let mut def = self
            .definitions
            .remove(&key)
            .unwrap_or_else(|| Definition::new(self.files.len()));
        let already_provided = def.providers.iter().any(|p| p.file == file);
        let unchanged = def.value.as_ref().is_some_and(|old| {
            old.compatible(&pending.value)
                || (already_provided
                    && def.providers.len() == 1
                    && old.equivalent(&pending.value, heap))
        });

        if unchanged {
            if already_provided {
                def.providers.retain(|p| p.file != file);
            } else {
                self.invalidate_users(&mut def, key, build_id, |def, user| {
                    let visible = project.visibility(user);
                    visible.get(file) && !def.visible(visible)
                });
            }
        } else {
            self.invalidate_users(&mut def, key, build_id, |def, user| {
                let visible = project.visibility(user);
                visible.get(file) || def.visible(visible)
            });

            // Only unvisited files can still have a conflicting definition here.
            for p in def.providers.drain(..) {
                if p.file != file {
                    let previous = &mut self.files[p.file.index()];
                    assert_ne!(previous.last_build_id, build_id);
                    previous.dirty = true;
                    previous.defs.retain(|&k| k != key);
                }
            }
        }
        def.providers.push(Provider {
            file,
            location: pending.location,
            documentation: pending.documentation,
        });
        def.value = Some(pending.value);
        self.definitions.insert(key, def);
    }

    /// Commit the definitions from a successfully compiled file. All checks
    /// that can produce a compiler error have already happened.
    pub fn commit(&mut self, pending: PendingFile, heap: &Heap, project: &Project) {
        let PendingFile {
            file,
            build_id,
            definitions,
            uses,
        } = pending;
        let info = &mut self.files[file.index()];

        for usage in info.uses.drain(..) {
            if let Some(def) = self.definitions.get_mut(&usage.key) {
                def.users.clear(file);
                if def.value.is_none() && def.users.iter_ones().next().is_none() {
                    self.definitions.remove(&usage.key);
                }
            }
        }

        for key in std::mem::take(&mut info.defs) {
            if !definitions.contains_key(&key) {
                self.withdraw(file, key, build_id, project);
            }
        }
        for (key, def) in definitions {
            self.install(file, key, def, build_id, heap, project);
            self.files[file.index()].defs.push(key);
        }
        for usage in &uses {
            self.definitions
                .entry(usage.key)
                .or_insert_with(|| Definition::new(self.files.len()))
                .users
                .set(file);
        }
        let info = &mut self.files[file.index()];
        info.uses = uses;
        info.dirty = false;
        info.last_build_id = build_id;
    }

    pub fn gc_roots(&self) -> Vec<Value> {
        let mut roots = Vec::new();
        let defaults = |keys: &[KeywordParam], roots: &mut Vec<Value>| {
            roots.extend(
                keys.iter()
                    .filter_map(|k| k.default_value.map(|obj| obj.value)),
            );
        };
        for def in self.definitions.values().filter_map(|d| d.value.as_ref()) {
            match def {
                DefValue::Constant(obj) | DefValue::StateHandlers(obj) => roots.push(obj.value),
                DefValue::InlineFunction(f) => roots.push(f.body.value),
                DefValue::Macro(id) => roots.push(Value::Closure(*id)),
                DefValue::Function(f) => defaults(&f.keywords, &mut roots),
                DefValue::Type(ty) => {
                    for method in &ty.methods {
                        defaults(&method.keywords, &mut roots);
                    }
                }
                DefValue::Global(_) | DefValue::TypeParent(_) | DefValue::VuLabels(_) => (),
            }
        }
        roots
    }
}
