//! Parser for project files, determines build order and file-level visibility.
use crate::containers::{BitSet, Idx};
use crate::intern::{SymId, SymbolTable, sym};
use crate::read::{FileId, FilePath, Reader};
use crate::scheme_object::{Error, Heap, Object, Symbol, Value, it};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum NodeId {
    File(SymId),
    Library(SymId),
}

enum NodeKind {
    File,
    Library { package: bool },
}

struct Node {
    kind: NodeKind,
    dependencies: Vec<NodeId>,
}

#[derive(Default)]
struct ProjectBuilder {
    nodes: BTreeMap<NodeId, Node>,
    first_seen: Vec<NodeId>,
    refs: BTreeMap<NodeId, Object>,
}

pub struct CompilerSettings {
    pub bugfix_negative_constant: bool,
}

impl CompilerSettings {
    fn parse(form: Object, heap: &Heap, st: &SymbolTable) -> Result<Self, Error> {
        let mut entries = it(form);
        let head = entries.next_e(heap)?;
        if st.lookup(head.symi_e()?) != "compiler-settings" {
            return Err(head.err("expected compiler-settings at the start of the project"));
        }

        let mut bugfix_negative_constant = None;
        while let Some(entry) = entries.next(heap) {
            let [key, value] = it(entry?).collect_exact(heap)?;
            let name = st.lookup(key.symi_e()?);
            match name {
                "bugfix-negative-constant" => {
                    if bugfix_negative_constant.replace(value.bool_e()?).is_some() {
                        return Err(key.err(format!("duplicate compiler setting {name}")));
                    }
                }
                _ => return Err(key.err(format!("unknown compiler setting {name}"))),
            }
        }
        Ok(Self {
            bugfix_negative_constant: bugfix_negative_constant
                .ok_or_else(|| form.err("missing compiler setting bugfix-negative-constant"))?,
        })
    }
}

pub struct Project {
    pub settings: CompilerSettings,
    node: BTreeMap<NodeId, Node>,
    pub build_order: Vec<NodeId>,
    pub files: BTreeMap<SymId, FileId>,
    visibility: Vec<BitSet<FileId>>,
}

impl NodeId {
    pub fn name(&self, st: &SymbolTable) -> String {
        match self {
            NodeId::File(name) => format!("\"{}\"", st.lookup(*name)),
            NodeId::Library(name) => st.lookup(*name).to_string(),
        }
    }
}

impl ProjectBuilder {
    /// Parse a reference or definition: "filename" or (library name deps..) or ("filename" deps...)
    fn parse(&mut self, obj: Object, heap: &Heap, st: &mut SymbolTable) -> Result<NodeId, Error> {
        let (id, definition) = match obj.value {
            Value::String(s) => (NodeId::File(st.intern(heap.strings.get(s))), None),
            Value::Symbol(Symbol::Interned(s)) => (NodeId::Library(s), None),
            Value::Pair(_) => {
                let mut args = it(obj);
                let head = args.next_e(heap)?;
                let (id, kind) = match head.value {
                    Value::String(s) => {
                        (NodeId::File(st.intern(heap.strings.get(s))), NodeKind::File)
                    }
                    Value::Symbol(Symbol::Interned(s))
                        if s == sym!("library") || s == sym!("package") =>
                    {
                        let name = args.next_e(heap)?.symi_e()?;
                        let package = s == sym!("package");
                        (NodeId::Library(name), NodeKind::Library { package })
                    }
                    _ => return Err(head.err("expected filename, library or package")),
                };
                (id, Some((kind, args)))
            }
            _ => return Err(obj.err("expected project node")),
        };

        // Record the name before descending into its dependencies.
        self.refs.entry(id).or_insert_with(|| {
            self.first_seen.push(id);
            obj
        });

        if let Some((kind, mut args)) = definition {
            let mut dependencies = Vec::new();
            while let Some(arg) = args.next(heap) {
                dependencies.push(self.parse(arg?, heap, st)?);
            }
            let node = Node { kind, dependencies };
            if self.nodes.insert(id, node).is_some() {
                return Err(obj.err("duplicate definition"));
            }
        }
        Ok(id)
    }

    /// Resolve filenames from nodes to file ids in the reader's root folder.
    fn resolve_files(
        &self,
        order: &[NodeId],
        reader: &mut Reader,
        st: &SymbolTable,
    ) -> Result<BTreeMap<SymId, FileId>, Error> {
        let sources = reader
            .find_files("gc")
            .map_err(|err| Error { err, loc: None })?;

        let mut files = BTreeMap::new();

        for &id in order {
            let NodeId::File(name) = id else {
                continue;
            };

            let filename = st.lookup(name);
            let path = match sources.get(filename).map(Vec::as_slice) {
                Some([path]) => path,
                Some(paths) => {
                    let candidates = paths
                        .iter()
                        .map(|p| format!("  {}", p.display()))
                        .collect::<Vec<_>>()
                        .join("\n");

                    return Err(self.refs[&id]
                        .err(format!("ambiguous source file \"{filename}\":\n{candidates}")));
                }
                None => {
                    return Err(
                        self.refs[&id].err(format!("couldn't find source file \"{filename}.gc\""))
                    );
                }
            };

            let file_id = reader.intern_file(&FilePath::Relative(path.clone()));
            files.insert(name, file_id);
        }

        Ok(files)
    }

    fn build_visibility(
        &self,
        order: &[NodeId],
        files: &BTreeMap<SymId, FileId>,
        num_files: usize,
    ) -> Vec<BitSet<FileId>> {
        let mut visibility = vec![BitSet::new(0); num_files];
        let mut libraries = BTreeMap::new();

        for &id in order {
            let mut visible = BitSet::new(num_files);
            for &dep in &self.nodes[&id].dependencies {
                match dep {
                    NodeId::File(name) => {
                        let file = files[&name];
                        visible.set(file);
                        visible.set_bits(&visibility[file.index()]);
                    }
                    NodeId::Library(name) => visible.set_bits(&libraries[&name]),
                }
            }
            match id {
                NodeId::File(name) => visibility[files[&name].index()] = visible,
                NodeId::Library(name) => {
                    libraries.insert(name, visible);
                }
            }
        }
        visibility
    }

    /// Convert to a project, creating an error if any libraries are undefined.
    fn finish(
        mut self,
        st: &SymbolTable,
        reader: &mut Reader,
        settings: CompilerSettings,
    ) -> Result<Project, Error> {
        for (&id, obj) in &self.refs {
            if self.nodes.contains_key(&id) {
                continue;
            }

            match id {
                NodeId::File(_) => {
                    self.nodes.insert(
                        id,
                        Node {
                            kind: NodeKind::File,
                            dependencies: vec![],
                        },
                    );
                }
                NodeId::Library(s) => {
                    return Err(obj.err(format!("undefined library or package {}", st.lookup(s))));
                }
            }
        }

        let order = self.build_order()?;
        let files = self.resolve_files(&order, reader, st)?;
        let visibility = self.build_visibility(&order, &files, reader.num_files());

        Ok(Project {
            settings,
            node: self.nodes,
            build_order: order,
            files,
            visibility,
        })
    }

    /// Among nodes whose dependencies are satisfied, take the first mentioned in the project.
    fn build_order(&self) -> Result<Vec<NodeId>, Error> {
        let mut ready = BTreeSet::new();
        let mut dependents = BTreeMap::<NodeId, Vec<usize>>::new();
        let mut remaining = Vec::new();
        for (index, id) in self.first_seen.iter().enumerate() {
            let deps = &self.nodes[id].dependencies;
            remaining.push(deps.len());
            if deps.is_empty() {
                ready.insert(index);
            }
            for &dep in deps {
                dependents.entry(dep).or_default().push(index);
            }
        }

        let mut order = Vec::new();
        while let Some(index) = ready.pop_first() {
            let id = self.first_seen[index];
            order.push(id);
            if let Some(users) = dependents.remove(&id) {
                for user in users {
                    remaining[user] -= 1;
                    if remaining[user] == 0 {
                        ready.insert(user);
                    }
                }
            }
        }

        // Follow unresolved dependencies to report a node on the cycle itself.
        if let Some(&start) = dependents.keys().next() {
            let mut seen = BTreeSet::new();
            let mut id = start;
            while seen.insert(id) {
                let deps = &self.nodes[&id].dependencies;
                id = *deps.iter().find(|d| dependents.contains_key(d)).unwrap();
            }
            return Err(self.refs[&id].err("dependency cycle"));
        }
        Ok(order)
    }
}

pub fn parse_project_file(
    contents: Object,
    reader: &mut Reader,
    heap: &mut Heap,
    st: &mut SymbolTable,
) -> Result<Project, String> {
    let mut b = ProjectBuilder::default();
    let mut forms = it(contents);

    let run = || {
        let settings = CompilerSettings::parse(forms.next_e(heap)?, heap, st)?;
        while let Some(form) = forms.next(heap) {
            b.parse(form?, heap, st)?;
        }

        b.finish(st, reader, settings)
    };

    run().map_err(|e| format!("{}\n{}", e.err, reader.format_err_span(&e.loc)))
}

/// Read project file from disk and parse it.
pub fn parse_project_from_file(
    path: PathBuf,
    reader: &mut Reader,
    heap: &mut Heap,
    st: &mut SymbolTable,
) -> Result<Project, String> {
    let file_id = reader.intern_file(&FilePath::Relative(path));
    let contents = reader.update_file_from_disk(file_id, heap, st)?.code;
    parse_project_file(contents, reader, heap, st)
}

impl Project {
    pub fn visibility(&self, file: FileId) -> &BitSet<FileId> {
        &self.visibility[file.index()]
    }

    /// Collect the files needed to build the given nodes
    pub fn get_build_order(
        &self,
        nodes: &[NodeId],
        st: &SymbolTable,
    ) -> Result<Vec<SymId>, String> {
        self.collect_files(nodes, st, true)
    }

    // Collect the files belonging to the given package
    pub fn get_package_files(
        &self,
        package: NodeId,
        st: &SymbolTable,
    ) -> Result<Vec<SymId>, String> {
        self.collect_files(&[package], st, false)
    }

    fn collect_files(
        &self,
        nodes: &[NodeId],
        st: &SymbolTable,
        include_packages: bool,
    ) -> Result<Vec<SymId>, String> {
        let mut seen = BTreeSet::new();
        let mut pending = nodes.to_vec();

        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }

            for &dep in &self
                .node
                .get(&id)
                .ok_or_else(|| format!("unknown node: {}", id.name(st)))?
                .dependencies
            {
                if !include_packages
                    && matches!(self.node[&dep].kind, NodeKind::Library { package: true })
                {
                    continue;
                }

                pending.push(dep);
            }
        }

        Ok(self
            .build_order
            .iter()
            .filter_map(|&id| match id {
                NodeId::File(name) if seen.contains(&id) => Some(name),
                _ => None,
            })
            .collect())
    }
}
