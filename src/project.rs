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
    roots: Vec<NodeId>,
    refs: BTreeMap<NodeId, Object>,
}

pub struct Project {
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
        let id = match obj.value {
            // plain string -> file
            Value::String(s) => NodeId::File(st.intern(heap.strings.get(s))),
            // plain symbol -> library
            Value::Symbol(Symbol::Interned(s)) => NodeId::Library(s),
            // definition
            Value::Pair(_) => {
                let mut args = it(obj);
                let head = args.next_e(heap)?;

                // thing being defined (filname or library)
                let (id, kind) = match head.value {
                    // filename -> file
                    Value::String(s) => {
                        (NodeId::File(st.intern(heap.strings.get(s))), NodeKind::File)
                    }
                    // library or package -> library
                    Value::Symbol(Symbol::Interned(s))
                        if s == sym!("library") || s == sym!("package") =>
                    {
                        let name = args.next_e(heap)?.symi_e()?;
                        (
                            NodeId::Library(name),
                            NodeKind::Library {
                                package: s == sym!("package"),
                            },
                        )
                    }
                    _ => return Err(head.err("expected filename, library or package")),
                };

                // accumulate dependencies, which themselves may be definitions
                let mut dependencies = Vec::new();
                while let Some(arg) = args.next(heap) {
                    dependencies.push(self.parse(arg?, heap, st)?);
                }

                let node = Node { kind, dependencies };

                if self.nodes.insert(id, node).is_some() {
                    return Err(obj.err("duplicate definition"));
                }

                id
            }
            _ => return Err(obj.err("expected project node")),
        };

        self.refs.entry(id).or_insert(obj);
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
    fn finish(mut self, st: &SymbolTable, reader: &mut Reader) -> Result<Project, Error> {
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

        let mut order = Vec::new();
        let mut done = BTreeSet::new();
        let mut active = BTreeSet::new();

        for &id in &self.roots {
            self.visit(id, &mut active, &mut done, &mut order)?;
        }

        let files = self.resolve_files(&order, reader, st)?;
        let visibility = self.build_visibility(&order, &files, reader.num_files());

        Ok(Project {
            node: self.nodes,
            build_order: order,
            files,
            visibility,
        })
    }

    fn visit(
        &self,
        id: NodeId,
        active: &mut BTreeSet<NodeId>,
        done: &mut BTreeSet<NodeId>,
        order: &mut Vec<NodeId>,
    ) -> Result<(), Error> {
        if done.contains(&id) {
            return Ok(());
        }

        if !active.insert(id) {
            return Err(self.refs[&id].err("dependency cycle"));
        }

        for &dep in &self.nodes[&id].dependencies {
            self.visit(dep, active, done, order)?;
        }

        active.remove(&id);
        done.insert(id);
        order.push(id);
        Ok(())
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
        while let Some(form) = forms.next(heap) {
            let root = b.parse(form?, heap, st)?;
            b.roots.push(root);
        }

        b.finish(st, reader)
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
