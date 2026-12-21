//! This file has the main compiler struct, owning the full compiler state,
//! and implements the compiler-specific REPL behavior.

use crate::codegen::Codegen;
use crate::definition::CompilerDefs;
use crate::frontend::FileCompiler;
use crate::goos::Goos;
use crate::intern::{SymId, sym};
use crate::project::{self, Project, parse_project_from_file};
use crate::read::{FileId, FilePath};
use crate::scheme_object::{Error, Object, Pair, PairId, Symbol, Value, it};
use crate::type_system::TypeSpecTable;
use std::path::{Path, PathBuf};

/// Main compiler struct. Runs the compiler REPL, manages incremental compilation logic,
/// runs compilation stages.
pub struct Compiler {
    goos: Goos,
    project: Project,
    pub want_exit: bool,
    repl_file: FileId,
    last_targets: Option<Vec<project::NodeId>>,
    defs: CompilerDefs,
    specs: TypeSpecTable,
    build_id: u32,
    obj_dir: PathBuf,
    codegen: Codegen,
}

impl Compiler {
    /// Create a new compiler for the given project. Validates the project file and loads the project.
    pub fn new(project_path: PathBuf) -> Result<Self, String> {
        let dir = project_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let proj_file = project_path
            .file_name()
            .ok_or_else(|| "project path is not a file")?;
        let mut goos = Goos::new(dir.to_path_buf())?;
        let repl_file = goos
            .reader
            .intern_file(&FilePath::Virtual("goal-repl".to_owned()));
        let project = parse_project_from_file(
            proj_file.into(),
            &mut goos.reader,
            &mut goos.heap,
            &mut goos.st,
        )?;
        let mut defs = CompilerDefs::new(goos.reader.num_files());
        for (&name, &file) in &project.files {
            defs.set_file_name(file, goos.st.lookup(name));
        }
        println!("loaded project with {} nodes", project.build_order.len());
        Ok(Self {
            goos,
            project,
            want_exit: false,
            repl_file,
            last_targets: None,
            defs,
            specs: TypeSpecTable::default(),
            build_id: 1,
            obj_dir: dir.join("obj"),
            codegen: Codegen::new(),
        })
    }

    /// Handle input from the REPL, returning what should be printed.
    pub fn handle_repl(&mut self, input: &str) -> Result<String, String> {
        let read_result = self.goos.reader.update_file_contents(
            self.repl_file,
            input.to_string(),
            &mut self.goos.heap,
            &mut self.goos.st,
        )?;

        let eval_result = self
            .repl_body(read_result.code)
            .map_err(|e| format!("{}\n{}", e.err, self.goos.reader.format_err_span(&e.loc)));

        // No temporary values or pending definitions survive REPL evaluation.
        self.goos
            .heap
            .gc_and_report(self.defs.gc_roots().into_iter());
        eval_result
    }

    /// Evaluate a list of forms in the REPL.
    fn repl_body(&mut self, rest: Object) -> Result<String, Error> {
        let mut ret = String::new();
        let mut p = it(rest);
        while let Some(it) = p.next(&self.goos.heap) {
            let it = it?;
            ret.push_str(self.repl_eval(it)?.as_str());
        }
        Ok(ret)
    }

    /// Evaluate a single form in the REPL.
    fn repl_eval(&mut self, obj: Object) -> Result<String, Error> {
        match obj.value {
            Value::Pair(p) => self.repl_eval_pair(p),
            _ => Err(obj.err("unsupported REPL input")),
        }
    }

    /// Get the pair from the goos heap.
    fn pair(&self, p: PairId) -> &Pair {
        &self.goos.heap.pairs.get(p)
    }

    /// Evaluate a pair in the REPL -- dispatch for GOAL REPL.
    fn repl_eval_pair(&mut self, p: PairId) -> Result<String, Error> {
        let p = self.pair(p);
        if let Value::Symbol(Symbol::Interned(sid)) = p.car.value {
            match sid {
                sym!("m") => self.repl_eval_m(p.cdr),
                sym!("collect-goal-nodes") => self.repl_eval_collect_goal_nodes(p.cdr),
                _ => Err(p.car.err("unsupported REPL input")),
            }
        } else {
            Err(p.car.err("expected symbol"))
        }
    }

    fn project_target(&mut self, target: Object) -> Result<project::NodeId, Error> {
        match target.value {
            Value::Symbol(Symbol::Interned(name)) => Ok(project::NodeId::Library(name)),
            Value::String(s) => {
                let name = self.goos.st.intern(self.goos.heap.strings.get(s));
                Ok(project::NodeId::File(name))
            }
            Value::Pair(p) if self.pair(p).car.symi_e()? == sym!("quote") => {
                let [name] = it(self.pair(p).cdr).collect_exact(&self.goos.heap)?;
                Ok(project::NodeId::Library(name.symi_e()?))
            }
            _ => Err(target.err("expected a library name or filename")),
        }
    }

    /// (collect-goal-nodes node-name) lists every file in build order, even if up to date.
    fn repl_eval_collect_goal_nodes(&mut self, rest: Object) -> Result<String, Error> {
        let [node] = it(rest).collect_exact(&self.goos.heap)?;
        let target = self.project_target(node)?;
        let order = self
            .project
            .get_build_order(&[target], &self.goos.st)
            .map_err(|e| node.err(e))?;
        let names: Vec<_> = order
            .into_iter()
            .map(|name| project::NodeId::File(name).name(&self.goos.st))
            .collect();
        Ok(format!("({})", names.join(" ")))
    }

    /// Evaluate the make form.
    fn repl_eval_m(&mut self, rest: Object) -> Result<String, Error> {
        let build_id = self.build_id;
        self.build_id += 1;
        let mut p = it(rest);
        let targets = if p.ended() {
            if let Some(last) = &self.last_targets {
                last.clone()
            } else {
                return Err(rest.err("No target specified. Specify a target package name."));
            }
        } else {
            let mut targets = Vec::new();
            while let Some(target) = p.next(&self.goos.heap) {
                targets.push(self.project_target(target?)?);
            }
            self.last_targets = Some(targets.clone());
            targets
        };

        let build_order = self
            .project
            .get_build_order(&targets, &self.goos.st)
            .map_err(|e| rest.err(e.as_str()))?;

        println!("Targets have {} dependencies", build_order.len());

        for target in build_order {
            self.make_file(target, build_id)?;
        }

        Ok("ok".to_string())
    }

    /// Make a file, as a step in a build. Assumes that dependencies are already rebuilt.
    fn make_file(&mut self, target: SymId, build_id: u32) -> Result<(), Error> {
        let &file = self
            .project
            .files
            .get(&target)
            .ok_or_else(|| format!("unknown target: {}", self.goos.st.lookup(target)))?;

        let (contents, changed) = self.goos.reader.read_from_disk(file)?;

        let name = self.goos.st.lookup(target).to_owned();
        let path = self.obj_dir.join(format!("{name}.o"));
        if !changed && !self.defs.is_dirty(file) && path.is_file() {
            self.defs.mark_visited(file, build_id);
            println!("{} is up to date", self.goos.st.lookup(target));
            return Ok(());
        }

        if changed {
            println!("{} changed on disk", self.goos.st.lookup(target));
        } else {
            println!("{} is dirty", self.goos.st.lookup(target));
        }

        // read the file. If it fails, it preserves the old version
        // TODO: this currently re-parses even if the file on disk is unchanged.
        // This avoids storing forms, so it's not clearly a bad idea.
        let read_result = self.goos.reader.update_file_contents(
            file,
            contents,
            &mut self.goos.heap,
            &mut self.goos.st,
        )?;

        let defs = self.defs.begin_file(file, build_id, self.project.visibility(file));
        let mut fc = FileCompiler::new(
            &mut self.goos,
            &mut self.specs,
            defs,
            &self.project.settings,
            &self.codegen,
        );
        let bytes = fc.compile_file(read_result.code, &name)?;

        std::fs::create_dir_all(&self.obj_dir)
            .and_then(|_| std::fs::write(&path, bytes))
            .map_err(|e| format!("couldn't write {}: {e}", path.display()))?;

        // Commit definitions (can't fail)
        let pending = fc.defs.finish();
        self.defs.commit(pending, &self.goos.heap, &self.project);
        Ok(())
    }
}
