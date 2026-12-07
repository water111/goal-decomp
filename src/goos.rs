use crate::read::{FileId, FilePath, Reader, SpanRef};
use crate::scheme_object::{Heap, Object};
use crate::intern::SymbolTable;
use std::path::PathBuf;

pub struct Goos {
    reader: Reader,
    pub heap: Heap,
    st: SymbolTable,
    repl_file: FileId,
}

pub struct Error {
    err: String,
    loc: Option<SpanRef>,
}

impl Goos {
    pub fn new(root_path: PathBuf) -> Self {
        let mut reader = Reader::new(root_path);
        let repl_file = reader.intern_file(&FilePath::Virtual("repl".to_owned()));
        Self { reader, heap: Heap::new(), st: SymbolTable::default(), repl_file }
    }

    pub fn read_eval_print(&mut self, input: String) -> Result<String, String> {
        let read_result = self
            .reader
            .update_file_contents(self.repl_file, input, &mut self.heap, &mut self.st)?;
        


        let mut ret = String::new();
        read_result.code.write(&self.heap, &self.st, &mut ret).unwrap();
        Ok(ret)
    }

    pub fn eval(&mut self, obj: &Object) -> Result<Object, Error> {
        

        Ok(Object::empty_list())
    }
}
