//! This file implements the compiler's frontend, the framework used to compile functions.

use crate::definition::DefinitionContext;
use crate::goos::Goos;
use crate::scheme_object::{Error, Object, it};

pub(crate) struct FileCompiler<'a> {
    pub goos: &'a mut Goos,
    pub defs: DefinitionContext<'a>,
}

impl FileCompiler<'_> {
    pub fn compile_file(&mut self, _code: Object) -> Result<(), Error> {
        Ok(())
    }

}
