// Tracking of definitions for incremental compilation,
// go-to-definition, go-to-use.

use crate::intern::SymId;
use crate::read::{SpanRef, FileId};
use crate::containers::BitSet;
use crate::scheme_object::{Object, ClosureId};

use std::collections::BTreeMap;

/// Key to look up a definition.
enum DefKey {
    Constant(SymId),
    Macro(SymId),
    Global(SymId),
    Type(SymId),
    InlineFunction(SymId),
    Function(SymId),
}

/// The value of the thing being defined (eg: a constant's value),
/// where it's defined, and some metadata.
struct Definition<T, M> {
    location: SpanRef,
    value: T,
    meta: M,
}

/// Metadata for a definition: who defines it and who uses it.
struct DefMeta {
    definer: FileId,
    users: BitSet<FileId>,
}

/// Storage for definitions, sorted by kind
struct Definitions<M> {
    constants: BTreeMap<SymId, Definition<Object, M>>,
    macros: BTreeMap<SymId, Definition<ClosureId, M>>,
}

/// Storage for definitions created by an in-progress file
type PendingDefs = Definitions<()>;

/// Storage for definitions in the compiler
type Defs = Definitions<DefMeta>;

/// Record of a definition being used.
struct Usage {
    key: DefKey,
    loc: SpanRef,
}

struct PendingFile {
    file: FileId,
    definitions: PendingDefs,
    uses: Vec<Usage>,
}

/// The uses and definitions within one file.
struct FileDefs {
    defs: Vec<DefKey>,
    uses: Vec<Usage>,
}

struct CompilerDefs {
    definitions: Defs,
    files: Vec<FileDefs>,
}
