use crate::read::FileId;
use crate::containers::BitSet;

struct ProjectFile {
    dependencies: Vec<FileId>,
    visible: BitSet<FileId>,
}

struct Project {
    files: Vec<ProjectFile>,
    compilation_order: Vec<FileId>,
}
