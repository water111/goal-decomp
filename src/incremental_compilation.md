# Incremental Compilation Design

When reading a file, the compiler stores the text and revision ID of the file. The revision ID is incremented each time a file is updated. The reader maintains a list of files, storing the name, contents, ID, and parsed code.

We start with a file-level graph of dependencies, specified by the user in the project file. Conceptually, this a list of files that should be included, and which files they depend on. This is used to construct the initial compilation order.

During compilation, the compiler tracks the source file of each definition. When accessing a definition, it checks to make sure that the source file is a dependency of the current file, then records this symbol-level dependency. It writes new definitions into a separate definition list which can be discarded or inspected before inserting into the compiler's main dependency graph.

During incremental compilation, it's important that we can recover from compilation errors. We accomplish this by always leaving the graph in a consistent state with dirty flags.

When compiling any file for any reason, we iterate over its dependencies, find dirty flags, and compile to resolve them. We don't have to propagte all dirty flags as soon as we set them since we require the compiler to always iterate dependencies first.

The rough process for each file is:
- Check if file has changed on disk. If so, try reading it.
- If reading fails, stop here and present error. Restarting will still see the change and continue. (or, if the user reverts their change, it will continue correctly).
- If reading succeeds, the reader stores the contents and increments the version. Set the dirty flag to indicate we haven't compiled the newly read code yet. Currently the reader doesn't store the parsed code, but we may reconsider this.
- Try compiling the file.
  - If it fails, stop here, we'll try again due to the dirty flag.
  - If we use a definition in one of our dependencies -- this is safe and fine, we've already scanned it and confirmed it's not dirty.
  - If we use a definition in one of our dependents or our own old version -- the compiler flags this and throws an error. Same as fresh compilation.
  - If we redefine something -- it's allowed only if the original definition isn't visible.
  - If we use a definition in our new version -- ok, same as fresh compilation.
  - Look at our definitions. If we change or remove a definition, mark users dirty and disconnect their uses. Unchanged definitions don't propagate dirtiness, but should update their source location. If we add a definition that conflicts with a non-visible definition, check to see if we've visited the defining file in this pass. If so, throw an error, otherwise use our definition and flag the definer as dirty.
  - If we get this far, commit the definitions and remove the dirty flag.

Note that you can't check a single dirty flag by itself to know the state of a file -- you must check a file dependencies too. Additionally, `dirty` represents that the compiler and the reader's copy of the parsed code aren't up to date -- it doesn't involve the file on disc at all.
