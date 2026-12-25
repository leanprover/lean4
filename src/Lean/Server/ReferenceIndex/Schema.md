# Schema of the reference index

Each layer of the reference index is one SQLite file. `Schema.lean` creates its schema, and this file describes the schema. The module docstring of `Schema.lean` describes the layers and how queries combine them.

Keep this file current when you change the schema. A schema change also needs a new `formatVersion` (see `tests/elab/reference_index_format_version.lean`).

## Conventions

- Ids are local to one layer. Queries join the layers by the text of names, not by ids.
- A column whose name ends in `name_id` holds the `id` of a row in `name`. A column whose name ends in `module_id` holds the `id` of a row in `module`.
- A flag column (`is_*`) holds 1 for true and 0 for false.
- Ranges are LSP ranges: 0-based lines, and characters in UTF-16 code units.
- Times are nanoseconds since the Unix epoch.
- A 64-bit hash is stored as a signed 64-bit integer.
- Every data table has a primary key that starts with `module_id`, so the rows of a module form one key range. `symbol_trigram` is the exception, and `symbol` holds its row ids for each module.

## File header

| Field | Value |
|---|---|
| `PRAGMA application_id` | `0x4C45414E`, that is, `LEAN` in ASCII (`applicationId`). |
| `PRAGMA user_version` | The format version (`formatVersion`). |

## Tables of each kind of layer

| Table | Base file | Delta | Live layer |
|---|---|---|---|
| `name`, `ident`, `ref`, `decl`, `module_import` | yes | yes | yes |
| `module` | yes | yes | yes, with two more columns |
| `symbol`, `symbol_trigram` | yes | yes | yes, but always empty |
| `artifact`, `library_dir`, `delta_state` | no | yes | no |
| `worker_final`, `live_state` | no | no | yes |

## Tables of all layers

### `name`

Each row is a name that the layer uses: the name of a module or of a declaration. Other tables refer to names by id, so the text of a name exists only once in each layer. A sweep removes the names that no row uses.

| Column | Type | Description |
|---|---|---|
| `id` | `INTEGER PRIMARY KEY` | The id that the `*name_id` columns hold. |
| `value` | `TEXT NOT NULL UNIQUE` | The text of the name, as `Name.toString` gives it. |

### `ident`

Each row is an ident that references refer to: a constant or a local variable. Only the live layer has local variables. A sweep removes the idents that no reference uses.

| Column | Type | Description |
|---|---|---|
| `id` | `INTEGER PRIMARY KEY` | The id that `ref.ident_id` and `symbol.ident_id` hold. |
| `module_name_id` | `INTEGER NOT NULL` | The module that declares the constant, or the module that contains the local variable. |
| `name_id` | `INTEGER` | The name of the constant. `NULL` for a local variable. |
| `local_number` | `INTEGER` | The number of the local variable. `NULL` for a constant. The file worker numbers the local variables of a document version in the order in which it first reports them. |

A `CHECK` requires exactly one of `name_id` and `local_number`. Two partial unique indexes keep each ident once and serve the lookups of the indexer and the reader: `ident_constant` on `(name_id, module_name_id)` for constants, and `ident_local` on `(module_name_id, local_number)` for local variables. A unique constraint over all three columns would not prevent duplicates, because each row has a `NULL` in one of them, and SQLite treats `NULL` values as distinct.

### `module`

Each row is a module that the layer holds. A layer holds a module if it has this row, also if it has no other rows for the module. For each module, the first layer that holds it hides the rows of the module in the later layers.

| Column | Type | Description |
|---|---|---|
| `id` | `INTEGER PRIMARY KEY` | The id that the `module_id` columns hold. |
| `name_id` | `INTEGER NOT NULL UNIQUE` | The name of the module. |
| `content_hash` | `INTEGER` | The content hash from the header of the `.ilean` file of the module (`ByteArray.hash` of its body). `NULL` in the live layer. |

The live layer has two more columns:

| Column | Type | Description |
|---|---|---|
| `worker_id` | `INTEGER NOT NULL` | The file worker that wrote the rows of the module. |
| `doc_version` | `INTEGER NOT NULL` | The document version of the rows. |

### `ref`

Each row is a reference of a module to an ident: a use, or the definition. If an `.ilean` file has the same reference two times, only the first one gets a row. A reference that spans several lines gets no row: it is the syntax of a term around an identifier with its own reference, such as `do c`, or of a generated constant, such as `unsafe_impl_1`. Thus each row has one line, and a query for the references at a position reads only the references on its line.

| Column | Type | Description |
|---|---|---|
| `module_id` | `INTEGER NOT NULL` | The module whose source contains the reference. |
| `line`, `start_char`, `end_char` | `INTEGER NOT NULL` | The range of the reference: its line, and the characters where it starts and ends. |
| `ident_id` | `INTEGER NOT NULL` | The ident that the reference refers to. |
| `is_def` | `INTEGER NOT NULL` | 1 for the definition of the ident, 0 for a use. |
| `parent_name_id` | `INTEGER` | The name of the declaration that contains the reference. `NULL` if the `.ilean` file gives no declaration, for example for the name of a declaration itself. |

Primary key: `(module_id, line, start_char, end_char, ident_id)`, without row ids.

### `decl`

Each row is a declaration of a module. The incoming calls of the call hierarchy take the ranges of the declaration that contains a reference (`ref.parent_name_id`) from this table.

| Column | Type | Description |
|---|---|---|
| `module_id` | `INTEGER NOT NULL` | The module that contains the declaration. |
| `name_id` | `INTEGER NOT NULL` | The name of the declaration. |
| `start_line`, `start_char`, `end_line`, `end_char` | `INTEGER NOT NULL` | The range of the whole declaration. |
| `sel_line`, `sel_start_char`, `sel_end_char` | `INTEGER` | The selection range of the declaration, usually the range of its name: its line, and the characters where it starts and ends. `NULL` if the selection range is the range of the whole declaration: the indexer stores a selection range that equals the range, or that spans several lines, in this way. A selection range over several lines is the whole command of a generated declaration, such as an auxiliary of `macro_rules`, and can even reach beyond the range. A `CHECK` requires all three columns or none. |

Primary key: `(module_id, name_id)`, without row ids.

### `module_import`

Each row is a direct import of a module. Repeated imports of the same module give one row, with merged flags.

| Column | Type | Description |
|---|---|---|
| `module_id` | `INTEGER NOT NULL` | The importing module. |
| `imported_name_id` | `INTEGER NOT NULL` | The imported module. |
| `is_private` | `INTEGER NOT NULL` | 1 for a private import. A merged row is private only if all of its imports are private. |
| `is_all` | `INTEGER NOT NULL` | 1 for `import all`. A merged row has the flag if one of its imports has it. |
| `meta_kind` | `INTEGER NOT NULL` | 0 for an import without `meta`, 1 for `meta import`, and 2 for a merged row with imports with and without `meta`. |

Primary key: `(module_id, imported_name_id)`, without row ids.

### `symbol`

Each row is a constant that a module defines. The workspace symbol search uses this table and `symbol_trigram`. The live layer leaves both tables empty, and the symbol search reads the definitions in `ref` of the live layer instead.

| Column | Type | Description |
|---|---|---|
| `module_id` | `INTEGER NOT NULL` | The module that defines the constant. |
| `ident_id` | `INTEGER NOT NULL` | The ident of the constant. |
| `trigram_rowid` | `INTEGER NOT NULL` | The row id of the user-facing name of the constant in `symbol_trigram`. |
| `is_private` | `INTEGER NOT NULL` | 1 if the constant is private. |

Primary key: `(module_id, ident_id)`, without row ids.

### `symbol_trigram`

An FTS5 table with the trigram tokenizer: the index of the user-facing names of the constants in `symbol`. The user-facing name of a private constant is its name without the private prefix.

| Column | Description |
|---|---|
| `rowid` | The length of the name times 2^40, plus a counter (`symbolRowId`). Thus a scan in row id order finds the short names first. |
| `name` | The user-facing name. |

An indexer adds the names of one write transaction in the order of their row ids (`Indexer.withBatch`). FTS5 writes its pending data to the database at each row id that is not above the row id before it in the same transaction, so names in the order of their modules would give one small segment for nearly each name.

The options of the table:

- `content = ''`: the table stores only the index, not the names.
- `contentless_delete = 1`: the indexer can delete rows, although the table stores no names.
- `detail = 'none'`: the index stores no positions of trigrams, so a query cannot ask for adjacent trigrams. A query for all trigrams of the words of a search finds a superset of the matches, and the symbol search then examines the names (`SymbolQuery.matches`).

## Tables of the delta

The maintainer writes `artifact` and `library_dir`, its records of the artifacts on the search path (`Lean.Server.ReferenceIndex.Artifacts`), through `RecordStatements`.

### `artifact`

Each row is the record of a `.ilean` file in a library directory: its stat and content hash when the index last got up to date with it, by copying it into the delta or by finding its content in the delta or a base file. A module has at most one row, for the artifact that counts for it: the one in the first library directory of the search path that has one. The full stat scan skips a file if its stat equals its row: `lean -i` replaces an artifact with a new file, so a new version has a new modification time or size. Its file id can be the one of the old version. The rows are up to date only with the search path and the base files of `delta_state.base_state`.

| Column | Type | Description |
|---|---|---|
| `library_dir_id` | `INTEGER NOT NULL` | The library directory of the file. |
| `module_name_id` | `INTEGER NOT NULL` | The module of the file. |
| `inode` | `INTEGER NOT NULL` | The file id of the file (`IO.FS.Metadata.fileId`). |
| `mtime_ns` | `INTEGER NOT NULL` | The modification time of the file. |
| `size` | `INTEGER NOT NULL` | The size of the file in bytes. |
| `content_hash` | `INTEGER NOT NULL` | The content hash from the header of the file. |

Primary key: `(library_dir_id, module_name_id)`, without row ids.

### `library_dir`

Each row is a library directory that the delta has records for. The maintainer adds the directories of its search path when it starts. A directory that is not on the search path of the watchdog that writes the delta keeps its rows while it exists: another watchdog of the delta can have it on its search path, or a later run. The requests of a server skip the modules without a source file on its own source search path. Once an artifact of the directory is gone, the maintainer deletes its `artifact` row and the data of its module. Once the directory is gone, the maintainer also deletes its row.

| Column | Type | Description |
|---|---|---|
| `id` | `INTEGER PRIMARY KEY` | The id that `artifact.library_dir_id` holds. |
| `key` | `TEXT NOT NULL UNIQUE` | The key of the directory (`libDirKey`): relative to the workspace root if the directory is in the workspace, absolute if not. |

### `delta_state`

The one row of this table holds the state of the delta.

| Column | Type | Description |
|---|---|---|
| `id` | `INTEGER PRIMARY KEY` | Always 0: with `CHECK (id = 0)`, the table keeps one row. |
| `rewrites` | `INTEGER NOT NULL` | The number of module rewrites and deletions since the last sweep of `name` and `ident`. A sweep runs when this number gets to the number of modules in the delta. |
| `next_symbol_counter` | `INTEGER NOT NULL` | The counter for the next row id of `symbol_trigram`. |
| `base_state` | `TEXT NOT NULL` | The search path and the base files that the `artifact` rows are up to date with: the id of each library directory of the search path, in order, with the stat of its base file and whether the maintainer can use it. The maintainer checks all modules again when the current state differs. Empty in a new delta. |

## Tables of the live layer

### `worker_final`

Each row is the last document version of a module that its file worker finalized. The row stays when the worker starts a newer version. A version whose header setup failed also gets a row, although the worker writes no other rows for it. After a crash of a worker, or its exit for a restart, the watchdog keeps all rows of the worker while the file stays open, also its row in this table. After the exit of a worker whose file closed, the watchdog deletes its rows, also its row here.

| Column | Type | Description |
|---|---|---|
| `module_name_id` | `INTEGER PRIMARY KEY` | The module of the file. |
| `worker_id` | `INTEGER NOT NULL` | The file worker. |
| `version` | `INTEGER NOT NULL` | The finalized document version. |

### `live_state`

The one row of this table holds the rewrite count of the live layer, which all its writers share.

| Column | Type | Description |
|---|---|---|
| `id` | `INTEGER PRIMARY KEY` | Always 0: with `CHECK (id = 0)`, the table keeps one row. |
| `rewrites` | `INTEGER NOT NULL` | The number of resets and deletions of module rows since the last sweep of `name` and `ident`. A sweep runs when this number gets to the number of modules in the live layer. |

## Lookup indexes

The first build of a base file or of the delta creates these indexes only at its end. Readers treat a delta without them as empty. A base file gets them before it is renamed into place, so readers never see one without them. The live layer creates them together with its tables.

| Index | Columns | Use |
|---|---|---|
| `ref_by_ident` | `ref (ident_id, is_def)` | The references of an ident, with or without its definition. |
| `module_import_by_imported_name` | `module_import (imported_name_id)` | The modules that import a module. |
| `symbol_by_trigram_rowid` | `symbol (trigram_rowid)`, unique | The `symbol` row of a row of `symbol_trigram`. |
