/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Indexer
import Init.Data.ToString.Macro
import Init.Data.String.Legacy
import Init.While
import Std.Data.Iterators.Producers.Range
import Std.Data.Iterators.Combinators.StepSize

/-!
# Base files

`lean --ilean-index <out> <list file>` writes a base file of the reference index from the module
artifacts in the list file. The install of a toolchain writes `lib/lean/lean-index/core.db` for
the core library directory. A development build of Lean has this base file only after a run of its
test suite, which writes it for the tests that start a language server. The CI of a package or the
admin of a cloud setup writes base files for other library directories in the same way.

The indexer and the schema belong to the toolchain, so callers do not need to know SQLite.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite

/--
The result of writing a base file: the base file is written, or it is not written because one of
its module artifacts has another version of the artifact format, for example because an older
`lean` wrote it.
-/
public inductive BaseFileResult where
  /-- `writeBaseFile` wrote the base file. -/
  | written
  /--
  `writeBaseFile` wrote no base file, because the module artifact at `path` has another version of
  the artifact format, for example because an older `lean` wrote it.
  -/
  | otherFormat (path : System.FilePath)

/--
Writes a base file to `out` from the module artifacts at `artifacts`: inserts all rows, then creates
the lookup indexes (`Indexer.finishFirstBuild`). Writes a temporary file and then replaces `out`,
so that readers of an old base file keep a consistent view. Writes nothing if an artifact has
another format, and fails if an artifact cannot be read.

If several artifacts hold the same module, the first one counts, as the first library directory on
the search path does for the language server. The others are logged with `log`.
-/
def writeBaseFile
    (out : System.FilePath) (artifacts : Array System.FilePath) (log : String → IO Unit)
    : IO BaseFileResult := do
  let tmp := out.addExtension s!"tmp.{← IO.Process.getPID}"
  removeTmp tmp
  -- The sorter that builds the lookup indexes writes large temporary files, next to `out`.
  let dir := (out.parent.getD ".").toString
  setTempDirectory (if dir.isEmpty then "." else dir)
  -- Bounds the number of artifacts in memory at once.
  let batchSize := 500
  let db ←
    try
      Connection.open tmp
    catch e =>
      removeTmp tmp
      throw e
  try
    -- The file is private until the rename. Defensive mode refuses `journal_mode = OFF`.
    db.exec "PRAGMA synchronous = OFF"
    createSchema db .base
    let ix ← Indexer.new db .base
    let mut seen : Std.HashMap Name System.FilePath := {}
    for start in (0...artifacts.size).iter.stepSize batchSize do
      let batch := artifacts.extract start (start + batchSize)
      let mut ileans := #[]
      for path in batch do
        let read ←
          try
            Ilean.read path
          catch e =>
            throw <| .userError s!"cannot read {path}: {e}"
        let { header, ilean } ←
          match read with
          | .ok decoded => pure decoded
          | .error (.badVersion _) =>
            db.close
            removeTmp tmp
            return .otherFormat path
          | .error e => throw <| .userError s!"cannot read {path}: {e}"
        if let some first := seen[ilean.module]? then
          log s!"skipping {path}: {first} already holds the module {ilean.module}"
          continue
        seen := seen.insert ilean.module path
        ileans := ileans.push (header, ilean)
      ix.withBatch do
        for (header, ilean) in ileans do
          ix.writeModule ilean (some header.contentHash)
    ix.finishFirstBuild
    -- The build leaves free pages in the file. Without them, the file of core is 12 % smaller.
    db.exec "VACUUM"
    db.close
    IO.FS.replaceFile tmp out
    return .written
  catch e =>
    -- The close releases the file, which Windows needs for the removal.
    discard <| db.close.toBaseIO
    removeTmp tmp
    throw e
where
  removeTmp (tmp : System.FilePath) : BaseIO Unit := do
    for p in #[tmp.toString, tmp.toString ++ "-journal"] do
      discard <| (IO.FS.removeFile p).toBaseIO

/--
Writes a base file to `out` from the module artifacts listed in `listFile`, one path per line.
-/
public def writeBaseFileFromList (out listFile : System.FilePath) (log : String → IO Unit)
    : IO BaseFileResult := do
  let lines ← IO.FS.lines listFile
  let artifacts := lines.filter (!·.isEmpty) |>.map System.FilePath.mk
  writeBaseFile out artifacts log

end Lean.Server.ReferenceIndex
