/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Schema
import Init.Data.BitVec.Basic
import Init.Data.ToString.Macro
import Init.Data.String.Search
import Init.Data.String.TakeDrop

/-!
# Layout of the reference index on disk

- A base file is `lean-index/core.db` in its library directory.
- The index directory of a workspace is `.lake/lean-index/`
  (`Lean.Server.Storage.WorkspaceSession`). It holds one delta for each toolchain, `core-<key>.db`,
  with the locks `users-<key>.lock` and `indexer-<key>.lock`, and the private directories of the
  running servers. Outside a writable workspace, a server uses a temporary session directory
  instead, with its own delta.
- The live layer of a server is `core.db` in its private directory.
-/

namespace Lean.Server.ReferenceIndex
open System

/--
The name of the index directory of a workspace below `.lake`, and of the directory in a library
directory that holds the base file of this library directory.
-/
public def indexDirName : String := "lean-index"

/--
The key of the library directory `dir` in the delta: relative to the workspace root `root?` if `dir`
is in it, absolute otherwise.
-/
public def libDirKey (root? : Option FilePath) (dir : FilePath) : IO String := do
  let abs := ((← IO.currentDir) / dir).normalize
  if let some root := root? then
    let sep := String.singleton FilePath.pathSeparator
    if let some rel := abs.toString.dropPrefix? (root.normalize.toString ++ sep) then
      return rel.toString
  return abs.toString

/-- The library directory of the key `key` (`libDirKey`). -/
public def libDirOfKey (root? : Option FilePath) (key : String) : FilePath :=
  match root? with
  -- `/` keeps an absolute key as it is.
  | some root => root / key
  | none => FilePath.mk key

/--
The base file of the library directory `dir`. A producer replaces it with a new file through a
rename, as `writeBaseFile` does, and never writes it in place: readers open base files as immutable,
so a write in place can give a reader a mix of old and new pages.
-/
public def baseFileOf (dir : FilePath) : FilePath := dir / indexDirName / "core.db"

/-- Whether `path` is the base file of a library directory (`baseFileOf`). -/
public def isBaseFile (path : FilePath) : Bool :=
  path.fileName == some "core.db" && path.parent.bind (·.fileName) == some indexDirName

/-- The glob pattern of base files, for file watchers. -/
public def baseFileGlob : String := s!"**/{indexDirName}/core.db"

/--
The key of the delta of the toolchain with the sysroot path `sysroot`: the index format version and
a hash of `sysroot`. The sysroot path stays the same for a development build and differs between
installed toolchains.
-/
public def deltaKey (sysroot : FilePath) : String :=
  s!"v{formatVersion}-{(hash sysroot.normalize.toString).toBitVec.toHex}"

/-- The delta of the key `key` in the index directory `dir`. -/
public def deltaFileOfKey (dir : FilePath) (key : String) : FilePath := dir / s!"core-{key}.db"

/--
The indexer lock of the delta of the key `key` in the index directory `dir`: the lock of the one
watchdog that writes this delta.
-/
public def indexerLockOf (dir : FilePath) (key : String) : FilePath := dir / s!"indexer-{key}.lock"

/-- The live layer in the private directory `dir` of a server. -/
public def liveFileIn (dir : FilePath) : FilePath := dir / "core.db"

/--
The key of the delta to which the file `fileName` of an index directory belongs: its database, its
WAL or its shared memory (`deltaFileOfKey`). `none` for another file.
-/
public def keyOfDeltaFile? (fileName : String) : Option String := do
  let rest ← fileName.dropPrefix? "core-"
  let key ← rest.dropSuffix? ".db" <|> rest.dropSuffix? ".db-wal" <|> rest.dropSuffix? ".db-shm"
  return key.toString

/-- The key of the indexer lock with the file name `fileName`, or `none` for another file. -/
public def keyOfIndexerLock? (fileName : String) : Option String := do
  return (← (← fileName.dropPrefix? "indexer-").dropSuffix? ".lock").toString

end Lean.Server.ReferenceIndex
