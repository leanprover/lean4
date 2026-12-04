/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Init.Data.Nat.Basic
public import Init.Data.Option.Basic
public import Init.Data.Ord.Basic
public import Lean.Data.Lsp.InitShutdown

/-!
# Fence of the live layer

File workers write the data of their open files into the live layer. Several writers can write for
the same module: the reporting tasks of an old and a new document version of one worker, and an old
worker that still writes after a restart while its successor already does. Each write carries its
writer, a worker ID and a document version, and the fence compares it with the current writer of the
module, or the writer of its final record:

- Worker IDs grow, so a newer worker always has a larger ID. An older worker never takes over a
  module or a final record from a newer one.
- Within one worker, document versions grow. A write of an older version never replaces the rows of
  a newer one.
- A batch adds rows only to the rows of its own writer, and a worker deletes its own rows and those
  of an older worker.
-/

namespace Lean.Server.ReferenceIndex.Fence

/-- The writer of live rows: a file worker and the document version that it writes. -/
public structure WorkerVersion where
  /-- The id of a file worker that writes rows of a module into the live layer. -/
  workerId : Lsp.WorkerId
  /--
  The document version for which the file worker `WorkerVersion.workerId` writes rows of a module
  into the live layer.
  -/
  version : Nat
deriving BEq, Ord, Inhabited

/--
Whether the writer `w` can replace the rows or the final record of a module in the live layer that
the writer `writer?` wrote: only if `writer?` is not newer than `w`, by worker and then by document
version. With `none`, the module has no rows or final record yet, and `w` can write them.
-/
public def mayReplace (writer? : Option WorkerVersion) (w : WorkerVersion) : Bool :=
  match writer? with
  | some writer => compare writer w != .gt
  | none => true

/--
Whether the writer `w` can add rows to the rows of a module in the live layer that the writer
`writer?` wrote: only to its own rows. With `none`, the module has no rows, so `w` cannot add to
them.
-/
public def mayExtend (writer? : Option WorkerVersion) (w : WorkerVersion) : Bool :=
  writer? == some w

/--
Whether the file worker `workerId` can delete the rows of a module in the live layer that the
writer `writer?` wrote: its own rows and the rows of an older file worker, which it replaces. With
`none`, the module has no rows to delete.
-/
public def mayDelete (writer? : Option WorkerVersion) (workerId : Lsp.WorkerId) : Bool :=
  match writer? with
  | some writer => writer.workerId.value ≤ workerId.value
  | none => false

end Lean.Server.ReferenceIndex.Fence
