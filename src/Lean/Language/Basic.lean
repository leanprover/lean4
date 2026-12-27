/-
Copyright (c) 2023 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The generic interface of a `#lang` language processor used by the language server and cmdline
driver. See the [server readme](../Server/README.md#worker-architecture) for an overview.

Authors: Sebastian Ullrich
-/

module

prelude
public import Lean.Parser.Types
public import Lean.Util.Trace
import Lean.Elab.InfoTree.Basic

public section

set_option linter.missingDocs true

namespace Lean.Language

/--
`MessageLog` with interactive diagnostics.

Can be created using `Diagnostics.empty` or `Diagnostics.ofMessageLog`.
-/
structure Snapshot.Diagnostics where
  private mk ::
  /-- Non-interactive message log. -/
  msgLog : MessageLog
  /--
  Dynamic mutable slot usable by the language server for memorizing interactive diagnostics. If
  `none`, interactive diagnostics are not remembered, which should only be used for messages not
  containing any interactive elements as client-side state will be lost on recreating a diagnostic.

  See also section "Communication" in Lean/Server/README.md.
  -/
  interactiveDiagsRef? : Option (IO.Ref (Option Dynamic))
deriving Inhabited

/-- The empty set of diagnostics. -/
def Snapshot.Diagnostics.empty : Snapshot.Diagnostics where
  msgLog := .empty
  -- nothing to memorize
  interactiveDiagsRef? := none

/--
  The base class of all snapshots: all the generic information the language server needs about a
  snapshot. -/
structure Snapshot where
  /-- Debug description shown by `trace.Elab.snapshotTree`, defaults to the caller's decl name. -/
  desc : String := by exact decl_name%.toString
  /--
    The messages produced by this step. The union of message logs of all finished snapshots is
    reported to the user. -/
  diagnostics : Snapshot.Diagnostics
  /-- General elaboration metadata produced by this step. -/
  infoTree? : Option Elab.InfoTree := none
  /--
  Trace data produced by this step. Currently used only by `trace.profiler.output`, otherwise we
  depend on the elaborator adding traces to `diagnostics` eventually.
  -/
  traces : TraceState := {}
  /--
  Whether it should be indicated to the user that a fatal error (which should be part of
  `diagnostics`) occurred that prevents processing of the remainder of the file.
  -/
  isFatal := false

instance : Inhabited Snapshot where
  default := { desc := "", diagnostics := default }

/-- Range that is marked as being processed by the server while a task is running. -/
inductive SnapshotTask.ReportingRange where
  /-- Inherit range from outer task if any, or else the entire file. -/
  | inherit
  /-- Use given range. -/
  | protected some (range : Lean.Syntax.Range)
  /-- Do not mark as being processed. Child nodes are still visited. -/
  | skip
deriving Inhabited

/--
Constructs a reporting range by replacing a missing range with `inherit`, which is a reasonable
default to ensure that a range is shown in all cases.
-/
def SnapshotTask.ReportingRange.ofOptionInheriting : Option Lean.Syntax.Range → SnapshotTask.ReportingRange
  | some range => .some range
  | none       => .inherit

/--
Yields the default reporting range of a `Syntax`, which is just the `canonicalOnly` range
of the syntax if any, or `inherit` otherwise.
-/
def SnapshotTask.defaultReportingRange (stx? : Option Syntax) : ReportingRange :=
  .ofOptionInheriting <| stx?.bind (·.getRange? (canonicalOnly := true))

/-- A task producing some snapshot type (usually a subclass of `Snapshot`). -/
-- Longer-term TODO: Give the server more control over the priority of tasks, depending on e.g. the
-- cursor position. This may require starting the tasks suspended (e.g. in `Thunk`). The server may
-- also need more dependency information for this in order to avoid priority inversion.
structure SnapshotTask (α : Type) where
  /--
  `Syntax` processed by this `SnapshotTask`.
  The `Syntax` is used by the language server to determine whether to force this `SnapshotTask`
  when a request is made.
  In general, the elaborator retains the following invariant:
  If `stx?` is `none`, then this snapshot task (and all of its children) do not contain `InfoTree`
  information that can be used in the language server, and so the language server will ignore it
  when it is looking for an `InfoTree`.
  Nonetheless, if `stx?` is `none`, then this snapshot task (and any of its children) may still
  contain message log information.
  -/
  stx? : Option Syntax
  /-- Range that is marked as being processed by the server while the task is running. -/
  reportingRange : SnapshotTask.ReportingRange := SnapshotTask.defaultReportingRange stx?
  /--
  Cancellation token that can be set by the server to cancel the task when it detects the results
  are not needed anymore.
  -/
  cancelTk? : Option IO.CancelToken
  /-- Underlying task producing the snapshot. -/
  task : Task α
deriving Nonempty, Inhabited

/-- Creates a snapshot task from the syntax processed by the task and a `BaseIO` action. -/
def SnapshotTask.ofIO (stx? : Option Syntax) (cancelTk? : Option IO.CancelToken)
    (reportingRange : SnapshotTask.ReportingRange := SnapshotTask.defaultReportingRange stx?) (act : BaseIO α) :
    BaseIO (SnapshotTask α) := do
  return {
    stx?, reportingRange, cancelTk?
    task := (← BaseIO.asTask act)
  }

/-- Creates a finished snapshot task. -/
def SnapshotTask.finished (stx? : Option Syntax) (a : α) : SnapshotTask α where
  stx?
  -- irrelevant when already finished
  reportingRange := .skip
  task := .pure a
  cancelTk? := none

/-- Transforms a task's output without changing the processed syntax. -/
def SnapshotTask.map (t : SnapshotTask α) (f : α → β) (stx? : Option Syntax := t.stx?)
    (reportingRange : SnapshotTask.ReportingRange := t.reportingRange) (sync := false) : SnapshotTask β :=
  { stx?, cancelTk? := t.cancelTk?, reportingRange, task := t.task.map (sync := sync) f }

/--
  Chains two snapshot tasks. The processed syntax and the reporting range are taken from the first
  task if not specified; the processed syntax and the reporting range of the second task are
  discarded. The cancellation tokens of both tasks are discarded. They are replaced with the given
  token if any. -/
def SnapshotTask.bindIO (t : SnapshotTask α) (act : α → BaseIO (SnapshotTask β))
    (stx? : Option Syntax := t.stx?) (reportingRange : SnapshotTask.ReportingRange := t.reportingRange)
    (cancelTk? : Option IO.CancelToken) (sync := false) : BaseIO (SnapshotTask β) := do
  return {
    stx?, reportingRange, cancelTk?
    task := (← BaseIO.bindTask (sync := sync) t.task fun a => (·.task) <$> (act a))
  }

/-- Synchronously waits on the result of the task. -/
def SnapshotTask.get (t : SnapshotTask α) : α :=
  t.task.get

/-- Returns task result if already finished or else `none`. -/
def SnapshotTask.get? (t : SnapshotTask α) : BaseIO (Option α) :=
  return if (← IO.hasFinished t.task) then some t.task.get else none

/--
Arbitrary value paired with a syntax that should be inspected when considering the value for reuse.
-/
structure SyntaxGuarded (α : Type) where
  /-- Syntax to be inspected for reuse. -/
  stx : Syntax
  /-- Potentially reusable value. -/
  val : α

/--
Pair of (optional) old snapshot task usable for incremental reuse and new snapshot promise for
incremental reporting. Inside the elaborator, we build snapshots by carrying such bundles and then
checking if we can reuse `old?` if set or else redoing the corresponding elaboration step. In either
case, we derive new bundles for nested snapshots, if any, and finally `resolve` `new` to the result.

Note that failing to `resolve` a created promise will block the language server indefinitely!
We use `withAlwaysResolvedPromise`/`withAlwaysResolvedPromises` to ensure this doesn't happen.

In the future, the 1-element history `old?` may be replaced with a global cache indexed by strong
hashes but the promise will still need to be passed through the elaborator.
-/
structure SnapshotBundle (α : Type) where
  /--
  Snapshot task of corresponding elaboration in previous document version if any, paired with its
  old syntax to be considered for reuse. Should be set to `none` as soon as reuse can be ruled out.
  -/
  old? : Option (SyntaxGuarded (SnapshotTask α))
  /--
  Promise of snapshot value for the current document. When resolved, the language server will
  report its result even before the current elaborator invocation has finished.
  -/
  new  : IO.Promise α

/--
  Tree of snapshots where each snapshot comes with an array of asynchronous further subtrees. Used
  for asynchronously collecting information about the entirety of snapshots in the language server.
  The involved tasks may form a DAG on the `Task` dependency level but this is not captured by this
  data structure. -/
structure SnapshotTree where
  /-- The immediately available element of the snapshot tree node. -/
  element : Snapshot
  /-- The asynchronously available children of the snapshot tree node. -/
  children : Array (SnapshotTask SnapshotTree)
deriving Inhabited, TypeName

/--
Transformation to be applied while walking a snapshot tree; applied implicitly on untyped walk
in `toSnapshotTreeM`. Used so that snapshot trees inside the transformation stay identical across
certain edits and thus allow for elab reuse.

More transformation elements may be added in the future.
-/
structure SnapshotTreeTransform where
  /-- Whitespace to be appended to contained syntax. -/
  addTrailing : Substring.Raw := "".toRawSubstring
deriving Inhabited

/-- Whether the transformation is the identity transformation. -/
def SnapshotTreeTransform.isIdentity (trans : SnapshotTreeTransform) : Bool :=
  trans.addTrailing.isEmpty

/-- Applies the transformation to the given syntax tree. -/
def SnapshotTreeTransform.transformSyntax (trans : SnapshotTreeTransform) (stx : Syntax) : Syntax :=
  stx.addTrailing trans.addTrailing

/-- Applies the transformation to the given info tree. -/
def SnapshotTreeTransform.transformInfoTree (trans : SnapshotTreeTransform) (t : Elab.InfoTree) : Elab.InfoTree :=
  t.addTrailing trans.addTrailing

/-- Applies the transformation to the given info tree; `none` if the tree is unchanged. -/
def SnapshotTreeTransform.transformInfoTree? (trans : SnapshotTreeTransform) (t : Elab.InfoTree) :
    Option Elab.InfoTree :=
  t.addTrailing? trans.addTrailing

/-- Composes two `SnapshotTreeTransform`s, applying `inner` first and then `outer`. -/
def SnapshotTreeTransform.compose (outer inner : SnapshotTreeTransform) : SnapshotTreeTransform where
  addTrailing :=
    if inner.addTrailing.stopPos == outer.addTrailing.startPos then
      { inner.addTrailing with stopPos := outer.addTrailing.stopPos }
    else inner.addTrailing

/-- Reader monad threading a `SnapshotTreeTransform` through `SnapshotTree` construction. -/
abbrev ToSnapshotTreeM (α : Type) := ReaderT SnapshotTreeTransform Id α

/-- Applies the current `SnapshotTreeTransform` to a `Snapshot`. -/
def Snapshot.transform (s : Snapshot) : ToSnapshotTreeM Snapshot := do
  if (← read).isIdentity then
    return s
  match s.infoTree?.bind ((← read).transformInfoTree? ·) with
  | some t => return { s with infoTree? := some t }
  | none   => return s

/-- Applies the current `SnapshotTreeTransform` to a `SnapshotTree` and recursively to its children. -/
partial def SnapshotTree.transform (t : SnapshotTree) : ToSnapshotTreeM SnapshotTree := do
  if (← read).isIdentity then
    return t
  let element ← Snapshot.transform t.element
  let trans ← read
  let children := t.children.map (·.map (sync := true) (·.transform trans))
  return { element, children }

/--
  Helper class for projecting a heterogeneous hierarchy of snapshot classes to a homogeneous
  representation. -/
class ToSnapshotTree (α : Type) where
  /-- Transforms a language-specific snapshot to a homogeneous snapshot tree. -/
  toSnapshotTreeM : α → ToSnapshotTreeM SnapshotTree
export ToSnapshotTree (toSnapshotTreeM)

/--
Converts a typed snapshot to a `SnapshotTree` using the default (identity) transformation.

`toSnapshotTreeM` must be used instead when in context of a transformation, e.g. when implementing
`ToSnapshotTree`.
-/
def toSnapshotTree [ToSnapshotTree α] (a : α) : SnapshotTree :=
  toSnapshotTreeM a |>.run default

/-- A typed snapshot paired with a `SnapshotTreeTransform`. -/
structure TransformedSnap (α : Type) where
  /--
  Untransformed snapshot; should be accessed with care so as not to present untransformed data. Use
  a corresponding `applyTransform` function to access transformed data instead.
  -/
  raw     : α
  /-- Transformation to be applied to the snapshot. -/
  transform : SnapshotTreeTransform := default

instance [Inhabited α] : Inhabited (TransformedSnap α) where
  default := { raw := default }

instance [ToSnapshotTree α] : ToSnapshotTree (TransformedSnap α) where
  toSnapshotTreeM s := do
    withReader (·.compose s.transform) do
      toSnapshotTreeM s.raw

/-- Composes an outer transformation with a snapshot-transform pair. -/
def TransformedSnap.compose (outer : SnapshotTreeTransform) (s : TransformedSnap α) : TransformedSnap α :=
  { s with transform := outer.compose s.transform }

/--
Lifts a typed snapshot inside a task to a `SnapshotTree` task by mapping with `f`, propagating the
current transform. Useful in recursive `ToSnapshotTree` instances, where the typeclass instance for
the recursive type is not yet available and `f` is the local recursive function.
-/
def SnapshotTask.transformWith (t : SnapshotTask α)
    (f : α → ToSnapshotTreeM SnapshotTree) :
    ToSnapshotTreeM (SnapshotTask SnapshotTree) :=
  return t.map (sync := true) (f · |>.run (← read))

/-- Lifts a typed snapshot inside a task to a `SnapshotTree` task via `ToSnapshotTree`. -/
def SnapshotTask.transform [ToSnapshotTree α] (t : SnapshotTask α) :
    ToSnapshotTreeM (SnapshotTask SnapshotTree) :=
  t.transformWith toSnapshotTreeM

instance : ToSnapshotTree SnapshotTree where
  toSnapshotTreeM s := s.transform

instance [ToSnapshotTree α] : ToSnapshotTree (Option α) where
  toSnapshotTreeM
    | some a => toSnapshotTreeM a
    | none   => default

/--
Recursively triggers all `SnapshotTask.cancelTk?` in the reachable tree, asynchronously.
-/
partial def SnapshotTask.cancelRec [ToSnapshotTree α] (t : SnapshotTask α) : BaseIO Unit := do
  if let some cancelTk := t.cancelTk? then
    cancelTk.set
  BaseIO.chainTask (sync := true) t.task fun snap => toSnapshotTree snap |>.children.forM cancelRec

/-- Snapshot type without child nodes. -/
structure SnapshotLeaf extends Snapshot
deriving TypeName

instance : Inhabited SnapshotLeaf where
  default := { toSnapshot := default }

instance : ToSnapshotTree SnapshotLeaf where
  toSnapshotTreeM s := return SnapshotTree.mk (← s.toSnapshot.transform) #[]

/-- Arbitrary snapshot type, used for extensibility. -/
structure DynamicSnapshot where
  /-- Concrete snapshot value as `Dynamic`. -/
  val  : Dynamic
  /-- Snapshot tree accessor retrieved from `val` before erasure. -/
  toSnapshotTreeM : ToSnapshotTreeM SnapshotTree

instance : ToSnapshotTree DynamicSnapshot where
  toSnapshotTreeM s := s.toSnapshotTreeM

/-- Creates a `DynamicSnapshot` from a typed snapshot value. -/
def DynamicSnapshot.ofTyped [TypeName α] [ToSnapshotTree α] (val : α) : DynamicSnapshot where
  val := .mk val
  toSnapshotTreeM := ToSnapshotTree.toSnapshotTreeM val

/-- Returns the original snapshot value if it is of the given type. -/
def DynamicSnapshot.toTyped? (α : Type) [TypeName α] (snap : DynamicSnapshot) :
    Option α :=
  snap.val.get? α

instance : Inhabited DynamicSnapshot where
  default := .ofTyped { diagnostics := .empty : SnapshotLeaf }

/--
  Runs a tree of snapshots to conclusion, incrementally performing `f` on each snapshot in tree
  preorder. -/
@[specialize] partial def SnapshotTree.forM [Monad m] (s : SnapshotTree)
    (f : Snapshot → m PUnit) : m PUnit := do
  match s with
  | mk element children =>
    f element
    children.forM (·.get.forM f)

/--
  Runs a tree of snapshots to conclusion,
  folding the function `f` over each snapshot in tree preorder. -/
@[specialize] partial def SnapshotTree.foldM [Monad m] (s : SnapshotTree)
    (f : α → Snapshot → m α) (init : α) : m α := do
  match s with
  | mk element children =>
    let a ← f init element
    children.foldlM (fun a snap => snap.get.foldM f a) a

/--
  Option for printing end position of each message in addition to start position. Used for testing
  message ranges in the test suite. -/
register_builtin_option printMessageEndPos : Bool := {
  defValue := false, descr := "print end position of each message in addition to start position"
}

/-- Maximum number of errors to report. -/
register_builtin_option maxErrors : Nat := {
  defValue := 100
  descr := "maximum number of errors to report (0 for no limit)"
}

/--
Reports messages on stdout and returns the new total number of errors reported.
If `json` is true, prints messages as JSON (one per line).
If a message's kind is in `severityOverrides`, it will be reported with
the specified severity.
-/
private def reportMessages (msgLog : MessageLog) (opts : Options)
    (json : Bool) (severityOverrides : NameMap MessageSeverity) (numErrors : Nat) : IO Nat := do
  let includeEndPos := printMessageEndPos.get opts
  msgLog.unreported.foldlM (init := numErrors) fun numErrors msg => do
    let msg : Message :=
      if let some severity := severityOverrides.find? msg.kind then
        {msg with severity}
      else
        msg
    let numErrors := numErrors + (if msg.severity matches .error then 1 else 0)
    let maxErrorsReached := maxErrors.get opts != 0 && numErrors > maxErrors.get opts
    let msg : Message :=
      if maxErrorsReached then { msg with
        data := s!"maximum number of errors ({maxErrors.get opts}; from option `maxErrors`) reached, exiting"
        severity := .error
      } else
        msg
    unless msg.isSilent do
      if json then
        let j ← msg.toJson
        IO.println j.compress
      else
        let s ← msg.toString includeEndPos
        IO.print s
    if maxErrorsReached then
      -- PROTOTYPE (shared build process): other modules are being elaborated in this process
      if (← isSharedProcess) then
        throw <| IO.userError "maximum number of errors reached"
      IO.Process.exit 1
    return numErrors

/--
  Runs a tree of snapshots to conclusion and incrementally report messages on stdout. Messages are
  reported in tree preorder. Returns whether any errors were reported.
  This function is used by the cmdline driver; see `Lean.Server.FileWorker.reportSnapshots` for how
  the language server reports snapshots asynchronously.  -/
def SnapshotTree.runAndReport (s : SnapshotTree) (opts : Options)
    (json := false) (severityOverrides : NameMap MessageSeverity := {}) : IO Bool := do
  let numErrors ← s.foldM (init := 0) fun e snap => do
    reportMessages snap.diagnostics.msgLog opts json severityOverrides e
  return numErrors > 0

/-- Waits on and returns all snapshots in the tree. -/
def SnapshotTree.getAll (s : SnapshotTree) : Array Snapshot :=
  Id.run <| s.foldM (pure <| ·.push ·) #[]

/-- Returns a task that waits on all snapshots in the tree. -/
partial def SnapshotTree.waitAll : SnapshotTree → BaseIO (Task Unit)
  | mk _ children => go children.toList
where
  go : List (SnapshotTask SnapshotTree) → BaseIO (Task Unit)
    | [] => return .pure ()
    | t::ts => BaseIO.bindTask (sync := true) t.task fun t => go (t.children.toList ++ ts)

/-- Context of an input processing invocation. -/
structure ProcessingContext extends Parser.InputContext

/-- Monad transformer holding all relevant data for processing. -/
abbrev ProcessingT m := ReaderT ProcessingContext m
/-- Monad holding all relevant data for processing. -/
abbrev ProcessingM := ProcessingT BaseIO

instance : MonadLift ProcessingM (ProcessingT IO) where
  monadLift := fun act ctx => act ctx

/--
Creates snapshot message log from non-interactive message log, also allocating a mutable cell
that can be used by the server to memorize interactive diagnostics derived from the log.
-/
def Snapshot.Diagnostics.ofMessageLog (msgLog : Lean.MessageLog) :
    BaseIO Snapshot.Diagnostics := do
  return { msgLog, interactiveDiagsRef? := some (← IO.mkRef none) }

/-- Creates diagnostics from a single error message that should span the whole file. -/
def diagnosticsOfHeaderError (msg : String) : ProcessingM Snapshot.Diagnostics := do
  let msgLog := MessageLog.empty.add {
    fileName := "<input>"
    pos := ⟨1, 0⟩
    endPos := (← read).fileMap.toPosition (← read).fileMap.source.rawEndPos
    data := msg
  }
  Snapshot.Diagnostics.ofMessageLog msgLog

/--
  Adds unexpected exceptions from header processing to the message log as a last resort; standard
  errors should already have been caught earlier. -/
def withHeaderExceptions (ex : Snapshot → α) (act : ProcessingT IO α) : ProcessingM α := do
  match (← (act (← read)).toBaseIO) with
  | .error e => return ex { diagnostics := (← diagnosticsOfHeaderError e.toString) }
  | .ok a => return a

end Language

/--
  Builds a function for processing a language using incremental snapshots by passing the previous
  snapshot to `Language.process` on subsequent invocations. -/
def Language.mkIncrementalProcessor (process : Option InitSnap → ProcessingM InitSnap) :
    BaseIO (Parser.InputContext → BaseIO InitSnap) := do
  let oldRef ← IO.mkRef none
  return fun ictx => do
    let snap ← process (← oldRef.get) { ictx with }
    oldRef.set (some snap)
    return snap
