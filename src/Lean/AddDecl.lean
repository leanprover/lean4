/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.Sorry
public import Lean.Util.CollectAxioms
public import Lean.OriginalConstKind
public import Lean.AutoDecl
import Lean.Linter.Init
import Lean.Compiler.MetaAttr
import Lean.Util.RecDepth
import Lean.Util.FoldConsts
import all Lean.OriginalConstKind  -- for accessing `privateConstKindsExt`

public section

namespace Lean

/-- Converts `maxRecDepth` for the kernel, mapping values that do not fit in `USize` to `0` (unlimited). -/
private def kernelMaxRecDepth (opts : Options) : USize :=
  let max := maxRecDepth.get opts
  if max < USize.size then max.toUSize else 0

/-- Adds given declaration to the environment, respecting `debug.skipKernelTC`. -/
def Kernel.Environment.addDecl (env : Environment) (opts : Options) (decl : Declaration)
    (cancelTk? : Option IO.CancelToken := none) : Except Exception Environment :=
  if debug.skipKernelTC.get opts then
    addDeclWithoutChecking env decl
  else
    addDeclCore env (Core.getMaxHeartbeats opts).toUSize (kernelMaxRecDepth opts) decl cancelTk?

private def Environment.addDeclAux (env : Environment) (opts : Options) (decl : Declaration)
    (cancelTk? : Option IO.CancelToken := none) : Except Kernel.Exception Environment :=
  env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (kernelMaxRecDepth opts) decl cancelTk?
    (!debug.skipKernelTC.get opts)

open Linter in
/--
Saves the state of `Lean.Option`s associated with environment linters into `envLinterSnapshotExt`
-/
def snapshotEnvLinterOptions (declName : Name) : CoreM Unit := do
  let envLinterOpts ← envLinterOptionsRef.get
  unless envLinterOpts.isEmpty do
    let linterOptions ← getLinterOptions
    unless ← isAutoDeclOrPrivate_Internal declName do
      let mut snapshot : NameMap Bool := {}
      for opt in envLinterOpts do
        snapshot := snapshot.insert opt.name (getLinterValue opt linterOptions)
      modifyEnv (envLinterSnapshotExt.insert · declName snapshot)

private def isNamespaceName : Name → Bool
  | .str .anonymous _ => true
  | .str p _          => isNamespaceName p
  | _                 => false

private def registerNamePrefixes (env : Environment) (name : Name) : Environment :=
  -- namespaces are based on the un-encoded name (`isNamespaceName` is false for any private name)
  let name := privateToUserName name
  match name with
    | .str _ s =>
      if s.front == '_' then
        -- Do not register namespaces that only contain internal declarations.
        env
      else
        go env name
    | _ => env
where go env
  | .str p _ => if isNamespaceName p then go (env.registerNamespace p) p else env
  | _        => env

/-- If `warn.sorry` is set to true, then, so long as the message log does not already have any errors,
declarations with `sorryAx` generate the "declaration uses `sorry`" warning. -/
register_builtin_option warn.sorry : Bool := {
  defValue := true
  descr    := "warn about uses of `sorry` in declarations added to the environment"
}

/--
If the `warn.sorry` option is set to true and there are no errors in the log already,
logs a warning if the declaration uses `sorry`.
-/
def warnIfUsesSorry (decl : Declaration) : CoreM Unit := do
  if warn.sorry.get (← getOptions) then
    if !(← MonadLog.hasErrors) && decl.hasSorry then
      -- Find an actual sorry expression to use for `sorry`.
      -- That way the user can hover over it to see its type and use "go to definition" if it is a labeled sorry.
      let findSorry : StateRefT (Array (Bool × MessageData)) MetaM Unit := decl.forEachSorryM fun s => do
        let s' ← addMessageContext s
        modify fun arr => arr.push (s.isSyntheticSorry, s')
      let (_, sorries) ← findSorry |>.run #[] |>.run'
      -- Prefer reporting a synthetic sorry.
      -- These can appear without logged errors if `decl` is referring to declarations with elaboration errors;
      -- that's where a user should direct their focus.
      if let some (_, s) := sorries.find? (·.1) <|> sorries[0]? then
        logWarning <| .tagged `hasSorry m!"declaration uses `{s}`"
      else
        -- This case should not happen, but it ensures a warning will get logged no matter what.
        logWarning <| .tagged `hasSorry m!"declaration uses `sorry`"

register_builtin_option trustEvalAsAxioms : Bool := {
  defValue := false
  descr    := "allow proofs (e.g. by `native_decide`) that evaluate code like `#eval` does, \
    following `@[implemented_by]` and `@[extern]` implementations, and assert the result as a new \
    axiom; this axiom shows up in `#print axioms`, and makes `lake comparator` and `lake check` fail"
}

/--
If `n` is the name of an axiom added by `Lean.Meta.nativeEqTrue` to assert the result of a native
computation, returns the `<prefix>` of its name `<prefix>._native.<tactic>.ax<suffix>`, which is the
name of the declaration whose elaboration created it.
-/
def nativeComputationAxiomPrefix? (n : Name) : Option Name :=
  match n.eraseMacroScopes with
  | .str (.str (.str p "_native") _) s => if s.startsWith "ax" then some p else none
  | _ => none

/--
Returns `true` if `n` is the name of an axiom added by `Lean.Meta.nativeEqTrue` to assert the result
of a native computation.
-/
def isNativeComputationAxiomName (n : Name) : Bool :=
  (nativeComputationAxiomPrefix? n).isSome

/--
Maps the native computation axioms that `checkTrustEvalAsAxioms` should reject to the syntax of the
tactic invocation that created them. Not persisted: the declaration using such an axiom is added in
the same elaboration as the axiom itself.
-/
builtin_initialize nativeComputationRefExt : EnvExtension (NameMap Syntax) ←
  registerEnvExtension (pure {}) (asyncMode := .local) (logWrites := true)

/-- Records `ref` as the tactic invocation that created the native computation axiom `axName`. -/
def addNativeComputationRef (env : Environment) (axName : Name) (ref : Syntax) : Environment :=
  nativeComputationRefExt.modifyState (log := .decl axName) env (·.insert axName ref)

/-- Returns `true` if `e` uses an axiom asserting the result of a native computation. -/
def Expr.hasNativeComputationAxiom (e : Expr) : Bool :=
  e.find? (fun | .const n _ => isNativeComputationAxiomName n | _ => false) |>.isSome

/-- Returns the native computation axioms (see `isNativeComputationAxiomName`) used in `d`. -/
def Declaration.getNativeComputationAxioms (d : Declaration) : Array Name := Id.run do
  -- fast path, as this runs on every declaration
  unless Id.run (d.foldExprM (fun r e => r || e.hasNativeComputationAxiom) false) do
    return #[]
  d.foldExprM (a := (#[] : Array Name)) fun axs e =>
    e.foldConsts axs fun c axs =>
      if isNativeComputationAxiomName c && !axs.contains c then axs.push c else axs

/--
Unless the `trustEvalAsAxioms` option is set, logs an error for each native computation axiom
recorded by `addNativeComputationRef` during the elaboration of the declaration and used by it
directly, at the tactic invocation that created it.
-/
def checkTrustEvalAsAxioms (decl : Declaration) : CoreM Unit := do
  if trustEvalAsAxioms.get (← getOptions) then
    return
  let axs := decl.getNativeComputationAxioms
  if axs.isEmpty then
    return
  let refs := nativeComputationRefExt.getState (← getEnv)
  -- An axiom's name is prefixed by the declaration whose elaboration created it. Axioms of other
  -- declarations, referenced explicitly, are treated like references to these declarations.
  let names := decl.getNames.map (privateToUserName ·.eraseMacroScopes)
  let isLocal (ax : Name) : Bool := Id.run do
    let some p := nativeComputationAxiomPrefix? ax | return false
    return names.any (privateToUserName p).isPrefixOf
  -- Combinators such as `<;>` run the same tactic invocation several times; report it once.
  let mut byRef : Array (Syntax × Array Name) := #[]
  for ax in axs do
    let some ref := if isLocal ax then refs.find? ax else none | continue
    let key := (ref.getPos?, ref.getTailPos?)
    if let some i := byRef.findIdx? (fun (r, _) => key.1.isSome && (r.getPos?, r.getTailPos?) == key) then
      byRef := byRef.modify i fun (r, axs) => (r, axs.push ax)
    else
      byRef := byRef.push (ref, #[ax])
  for (ref, axs) in byRef do
    let axsMsg := MessageData.joinSep (axs.toList.map (m!"`{.ofConstName ·}`")) ", "
    let axsMsg := if axs.size == 1 then m!"the axiom {axsMsg}" else m!"the axioms {axsMsg}"
    logErrorAt ref m!"`{ref}` uses native computation, which requires trusting the Lean \
      compiler\n\n\
      It proves the goal by evaluating code like `#eval` does, following `@[implemented_by]` and \
      `@[extern]` implementations, and asserting the result as a new axiom, instead of \
      constructing a proof that the kernel can check. Relying on such a proof means trusting the \
      Lean compiler and all `@[implemented_by]` and `@[extern]` implementations involved, \
      including those introduced by `unsafe` terms, in addition to the kernel. `#print axioms` \
      lists {axsMsg} for this declaration and every declaration depending on it, and \
      `lake comparator` and `lake check` fail on them.\n\n\
      If this is acceptable, native computation can be allowed for a single declaration using \
      `set_option trustEvalAsAxioms true in`, or for an entire project by setting \
      `trustEvalAsAxioms` to `true` in the `leanOptions` of the Lake package configuration."

register_builtin_option Elab.persistentSignatures : Bool := {
  defValue := true
  descr    := "mark the types of declarations as persistent when they are added to the environment, \
    which stops reference counting on them, in particular from multiple threads at once, but means \
    they are never deallocated; the language server turns this off by default"
}

/-- Marks `type`, the type of a constant about to be added, as persistent if so configured. -/
def markSignaturePersistent (type : Expr) : CoreM Unit := do
  if Elab.persistentSignatures.get (← getOptions) then
    discard <| unsafe Runtime.markPersistent type

/-- Applies `markSignaturePersistent` to the types of all constants given in `decl`. -/
private def markSignaturesPersistent (decl : Declaration) : CoreM Unit := do
  match decl with
  | .axiomDecl d => markSignaturePersistent d.type
  | .defnDecl d => markSignaturePersistent d.type
  | .thmDecl d => markSignaturePersistent d.type
  | .opaqueDecl d => markSignaturePersistent d.type
  | .mutualDefnDecl ds => ds.forM (markSignaturePersistent ·.type)
  | .inductDecl _ _ types _ =>
    for type in types do
      markSignaturePersistent type.type
      type.ctors.forM (markSignaturePersistent ·.type)
  | .quotDecl => pure ()

builtin_initialize
  registerTraceClass `addDecl

/--
Records that `declName` is about to be added as a declaration of kind `kind` that is exported as a
different kind; see `getOriginalConstKind?`. `addDecl` does this by itself, so this function is
needed only where `addDecl` is run on a different environment branch, in order to make the
information available on the current branch early.
-/
def recordOriginalConstKind (env : Environment) (declName : Name) (kind : ConstantKind) :
    Environment :=
  privateConstKindsExt.insert env declName kind

private def addDeclCore (decl : Declaration) (forceExpose : Bool) : CoreM Unit :=
  withTraceNode `addDecl (fun _ => return m!"adding declarations {decl.getNames}") do
  markSignaturesPersistent decl
  -- register namespaces for newly added constants; this used to be done by the kernel itself
  -- but that is incompatible with moving it to a separate task
  -- NOTE: we do not use `getTopLevelNames` here so that inductive types are registered as
  -- namespaces
  modifyEnv (decl.getNames.foldl registerNamePrefixes)

  -- convert `Declaration` to `ConstantInfo` to use as a preliminary value in the environment until
  -- kernel checking has finished; not all cases are supported yet
  let mut exportedInfo? := none
  let (name, info, kind) ← match decl with
    | .thmDecl thm =>
      if !forceExpose && (← getEnv).header.isModule then
        trace[addDecl] "exporting theorem {thm.name} as axiom"
        exportedInfo? := some <| .axiomInfo { thm with isUnsafe := false }
      pure (thm.name, .thmInfo thm, .thm)
    | .defnDecl defn | .mutualDefnDecl [defn] =>
      if !forceExpose && (← getEnv).header.isModule && !(← getEnv).isExporting then
        trace[addDecl] "exporting definition {defn.name} as axiom"
        exportedInfo? := some <| .axiomInfo { defn with isUnsafe := defn.safety != .safe }
      pure (defn.name, .defnInfo defn, .defn)
    | .opaqueDecl op =>
      if !forceExpose && (← getEnv).header.isModule && !(← getEnv).isExporting then
        trace[addDecl] "exporting opaque {op.name} as axiom"
        exportedInfo? := some <| .axiomInfo { op with }
      pure (op.name, .opaqueInfo op, .opaque)
    | .axiomDecl ax => pure (ax.name, .axiomInfo ax, .axiom)
    | _ =>
      trace[addDecl] "no matching async adding rules, adding synchronously"
      doAdd
      -- the kernel generates further constants for inductive types
      for n in decl.getNames do
        if let some info := (← getEnv).find? n then
          markSignaturePersistent info.type
      return

  -- Check early so we can avoid related env ext panics that would happen before the check in the
  -- kernel.
  if (← getEnv).containsOnBranch name then
    throwKernelException <| .alreadyDeclared (← getEnv).toKernelEnv name

  if decl.getTopLevelNames.all isPrivateName then
    if (← ResolveName.backward.privateInPublic.getM) then
      trace[addDecl] "private decl under `privateInPublic`, exporting as is"
      exportedInfo? := some info
    else
      trace[addDecl] "not exporting private declaration at all"
      exportedInfo? := none
  else
    -- preserve original constant kind in extension if different from exported one
    if exportedInfo?.isSome then
      -- may already have been done by `recordOriginalConstKind`
      if (privateConstKindsExt.find? (asyncMode := .local) (← getEnv) name).isNone then
        modifyEnv (privateConstKindsExt.insert · name kind)
    else
      trace[addDecl] "no matching exporting rules, exporting as is"
      exportedInfo? := some info

  let env ← getEnv
  -- no environment extension changes to report after kernel checking; ensures we do not
  -- accidentally wait for this snapshot when querying extension states
  let async ← env.addConstAsync (reportExts := false) name kind
    (exportedKind? := exportedInfo?.map (.ofConstantInfo))
  -- report preliminary constant info immediately
  async.commitConst async.asyncEnv (some info) (exportedInfo? <|> info)
  setEnv async.mainEnv

  let doAddAndCommit := do
    setEnv async.asyncEnv
    try
      doAdd
    finally
      async.commitCheckEnv (← getEnv)

  if Elab.async.get (← getOptions) then
    let cancelTk ← IO.CancelToken.new
    let checkAct ← Core.wrapAsyncAsSnapshot (cancelTk? := cancelTk) fun _ => doAddAndCommit
    let t ← BaseIO.mapTask checkAct env.checked
    -- Do not display reporting range; most uses of `addDecl` are for registering auxiliary decls
    -- users should not worry about and other callers can add a separate task with ranges
    -- themselves, see `MutualDef`.
    Core.logSnapshotTask { stx? := none, reportingRange := .skip, task := t, cancelTk? := cancelTk }
  else
    try
      doAddAndCommit
    finally
      setEnv async.mainEnv
where
  doAdd := do
    profileitM Exception "type checking" (← getOptions) do
      withTraceNode `Kernel (fun _ => return m!"typechecking declarations {decl.getTopLevelNames}") do
        warnIfUsesSorry decl
        checkTrustEvalAsAxioms decl
        try
          let env ← (← getEnv).addDeclAux (← getOptions) decl (← read).cancelTk?
            |> ofExceptKernelException
          setEnv env
        catch ex =>
          -- avoid follow-up errors by (trying to) add broken decl as axiom
          addAsAxiom
          throw ex
  addAsAxiom := do
    -- try to add as axiom with given type for def/theorem
    match decl with
    | .defnDecl d | .thmDecl d =>
      let fallbackDecl := .axiomDecl {
        name := d.name, levelParams := d.levelParams, type := d.type, isUnsafe := false
      }
      try
        let env ← (← getEnv).addDeclAux (← getOptions) fallbackDecl (← read).cancelTk?
          |> ofExceptKernelException
        setEnv env
        return
      catch _ => pure ()
    | _ => pure ()

    -- otherwise, add as axiom with type `sorry`
    for n in decl.getNames do
      let fallbackDecl := .axiomDecl {
        name := n, levelParams := []
        type := mkApp2 (mkConst ``sorryAx [1]) (mkSort 0) (mkConst ``true), isUnsafe := false
      }
      try
        let env ← (← getEnv).addDeclAux (← getOptions) fallbackDecl (← read).cancelTk?
          |> ofExceptKernelException
        setEnv env
        return
      catch _ => pure ()

/--
Adds the given declaration to the environment's private scope, deriving a suitable presentation in
the public scope if under the module system and if the declaration is not private. If `forceExpose`
is true, exposes the declaration body, i.e. preserves the full representation in the public scope,
independently of `Environment.isExporting` and even for theorems.
-/
def addDecl (decl : Declaration) (forceExpose := false) : CoreM Unit := do
  addDeclCore decl forceExpose
  discard <| decl.getTopLevelNames.mapM snapshotEnvLinterOptions

def addAndCompile (decl : Declaration) (logCompileErrors : Bool := true)
    (markMeta : Bool := false) : CoreM Unit := do
  addDecl decl
  if markMeta then
    for n in decl.getNames do
      modifyEnv (Lean.markMeta · n)
  compileDecl decl (logErrors := logCompileErrors)

end Lean
