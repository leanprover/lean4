/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.AddDecl
public import Lean.Elab.InfoTree.Main
import Init.Data.Range.Polymorphic.Stream
import Lean.Compiler.NameMangling
import Lean.Compiler.ModPkgExt

public section

namespace Lean

private def getIOTypeArg : Expr → Option Expr
  | Expr.app (Expr.const `IO _) arg => some arg
  | _                               => none

private def isUnitType : Expr → Bool
  | Expr.const `Unit _ => true
  | _                  => false

private def isIOUnit (type : Expr) : Bool :=
  match getIOTypeArg type with
  | some type => isUnitType type
  | _ => false

@[extern "lean_run_mod_init_core"]
private unsafe opaque runModInitCore (sym : @& String) : IO Bool

/--
Run the initializer of the given module (without `builtin_initialize` commands).
Return `false` if the initializer is not available as native code.
Initializers do not have corresponding Lean definitions, so they cannot be interpreted in this case.
-/
@[inline] private unsafe def runModInit (mod : Name) (pkg? : Option String) (phases : IRPhases) : IO Bool :=
  runModInitCore (mkModuleInitializationFunctionName mod pkg? phases)

/--
Run the initializer for `decl` and store its value for global access. `mod` is the module that
declares `decl` and `initDecl`. Should only be used while importing.
-/
@[extern "lean_run_init"]
unsafe opaque runInit (env : @& Environment) (opts : @& Options) (mod decl initDecl : @& Name) : IO Unit

/-- Evaluates the `IO Unit` initializer `decl` declared in module `mod`. -/
@[extern "lean_eval_init_in"]
private unsafe opaque evalInitIn (env : @& Environment) (opts : @& Options) (mod decl : @& Name) :
    Except String (IO Unit)

/-- Set of modules for which we have already run the module initializer in the interpreter. -/
builtin_initialize interpretedModInits : IO.Ref NameSet ← IO.mkRef {}

/--
PROTOTYPE (shared build process). The `[init]` declarations run by the interpreter so far.
Which initializers of a module an import runs depends on the importer: one that needs the module
at run time only skips those of the runtime phase, and it sees only the entries of the parts it
loads. A later elaboration of the same process may thus need more of them, so a shared process
tracks declarations instead of modules.
-/
builtin_initialize interpretedInits : IO.Ref NameSet ← IO.mkRef {}

/--
Records that the module has no native code, so that the interpreter does not look up native symbols
for its declarations until the next dynamic library is loaded.
-/
@[extern "lean_mark_non_native_module"]
private opaque markNonNativeModule (mod : @& Name) : BaseIO Unit

unsafe def registerInitAttrUnsafe (attrName : Name) (runAfterImport : Bool) (ref : Name) : IO (ParametricAttribute Name) :=
  registerParametricAttribute {
    ref := ref
    name := attrName
    descr := "initialization procedure for global references"
    -- We want to run `[init]` in declaration order
    preserveOrder := true
    getParam := fun declName stx => withoutExporting do
      if (← isMetaRestricted) then
        throwError "Cannot use `[{attrName}]` because `meta.restrict` is set"
      let decl ← getConstInfo declName
      match (← Attribute.Builtin.getIdent? stx) with
      | some initFnStx =>
        let initFnName ← Elab.realizeGlobalConstNoOverloadWithInfo initFnStx
        Core.checkDeprecatedAt initFnStx initFnName
        if (← getEnv).isImportedConst initFnName then
          throwErrorAt initFnStx "initialization function `{.ofConstName initFnName}` must be declared \
            in the same module as `{.ofConstName declName}`"
        let initDecl ← getConstInfo initFnName
        match getIOTypeArg initDecl.type with
        | none => throwError "initialization function `{initFnName}` must have type of the form `IO <type>`"
        | some initTypeArg =>
          if decl.type == initTypeArg then pure initFnName
          else throwError "initialization function `{initFnName}` type mismatch"
      | none =>
        if isIOUnit decl.type then pure Name.anonymous
        else throwError "initialization function must have type `IO Unit`"
    -- Save `meta initialize` in .olean; `initialize`s of any kind will be stored in .ir by
    -- `exportIREntries` analogously to `Lean.IR.declMapExt` so we can run them when meta-imported,
    -- even without the .olean file.
    filterExport := fun env declName _ =>
      -- TODO: The interpreter currently depends on `[builtin_init]` to be exported for
      -- `prefer_native` handling but this is incorrect with private imports anyway and should be
      -- replaced by consulting a builtin list.
      !runAfterImport || isMarkedMeta env declName
  }

@[implemented_by registerInitAttrUnsafe]
private opaque registerInitAttrInner (attrName : Name) (runAfterImport : Bool) (ref : Name) : IO (ParametricAttribute Name)

@[inline]
def registerInitAttr (attrName : Name) (runAfterImport : Bool) (ref : Name := by exact decl_name%) : IO (ParametricAttribute Name) :=
  registerInitAttrInner attrName runAfterImport ref

/--
Registers an initialization procedure. Initialization procedures are run in files that import the
file they are defined in.

Without arguments, `@[init]` runs the tagged declaration of type `IO Unit` during initialization.
On an opaque constant of type `α`, `@[init f]` runs `f : IO α` and stores the result as the value
of the constant. The function `f` must be declared in the same module as the constant.

The `initialize` command should usually be preferred over using this attribute directly.
-/
@[builtin_doc]
builtin_initialize regularInitAttr : ParametricAttribute Name ← registerInitAttr `init true

/--
Registers a builtin initialization procedure.

This attribute is used internally to define builtin initialization procedures for bootstrapping and
should not be used otherwise.
-/
@[builtin_doc]
builtin_initialize builtinInitAttr : ParametricAttribute Name ← registerInitAttr `builtin_init false

/--
Returns the init function of `fn`, if any. `modIdx?` is the imported module that declares `fn`, or
`none` for the current module.
-/
def getInitFnNameForCore? (env : Environment) (attr : ParametricAttribute Name) (fn : Name)
    (modIdx? : Option ModuleIdx := env.getModuleIdxFor? fn) : Option Name :=
  match attr.getParam? env fn modIdx? with
  | some Name.anonymous => none
  | some n              => some n
  | _                   => none

def getBuiltinInitFnNameFor? (env : Environment) (fn : Name) : Option Name :=
  getInitFnNameForCore? env builtinInitAttr fn

def getRegularInitFnNameFor? (env : Environment) (fn : Name) : Option Name :=
  getInitFnNameForCore? env regularInitAttr fn

set_option compiler.exportBorrowAnnotation true in
@[export lean_get_init_fn_name_for]
def getInitFnNameFor? (env : @& Environment) (fn : @& Name) : Option Name :=
  getBuiltinInitFnNameFor? env fn <|> getRegularInitFnNameFor? env fn

def isIOUnitInitFnCore (env : Environment) (attr : ParametricAttribute Name) (fn : Name) : Bool :=
  match attr.getParam? env fn with
  | some Name.anonymous => true
  | _ => false

def isIOUnitRegularInitFn (env : Environment) (fn : Name) : Bool :=
  isIOUnitInitFnCore env regularInitAttr fn

def isIOUnitBuiltinInitFn (env : Environment) (fn : Name) : Bool :=
  isIOUnitInitFnCore env builtinInitAttr fn

def isIOUnitInitFn (env : Environment) (fn : Name) : Bool :=
  isIOUnitBuiltinInitFn env fn || isIOUnitRegularInitFn env fn

def hasInitAttr (env : Environment) (fn : Name) : Bool :=
  (getInitFnNameFor? env fn).isSome

def setBuiltinInitAttr (env : Environment) (declName : Name) (initFnName : Name := Name.anonymous) : Except String Environment :=
  builtinInitAttr.setParam env declName initFnName

def declareBuiltin (forDecl : Name) (value : Expr) : CoreM Unit :=
  -- can always be private, not referenced directly except through emitted C code
  withoutExporting do
    let name ← mkAuxDeclName (kind := `_regBuiltin ++ forDecl)
    let type := mkApp (mkConst `IO) (mkConst `Unit)
    let decl := Declaration.defnDecl { name, levelParams := [], type, value, hints := ReducibilityHints.opaque,
                                       safety := DefinitionSafety.safe }
    addAndCompile decl
    IO.ofExcept (setBuiltinInitAttr (← getEnv) name) >>= setEnv

/--
Returns whether some direct import of module {name}`modIdx` is marked in {name}`noNative`. The
native initializer of a module calls those of all its direct imports, so in that case the module
cannot have native code either, provided that the native code was compiled from the sources of the
imported `.olean` files.
-/
private def hasNonNativeImport (env : Environment) (noNative : Array Bool) (modIdx : Nat) :
    Bool := Id.run do
  let some data := env.header.moduleData[modIdx]? | return false
  for imp in data.imports do
    if let some idx := env.getModuleIdx? imp.module then
      if noNative[idx.toNat]?.getD false then
        return true
  return false

/--
Runs the initializers of the given imported module. {name}`noNative` marks the modules with a
lower index known to have no native code; returns whether this module has none either.
-/
private unsafe def runInitAttrForMod
    (env : Environment) (opts : Options) (mod : EffectiveImport) (modIdx : Nat)
    (noNative : Array Bool := #[]) : IO Bool := withInitializingModule mod.module do
  let initRuntime := Elab.inServer.get opts || mod.irPhases != .runtime

  -- any native Lean code reachable by the interpreter (i.e. from shared
  -- libraries with their corresponding module in the Environment) must
  -- first be initialized
  -- The stage 0 compiler imports `.olean` files of newer sources than its own native code, which may
  -- contain modules it lacks below ones it has.
  if Internal.isStage0 () || !hasNonNativeImport env noNative modIdx then
    let pkg? := env.getModulePackageByIdx? modIdx
    if env.header.isModule then
      let initializedRuntime ← pure initRuntime <&&> runModInit (phases := .runtime) mod.module pkg?
      let initializedComptime ← runModInit (phases := .comptime) mod.module pkg?
      if initializedRuntime || initializedComptime then
        return false
    else
      if (← runModInit (phases := .all) mod.module pkg?) then
        return false
  markNonNativeModule mod.module

  -- As `[init]` decls can have global side effects, ensure we run them at most once,
  -- just like the compiled code does.
  let shared ← isSharedProcess
  unless shared do
    if (← interpretedModInits.get).contains mod.module then
      return true
    interpretedModInits.modify (·.insert mod.module)
  let modEntries := regularInitAttr.ext.getModuleEntries env modIdx
  -- `getModuleIREntries` is identical to `getModuleEntries` if we loaded only one of
  -- .olean (from `meta initialize`)/.ir (`initialize` via transitive `meta import`)
  -- so deduplicate (these lists should be very short).
  -- If we have both, we should not need to worry about their relative ordering as `meta` and
  -- non-`meta` initialize should not have interdependencies.
  let modEntries := modEntries ++ (regularInitAttr.ext.getModuleIREntries env modIdx).filter (!modEntries.contains ·)
  for (decl, initDecl) in modEntries do
    if !initRuntime && getIRPhases env decl (some modIdx) == .runtime then
      continue
    if shared then
      if (← interpretedInits.get).contains decl then
        continue
      interpretedInits.modify (·.insert decl)
    if initDecl.isAnonymous then
        -- Don't check `meta` again as it would not respect `Elab.inServer`
      let initFn ← IO.ofExcept <| evalInitIn env opts mod.module decl
      initFn
    else
      runInit env opts mod.module decl initDecl
  return true

@[extern "lean_init_attrs_lock"]
private opaque initAttrsLock : BaseIO Unit

@[extern "lean_init_attrs_unlock"]
private opaque initAttrsUnlock : BaseIO Unit

/--
PROTOTYPE (shared build process). Runs `x` while holding the process-wide initializer lock, as
`[init]` declarations update global state without synchronization.
-/
private def withInitAttrsLock (x : IO α) : IO α := do
  initAttrsLock
  -- the results of initializers outlive the elaboration that runs them
  try withMainHeap x finally initAttrsUnlock

@[export lean_run_init_attrs]
private unsafe def runInitAttrs (env : Environment) (opts : Options) : IO Unit := do
  if !(← isInitializerExecutionEnabled) then
    throw <| IO.userError "`enableInitializersExecution` must be run before calling `importModules (loadExts := true)`"
  withInitAttrsLock do
    let mut noNative := Array.emptyWithCapacity env.header.modules.size
    for mod in env.header.modules, modIdx in 0...* do
      noNative := noNative.push (← runInitAttrForMod env opts mod modIdx noNative)

/--
Like `runInitAttrs`, but walks only the given module indices. Used by `--incr-load`: the indices
identify modules with non-empty `regularInitAttr` entries, so the loader skips page-faulting
dep-region pages for modules without `[init]` work. Assumes the host process has already
initialized the saved env's native `builtin_initialize` side effects (typically because the
statically-linked Lean runtime ran them at startup) and skips `runModInit` for the omitted modules.
-/
unsafe def runInitAttrsForModules
    (env : Environment) (modIdxs : Array Nat) (opts : Options) : IO Unit := do
  if !(← isInitializerExecutionEnabled) then
    throw <| IO.userError "`enableInitializersExecution` must be run before reusing a `--incr-load` snapshot"
  withInitAttrsLock do
    for modIdx in modIdxs do
      if h : modIdx < env.header.modules.size then
        discard <| runInitAttrForMod env opts env.header.modules[modIdx] modIdx

/--
Returns the indices of modules in `env.header.modules` whose `regularInitAttr` has non-empty
entries. Computed at `--incr-(header-)save` time and consumed by `runInitAttrsForModules` on
`--incr-load`.
-/
def getRegularInitAttrModIdxs (env : Environment) : Array Nat := Id.run do
  let mut idxs := Array.emptyWithCapacity env.header.modules.size
  for modIdx in 0...env.header.modules.size do
    if !(regularInitAttr.ext.getModuleEntries env modIdx).isEmpty
        || !(regularInitAttr.ext.getModuleIREntries env modIdx).isEmpty then
      idxs := idxs.push modIdx
  idxs

end Lean
