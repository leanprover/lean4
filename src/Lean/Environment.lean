/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init.Data.Array.BinSearch
public import Init.Data.Stream
public import Init.System.Promise
public import Init.System.CancelToken
public import Lean.Data.NameTrie
public import Lean.Setup
public import Lean.LocalContext
public import Lean.Util.Path
public import Lean.Util.Profile
public import Lean.Util.InstantiateLevelParams
public import Lean.Util.FoldConsts
public import Lean.PrivateName
public import Lean.LoadDynlib
public import Lean.CompactedRegion
public import Lean.ConstMap
public import Init.Dynamic
import Init.Data.Slice
import Init.Data.String.TakeDrop
import Init.Data.Range.Polymorphic.Iterators
import Init.While

public section

/-!
# Note [Environment Branches]

The kernel environment type `Lean.Kernel.Environment` enforces a linear order on the addition of
declarations: `addDeclCore` takes an environment and returns a new one, assuming type checking
succeeded. On the other hand, the metaprogramming-level `Lean.Environment` wrapper must allow for
*branching* environment transformations so that multiple declarations can be elaborated
concurrently while still being able to access information about preceding declarations that have
also been branched out as soon as they are available.

The basic function to introduce such branches is `addConstAsync`, which takes an environment and
returns a structure containing two environments: one for the "main" branch that can be used in
further branching and eventually contains all the declarations of the file and one for the "async"
branch that can be used concurrently to the main branch to elaborate and add the declaration for
which the branch was introduced. Branches are "joined" back together implicitly via the kernel
environment, which as mentioned cannot be changed concurrently: when the main branch first tries to
access it, evaluation is blocked until the kernel environment on the async branch is complete.
Thus adding two declarations A and B concurrently can be visualized like this:
```text
o addConstAsync A
|\
| \
|  \
o addConstAsync B
|\   \
| \   o elaborate A
|  \  |
|   o elaborate B
|   | |
|   | o addDeclCore A
|   |/
|   o addDeclCore B
|  /
| /
|/
o .olean serialization calls Environment.toKernelEnv
```
While each edge represents a `Lean.Environment` that has its own view of the state of the module,
the kernel environment really lives only in the right-most path, with all other paths merely holding
an unfulfilled `Task` representing it and where forcing that task leads to the back-edges joining
paths back together.
-/

namespace Lean
register_builtin_option debug.skipKernelTC : Bool := {
  defValue := false
  descr    := "skip kernel type checker. WARNING: setting this option to true may compromise soundness because your proofs will not be checked by the Lean kernel"
}

/-- Opaque environment extension state. -/
opaque EnvExtensionStateSpec : (α : Type) × Inhabited α := ⟨Unit, ⟨()⟩⟩
@[expose] def EnvExtensionState : Type := EnvExtensionStateSpec.fst
instance : Inhabited EnvExtensionState := EnvExtensionStateSpec.snd

@[expose] def ModuleIdx := Nat
  deriving BEq, ToString, Hashable

abbrev ModuleIdx.toNat (midx : ModuleIdx) : Nat := midx

instance : Inhabited ModuleIdx where default := (0 : Nat)

instance : GetElem (Array α) ModuleIdx α (fun a i => i.toNat < a.size) where
  getElem a i h := a[i.toNat]

instance : GetElem? (Array α) ModuleIdx α (fun a i => i.toNat < a.size) where
  getElem? a i := a[i.toNat]?
  getElem! a i := a[i.toNat]!

/-- Opaque persistent environment extension entry. -/
opaque EnvExtensionEntrySpec : NonemptyType.{0}
@[expose] def EnvExtensionEntry : Type := EnvExtensionEntrySpec.type
instance : Nonempty EnvExtensionEntry := EnvExtensionEntrySpec.property

/-- Content of a .olean file.
   We use `compact.cpp` to generate the image of this object in disk. -/
structure ModuleData where
  /-- Participating in the module system? -/
  isModule        : Bool
  imports         : Array Import
  /--
  `constNames` contains all constant names in `constants`.
  This information is redundant. It is equal to `constants.map fun c => c.name`,
  but it improves the performance of `importModules`. `perf` reports that 12% of the
  runtime was being spent on `ConstantInfo.name` when importing a file containing only `import Lean`
  -/
  constNames      : Array Name
  constants       : Array ConstantInfo
  /--
  Extra entries for `importedExtraConsts` in the `Environment` object.
  The code generator creates auxiliary declarations that are not in the
  mapping `constants`, but we want to know in which module they were generated.
  -/
  extraConstNames : Array Name
  entries         : Array (Name × Array EnvExtensionEntry)
  /--
  Prefix tree over `constNames`/`constants`, set by `writeModule` and `saveModuleDataParts` when
  the module is written and thus present in all module data read from disk. It resides in the same
  compacted region as the rest of the module data, so importing it is free; see `ConstTrie`.
  -/
  constTrie?      : Option (ConstTrie ConstantInfo) := none
  /-- Prefix tree over `extraConstNames`, set like `constTrie?`. -/
  extraConstTrie? : Option (ConstTrie Unit) := none
  deriving Inhabited

/-- Import including information resulting from processing of the entire import DAG. -/
structure EffectiveImport extends Import where
  /-- Phases for which the import's IR is available. -/
  irPhases : IRPhases
  /-- Whether the import's `.olean*` data has been loaded (otherwise only the `.ir` is). -/
  hasData : Bool
deriving Inhabited

/-- Environment fields that are not used often. -/
structure EnvironmentHeader where
  /--
  The trust level used by the kernel. For example,
  the kernel assumes imported constants are type correct when the trust level is greater than zero.
  -/
  trustLevel   : UInt32       := 0
  /--
  Name of the module being compiled.
  -/
  mainModule   : Name         := default
  /-- Participating in the module system? -/
  isModule     : Bool         := false
  /-- Direct imports -/
  imports      : Array Import := #[]
  /-- Compacted regions for all imported modules. Objects in these regions are not reference counted. -/
  regions      : Array CompactedRegion := #[]
  /-- Whether the imported regions are guaranteed to stay mapped until process exit. -/
  importsPermanent : Bool := false
  /--
  Direct and transitive imports. Modules are given with their effective import modifiers, not their
  original ones. Each module is listed at most once. The index of a module in the array equals the
  `ModuleIdx` for the same module.
  -/
  modules      : Array EffectiveImport := #[]
  /--
  Name of all imported modules (directly and indirectly).
  The index of a module name in the array equals the `ModuleIdx` for the same module.
  -/
  moduleNames  : Array Name := modules.map (·.module)
  /-- For `getModuleIdx?` -/
  private moduleName2Idx : Std.HashMap Name ModuleIdx := Id.run do
    let mut m := {}
    for _h : idx in [0:modules.size] do
      let mod := modules[idx]
      m := m.insert mod.module idx
    return m
  /--
  Subset of `modules` for which `importAll` is `true`. This is assumed to be a much smaller set so
  we precompute it instead of iterating over all of `modules` multiple times. However, note that
  in a non-`module` file, this is identical to `modules`.
  -/
  importAllModules : Array EffectiveImport := modules.filter (·.importAll)
  /-- Module data for all imported modules. -/
  moduleData   : Array ModuleData := #[]
  deriving Nonempty

namespace Kernel

structure Diagnostics where
  /-- Number of times each declaration has been unfolded by the kernel. -/
  unfoldCounter : PHashMap Name Nat := {}
  /-- If `enabled = true`, kernel records declarations that have been unfolded. -/
  enabled : Bool := false
  deriving Inhabited

/--
An environment stores declarations provided by the user. The kernel
currently supports different kinds of declarations such as definitions, theorems,
and inductive families. Each has a unique identifier (i.e., `Name`), and can be
parameterized by a sequence of universe parameters.
A constant in Lean is just a reference to a `ConstantInfo` object. The main task of
the kernel is to type check these declarations and refuse type incorrect ones. The
kernel does not allow declarations containing metavariables and/or free variables
to be added to an environment. Environments are never destructively updated.

The environment also contains a collection of extensions. For example, the `simp` theorems
declared by users are stored in an environment extension. Users can declare new extensions
using meta-programming.
-/
structure Environment where
  /--
  The constructor of `Environment` is private to protect against modification that bypasses the
  kernel.
  -/
  private mk ::
  /--
  Mapping from constant name to `ConstantInfo`. It contains all constants (definitions, theorems,
  axioms, etc) that have been already type checked by the kernel.
  -/
  constants   : ConstMap
  /--
  `quotInit = true` if the command `init_quot` has already been executed for the environment, and
  `Quot` declarations have been added to the environment. When the flag is set, the type checker can
  assume that the `Quot` declarations in the environment have indeed been added by the kernel and
  not by the user.
  -/
  quotInit    : Bool := false
  /--
  Diagnostic information collected during kernel execution.

  Remark: We store kernel diagnostic information in an environment field to simplify the interface
  with the kernel implemented in C/C++. Thus, we can only track declarations in methods, such as
  `addDecl`, which return a new environment. `Kernel.isDefEq` and `Kernel.whnf` do not update the
  statistics. We claim this is ok since these methods are mainly used for debugging.
  -/
  diagnostics : Diagnostics := {}
  /--
  The merged extra constant names of all imported modules: auxiliary constants, created by
  the code generator, that are **not** in the field `constants`. These auxiliary constants are
  invisible to the Lean kernel and elaborator. Only the code generator uses them.
  -/
  importedExtraConsts     : ImportedConsts Unit := .empty
  /--
  Environment extensions. It also includes user-defined extensions.
  -/
  private extensions      : Array EnvExtensionState
  /--
  Additional imported environment extension state for the interpreter. Access via
  `getModuleIREntries`.
  -/
  private irBaseExts      : Array EnvExtensionState
  /--
  Generations of the generation-tracked extensions, indexed by `EnvExtension.genIdx?` and sized like
  `extensions`, next to whose states they are kept so that both are always replaced together.
  -/
  private extGens         : Array Nat
  /--
  Counter bumped by every modification of a generation-tracked extension
  (`PersistentEnvExtensionDescrCore.trackGen`): while it is unchanged, no such extension has
  changed. Like the generations, it rolls back with the environment, so after a rollback a different
  modification can reach a value seen before. Results stored in the environment roll back with it
  and stay sound. As the counter only grows along one environment branch, a result stored outside
  the environment stays sound across a rollback only if it was stamped with at most the restored
  value; later ones must be dropped.
  -/
  trackedGen              : Nat := 0
  /-- The header contains additional information that is set at import time. -/
  header                  : EnvironmentHeader := private_decl% {}
deriving Nonempty

/-- Exceptions that can be raised by the kernel when type checking new declarations. -/
inductive Exception where
  | unknownConstant  (env : Environment) (name : Name)
  | alreadyDeclared  (env : Environment) (name : Name)
  | declTypeMismatch (env : Environment) (decl : Declaration) (givenType : Expr)
  | declHasMVars     (env : Environment) (name : Name) (expr : Expr)
  | declHasFVars     (env : Environment) (name : Name) (expr : Expr)
  | funExpected      (env : Environment) (lctx : LocalContext) (expr : Expr)
  | typeExpected     (env : Environment) (lctx : LocalContext) (expr : Expr)
  | letTypeMismatch  (env : Environment) (lctx : LocalContext) (name : Name) (givenType : Expr) (expectedType : Expr)
  | exprTypeMismatch (env : Environment) (lctx : LocalContext) (expr : Expr) (expectedType : Expr)
  | appTypeMismatch  (env : Environment) (lctx : LocalContext) (app : Expr) (funType : Expr) (argType : Expr)
  | invalidProj      (env : Environment) (lctx : LocalContext) (proj : Expr)
  | thmTypeIsNotProp (env : Environment) (name : Name) (type : Expr)
  | other            (msg : String)
  | deterministicTimeout
  | excessiveMemory
  | deepRecursion
  | interrupted
deriving Nonempty

namespace Environment

set_option compiler.exportBorrowAnnotation true in
@[export lean_environment_find]
def find? (env : @& Environment) (n : @& Name) : Option ConstantInfo :=
  /- Check the (small) local map first: local lookups stay cheap and imported lookups only pay a
     single extra probe, while a local name missing in `map₁` would walk a trie path. -/
  env.constants.find? n

/--
Checks whether the final name component looks like one generated by the code generator
(specialization and closure-lifting artifacts, closed terms, boxed wrappers). Such names usually
live in `importedExtraConsts`, so looking them up there first avoids a pointless walk of (and a
negative cache entry in) the much larger `constants.map₁`.
-/
private def looksLikeCodegenName : Name → Bool
  | .str _ s =>
    "_".isPrefixOf s && (s == "_boxed" || s == "_redArg" || "_closed_".isPrefixOf s
      || "_lam_".isPrefixOf s || "_elambda".isPrefixOf s || "_cstage".isPrefixOf s)
  | _ => false

/--
Returns the index of the module in which `declName` was declared, taking auxiliary code-generator
constants into account; `none` if `declName` was declared in the current module.
-/
def getModuleIdxFor? (env : Environment) (declName : Name) : Option ModuleIdx :=
  if looksLikeCodegenName declName then
    env.importedExtraConsts.findExtraModIdxCached? declName
      <|> env.constants.map₁.findConstModIdxCached? declName
  else
    env.constants.map₁.findConstModIdxCached? declName
      <|> env.importedExtraConsts.findExtraModIdxCached? declName

@[export lean_environment_mark_quot_init]
private def markQuotInit (env : Environment) : Environment :=
  { env with quotInit := true }

set_option compiler.exportBorrowAnnotation true in
@[export lean_environment_quot_init]
private def isQuotInit (env : @& Environment) : Bool :=
  env.quotInit

/-- Type check given declaration and add it to the environment -/
@[extern "lean_add_decl"]
opaque addDeclCore (env : Environment) (maxHeartbeats : USize) (maxRecDepth : USize)
  (decl : @& Declaration) (cancelTk? : @& Option IO.CancelToken) : Except Exception Environment

/--
Add declaration to kernel without type checking it.

**WARNING** This function is meant for temporarily working around kernel performance issues.
It compromises soundness because, for example, a buggy tactic may produce an invalid proof,
and the kernel will not catch it if the new option is set to true.
-/
@[extern "lean_add_decl_without_checking"]
opaque addDeclWithoutChecking (env : Environment) (decl : @& Declaration) : Except Exception Environment

@[export lean_environment_add]
private def add (env : Environment) (cinfo : ConstantInfo) : Environment :=
  { env with constants := env.constants.insert cinfo.name cinfo }

set_option compiler.exportBorrowAnnotation true in
@[export lean_kernel_diag_is_enabled]
def Diagnostics.isEnabled (d : @& Diagnostics) : Bool :=
  d.enabled

/-- Enables/disables kernel diagnostics. -/
def enableDiag (env : Environment) (flag : Bool) : Environment :=
  { env with diagnostics.enabled := flag }

def isDiagnosticsEnabled (env : Environment) : Bool :=
  env.diagnostics.enabled

def resetDiag (env : Environment) : Environment :=
  { env with diagnostics.unfoldCounter := {} }

@[export lean_kernel_record_unfold]
def Diagnostics.recordUnfold (d : Diagnostics) (declName : Name) : Diagnostics :=
  if d.enabled then
    let cNew := if let some c := d.unfoldCounter.find? declName then c + 1 else 1
    { d with unfoldCounter := d.unfoldCounter.insert declName cNew }
  else
    d

set_option compiler.exportBorrowAnnotation true in
@[export lean_kernel_get_diag]
def getDiagnostics (env : @& Environment) : Diagnostics :=
  env.diagnostics

@[export lean_kernel_set_diag]
def setDiagnostics (env : Environment) (diag : Diagnostics) : Environment :=
  { env with diagnostics := diag}

end Kernel.Environment



inductive ConstantKind where
  | defn | thm | «axiom» | «opaque» | quot | induct | ctor | recursor
deriving Inhabited, BEq, Repr

def ConstantKind.ofConstantInfo : ConstantInfo → ConstantKind
  | .defnInfo   _ => .defn
  | .thmInfo    _ => .thm
  | .axiomInfo  _ => .axiom
  | .opaqueInfo _ => .opaque
  | .quotInfo   _ => .quot
  | .inductInfo _ => .induct
  | .ctorInfo   _ => .ctor
  | .recInfo    _ => .recursor

/-- `ConstantInfo` variant that allows for asynchronous filling of components via tasks. -/
structure AsyncConstantInfo where
  /-- The declaration name, known immediately. -/
  name      : Name
  /-- The kind of the constant, known immediately. -/
  kind      : ConstantKind
  /-- The "signature" including level params and type, potentially filled asynchronously. -/
  sig       : Task ConstantVal
  /-- The final, complete constant info, potentially filled asynchronously. -/
  constInfo : Task ConstantInfo
deriving Inhabited

namespace AsyncConstantInfo

def toConstantVal (c : AsyncConstantInfo) : ConstantVal :=
  c.sig.get

def toConstantInfo (c : AsyncConstantInfo) : ConstantInfo :=
  c.constInfo.get

def ofConstantInfo (c : ConstantInfo) : AsyncConstantInfo where
  name := c.name
  kind := .ofConstantInfo c
  sig := .pure c.toConstantVal
  constInfo := .pure c

def isUnsafe (c : AsyncConstantInfo) : Bool :=
  match c.kind with
  | .thm => false
  | _ => c.toConstantInfo.isUnsafe

end AsyncConstantInfo

/--
Information about the current branch of the environment representing asynchronous elaboration.

Use `Environment.enterAsync` instead of `mkRaw`.
-/
private structure AsyncContext where mkRaw ::
  /--
  Name of the declaration asynchronous elaboration was started for. All constants added to this
  environment branch must have the name as a prefix, after erasing macro scopes and private name
  prefixes.
  -/
  declPrefix : Name
  /--
  Reverse list of ongoing `realizeConst` calls, used to restrict env ext modifications and detect
  cyclic realizations.
  -/
  realizingStack : List Name
deriving Nonempty

/--
Checks whether a declaration named `n` may be added to the environment in the given context. See
also `AsyncContext.declPrefix`.
-/
private def AsyncContext.mayContain (ctx : AsyncContext) (n : Name) : Bool :=
  ctx.declPrefix.isPrefixOf <| privateToUserName n.eraseMacroScopes

private def AsyncContext.descr (ctx : AsyncContext) : String :=
  if let (n :: _) := ctx.realizingStack then
    s!"realization context '{n}'"
  else
    s!"async context '{ctx.declPrefix}'"

/--
Constant info and environment extension states eventually resulting from async elaboration.
-/
private structure AsyncConst where
  constInfo   : AsyncConstantInfo
  /--
  Reported extension state eventually fulfilled by promise; may be missing for tasks (e.g. kernel
  checking, synchronous decl addition) that can eagerly guarantee they will not report any state.
  -/
  exts?       : Option (Task (Array EnvExtensionState))
  /--
  `Task AsyncConsts` except for problematic recursion. The set of nested constants created while
  elaborating this constant.
  -/
  aconstsImpl : Task Dynamic
  /-- True if generated by `realizeConst`. -/
  isRealized  : Bool := false

/-- Data structure holding a sequence of `AsyncConst`s optimized for efficient access. -/
private structure AsyncConsts where
  size : Nat
  revList : List AsyncConst
  /-- Map from declaration name to const for fast direct access. -/
  map : NameMap AsyncConst
  /-- Trie of declaration names without private name prefixes for fast longest-prefix access. -/
  normalizedTrie : NameTrie AsyncConst
deriving Inhabited, TypeName

private def AsyncConst.aconsts (c : AsyncConst) : Task AsyncConsts :=
  c.aconstsImpl.map (sync := true) fun dyn =>
    dyn.get? AsyncConsts |>.getD default

private def AsyncConsts.add (aconsts : AsyncConsts) (aconst : AsyncConst) : AsyncConsts :=
  let normalizedName := privateToUserName aconst.constInfo.name
  if let some aconst' := aconsts.normalizedTrie.find? normalizedName then
    let _ : Inhabited AsyncConsts := ⟨aconsts⟩
    panic! s!"duplicate normalized declaration name {aconst.constInfo.name} vs. {aconst'.constInfo.name}"
  else { aconsts with
    size := aconsts.size + 1
    revList := aconst :: aconsts.revList
    map := aconsts.map.insert aconst.constInfo.name aconst
    normalizedTrie := aconsts.normalizedTrie.insert normalizedName aconst
  }

private def AsyncConsts.find? (aconsts : AsyncConsts) (declName : Name) : Option AsyncConst :=
  aconsts.map.find? declName

/-- Finds the constant in the collection that is a prefix of `declName`, if any. -/
private def AsyncConsts.findPrefix? (aconsts : AsyncConsts) (declName : Name) : Option AsyncConst :=
  -- as macro scopes are a strict suffix, we do not have to remove them before calling
  -- `findLongestPrefix?`
  aconsts.normalizedTrie.findLongestPrefix? (privateToUserName declName)

/--
Finds constants including from other environment branches by recursively looking up longest
prefixes (which is sufficient by `AsyncContext.mayContain`).
-/
private partial def AsyncConsts.findRec? (aconsts : AsyncConsts) (declName : Name) : Option AsyncConst := do
  let c ← aconsts.findPrefix? declName
  if c.constInfo.name == declName then
    return c
  -- If privacy is the only difference between `declName` and `findPrefix?` result, we can assume
  -- `declName` does not exist according to the `add` invariant
  guard <| privateToUserName c.constInfo.name != privateToUserName declName
  let aconsts ← c.aconsts.get
  AsyncConsts.findRec? aconsts declName

/-- Like `findRec?`; allocating tasks is (currently?) too costly to do always. -/
private partial def AsyncConsts.findRecTask (aconsts : AsyncConsts) (declName : Name) : Task (Option AsyncConst) := Id.run do
  let some c := aconsts.findPrefix? declName | .pure none
  if c.constInfo.name == declName then
    return .pure c
  c.aconsts.bind (sync := true) fun aconsts => Id.run do
    AsyncConsts.findRecTask aconsts declName

/-- Like `findRec?` but also returns the constant that has `declName` in its `consts`, if any. -/
private partial def AsyncConsts.findRecAndParent? (aconsts : AsyncConsts) (declName : Name) : Option (AsyncConst × Option AsyncConst) :=
  go none aconsts
where go parent? aconsts := do
  let c ← aconsts.findPrefix? declName
  if c.constInfo.name == declName then
    return (c, parent?)
  -- If privacy is the only difference between `declName` and `findPrefix?` result, we can assume
  -- `declName` does not exist according to the `add` invariant
  guard <| privateToUserName c.constInfo.name != privateToUserName declName
  go (some c) c.aconsts.get

/-- Accessibility levels of declarations in `Lean.Environment`. -/
inductive Environment.Visibility where
  /-- Information private to the module. -/
  | «private»
  /-- Information to be exported to other modules. -/
  | «public»
deriving Inhabited, BEq

/-- Maps `Visibility` to `α`. -/
private structure VisibilityMap (α : Type) where
  «private» : α
  «public»  : α
deriving Inhabited, Nonempty

/-- Context for `realizeConst` established by `enableRealizationsForConst`. -/
private structure RealizationContext where
  /--
  Saved `Environment`, untyped to avoid cyclic reference. Import environment for imported constants.
  -/
  env       : NonScalar
  /-- Saved options. Empty for imported constants. -/
  opts      : Options
  /--
  `realizeValue _ key ..` adds a mapping from `(typeName key, key)` to a task of the realization
  result (`RealizeValueResult` when called from `Lean.realizeValue`, `RealizeConstResult` from
  `Environment.realizeConst`).
  -/
  realizeMapRef : IO.Ref (NameMap NonScalar /- PHashMap α (Task Dynamic) -/)

/--
The declarations whose declaration-keyed state changed, as recorded in `Environment.declChangeLog`.
A list with the newest entry first, as the log only grows at one end and validation only reads the
entries logged since some position: appending then never copies the log, even while older
environments share it.
-/
structure DeclChangeLog where
  /-- Number of entries, which positions in the log refer to. -/
  size : Nat := 0
  /-- The logged declarations, newest first. -/
  entries : List Name := []
  deriving Inhabited

/-- Appends `declName` to the log. -/
def DeclChangeLog.push (log : DeclChangeLog) (declName : Name) : DeclChangeLog :=
  { size := log.size + 1, entries := declName :: log.entries }

/-- Returns whether `p` holds for all entries logged since position `fromPos`. -/
def DeclChangeLog.allSince (log : DeclChangeLog) (fromPos : Nat) (p : Name → Bool) : Bool :=
  go (log.size - fromPos) log.entries
where
  go : Nat → List Name → Bool
    | 0, _ | _, [] => true
    | n + 1, d :: ds => p d && go n ds

/--
Elaboration-specific extension of `Kernel.Environment` that adds tracking of asynchronously
elaborated declarations.
-/
structure Environment where
  /-
  Like with `Kernel.Environment`, this constructor is private to protect consistency of the
  environment, though there are no soundness concerns in this case given that it is used purely for
  elaboration.
  -/
  private mk ::
  /--
  Kernel environments containing imported constants. Also stores environment extension state for the
  current branch of the environment (in `private`). Any other data should be considered
  indeterminate.

  As `base` is eagerly available, we prefer taking information from it instead of `checked` whenever
  possible.
  -/
  private base : VisibilityMap Kernel.Environment
  /--
  Additional imported environment extension state for use in the language server. This field is
  identical to `base.extensions` in other contexts. Access via
  `getModuleEntries (level := .server)`.
  -/
  private serverBaseExts : Array EnvExtensionState := private_decl% base.private.extensions
  /--
  Kernel environment task that is fulfilled when all asynchronously elaborated declarations are
  finished, containing the resulting environment. Also collects the environment extension state of
  all environment branches that contributed contained declarations.
  -/
  checked             : Task Kernel.Environment := private_decl% (.pure base.private)
  /--
  Container of asynchronously elaborated declarations. For consistency, `Lean.addDecl` makes sure
  this contains constants added even synchronously, i.e. `base ⨃ asyncConsts` is the set of
  constants known on the current environment branch, which is a subset of `checked`.

  Private view should correspond to kernel map. Public view may contain fewer constants and less
  data per constant.
  -/
  private asyncConstsMap : VisibilityMap AsyncConsts := default
  /-- Information about this asynchronous branch of the environment, if any. -/
  private asyncCtx?   : Option AsyncContext := none
  /-- Realized values belonging to imported declarations. Initialized by `finalizeImport`. -/
  private importRealizationCtx? : Option RealizationContext
  /--
  Realized values belonging to local declarations. This is a map from local declarations, which
  need to be registered synchronously using `enableRealizationsForConst`, to their realization
  context.
  -/
  private localRealizationCtxMap  : NameMap RealizationContext := {}
  /--
  Task collecting all realized constants from the current and already-forked environment branches,
  akin to how `checked` collects all declarations. We only use it as a fallback in
  `findAsyncCore?`/`getState`; see there.
  -/
  private allRealizations : Task (NameMap AsyncConst) := .pure {}
  /--
  Indicates whether the environment is being used in an exported context, i.e. whether it should
  provide access to only the data to be imported by other modules participating in the module
  system. Apart from controlling access, some operations such as `mkAuxDeclName` may also change
  their output based on this flag.

  By default, `isExporting` is set to false when command elaborators are invoked such that they have
  access to the full local environment. Use `with(out)Exporting` to modify based on context. For
  example, `elabDeclaration` sets it based on `(← getScope).isPublic` on the top level, then
  `elabMutualDef` may switch from public to private when e.g. entering the proof of a theorem.
  -/
  isExporting : Bool := false
  /--
  Mirrors `Lean.Core.Context.isRecordingDeps` for pure extension reads, which cannot see the
  context: while set, a generation-tracked extension must be read with `(genRecorded := true)`, by
  which the caller asserts that it recorded the generation (`Lean.recordExtGenAccess`), and any other
  extension must have `EnvExtension.logWrites`; other reads panic.
  -/
  isRecordingDeps : Bool := false
  /--
  Persistent tier of the type class resolution cache, `none` for empty. The value is a
  `Lean.Meta.SynthInstanceCache`, which is not nameable in this module; see
  `Lean.Environment.synthCache`. It lives in a plain field rather than an environment extension so
  that adding an entry costs one structure copy, while keeping value semantics: new entries roll
  back with the environment, and parallel elaboration branches never observe each other's entries.

  If `CommandElabM` is changed to be based on top of `CoreM`, `Core.State` may become the better
  home for this field.
  -/
  private synthCacheRaw? : Option NonScalar := none
  /--
  Log of declaration-keyed state changes some recording computation could have observed
  (`logDeclChange`): a write about a declaration is appended when the declaration was added before
  the latest recording started (`recordingConstGen`), as writes about younger declarations cannot
  invalidate a recorded result. A recorded result is validated against the entries appended since it
  was recorded (`checkDeclChangeLog`); reducibility changes are the most common source.
  -/
  declChangeLog : DeclChangeLog := {}
  /--
  `constGen` when a recording computation last started on this branch, or a later value carried over
  a rollback (`raiseRecordingConstGen`); see `declChangeLog`.
  -/
  recordingConstGen : Nat := 0
  /--
  For each constant added on this environment branch, the `constGen` at which it became observable
  here (synchronous `addDecl`, asynchronous registration, merged realizations); see
  `constAddedGen`.
  -/
  constAddedGens : PHashMap Name Nat := {}
  /--
  Counter bumped by every constant added on this environment branch: a consumer capturing it at
  some point knows that a constant with a larger `constAddedGen` did not exist then.
  -/
  constGen : Nat := 0
deriving Nonempty

@[inline] private def VisibilityMap.get (m : VisibilityMap α) (env : Environment) : α :=
  if env.isExporting then m.public else m.private

private def VisibilityMap.map (m : VisibilityMap α) (f : α → β) : VisibilityMap β where
  «private» := f m.private
  «public»  := f m.public

private def VisibilityMap.const (a : α) : VisibilityMap α :=
  { «private» := a, «public» := a }

namespace Environment

@[inherit_doc Kernel.Environment.trackedGen]
def trackedGen (env : Environment) : Nat :=
  env.base.private.trackedGen

def header (env : Environment) : EnvironmentHeader :=
  -- can be assumed to be in sync with `env.checked`; see `setMainModule`, the only modifier of the header
  env.base.private.header

set_option compiler.exportBorrowAnnotation true in
@[export lean_environment_imports_permanent]
private def importsPermanent (env : @& Environment) : Bool :=
  env.header.importsPermanent

def imports (env : Environment) : Array Import :=
  env.header.imports

def allImportedModuleNames (env : Environment) : Array Name :=
  env.header.moduleNames

private def asyncConsts (env : Environment) : AsyncConsts :=
  env.asyncConstsMap.get env

/--
Constructs an elaboration environment from a given kernel environment's constants. All constants are
accessible in both the private and public scope. All other data is empty.
-/
def ofKernelEnv (env : Kernel.Environment) : Environment :=
  { base.private := env, base.public := env, importRealizationCtx? := none }

set_option compiler.exportBorrowAnnotation true in
@[export lean_elab_environment_to_kernel_env]
def toKernelEnv (env : @& Environment) : Kernel.Environment :=
  env.checked.get

/-- Updates `env.isExporting`. Ignored if `env.header.isModule` is false. -/
def setExporting (env : Environment) (isExporting : Bool) : Environment :=
  if !env.header.isModule || env.isExporting == isExporting then
    env
  else
    { env with isExporting }

/--
Registers `n` as added now on this environment branch, unless it already was: a constant announced
by `addConstAsync` keeps the generation of its announcement when its asynchronous branch adds it.
-/
def registerConstAdded (env : Environment) (n : Name) : Environment :=
  if env.constAddedGens.contains n then
    env
  else
    { env with constAddedGens := env.constAddedGens.insert n (env.constGen + 1)
               constGen := env.constGen + 1 }

/--
The `constGen` at which `n` was added on this branch. Constants not registered, in particular
imported ones, have generation 0, i.e. are treated as older than anything a consumer captured. For
caching that is a conservative approximation as lower generation numbers lead to more cache misses.
-/
def constAddedGen (env : Environment) (n : Name) : Nat :=
  env.constAddedGens.find? n |>.getD 0

/--
Records a change of the declaration-keyed state about `declName` in `Environment.declChangeLog`, if
some recording computation could have observed the previous state. Callers invoke this only for
writes that change observable state.
-/
def logDeclChange (env : Environment) (declName : Name) : Environment :=
  if env.constAddedGen declName ≤ env.recordingConstGen then
    -- No deduplication: a result recorded between two writes about `declName` is validated only
    -- against the entries after its position (`checkDeclChangeLog`)
    { env with declChangeLog := env.declChangeLog.push declName }
  else
    env

/--
Returns whether a result recorded at log position `fromPos` when `constGen` was `baseConstGen` is
still valid: every change logged since must be about a declaration added after that point.
-/
def checkDeclChangeLog (env : Environment) (fromPos baseConstGen : Nat) : Bool :=
  fromPos ≤ env.declChangeLog.size &&
    env.declChangeLog.allSince fromPos fun d => env.constAddedGen d > baseConstGen

/-- Notes that a recording computation starts on this branch; see `Environment.declChangeLog`. -/
def markRecordingStart (env : Environment) : Environment :=
  -- Called at the start of every type class resolution query; avoid copying the environment. Never
  -- lowers the value, which `raiseRecordingConstGen` may have carried across a rollback.
  if env.constGen ≤ env.recordingConstGen then env else { env with recordingConstGen := env.constGen }

/--
Raises `recordingConstGen` to at least `gen`. A rollback of the environment restores an earlier
recording start, while results recorded since may survive it; carrying the later start over keeps
changes to the declarations they could have observed logged.
-/
def raiseRecordingConstGen (env : Environment) (gen : Nat) : Environment :=
  if gen ≤ env.recordingConstGen then env else { env with recordingConstGen := gen }

/-- Updates `Environment.isRecordingDeps`. -/
def setRecordingDeps (env : Environment) (recording : Bool) : Environment :=
  if env.isRecordingDeps == recording then env else { env with isRecordingDeps := recording }

/-- Consistently updates synchronous and (private) asynchronous parts of the environment without blocking. -/
private def modifyCheckedAsync (env : Environment) (f : Kernel.Environment → Kernel.Environment) : Environment :=
  { env with checked := env.checked.map (sync := true) f, base.private := f env.base.private }

/-- Sets synchronous and (private) asynchronous parts of the environment to the given kernel environment. -/
private def setCheckedSync (env : Environment) (newChecked : Kernel.Environment) : Environment :=
  { env with checked := .pure newChecked, base.private := newChecked }

/-- The declaration prefix to which the environment is restricted to, if any. -/
def asyncPrefix? (env : Environment) : Option Name :=
  env.asyncCtx?.map (·.declPrefix)

/-- True while inside `realizeConst`'s `realize`. -/
def isRealizing (env : Environment) : Bool :=
  env.asyncCtx?.any (!·.realizingStack.isEmpty)

/--
Returns the environment just after importing. `none` if `finalizeImport` has never been called on
it.
-/
def importEnv? (env : Environment) : Option Environment :=
  -- safety: `RealizationContext` is private
  unsafe env.importRealizationCtx?.map (unsafeCast (β := Environment) ·.env)

/-- Forgets about the asynchronous context restrictions. Used only for `withoutModifyingEnv`. -/
def unlockAsync (env : Environment) : Environment :=
  { env with asyncCtx? := none }

@[extern "lean_elab_add_decl"]
private opaque addDeclCheck (env : Environment) (maxHeartbeats : USize) (maxRecDepth : USize)
  (decl : @& Declaration) (cancelTk? : @& Option IO.CancelToken) : Except Kernel.Exception Environment

@[extern "lean_elab_add_decl_without_checking"]
private opaque addDeclWithoutChecking (env : Environment) (decl : @& Declaration) :
  Except Kernel.Exception Environment

/--
Adds given declaration to the environment, type checking it unless `doCheck` is false.

This is a plumbing function for the implementation of `Lean.addDecl`, most users should use it
instead.
-/
def addDeclCore (env : Environment) (maxHeartbeats : USize) (maxRecDepth : USize)
    (decl : @& Declaration) (cancelTk? : @& Option IO.CancelToken) (doCheck := true) :
    Except Kernel.Exception Environment := do
  if let some ctx := env.asyncCtx? then
    if let some n := decl.getTopLevelNames.find? (!ctx.mayContain ·) then
      throw <| .other s!"cannot add declaration {n} to environment as it is restricted to the \
        prefix {ctx.declPrefix}"
  let mut env ← if doCheck then
    addDeclCheck env maxHeartbeats maxRecDepth decl cancelTk?
  else
    addDeclWithoutChecking env decl

  -- Let the elaborator know about the new constants. This uses the same constant for both
  -- visibility scopes but the caller can still customize the public one on the main elaboration
  -- branch by use of `addConstAsync` as is the case for `Lean.addDecl`.
  for n in decl.getNames do
    env := env.registerConstAdded n
    let some info := env.checked.get.find? n | unreachable!
    env := { env with asyncConstsMap.private := env.asyncConstsMap.private.add {
      constInfo := .ofConstantInfo info
      exts? := none
      aconstsImpl := .pure <| .mk (α := AsyncConsts) default
    } }
    -- TODO
    if true /- !isPrivateName n-/ then
      env := { env with asyncConstsMap.public := env.asyncConstsMap.public.add {
        constInfo := .ofConstantInfo info
        exts? := none
        aconstsImpl := .pure <| .mk (α := AsyncConsts) default
      } }

  return env

@[inherit_doc Kernel.Environment.constants]
def constants (env : Environment) : ConstMap :=
  env.toKernelEnv.constants

-- only needed for the lakefile.lean cache
@[export lake_environment_add]
private def lakeAdd (env : Environment) (cinfo : ConstantInfo) : Environment :=
  let env := env.setCheckedSync <| env.checked.get.add cinfo
  {
    env with
    asyncConstsMap := env.asyncConstsMap.map (·.add {
      constInfo := .ofConstantInfo cinfo
      exts? := none
      aconstsImpl := .pure <| .mk (α := AsyncConsts) default
    })
  }

-- forward reference due to too many cyclic dependencies
@[extern "lean_is_reserved_name"]
private opaque isReservedName (env : @& Environment) (name : @& Name) : Bool

@[inline] private def findAsyncConst? (env : Environment) (n : Name) (skipRealize := false) :
    Option AsyncConst := do
  if let some c := env.asyncConsts.find? n then
    -- Constant for which an asynchronous elaboration task was spawned
    -- (this is an optimized special case of the next branch)
    return c
  if let some c := env.asyncConsts.findRec? n then
    -- Constant generated in a different environment branch
    return c
  if !skipRealize && isReservedName env n then
    if let some c := env.allRealizations.get.find? n then
      return c
  -- Not in the kernel environment nor in the name prefix of a known environment branch: undefined
  -- by `addDeclCore` invariant.
  none

/-- `findAsync?` after `base` access -/
private def findAsyncCore? (env : Environment) (n : Name) (skipRealize := false) :
    Option AsyncConstantInfo := do
  if let some c := env.findAsyncConst? n (skipRealize := skipRealize) then
    return c.constInfo
  -- Also query local kernel map eventually; this should only be needed on `ofKernelEnv` results as
  -- after importing, the `base` local map is and stays empty.
  return .ofConstantInfo (← env.base.get env |>.constants.map₂.find? n)

/-- Like `findAsyncCore?`; allocating tasks is (currently?) too costly to do always. -/
private def findTaskCore (env : Environment) (n : Name) (skipRealize := false) :
    Task (Option AsyncConstantInfo) := Id.run do
  if let some c := env.asyncConsts.find? n then
    -- Constant for which an asynchronous elaboration task was spawned
    -- (this is an optimized special case of the next branch)
    return .pure c.constInfo
  env.asyncConsts.findRecTask n |>.bind (sync := true) fun
  | some c =>
    -- Constant generated in a different environment branch
    .pure c.constInfo
  | _ => Id.run do
    if isReservedName env n && !skipRealize then
      return env.allRealizations.map (sync := true) fun allRealizations => do
        if let some c := allRealizations.find? n then
          return c.constInfo
        none
    -- see `findAsyncCore?`
    .pure <| .ofConstantInfo <$> (env.base.get env |>.constants.map₂.find? n)

/-- Like `findAsync?`, but avoid allocating tasks for the type and body of an imported constant. -/
@[inline] def withAsyncConst (env : @& Environment) (n : @& Name)
    (onImported : ConstantInfo → α) (onLocal : Option AsyncConstantInfo → α)
    (skipRealize := false) : α :=
  if let some c := env.base.get env |>.constants.map₁.findConstCached? n then
    onImported c
  else
    onLocal (env.findAsyncCore? n (skipRealize := skipRealize))

/--
Looks up the given declaration name in the environment, avoiding forcing any in-progress elaboration
tasks unless necessary. This can usually be done efficiently because `addConstAsync` ensures that
declarations added in an environment branch have that branch's declaration name as a prefix, so we
know exactly what tasks to wait for to find a declaration. However, this is not true for
declarations from `realizeConst`, which are not restricted to the current prefix, and reference to
which may escape the branch(es) they have been realized on such as when looking into the type `Expr`
of a declaration found on another branch. Thus when we cannot find the declaration using the fast
prefix-based lookup, we fall back to waiting for and looking at the realizations from all branches.
To avoid this expensive search for realizations from other branches, `skipRealize` can be set to ensure
negative lookups are as fast as positive ones.

Use `findTask` instead if any blocking should be avoided.
-/
def findAsync? (env : @& Environment) (n : @& Name) (skipRealize := false) :
    Option AsyncConstantInfo :=
  env.withAsyncConst n (fun c => some (.ofConstantInfo c)) id skipRealize

/-- Like `findAsync?` but returns a task instead of resorting to blocking. -/
def findTask (env : @& Environment) (n : @& Name) (skipRealize := false) :
    Task (Option AsyncConstantInfo) := Id.run do
  -- Avoid going through `AsyncConstantInfo` for `base` access
  if let some c := env.base.get env |>.constants.map₁.findConstCached? n then
    return .pure <| some <| .ofConstantInfo c
  findTaskCore (skipRealize := skipRealize) env n

/--
Like `findAsync` but blocks on everything but the constant's body (if any), which is not accessible
through the result.
-/
def findConstVal? (env : @& Environment) (n : @& Name) (skipRealize := false) :
    Option ConstantVal :=
  env.withAsyncConst n (fun c => some c.toConstantVal) (fun c? => c?.map (·.toConstantVal)) skipRealize

/-- Like `findAsync?`, but blocks until the constant's info is fully available.  -/
def find? (env : @& Environment) (n : @& Name) (skipRealize := false) :
    Option ConstantInfo :=
  env.withAsyncConst n some (fun c? => c?.map (·.toConstantInfo)) skipRealize

/-- Checks if, in the public scope (`Environment.isExporting`), the given name refers to a
definition with a visible body, i.e. `ConstantInfo.hasValue`. Recall that outside the module
system, this is any definition. -/
def hasExposedBody (env : Environment) (n : Name) : Bool :=
  env.setExporting true |>.find? n |>.any (·.hasValue)

def getModuleIdxFor? (env : Environment) (declName : Name) : Option ModuleIdx :=
  -- async constants are always from the current module
  env.base.get env |>.getModuleIdxFor? declName

def isImportedConst (env : Environment) (declName : Name) : Bool :=
  env.getModuleIdxFor? declName |>.isSome

/--
Allows `realizeConst` calls for the given declaration in all derived environment branches.
Realizations will run using the given environment and options to ensure deterministic results. Note
that while we check that the function isn't called before the declaration is actually added to the
environment, we cannot automatically check that it isn't otherwise called too early in the sense
that helper declarations and environment extension state that may be relevant to realizations may
not have been added yet. We do check that we are not calling it from a different branch than `c` was
added on, which would be definitely too late. Thus, this function should generally be called in
elaborators calling `addDecl` (when that declaration is a plausible target for realization) at the
latest possible point, i.e. at the very end of the elaborator or just before a first realization may
be triggered if any.
-/
def enableRealizationsForConst (env : Environment) (opts : Options) (c : Name) :
    BaseIO Environment := do
  -- Meta code working on a non-exported declaration should usually do so inside `withoutExporting`
  -- but we're lenient here in case this call is the only one that needs the setting.
  if env.setExporting false |>.findAsync? c |>.isNone then
    panic! s!"declaration {c} not found in environment"
    return env
  if let some asyncCtx := env.asyncCtx? then
    if !asyncCtx.mayContain c then
      panic! s!"{c} is outside current context {asyncCtx.declPrefix}"
      return env
  if env.localRealizationCtxMap.contains c then
    return env
  return { env with localRealizationCtxMap := env.localRealizationCtxMap.insert c {
    -- safety: `RealizationContext` is private
    env := unsafe unsafeCast env
    opts
    realizeMapRef := (← IO.mkRef {}) } }

def areRealizationsEnabledForConst (env : Environment) (c : Name) : Bool :=
  env.isImportedConst c || env.localRealizationCtxMap.contains c

/-- Returns debug output about the asynchronous state of the environment. -/
def dbgFormatAsyncState (env : Environment) : BaseIO String :=
  return s!"\
    asyncCtx.declPrefix: {repr <| env.asyncCtx?.map (·.declPrefix)}\
  \nasyncConsts: {repr <| env.asyncConsts.revList.reverse.map (·.constInfo.name)}
  \nbase.private.constants.map₂: {repr <| env.base.private.constants.map₂.toList.map (·.1)}"

/-- Returns debug output about the synchronous state of the environment. -/
def dbgFormatCheckedSyncState (env : Environment) : BaseIO String :=
  return s!"checked.get.constants.map₂: {repr <| env.checked.get.constants.map₂.toList.map (·.1)}"

/-- Result of `Lean.Environment.promiseChecked`. -/
structure PromiseCheckedResult where
  /--
  Resulting "main branch" environment. Accessing the kernel environment will block until
  `PromiseCheckedResult.commitChecked` has been called.
  -/
  mainEnv : Environment
  /--
  Resulting "async branch" environment which should be used in a new task and then to call
  `PromiseCheckedResult.commitChecked` to commit results back to the main environment. If it is not
  called and the `PromiseCheckedResult` object is dropped, the kernel environment will be left
  unchanged.
  -/
  asyncEnv : Environment
  private checkedEnvPromise : IO.Promise Kernel.Environment

def realizingStack (env : Environment) : List Name :=
  env.asyncCtx?.map (·.realizingStack) |>.getD []

/-- Creates an async context for the given declaration name, normalizing it for use as a prefix. -/
private def enterAsync (declName : Name) (env : Environment) : Environment :=
  { env with asyncCtx? := some {
    declPrefix := privateToUserName declName.eraseMacroScopes
    realizingStack := env.realizingStack } }

/-- Creates an async context when realizing `declName` -/
private def enterAsyncRealizing (declName : Name) (env : Environment) : Environment :=
  { env with asyncCtx? := some {
    declPrefix := .anonymous
    realizingStack := declName :: env.realizingStack } }

/--
Starts an asynchronous modification of the kernel environment. The environment is split into a
"main" branch that will block on access to the kernel environment until
`PromiseCheckedResult.commitChecked` has been called on the "async" environment branch.
-/
def promiseChecked (env : Environment) : BaseIO PromiseCheckedResult := do
  let checkedEnvPromise ← IO.Promise.new
  return {
    mainEnv := { env with
      checked := checkedEnvPromise.result?.bind (sync := true) fun
        | some kenv => .pure kenv
        | none      => env.checked }
    -- Do not allow adding new constants
    asyncEnv := env.enterAsync `__reserved__Environment_promiseChecked
    checkedEnvPromise
  }

/-- Commits the kernel environment of the given environment back to the main branch. -/
def PromiseCheckedResult.commitChecked (res : PromiseCheckedResult) (env : Environment) :
    BaseIO Unit :=
  assert! env.asyncCtx?.isSome
  res.checkedEnvPromise.resolve env.toKernelEnv

/-- Data transmitted by `AddConstAsyncResult.commitConst`. -/
private structure ConstPromiseVal where
  privateConstInfo     : ConstantInfo
  exportedConstInfo    : ConstantInfo
  exts                 : Array EnvExtensionState
  nestedConsts         : VisibilityMap AsyncConsts
deriving Nonempty

/--
Result of `Lean.Environment.addConstAsync` which is necessary to complete the asynchronous addition.
-/
structure AddConstAsyncResult where
  /--
  Resulting "main branch" environment which contains the declaration name as an asynchronous
  constant. Accessing the constant or kernel environment will block until the corresponding
  `AddConstAsyncResult.commit*` function has been called.
  -/
  mainEnv : Environment
  /--
  Resulting "async branch" environment which should be used to add the desired declaration in a new
  task and then call `AddConstAsyncResult.commit*` to commit results back to the main environment.
  `commitCheckEnv` completes the addition; if it is not called and the `AddConstAsyncResult` object
  is dropped, `sorry`ed default values will be reported instead and the kernel environment will be
  left unchanged.
  -/
  asyncEnv : Environment
  private constName : Name
  private kind : ConstantKind
  private exportedKind? : Option ConstantKind
  private sigPromise : IO.Promise ConstantVal
  private constPromise : IO.Promise ConstPromiseVal
  private checkedEnvPromise : IO.Promise Kernel.Environment
  private allRealizationsPromise : IO.Promise (NameMap AsyncConst)

/-- Creates fallback info to be used in case promises are dropped unfulfilled. -/
private def mkFallbackConstInfo (constName : Name) (kind : ConstantKind) : ConstantInfo :=
  let fallbackVal : ConstantVal := {
    name := constName
    levelParams := []
    type := mkApp2 (mkConst ``sorryAx [1]) (mkSort 0) (mkConst ``true)
  }
  match kind with
    | .defn => .defnInfo { fallbackVal with
      value := mkApp2 (mkConst ``sorryAx [0]) fallbackVal.type (mkConst ``true)
      hints := .abbrev
      safety := .safe
    }
    | .thm  => .thmInfo { fallbackVal with
      value := mkApp2 (mkConst ``sorryAx [0]) fallbackVal.type (mkConst ``true)
    }
    | .axiom  => .axiomInfo { fallbackVal with
      isUnsafe := false
    }
    | k => panic! s!"unsupported constant kind {repr k}"

/--
Starts the asynchronous addition of a constant to the environment. The environment is split into a
"main" branch that holds a reference to the constant to be added but will block on access until the
corresponding information has been added on the "async" environment branch and committed there; see
the respective fields of `AddConstAsyncResult` as well as the [Environment Branches] note for more
information.

`exportedKind?` must be passed if the eventual kind of the constant in the exported constant map
will differ from that of the private version. It must be `none` if the constant will not be
exported.
-/
def addConstAsync (env : Environment) (constName : Name) (kind : ConstantKind)
    (exportedKind? : Option ConstantKind := some kind) (reportExts := true) (checkMayContain := true) :
    IO AddConstAsyncResult := do
  if checkMayContain then
    if let some ctx := env.asyncCtx? then
      if !ctx.mayContain constName then
        throw <| .userError s!"cannot add declaration {constName} to environment as it is \
          restricted to the prefix {ctx.declPrefix}"
  let sigPromise ← IO.Promise.new
  let constPromise ← IO.Promise.new
  let allRealizationsPromise ← IO.Promise.new
  let checkedEnvPromise ← IO.Promise.new

  let privateAsyncConst := {
    constInfo := {
      name := constName
      kind
      sig := sigPromise.resultD (mkFallbackConstInfo constName kind).toConstantVal
      constInfo := constPromise.result?.map (sync := true) fun
        | some c => c.privateConstInfo
        | none   => mkFallbackConstInfo constName kind
    }
    exts? := guard reportExts *> some (constPromise.result?.map (sync := true) fun
      | some v => v.exts
      -- any value should work here, `base` does not block
      | none   => env.base.private.extensions)
    aconstsImpl := constPromise.result?.map (sync := true) fun
      | some v => .mk v.nestedConsts.private
      | none   => .mk (α := AsyncConsts) default
  }
  let exportedAsyncConst? := exportedKind?.map fun exportedKind => { privateAsyncConst with
    constInfo := { privateAsyncConst.constInfo with
      kind := exportedKind
      constInfo :=
        if kind matches .thm && exportedKind matches .axiom then
          -- A theorem exported as an axiom is fully determined by its signature, so do not wait for
          -- the proof. This does not hold for other kinds, whose `isUnsafe` flag is not part of the
          -- signature.
          sigPromise.result?.map (sync := true) fun
            | some sig => .axiomInfo { sig with isUnsafe := false }
            | none     => mkFallbackConstInfo constName exportedKind
        else
          constPromise.result?.map (sync := true) fun
            | some c => c.exportedConstInfo
            | none   => mkFallbackConstInfo constName exportedKind
    }
    aconstsImpl := constPromise.result?.map (sync := true) fun
      | some v => .mk v.nestedConsts.public
      | none   => .mk (α := AsyncConsts) default
  }
  let env := env.registerConstAdded constName
  return {
    constName, kind, exportedKind?
    mainEnv := { env with
      asyncConstsMap := {
        «private» := env.asyncConstsMap.private.add privateAsyncConst
        «public»  := exportedAsyncConst?.map (env.asyncConstsMap.public.add ·)
          |>.getD env.asyncConstsMap.public
      }
      checked := checkedEnvPromise.result?.bind (sync := true) fun
        | some kenv => .pure kenv
        | none      => env.checked
      allRealizations := allRealizationsPromise.result?.bind (sync := true) fun
        | some r => .pure r
        | none   => env.allRealizations }
    asyncEnv := env.enterAsync constName
    sigPromise, constPromise, allRealizationsPromise, checkedEnvPromise
  }

/--
Commits the signature of the constant to the main environment branch. The declaration name must
match the name originally given to `addConstAsync`. It is optional to call this function but can
help in unblocking corresponding accesses to the constant on the main branch.
-/
def AddConstAsyncResult.commitSignature (res : AddConstAsyncResult) (sig : ConstantVal) :
    IO Unit := do
  if sig.name != res.constName then
    throw <| .userError s!"AddConstAsyncResult.commitSignature: constant has name {sig.name} but expected {res.constName}"
  res.sigPromise.resolve sig

/--
Commits the full constant info as well as the current environment extension state and set of nested
asynchronous constants to the main environment branch. If `info?` is `none`, it is taken from the
given environment. The declaration name and kind must match the original values given to
`addConstAsync`. The signature must match the previous `commitSignature` call, if any.
-/
def AddConstAsyncResult.commitConst (res : AddConstAsyncResult) (env : Environment)
    (info? : Option ConstantInfo := none) (exportedInfo? : Option ConstantInfo := none) :
    IO Unit := do
  -- Make sure to access the non-exported version here
  let info ← match info? <|> (env.setExporting false).find? res.constName with
    | some info => pure info
    | none =>
      throw <| .userError s!"AddConstAsyncResult.commitConst: constant {res.constName} not found in async context"
  res.commitSignature info.toConstantVal
  let kind' := .ofConstantInfo info
  if res.kind != kind' then
    throw <| .userError s!"AddConstAsyncResult.commitConst: constant has kind {repr kind'} but expected {repr res.kind}"
  let sig := res.sigPromise.result!.get
  if sig.levelParams != info.levelParams then
    throw <| .userError s!"AddConstAsyncResult.commitConst: constant has level params {info.levelParams} but expected {sig.levelParams}"
  if sig.type != info.type then
    throw <| .userError s!"AddConstAsyncResult.commitConst: constant has type {info.type} but expected {sig.type}"
  let mut exportedInfo? := exportedInfo?
  if let some exportedInfo := exportedInfo? then
    if exportedInfo.toConstantVal != info.toConstantVal then
      -- may want to add more details if necessary
      throw <| .userError s!"AddConstAsyncResult.commitConst: exported constant has different signature"
  else if res.exportedKind?.isNone then
    exportedInfo? := some info  -- avoid `find?` call, ultimately unused
  res.constPromise.resolve {
    privateConstInfo := info
    exportedConstInfo := (exportedInfo? <|> (env.setExporting true).find? res.constName).getD info
    exts := env.base.private.extensions
    nestedConsts := env.asyncConstsMap
  }

/--
Assuming `Lean.addDecl` has been run for the constant to be added on the async environment branch,
commits the full constant info from that call to the main environment, (asynchronously) waits for
the final kernel environment resulting from the `addDecl` call, and commits it to the main branch as
well, unblocking kernel additions there. All `commitConst` preconditions apply.
-/
def AddConstAsyncResult.commitCheckEnv (res : AddConstAsyncResult) (env : Environment) :
    IO Unit := do
  -- We should skip `commitConst` in case it has already been called, perhaps with a different
  -- `info?`
  if !(← res.constPromise.isResolved) then
    res.commitConst env
  BaseIO.chainTask (sync := true) env.checked fun checked => do
    res.checkedEnvPromise.resolve checked
    BaseIO.chainTask (sync := true) env.allRealizations res.allRealizationsPromise.resolve

/--
Checks whether `findAsync?` would return a result.

NOTE: Unlike `findAsync`, this function defaults `skipRealize` to `true` to avoid unnecessary
blocking on realizations, which should always be brought into scope by running `realizeConst`, which
does its own, optimized existence check.
-/
def contains (env : @& Environment) (n : @& Name) (skipRealize := true) : Bool :=
  -- Inlining avoids constructing the tasks in `AsyncConstantInfo` on imported hits.
  (inline <| env.findAsync? (skipRealize := skipRealize) n).isSome

/--
Checks whether the given declaration is known on the current branch, in which case `findAsync?` will
not block.
-/
def containsOnBranch (env : Environment) (n : Name) : Bool :=
  (env.asyncConsts.find? n |>.isSome) || (env.base.get env).constants.contains n

/--
Returns whether `realizeConst forConst` callbacks can access `c` in the private scope, i.e. whether
`c` is part of the realization environment of `forConst`. Returns `false` if realizations for
`forConst` are not enabled on the current environment branch. Like `contains`, may block on
asynchronous elaboration.

Use this to choose `forConst` when a realization depends on two (or more) constants: a correct target
is one whose realization environment contains all others.
-/
def realizationEnvContains (env : Environment) (forConst c : Name) : Bool :=
  let env := env.setExporting false
  if env.isImportedConst forConst then
    env.isImportedConst c
  else match env.localRealizationCtxMap.find? forConst with
    | some ctx =>
      -- safety: `RealizationContext` is private
      let realizeEnv : Environment := unsafe unsafeCast ctx.env
      realizeEnv.setExporting false |>.contains c
    | none => false

/--
Returns the constants added in the current module, in elaboration tree pre-order: the top-level
declarations in elaboration order, each followed by its asynchronous sub-declarations, recursively.
The recursive part can optionally be skipped for theorems for when their sub-decls are unimportant
and visiting them would only add latency by having to wait for proof elaboration to finish.

Unlike iterating `env.constants.map₂`, this does not block on `env.checked`, i.e. kernel checking.
-/
partial def getLocalConstantInfos (env : Environment) (skipTheoremSubDecls := false) :
    BaseIO (Array AsyncConstantInfo) := do
  let (arr, _) ← go env.asyncConsts #[] {}
  return arr
where
  go (aconsts : AsyncConsts) (acc : Array AsyncConstantInfo) (seen : NameSet) :
      BaseIO (Array AsyncConstantInfo × NameSet) := do
    let mut acc := acc
    let mut seen := seen
    -- A child's `aconsts` currently inherits the sibling constants that existed when
    -- its asynchronous elaboration forked, so a recursive walk revisits them; deduplicate by name.
    -- Can be removed once `AsyncConst.aconsts` only contains the constants actually nested under it.
    for c in aconsts.revList.reverse do
      if seen.contains c.constInfo.name then continue
      seen := seen.insert c.constInfo.name
      acc := acc.push c.constInfo
      unless skipTheoremSubDecls && c.constInfo.kind == .thm do
        (acc, seen) ← go c.aconsts.get acc seen
    return (acc, seen)

def setMainModule (env : Environment) (m : Name) : Environment := Id.run do
  let env := env.modifyCheckedAsync ({ · with
    header.mainModule := m
  })
  { env with importRealizationCtx? := env.importRealizationCtx?.map ({ · with
      -- safety: `RealizationContext` is private
      env := unsafe unsafeCast env
    }) }

def mainModule (env : Environment) : Name :=
  env.header.mainModule

def isConstructor (env : Environment) (declName : Name) : Bool :=
  env.findAsync? declName |>.any (·.kind == .ctor)

def isSafeDefinition (env : Environment) (declName : Name) : Bool :=
  match env.findAsync? declName with
  | some { kind := .defn, constInfo, .. } => (constInfo.get matches .defnInfo { safety := .safe, .. })
  | _ => false

def getModuleIdx? (env : Environment) (moduleName : Name) : Option ModuleIdx :=
  env.header.moduleName2Idx[moduleName]?

end Environment

def ConstantVal.instantiateTypeLevelParams (c : ConstantVal) (ls : List Level) : Expr :=
  c.type.instantiateLevelParams c.levelParams ls

namespace ConstantInfo

def instantiateTypeLevelParams (c : ConstantInfo) (ls : List Level) : Expr :=
  c.toConstantVal.instantiateTypeLevelParams ls

def instantiateValueLevelParams! (c : ConstantInfo) (ls : List Level) (allowOpaque := false) : Expr :=
  (c.value! (allowOpaque := allowOpaque)).instantiateLevelParams c.levelParams ls

end ConstantInfo

/--
Branch specification for asynchronous environment extension access.

Note: For declarations not created via `addConstAsync`, including those created via `realizeConst`,
the two specifiers are equivalent.
-/
inductive AsyncBranch where
  /--
  The main branch that initiated adding a declaration, i.e. `AddConstAsyncResult.mainEnv`.

  This is the more common case and true for e.g. all accesses from attributes.
  -/
  | mainEnv
  /-- The async branch that finished adding a declaration, i.e. `AddConstAsyncResult.asyncEnv`. -/
  | asyncEnv
deriving BEq

/--
Async access mode for environment extensions used in `EnvExtension.get/set/modifyState`.
When modified in concurrent contexts, extensions may need to switch to a different mode than the
default `mainOnly`, which will panic in such cases. The access mode is set at environment extension
registration time but can be overridden when calling the mentioned functions in order to weaken it
for specific accesses.

In all modes, the state stored into the `.olean` file for persistent environment extensions is the
result of `getState (asyncMode := .sync)` called on the main environment branch at the end of the
file, i.e. it encompasses all modifications on all branches except for `local` modifications for
which only the main branch is included.
-/
inductive EnvExtension.AsyncMode where
  /--
  Safest access mode, writes and reads the extension state to/from the full `checked`
  environment. This mode ensures the observed state is identical independently of whether or how
  parallel elaboration is used but `getState` will block on all prior environment branches by
  waiting for `checked`. `setState` and `modifyState` do not block.

  While a safe fallback for when `mainOnly` is not sufficient, any extension that reasonably could
  be used in parallel elaboration contexts should opt for a weaker mode to avoid blocking unless
  there is no way to access the correct state without waiting for all prior environment branches, in
  which case its data management should be restructured if at all possible.
  -/
  | sync
  /--
  Accesses only the state of the current environment branch. Modifications on other branches are not
  visible and are ultimately discarded except for the main branch. Provides the fastest accessors,
  will never block.

  This mode is particularly suitable for extensions where state does not escape from lexical scopes
  even without parallelism, e.g. `ScopedEnvExtension`s when setting local entries.
  -/
  | local
  /--
  Default access mode. Like `local` but panics when trying to modify the state on anything but the
  main environment branch. For extensions that fulfill this requirement, all modes functionally
  coincide with `local` but this is the safest and most efficient choice in that case, preventing
  accidental misuse.

  This mode is suitable for extensions that are modified only at the command elaboration level
  before any environment forks in the command, and in particular for extensions that are modified
  only at the very beginning of the file.
  -/
  | mainOnly
  /--
  Accumulates modifications in the `checked` environment like `sync`, but `get/modify/setState` will
  panic instead of blocking unless their `asyncDecl` parameter is specified, which will access the
  state of the environment branch corresponding to the passed declaration name, if any; see
  `AsyncBranch` for a description of the specific state accessed. In other words, at most the
  environment branch corresponding to that declaration will be blocked on instead of all prior
  branches. The local state can still be accessed by calling `getState` with mode `local`
  explicitly.

  This mode is suitable for extensions with map-like state where the key uniquely identifies the
  top-level declaration where it could have been set, e.g. because the key on modification is always
  the surrounding declaration's name. In particular, this mode is closest to how the environment's
  own constant map works which provides `findAsync?` for block-avoiding access.
  -/
  | async (branch : AsyncBranch)
  deriving Inhabited

abbrev ReplayFn (σ : Type) :=
  (oldState : σ) → (newState : σ) → (newConsts : List Name) → σ → σ

/--
Implementation of `takeNewEntriesRev`. Entries are only ever consed onto an extension's list, so
`oldEntries` is normally a physical suffix of `newEntries`: the very cons cell at which the two lists
join. We walk `newEntries` until `ptrEq` finds that cell, so only the new entries are visited,
whereas the reference implementation walks both lists in full to compute their lengths. The new
entries are consed onto `acc` as they are visited, which produces them oldest first without a final
`reverse`. If the walk reaches `[]` without finding the cell, `oldEntries` is not a physical
suffix (e.g. `[]` is a scalar and thus always found, but a list rebuilt with the same contents is
not), and we fall back to the reference implementation.
-/
private unsafe def takeNewEntriesRevUnsafe (newEntries oldEntries : List α) : List α :=
  go newEntries []
where
  go (l : List α) (acc : List α) : List α :=
    if ptrEq l oldEntries then
      acc
    else match l with
      | [] => newEntries.take (newEntries.length - oldEntries.length) |>.reverse
      | a :: as => go as (a :: acc)

/--
Returns the entries `newEntries` has in front of its suffix `oldEntries`, oldest first.

This is intended for `ReplayFn` implementations of extensions that record entries in a list, where
`newEntries` is `oldEntries` with the entries added in the meantime consed on. The suffix is found
by pointer equality, so the cost is proportional to the number of new entries rather than to the
number of all entries added in the current file; the latter matters because every realization
replays every such extension. If `oldEntries` is not a physical suffix of `newEntries`, the leading
`newEntries.length - oldEntries.length` entries are returned instead.
-/
@[implemented_by takeNewEntriesRevUnsafe]
def takeNewEntriesRev (newEntries oldEntries : List α) : List α :=
  newEntries.take (newEntries.length - oldEntries.length) |>.reverse

/-- Like `takeNewEntriesRev`, but returns the new entries in their order in `newEntries`. -/
def takeNewEntries (newEntries oldEntries : List α) : List α :=
  takeNewEntriesRev newEntries oldEntries |>.reverse

/--
Environment extension, can only be generated by `registerEnvExtension` that allocates a unique index
for this extension into each environment's extension state's array.
-/
structure EnvExtension (σ : Type) where private mk ::
  idx       : Nat
  mkInitial : IO σ
  asyncMode : EnvExtension.AsyncMode
  /--
  Optional function that, given state before and after realization and newly added constants,
  replays this change onto a state from another (derived) environment. This function is used only
  when making changes to an extension inside a `realizeConst` call, in which case it must be
  present.
  -/
  replay?   : Option (ReplayFn σ)
  /-- Name for diagnostics; set automatically for persistent extensions. -/
  name      : Name
  /--
  For a generation-tracked extension (`PersistentEnvExtensionDescrCore.trackGen`), the index of its
  generation in `Kernel.Environment.extGens`.
  -/
  genIdx?   : Option Nat
  /--
  Whether writes are logged by declaration in `Environment.declChangeLog`, so that type class
  resolution may read the extension without recording the read: every write some recording
  computation could have observed is appended to the log. Hence each write must name its declaration
  or be marked unlogged; see `EnvExtension.modifyState`.
  -/
  logWrites : Bool
  /--
  PROTOTYPE (shared build process). An initial state, set in a shared process. Another elaboration
  of the process can register an extension after an environment was created. That environment has
  no state for the extension and does not import its module, but code that visits all values of
  some process-global registry may still ask for it. Such an environment then reads this state,
  and writes to it are dropped, as if the extension held its initial state forever.
  -/
  initial?  : Option σ
  deriving Inhabited

namespace EnvExtension

/-- Whether `ext` is generation-tracked; see `PersistentEnvExtensionDescrCore.trackGen`. -/
def isGenTracked (ext : EnvExtension σ) : Bool :=
  ext.genIdx?.isSome

private builtin_initialize envExtensionsRef : IO.Ref (Array (EnvExtension EnvExtensionState)) ← IO.mkRef #[]
/--
PROTOTYPE (shared build process). For each element of `envExtensionsRef`, the imported module
whose initializer registered it, if any.
-/
private builtin_initialize envExtModulesRef : IO.Ref (Array (Option Name)) ← IO.mkRef #[]
private builtin_initialize numTrackedExtsRef : IO.Ref Nat ← IO.mkRef 0

/-- Pads `gens` with initial generations for the generation-tracked extensions registered since. -/
private def ensureGensArraySize (gens : Array Nat) : IO (Array Nat) := do
  let n ← numTrackedExtsRef.get
  return gens ++ .replicate (n - gens.size) 0

/--
PROTOTYPE (shared build process). Creates the initial state of `ext`. In a shared process, an
extension registered by an initializer reuses the state created at registration: its `mkInitial` is
code of its module, and this function is called before there is an environment to run it in.
-/
private def mkInitialState (ext : EnvExtension EnvExtensionState) (i : Nat) : IO EnvExtensionState := do
  if let some s := ext.initial? then
    if (← envExtModulesRef.get)[i]?.join.isSome then
      return s
  ext.mkInitial

/--
  User-defined environment extensions are declared using the `initialize` command.
  This command is just syntax sugar for the `init` attribute.
  When we `import` lean modules, the vector stored at `envExtensionsRef` may increase in size because of
  user-defined environment extensions. When this happens, we must adjust the size of the `env.extensions`.
  This method is invoked when processing `import`s.
-/
partial def ensureExtensionsArraySize (exts : Array EnvExtensionState) : IO (Array EnvExtensionState) := do
  loop exts.size exts
where
  loop (i : Nat) (exts : Array EnvExtensionState) : IO (Array EnvExtensionState) := do
    let envExtensions ← envExtensionsRef.get
    if h : i < envExtensions.size then
      let s ← mkInitialState envExtensions[i] i
      let exts := exts.push s
      loop (i + 1) exts
    else
      return exts

private def invalidExtMsg := "invalid environment extension has been accessed"

private unsafe def setStateImpl {σ} (ext : EnvExtension σ) (exts : Array EnvExtensionState) (s : σ) : Array EnvExtensionState :=
  if h : ext.idx < exts.size then
    exts.set ext.idx (unsafeCast s)
  else if ext.initial?.isSome then
    exts
  else
    -- do not return an empty array on panic, avoiding follow-up out-of-bounds accesses
    have : Inhabited (Array EnvExtensionState) := ⟨exts⟩
    panic! invalidExtMsg

private unsafe def modifyStateImpl {σ : Type} (ext : EnvExtension σ) (exts : Array EnvExtensionState) (f : σ → σ) : Array EnvExtensionState :=
  if ext.idx < exts.size then
    exts.modify ext.idx fun s =>
      let s : σ := unsafeCast s
      let s : σ := f s
      unsafeCast s
  else if ext.initial?.isSome then
    exts
  else
    -- do not return an empty array on panic, avoiding follow-up out-of-bounds accesses
    have : Inhabited (Array EnvExtensionState) := ⟨exts⟩
    panic! invalidExtMsg

@[inline] private unsafe def getStateImpl {σ} [Inhabited σ] (ext : EnvExtension σ) (exts : Array EnvExtensionState) : σ :=
  if h : ext.idx < exts.size then
    unsafeCast exts[ext.idx]
  else if let some s := ext.initial? then
    s
  else
    panic! invalidExtMsg

/-- Panics about a read of `ext` that `Environment.isRecordingDeps` forbids. -/
-- Out of line with a borrowed `ext`, so that `getStateImpl` stays small enough to be inlined.
@[noinline] private def panicUnrecordedRead {σ} [Inhabited σ] (ext : @& EnvExtension σ) : σ :=
  panic! s!"environment extension `{ext.name}` (index {ext.idx}) read while recording \
    dependencies, but it neither logs its writes (`logWrites`) nor is generation-tracked and read \
    with `(genRecorded := true)` (see `Environment.isRecordingDeps`)"

/--
PROTOTYPE (shared build process). Returns whether `env` has a state for `ext`. It has none if
another elaboration of this process registered `ext` after `env` was created; `env` then does not
import the module that declares `ext`. Code that visits all registered extensions must skip these.
-/
def hasState (ext : EnvExtension σ) (env : Environment) : Bool :=
  ext.idx < env.base.private.extensions.size

def mkInitialExtStates : IO (Array EnvExtensionState) := do
  let exts ← envExtensionsRef.get
  exts.mapIdxM fun i ext => mkInitialState ext i

/--
Checks whether `modifyState (asyncDecl := declName)` may be called on an async environment
extension; see `AsyncMode.async` for details.
-/
def asyncMayModify (ext : EnvExtension σ) (env : Environment) (asyncDecl : Name)
    (asyncMode := ext.asyncMode) : Bool :=
  env.asyncCtx?.all fun ctx =>
    match asyncMode with
    -- The main env's async context, if any, should be a strict prefix of `asyncDecl`. This does not
    -- conclusively check that we are not in some parent branch of `mainEnv` but it covers the most
    -- common case of confusing `mainEnv` and `asyncEnv`.
    | .async .mainEnv => ctx.mayContain asyncDecl && ctx.declPrefix != asyncDecl
    -- The async env's async context should either be `asyncDecl` itself or `asyncDecl` is a nested
    -- declaration that is known not to contribute env ext state (e.g. synchronously added decls).
    | .async .asyncEnv => ctx.declPrefix == asyncDecl ||
      (ctx.mayContain asyncDecl && (env.findAsyncConst? asyncDecl).any (·.exts?.isNone))
    | _ => true

/-- How a write to an extension is logged; see `EnvExtension.modifyState`. -/
inductive WriteLog where
  /-- No declaration named; panics for an extension with `logWrites`. -/
  | missing
  /-- Logs the write as a change of the state about `declName` (`Environment.logDeclChange`). -/
  | decl (declName : Name)
  /-- Not logged, where no unlogged change can be observed; the call site should state why. -/
  | unlogged

/-- The part of `modifyState` kept out of line. -/
private def modifyStateCore {σ : Type} (ext : EnvExtension σ) (env : Environment) (f : σ → σ)
    (asyncMode : AsyncMode) (asyncDecl : Name) (bumpGen : Bool) : Environment := Id.run do
  -- for panics
  let _ : Inhabited Environment := ⟨env⟩
  let env := match ext.genIdx? with
    | some i =>
      if !bumpGen then env else
      if i < env.base.private.extGens.size then
        { env with
          base.private.extGens := env.base.private.extGens.modify i (· + 1)
          base.private.trackedGen := env.base.private.trackedGen + 1 }
      else
        panic! invalidExtMsg
    | none => env
  -- safety: `ext`'s constructor is private, so we can assume the entry at `ext.idx` is of type `σ`
  match asyncMode with
  | .mainOnly =>
    if let some asyncCtx := env.asyncCtx? then
      return panic! s!"environment extension is marked as `mainOnly` but used in {asyncCtx.descr}"
    return { env with base.private.extensions := unsafe ext.modifyStateImpl env.base.private.extensions f }
  | .local =>
    return { env with base.private.extensions := unsafe ext.modifyStateImpl env.base.private.extensions f }
  | _ =>
    if asyncMode matches .async _ then
      if asyncDecl.isAnonymous then
        return panic! "called on `async` extension, must set `asyncDecl` in that case"

      if let some ctx := env.asyncCtx? then
        if !ext.asyncMayModify (asyncMode := asyncMode) env asyncDecl then
          return panic! s!"`asyncDecl` `{asyncDecl}` is outside current context {ctx.declPrefix}"

    if ext.replay?.isNone then
      if let some (n :: _) := env.asyncCtx?.map (·.realizingStack) then
        return panic! s!"environment extension must set `replay?` field to be \
          used in realization context '{n}'"
    env.modifyCheckedAsync fun env =>
      { env with extensions := unsafe ext.modifyStateImpl env.extensions f }

private def panicUnloggedWrite (ext : EnvExtension σ) (env : Environment) : Environment :=
  have : Inhabited Environment := ⟨env⟩
  panic! s!"environment extension `{ext.name}` logs writes, so a write must name its declaration \
    (`log := .decl`) or be marked `.unlogged`"

/--
Applies the given function to the extension state. See `AsyncMode` for details on how modifications
from different environment branches are reconciled.

For generation-tracked extensions the modification bumps the generation if `bumpGen` is set; see
`PersistentEnvExtensionDescrCore.trackGen`. For an extension with `logWrites`, `log` must name the
declaration the write is about, which logs it, or state `.unlogged`; otherwise the write panics.

Note that in modes `sync` and `async`, `f` will be called twice, on the local and on the `checked`
state.
-/
-- inlined so that `log` is a known constructor at the call site and never allocated
@[inline] def modifyState {σ : Type} (ext : EnvExtension σ) (env : Environment) (f : σ → σ)
    (asyncMode := ext.asyncMode) (asyncDecl : Name := .anonymous)
    (bumpGen := true) (log : WriteLog := .missing) : Environment :=
  let env := match log with
    | .decl declName => if ext.logWrites then env.logDeclChange declName else env
    | .unlogged => env
    | .missing => if ext.logWrites then panicUnloggedWrite ext env else env
  modifyStateCore ext env f asyncMode asyncDecl bumpGen

/--
Sets the extension state to the given value. See `AsyncMode` for details on how modifications from
different environment branches are reconciled.
-/
@[inline] def setState {σ : Type} (ext : EnvExtension σ) (env : Environment) (s : σ)
    (asyncMode := ext.asyncMode) (log : WriteLog := .missing) : Environment :=
  modifyState (asyncMode := asyncMode) (log := log) ext env fun _ => s

-- `unsafe` fails to infer `Nonempty` here
private unsafe def getStateUnsafe {σ : Type} [Inhabited σ] (ext : EnvExtension σ)
    (env : @& Environment) (asyncMode := ext.asyncMode) (asyncDecl : Name := .anonymous)
    (genRecorded := false) : σ := Id.run do
  if env.isRecordingDeps && (if ext.isGenTracked then !genRecorded else !ext.logWrites) then
    return panicUnrecordedRead ext
  -- safety: `ext`'s constructor is private, so we can assume the entry at `ext.idx` is of type `σ`
  match asyncMode with
  | .sync => ext.getStateImpl env.checked.get.extensions
  | .async branch =>
    if asyncDecl.isAnonymous then
      panic! "called on `async` extension, must set `asyncDecl` \
        or pass `(asyncMode := .local)` to explicitly access local state"

    -- analogous structure to `findAsync?`; see there
    -- safety: `ext`'s constructor is private, so we can assume the entry at `ext.idx` is of type `σ`
    if env.base.get env |>.constants.contains asyncDecl then
      return ext.getStateImpl env.base.private.extensions

    -- specialization of the following branch, nested async decls are rare
    if let some c := env.asyncConsts.find? asyncDecl then
      match branch with
      | .asyncEnv =>
        if let some exts := c.exts? then
          return ext.getStateImpl exts.get
        else
          return ext.getStateImpl env.base.private.extensions
      | .mainEnv =>
        if c.isRealized then
          if let some exts := c.exts? then
            return ext.getStateImpl exts.get
        else
          return ext.getStateImpl env.base.private.extensions

    if let some (c, parent?) := env.asyncConsts.findRecAndParent? asyncDecl then
      -- If `parent?` is `none`, the current branch is the parent
      let parentExts? := match parent? with
        | some c => c.exts?
        | none   => some <| .pure env.base.private.extensions
      if let some exts := (match branch with
          -- If the constant is not async, fall back to parent
          | .asyncEnv => c.exts? <|> parentExts?
          -- If the constant is realized, parent branch is empty and we should always look at `c`. In
          -- this specific case, accessing the latter will in particular not block longer than the
          -- former.
          | .mainEnv => if c.isRealized then c.exts? else parentExts?) then
        return ext.getStateImpl exts.get
      -- NOTE: if `exts?` is `none`, we should *not* try the following, more expensive branches that
      -- will just come to the same conclusion
    else if let some c := env.allRealizations.get.find? asyncDecl then
      if let some exts := c.exts? then
        return ext.getStateImpl exts.get
    -- fallback; we could enforce that `asyncDecl` and its extension state always exist but the
    -- upside of doing is unclear and it is not true in e.g. the compiler. One alternative would be
    -- to add a `getState?` that does not panic in such cases.
    ext.getStateImpl env.base.private.extensions
  | _         => ext.getStateImpl env.base.private.extensions

/--
Returns the current extension state. See `AsyncMode` for details on how modifications from
different environment branches are reconciled.

Overriding the extension's default `AsyncMode` is usually not recommended and should be considered
only for important optimizations.

`genRecorded` asserts that the caller recorded the extension's generation in the current recording
computation (`Lean.recordExtGenAccess`), which reading a generation-tracked extension while
`Environment.isRecordingDeps` is set requires.
-/
@[implemented_by getStateUnsafe]
opaque getState {σ : Type} [Inhabited σ] (ext : EnvExtension σ) (env : @& Environment)
  (asyncMode := ext.asyncMode) (asyncDecl : Name := .anonymous) (genRecorded := false) : σ

/--
Generation of the generation-tracked extension with index `genIdx` (`EnvExtension.genIdx?`) on the
current branch of `env`.
-/
def getGenAt (env : Environment) (genIdx : Nat) : Nat :=
  env.base.private.extGens[genIdx]!

/-- Generation of the generation-tracked extension `ext` on the current branch of `env`. -/
def getGen (ext : EnvExtension σ) (env : Environment) : Nat :=
  if let some i := ext.genIdx? then
    getGenAt env i
  else
    panic! s!"environment extension `{ext.name}` (index {ext.idx}) is not generation-tracked"

end EnvExtension

/-- Environment extensions can only be registered during initialization.
   Reasons:
   1- Our implementation assumes the number of extensions does not change after an environment object is created.
   2- We do not use any synchronization primitive to access `envExtensionsRef`.

   Note that by default, extension state is *not* stored in .olean files and will not propagate across `import`s.
   For that, you need to register a persistent environment extension.

   `trackGen` makes the extension generation-tracked; see
   `PersistentEnvExtensionDescrCore.trackGen`. -/
def registerEnvExtension {σ : Type} (mkInitial : IO σ)
    (replay? : Option (ReplayFn σ) := none)
    (asyncMode : EnvExtension.AsyncMode := .mainOnly)
    (name : Name := by exact decl_name%)
    (trackGen : Bool := false)
    (logWrites : Bool := false) : IO (EnvExtension σ) := do
  unless (← initializing) do
    throw (IO.userError "failed to register environment, extensions can only be registered during initialization")
  if trackGen then
    unless asyncMode matches .local | .mainOnly do
      throw (IO.userError "generation-tracked environment extensions must use `AsyncMode.local` or \
        `.mainOnly`; generations are branch-local (see `PersistentEnvExtensionDescrCore.trackGen`)")
  let exts ← EnvExtension.envExtensionsRef.get
  let idx := exts.size
  let genIdx? ← if trackGen then
    some <$> EnvExtension.numTrackedExtsRef.modifyGet fun n => (n, n + 1)
  else pure none
  let initial? ← if (← isSharedProcess) then some <$> mkInitial else pure none
  let ext : EnvExtension σ :=
    { idx, mkInitial, asyncMode, replay?, name, genIdx?, logWrites, initial? }
  -- the order matters for readers that take `envExtensionsRef` first and then index this array
  EnvExtension.envExtModulesRef.modify (·.push (← getInitializingModule?))
  -- safety: `EnvExtensionState` is opaque, so we can upcast to it
  EnvExtension.envExtensionsRef.modify fun exts => exts.push (unsafe unsafeCast ext)
  pure ext

/--
PROTOTYPE (shared build process). Returns the registered extensions, without those registered by
initializers of modules `env` does not import: a process that imports only the modules of `env`
does not have them, and their functions may be code `env` does not contain.
-/
def EnvExtension.registeredFor (env : Environment) :
    BaseIO (Array (EnvExtension EnvExtensionState)) := do
  let exts ← EnvExtension.envExtensionsRef.get
  unless (← isSharedProcess) do
    return exts
  let mods ← EnvExtension.envExtModulesRef.get
  return exts.zipIdx.filterMap fun (ext, i) =>
    match mods[i]?.join with
    | some mod => if (env.getModuleIdx? mod).isSome then some ext else none
    | none => some ext

private def mkInitialExtensionStates : IO (Array EnvExtensionState) := EnvExtension.mkInitialExtStates

def mkEmptyEnvironment (trustLevel : UInt32 := 0) : IO Environment := do
  let initializing ← IO.initializing
  if initializing then throw (IO.userError "environment objects cannot be created during initialization")
  let exts ← mkInitialExtensionStates
  return {
    base := .const {
      constants       := {}
      header          := { trustLevel }
      extensions      := exts
      irBaseExts      := exts
      extGens         := ← EnvExtension.ensureGensArraySize #[]
    }
    importRealizationCtx? := none
  }

structure PersistentEnvExtensionState (α : Type) (σ : Type) where
  importedEntries : Array (Array α)  -- entries per imported module
  state : σ

structure ImportM.Context where
  env  : Environment
  opts : Options

abbrev ImportM := ReaderT Lean.ImportM.Context IO

/-- The level of information to save/load. Each level includes all previous ones. -/
inductive OLeanLevel where
  /-- Information from exported contexts. -/
  | exported
  /-- Environment extension state for the language server. -/
  | server
  /-- Private module data. -/
  | «private»
deriving DecidableEq, Ord, Repr

instance : LE OLeanLevel := leOfOrd
instance : LT OLeanLevel := ltOfOrd

/-- Data computed once per extension for all three olean levels. Avoids calling the export function
    three separate times so that expensive computations can be shared. -/
structure OLeanEntries (α : Type) where
  exported : α
  server   : α
  «private» : α
  deriving Inhabited

/-- Create `OLeanEntries` with the same value for all levels. -/
def OLeanEntries.uniform (a : α) : OLeanEntries α := ⟨a, a, a⟩

/-- Look up the entry for a given level. -/
def OLeanEntries.get (e : OLeanEntries α) : OLeanLevel → α
  | .exported => e.exported
  | .server   => e.server
  | .private  => e.private

/--
An environment extension with support for storing/retrieving entries from a .olean file.
 - α is the type of the entries that are stored in .olean files.
 - β is the type of values used to update the state.
 - σ is the actual state.

For most extensions, α and β coincide. `α` and `β` do not coincide for extensions where the data
used to update the state contains elements which cannot be stored in files (for example, closures).

During elaboration of a module, state of type `σ` can be both read and written. When elaboration is
complete, the state of type `σ` is converted to serialized state of type `Array α` by
`exportEntriesFn`. To read the current module's state, use `PersistentEnvExtension.getState`. To
modify it, use `PersistentEnvExtension.addEntry`, with an `addEntryFn` that performs the appropriate
modification.

When a module is loaded, the values saved by all of its dependencies for this
`PersistentEnvExtension` are available as an `Array (Array α)` via the environment extension,
with one array per transitively imported module. The state of type `σ` used in the current module
can be initialized from these imports by specifying a suitable `addImportedFn`. The `addImportedFn`
runs at the beginning of elaboration for every module, so it's usually better for performance to
query the array of imported modules directly, because only a fraction of imported entries is usually
queried during elaboration of a module.

The most typical pattern for using `PersistentEnvExtension` is to set `σ` to a datatype such as
`NameMap` that efficiently tracks data for the current module. Then, in `exportEntriesFn`, this type
is converted to an array of pairs, sorted by the key. Given `ext : PersistentEnvExtension α β σ` and
`env : Environment`, the complete array of imported entries sorted by module index can be obtained
using `(ext.toEnvExtension.getState env).importedEntries`. To query the extension for some constant
name `n`, first use `env.getModuleIdxFor? n`. If it returns `none`, look up `n` in the current
module's state (the `NameMap`). If it returns `some idx`, use `ext.getModuleEntries env idx` to get
the array of entries for `n`'s defining module, and query it using `Array.binSearch`. This pattern
imposes a constraint that the extension can only track metadata that is declared in the same module
as the definition to which it applies; relaxing this restriction can make queries slower due to
needing to search _all_ modules. If it is necessary to search all modules, it is usually better to
initialize the state of type `σ` once from all imported entries and choose a more efficient search
datastructure for it.

Note that `addEntryFn` is not in `IO`. This is intentional, and allows us to write simple functions
such as
```
def addAlias (env : Environment) (a : Name) (e : Name) : Environment :=
aliasExtension.addEntry env (a, e)
```
without using `IO`. We have many functions like `addAlias`.
-/
structure PersistentEnvExtension (α : Type) (β : Type) (σ : Type) where
  toEnvExtension  : EnvExtension (PersistentEnvExtensionState α σ)
  name            : Name
  addImportedFn   : Array (Array α) → ImportM σ
  addEntryFn      : σ → β → σ
  /--
  Function to transform state into data that should be imported into other modules. Returns entries
  for all three olean levels at once so that expensive computations can be shared. When using the
  module system without `import all`, `OLeanLevel.exported` is imported, else `OLeanLevel.private`.
  Additionally, when using the module system in the language server, the `OLeanLevel.server` data is
  accessible via `getModuleEntries (level := .server)`. By convention, each level should include all
  data of previous levels.

  This function is run once after elaborating the file and joining all asynchronous threads.
  For non-module files, only the `private` field is used.
  -/
  exportEntriesFn : Environment → σ → OLeanEntries (Array α)
  statsFn         : σ → Format

instance {α σ} [Inhabited σ] : Inhabited (PersistentEnvExtensionState α σ) :=
  ⟨{importedEntries := #[], state := default }⟩

instance {α β σ} [Inhabited σ] : Inhabited (PersistentEnvExtension α β σ) where
  default := {
     toEnvExtension := default,
     name := default,
     addImportedFn := fun _ => default,
     addEntryFn := fun s _ => s,
     exportEntriesFn := fun _ _ => .uniform #[],
     statsFn := fun _ => Format.nil
  }

namespace PersistentEnvExtension

-- Inline the projection and lookup together so the successful bounds check can borrow
-- the extension state even though the panic fallback returns an owned value.
set_option compiler.small 2 in
/--
Returns the data saved by `ext.exportEntriesFn` when `m` was elaborated. See docs on the function for
details. When using the module system, `level` can be used to select the level of data to retrieve,
but is limited to the maximum level actually imported: `exported` on the cmdline and `server` in the
language server. Higher levels will return the data of the maximum imported level.
-/
def getModuleEntries {α β σ : Type} [Inhabited σ] (ext : PersistentEnvExtension α β σ)
    (env : Environment) (m : ModuleIdx) (level := OLeanLevel.exported) : Array α :=
  let exts := match level with
    | .exported => env.base.private.extensions
    | _         => env.serverBaseExts
  -- safety: as in `getStateUnsafe`
  unsafe (ext.toEnvExtension.getStateImpl exts).importedEntries[m]!

/-- Retrieves additional IR extension state for the interpreter. -/
def getModuleIREntries {α β σ : Type} [Inhabited σ] (ext : PersistentEnvExtension α β σ)
    (env : Environment) (m : ModuleIdx) : Array α :=
  -- safety: as in `getStateUnsafe`
  -- `importedEntries` is empty for extensions without any IR entries
  unsafe (ext.toEnvExtension.getStateImpl env.base.private.irBaseExts).importedEntries[m]?.getD #[]

@[inline] def addEntry {α β σ : Type} (ext : PersistentEnvExtension α β σ) (env : Environment)
    (b : β) (asyncMode := ext.toEnvExtension.asyncMode) (asyncDecl : Name := .anonymous)
    (log : EnvExtension.WriteLog := .missing) : Environment :=
  ext.toEnvExtension.modifyState (asyncMode := asyncMode) (asyncDecl := asyncDecl) (log := log) env
    fun s =>
    let state   := ext.addEntryFn s.state b;
    { s with state := state }

/--
Get the current state of the given extension in the given environment. For `genRecorded`, see
`EnvExtension.getState`.
-/
@[inline] def getState {α β σ : Type} [Inhabited σ] (ext : PersistentEnvExtension α β σ)
    (env : Environment) (asyncMode := ext.toEnvExtension.asyncMode)
    (asyncDecl : Name := .anonymous) (genRecorded := false) : σ :=
  (ext.toEnvExtension.getState (asyncMode := asyncMode) (asyncDecl := asyncDecl)
    (genRecorded := genRecorded) env).state

/-- Set the current state of the given extension in the given environment. -/
@[inline] def setState {α β σ : Type} (ext : PersistentEnvExtension α β σ) (env : Environment)
    (s : σ) (log : EnvExtension.WriteLog := .missing) : Environment :=
  ext.toEnvExtension.modifyState (log := log) env fun ps => { ps with state := s }

/-- Modify the state of the given extension in the given environment by applying the given function. -/
@[inline] def modifyState {α β σ : Type} (ext : PersistentEnvExtension α β σ) (env : Environment) (f : σ → σ)
    (asyncMode := ext.toEnvExtension.asyncMode) (asyncDecl : Name := Name.anonymous)
    (bumpGen := true) (log : EnvExtension.WriteLog := .missing) : Environment :=
  ext.toEnvExtension.modifyState (asyncMode := asyncMode) (asyncDecl := asyncDecl)
    (bumpGen := bumpGen) (log := log) env fun ps => { ps with state := f (ps.state) }

end PersistentEnvExtension

builtin_initialize persistentEnvExtensionsRef : IO.Ref (Array (PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)) ← IO.mkRef #[]

-- Helper structure to enable cyclic default values of `exportEntriesFn` and `exportEntriesFnEx`.
structure PersistentEnvExtensionDescrCore (α β σ : Type) where
  name              : Name := by exact decl_name%
  mkInitial         : IO σ
  addImportedFn     : Array (Array α) → ImportM σ
  addEntryFn        : σ → β → σ
  exportEntriesFnEx : Environment → σ → OLeanEntries (Array α)
  statsFn           : σ → Format := fun _ => Format.nil
  asyncMode         : EnvExtension.AsyncMode := .mainOnly
  replay?           : Option (ReplayFn σ) := none
  /--
  Whether the extension is generation-tracked: every modification bumps its generation
  (`EnvExtension.getGen`), so that a result computed from the state can be validated later by
  comparing generations. Generation-tracked extensions must use `AsyncMode.local` or `.mainOnly`, as
  generations are branch-local.

  Generations only grow along an environment branch, even when a modification restores an earlier
  state: returning to an earlier generation would let a later, different modification reach a
  generation some result was recorded at, validating it against a state it never saw. The
  environment itself rolling back to an earlier generation is covered at
  `Kernel.Environment.trackedGen`.
  -/
  trackGen          : Bool := false
  /-- See `EnvExtension.logWrites`. -/
  logWrites         : Bool := false

attribute [inherit_doc PersistentEnvExtension.exportEntriesFn]
  PersistentEnvExtensionDescrCore.exportEntriesFnEx

/--
Auxiliary function to signal to the structure instance elaborator that `default` should be used as
the default value for a field but only if `_otherField` has been given, which is added as an
artificial dependency.
-/
def useDefaultIfOtherFieldGiven (default : α) (_otherField : β) : α :=
  default

structure PersistentEnvExtensionDescr (α β σ : Type) extends PersistentEnvExtensionDescrCore α β σ where
  -- The cyclic default values force the user to specify at least one of the two following fields.
  /--
  Obsolete simpler version of `exportEntriesFnEx` that returns the same entries for all levels.
  Its value is ignored if the latter is also specified.
  -/
  exportEntriesFn : σ → Array α := useDefaultIfOtherFieldGiven (fun _ => #[]) exportEntriesFnEx
  exportEntriesFnEx := fun _ s => .uniform (exportEntriesFn s)

-- `[Inhabited σ]` makes `registerPersistentEnvExtensionUnsafe` template-like, so the compiler
-- skips specialization inside its body. Keeping the scan in this monomorphic helper lets the
-- compiler specialize `Array.any` to the name comparison and avoid per-iteration allocations.
private def checkPersistentEnvExtensionName (name : Name) : IO Unit := do
  if (← persistentEnvExtensionsRef.get).any (·.name == name) then
    throw <| IO.userError s!"invalid environment extension, '{name}' has already been used"

/--
PROTOTYPE (shared build process). For each element of `persistentEnvExtensionsRef`, the imported
module whose initializer registered it, or `none` for a builtin extension.
-/
builtin_initialize persistentEnvExtModulesRef : IO.Ref (Array (Option Name)) ← IO.mkRef #[]

/--
PROTOTYPE (shared build process). Given values registered by initializers together with their
`getInitializingModule?`, in registration order, returns the values a process that imported only
the modules of `env` has, in the order it has them: builtin values first, then by module.
-/
def Environment.scopeRegistered (env : Environment) (xs : Array (Option Name × α)) : Array α :=
  let keyed := xs.zipIdx.filterMap fun ((mod?, x), i) =>
    match mod? with
    | none => some (0, i, x)
    | some mod => (env.getModuleIdx? mod).map fun modIdx => (modIdx.toNat + 1, i, x)
  let keyed := keyed.qsort fun (k₁, i₁, _) (k₂, i₂, _) => k₁ < k₂ || (k₁ == k₂ && i₁ < i₂)
  keyed.map (·.2.2)

/--
PROTOTYPE (shared build process). A list of values that `initialize` declarations register and
that code looks up later, such as hooks and handlers. An environment sees the values of the modules
it imports, in import order, like a process that imports only these modules. In a shared process,
a plain `IO.Ref` would also show the values of modules other elaborations import.

Create one with `initialize hooks : InitRegistry α ← InitRegistry.new`.
-/
structure InitRegistry (α : Type) where
  private ref : IO.Ref (Array (Option Name × α))
  deriving Nonempty

/-- Creates an empty registry. -/
def InitRegistry.new {α : Type} : BaseIO (InitRegistry α) :=
  return { ref := ← IO.mkRef #[] }

/-- Registers `a`. Must be called by an `initialize` declaration. -/
def InitRegistry.add {α : Type} (r : InitRegistry α) (a : α) : IO Unit := do
  unless (← initializing) do
    throw (IO.userError "values can only be added to an `InitRegistry` during initialization")
  r.ref.modify (·.push ((← getInitializingModule?), a))

/-- Returns the values registered by builtin code and by the modules `env` imports. -/
def InitRegistry.get {α : Type} (r : InitRegistry α) (env : Environment) : BaseIO (Array α) := do
  let xs ← r.ref.get
  if (← isSharedProcess) then
    return env.scopeRegistered xs
  else
    return xs.map (·.2)

unsafe def registerPersistentEnvExtensionUnsafe {α β σ : Type} [Inhabited σ] (descr : PersistentEnvExtensionDescr α β σ) : IO (PersistentEnvExtension α β σ) := do
  checkPersistentEnvExtensionName descr.name
  let replay? := descr.replay?.map fun replay =>
    fun oldState newState newConsts s => { s with state := replay oldState.state newState.state newConsts s.state }
  let ext ← registerEnvExtension (asyncMode := descr.asyncMode) (replay? := replay?)
      (name := descr.name) (trackGen := descr.trackGen)
      (logWrites := descr.logWrites) do
    let initial ← descr.mkInitial
    let s : PersistentEnvExtensionState α σ := {
      importedEntries := #[],
      state           := initial
    }
    pure s
  let pExt : PersistentEnvExtension α β σ := {
    toEnvExtension  := ext,
    name            := descr.name,
    addImportedFn   := descr.addImportedFn,
    addEntryFn      := descr.addEntryFn,
    exportEntriesFn := descr.exportEntriesFnEx,
    statsFn         := descr.statsFn
  }
  -- the order matters for readers that take the first array and then index the second
  persistentEnvExtModulesRef.modify (·.push (← getInitializingModule?))
  persistentEnvExtensionsRef.modify fun pExts => pExts.push (unsafeCast pExt)
  return pExt

@[implemented_by registerPersistentEnvExtensionUnsafe]
opaque registerPersistentEnvExtension {α β σ : Type} [Inhabited σ] (descr : PersistentEnvExtensionDescr α β σ) : IO (PersistentEnvExtension α β σ)

/--
Fills the `ModuleData` prefix tree fields from the corresponding arrays. Done by the module writers
just before saving so that no `ModuleData` producer can leave them inconsistent.
-/
private def ModuleData.setupTries (data : ModuleData) : ModuleData :=
  { data with
    constTrie?      := some (.ofArrays data.constNames data.constants)
    extraConstTrie? := some (.ofNames data.extraConstNames) }

/--
Stores each given module data in the respective file name. Objects shared with prior parts are not
duplicated. Thus the data cannot be loaded with individual `readModuleData` calls but must loaded by
passing (a prefix of) the file names to `readModuleDataParts`. `mod` is used to determine an
arbitrary but deterministic base address for `mmap`.
-/
def saveModuleDataParts (mod : Name) (parts : Array (System.FilePath × ModuleData)) : IO Unit := do
  /- The tries must be added to all parts before the first save: the chained compactor tracks
     already-compacted objects by address, so objects reachable from earlier parts must stay alive
     until the last save lest reused addresses alias stale compactor entries. -/
  let parts := parts.map fun (fname, data) => (fname, data.setupTries)
  let mut cs : Option Compactor := none
  for h : i in [:parts.size] do
    let (fname, data) := parts[i]
    cs := some (← unsafe CompactedRegion.save fname mod data #[] cs)

/--
Loads the module data from the given file names. The files must be (a prefix of) the result of a
`saveModuleDataParts` call.
-/
def readModuleDataParts (fnames : Array System.FilePath) :
    IO (Array (ModuleData × CompactedRegion)) := do
  let mut depRegions : Array CompactedRegion := #[]
  let mut result : Array (ModuleData × CompactedRegion) := #[]
  for fname in fnames do
    let part ← unsafe CompactedRegion.read (α := ModuleData) fname depRegions
    result := result.push part
    depRegions := depRegions.push part.2
  return result

def saveModuleData (fname : System.FilePath) (mod : Name) (data : ModuleData) : IO Unit := do
  let _ ← unsafe CompactedRegion.save fname mod data #[] none

def readModuleData (fname : @& System.FilePath) : IO (ModuleData × CompactedRegion) :=
  unsafe CompactedRegion.read fname #[]

/--
  Free compacted regions of imports. Requires `env.header.importsPermanent = false`.
  No live references to imported objects may remain. In particular, `env` should be the last
  reference to any `Environment` derived from these imports. -/
@[noinline, export lean_environment_free_regions]
unsafe def Environment.freeRegions (env : Environment) : IO Unit :=
  /-
    NOTE: This assumes `env` is not inferred as a borrowed parameter, and is freed after extracting the `header` field.
    Otherwise, we would encounter undefined behavior when the constant map in `env`, which may reference objects in
    compacted regions, is freed after the regions.

    In the currently produced IR, we indeed see:
    ```
      def Lean.Environment.freeRegions (x_1 : obj) (x_2 : obj) : obj :=
        let x_3 : obj := proj[3] x_1;
        inc x_3;
        dec x_1;
        ...
    ```

    TODO: statically check for this. -/
  env.header.regions.forM CompactedRegion.free

def OLeanLevel.adjustFileName (base : System.FilePath) : OLeanLevel → System.FilePath
  | .exported => base
  | .server   => base.addExtension "server"
  | .private  => base.addExtension "private"

@[extern "lean_get_ir_extra_const_names"]
private opaque getIRExtraConstNames (env : Environment) (level : OLeanLevel) (includeDecls := false) : Array Name

/--
Compute extension entries for all levels at once by calling `exportEntriesFn` once per extension.
Returns an `OLeanEntries` of arrays mapping extension names to their exported data.
-/
private def computeExtEntries (env : Environment) :
    IO (OLeanEntries (Array (Name × Array EnvExtensionEntry))) := do
  let pExts ← persistentEnvExtensionsRef.get
  -- read second, so that it has an element for each extension in `pExts`
  let pExtMods ← persistentEnvExtModulesRef.get
  -- PROTOTYPE (shared build process): another elaboration in this process may have registered
  -- extensions after `env` was created; `env` has no state and thus no entries for them.
  let tagged := pExts.mapIdx (fun i pExt => (pExtMods[i]?.join, pExt)) |>.filter
    (·.2.toEnvExtension.idx < env.base.private.extensions.size)
  -- The order of the entries must not depend on which elaboration of this process first imported
  -- the modules that register extensions.
  let pExts := if (← isSharedProcess) then env.scopeRegistered tagged else tagged.map (·.2)
  let allEntries := pExts.map fun pExt =>
    let asyncMode := match pExt.toEnvExtension.asyncMode with
      | .async _ => .sync
      | m => m
    let state := pExt.getState (asyncMode := asyncMode) env
    let oe := pExt.exportEntriesFn env state
    (pExt.name, oe)
  let filterNonEmpty (level : OLeanLevel) :=
    allEntries.filterMap fun (name, oe) => do
      let ents := oe.get level
      guard !ents.isEmpty
      pure (name, ents)
  return {
    exported := filterNonEmpty .exported
    server   := filterNonEmpty .server
    «private» := filterNonEmpty .private
  }

def mkModuleData (env : Environment) (level : OLeanLevel := .private)
    (extEntries? : Option (OLeanEntries (Array (Name × Array EnvExtensionEntry))) := none) :
    IO ModuleData := do
  let env := env.setExporting (level != .private)
  let entries ← match extEntries? with
    | some ee => pure (ee.get level)
    | none => do
      let ee ← computeExtEntries env
      pure (ee.get level)
  let kenv := env.toKernelEnv
  let constNames := kenv.constants.foldStage2 (fun names name _ => names.push name) #[]
  -- not all kernel constants may be exported at `level < .private`
  let constants := if level == .private then
    -- (this branch makes very sure all kernel constants are exported eventually)
    kenv.constants.foldStage2 (fun cs _ c => cs.push c) #[]
  else
    constNames.filterMap (fun n =>
        -- Realizations triggered only from other environment branches such as proofs are not
        -- exported; importers realize them again on demand.
        env.find? (skipRealize := true) n)
      -- While `constants.foldStage2` itself results in a deterministic ordering, then filtering out
      -- some elements leaves the order of remaining dependent on those filtered elements, which
      -- would make `.olean` output dependent on `.olean.private`, so we re-sort them here.
      |>.qsort (lt := fun c₁ c₂ => c₁.name.quickCmp c₂.name == .lt)
  let constNames := constants.map (·.name)
  return { env.header with
    -- All olean parts of a module carry the same IR (see `declMapExt`); the extra constants of
    -- the remaining IR are listed by the `.ir` part.
    extraConstNames := getIRExtraConstNames env (if env.header.isModule then .exported else .private)
    constNames, constants, entries
  }

@[extern "lean_ir_export_entries"]
private opaque exportIREntries (env : Environment) : Array (Name × Array EnvExtensionEntry)

private def mkIRData (env : Environment) : ModuleData :=
  -- TODO: should we use a more specific/efficient data format for IR?
  { env.header with
    entries := exportIREntries env
    constants := default
    constNames := default
    -- make sure to include all names in case only `.ir` is loaded
    extraConstNames := getIRExtraConstNames env .private (includeDecls := true)
  }

def writeModule (env : Environment) (fname : System.FilePath) (writeIR := true) : IO Unit := do
  if env.header.isModule then
    let extEntries ← computeExtEntries env
    let mkPart (level : OLeanLevel) :=
      return (level.adjustFileName fname, (← mkModuleData env level extEntries))
    saveModuleDataParts env.mainModule #[
      (← mkPart .exported),
      (← mkPart .server),
      (← mkPart .private)]
    if writeIR then
      let irData := mkIRData env
      -- Make sure to change the module name so we derive a different base address
      saveModuleDataParts (env.mainModule ++ `ir) #[
        (fname.withExtension "ir.sig", default),  -- to be filled by leanir instead
        (fname.withExtension "ir", irData)]
  else
    saveModuleData fname env.mainModule (← mkModuleData env).setupTries

/--
Construct a mapping from persistent extension name to extension index at the array of persistent extensions.
We only consider extensions starting with index `>= startingAt`.
-/
def mkExtNameMap (startingAt : Nat) : IO (Std.HashMap Name Nat) := do
  let descrs ← persistentEnvExtensionsRef.get
  let mut result := {}
  for h : i in startingAt...descrs.size do
    let descr := descrs[i]
    result := result.insert descr.name i
  return result

private def setImportedEntries (states : Array EnvExtensionState) (mods : Array ModuleData)
    (startingAt : Nat := 0)
    -- PROTOTYPE (shared build process): the snapshot of `persistentEnvExtensionsRef` to use, as
    -- other threads may register further extensions `states` has no entry for yet
    (extDescrs? : Option (Array (PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)) := none) :
    IO (Array EnvExtensionState) := do
  let mut states := states
  let extDescrs ← match extDescrs? with
    | some extDescrs => pure extDescrs
    | none => persistentEnvExtensionsRef.get
  /- For extensions starting at `startingAt`, ensure their `importedEntries` array have size `mods.size`. -/
  for extDescr in extDescrs[startingAt...*] do
    -- safety: as in `modifyState`
    states := unsafe extDescr.toEnvExtension.modifyStateImpl states fun s =>
      { s with importedEntries := .replicate mods.size #[] }
  /- For each module `mod`, and `mod.entries`, if the extension name is one of the extensions after `startingAt`, set `entries` -/
  let mut extNameIdx : Std.HashMap Name Nat := {}
  for h : i in startingAt...extDescrs.size do
    extNameIdx := extNameIdx.insert extDescrs[i].name i
  for h : modIdx in *...mods.size do
    let mod := mods[modIdx]
    for (extName, entries) in mod.entries do
      if let some entryIdx := extNameIdx[extName]? then
        -- safety: as in `modifyState`
        states := unsafe extDescrs[entryIdx]!.toEnvExtension.modifyStateImpl states fun s =>
          { s with importedEntries := s.importedEntries.set! modIdx entries }
  return states

/--
Variant of `setImportedEntries` for `irBaseExts` that leaves `importedEntries` empty for extensions
without entries in `mods`, which `getModuleIREntries` accounts for.
-/
private def setImportedIREntries (states : Array EnvExtensionState) (mods : Array ModuleData) :
    IO (Array EnvExtensionState) := do
  let mut states := states
  let extDescrs ← persistentEnvExtensionsRef.get
  let extNameIdx ← mkExtNameMap 0
  for h : modIdx in *...mods.size do
    let mod := mods[modIdx]
    for (extName, entries) in mod.entries do
      if let some entryIdx := extNameIdx[extName]? then
        -- safety: as in `modifyState`
        states := unsafe extDescrs[entryIdx]!.toEnvExtension.modifyStateImpl states fun s =>
          let importedEntries :=
            if s.importedEntries.isEmpty then .replicate mods.size #[] else s.importedEntries
          { s with importedEntries := importedEntries.set! modIdx entries }
  return states

/--
  "Forward declaration" needed for updating the attribute table with user-defined attributes.
  User-defined attributes are declared using the `initialize` command. The `initialize` command is just syntax sugar for the `init` attribute.
  The `init` attribute is initialized after the `attributeExtension` is initialized. We cannot change the order since the `init` attribute is an attribute,
  and requires this extension.
  The `attributeExtension` initializer uses `attributeMapRef` to initialize the attribute mapping.
  When we a new user-defined attribute declaration is imported, `attributeMapRef` is updated.
  Later, we set this method with code that adds the user-defined attributes that were imported after we initialized `attributeExtension`.
-/
@[extern "lean_update_env_attributes"] opaque updateEnvAttributes : Environment → IO Environment

/-- "Forward declaration" for retrieving the number of builtin attributes. -/
@[extern "lean_get_num_attributes"] opaque getNumBuiltinAttributes : IO Nat

@[extern "lean_run_init_attrs"]
private opaque runInitAttrs (env : Environment) (opts : Options) : IO Unit

private def ensureExtensionsArraySize (env : Environment) : IO Environment := do
  let exts ← EnvExtension.ensureExtensionsArraySize env.base.private.extensions
  let extGens ← EnvExtension.ensureGensArraySize env.base.private.extGens
  return env.modifyCheckedAsync ({ · with extensions := exts, extGens })

@[extern "lean_request_set_env"]
private opaque requestSetEnv (env : @& Environment) (opts : @& Options) : BaseIO Unit

private partial def finalizePersistentExtensions (env : Environment) (mods : Array ModuleData)
    (opts : Options)
    -- number of persistent extensions the imported entries of `env` have been set for so far
    (knownSize : Nat) : IO Environment := do
  loop 0 knownSize (← getNumBuiltinAttributes) env
where
  /-
  `knownSize` and `knownAttrSize` are the numbers of persistent extensions and attributes `env`
  has been set up for. Both can grow when we import user-defined extensions and attributes, and
  (PROTOTYPE, shared build process) when another thread of this process does so at any time.
  -/
  loop (i knownSize knownAttrSize : Nat) (env : Environment) : IO Environment := do
    -- Recall that the size of the array stored `persistentEnvExtensionRef` may increase when we import user-defined environment extensions.
    let pExtDescrs ← persistentEnvExtensionsRef.get
    let attrSize ← getNumBuiltinAttributes
    -- Initializers also register extensions that are not persistent.
    let mut env ← ensureExtensionsArraySize env
    -- PROTOTYPE (request heaps): closures of initializers, such as `addImportedFn`, run in it
    requestSetEnv env opts
    if pExtDescrs.size > knownSize || attrSize > knownAttrSize then
      -- This branch is executed after `pExtDescrs[i - 1]` was the extension associated with the
      -- `init` attribute, and a user-defined persistent extension is imported.
      -- Thus, we invoke `setImportedEntries` to update the array `importedEntries` with the entries for the new extensions.
      -- `envExtensionsRef` is updated before `persistentEnvExtensionsRef`, so the states of all of
      -- `pExtDescrs` exist after this call.
      env := env.setCheckedSync { env.base.private with extensions := (← setImportedEntries env.base.private.extensions mods knownSize pExtDescrs) }
      -- See comment at `updateEnvAttributesRef`
      env ← updateEnvAttributes env
    if h : i < pExtDescrs.size then
      let extDescr := pExtDescrs[i]
      -- Use `sync` to avoid `async` checks; there is only one environment branch at this point
      -- anyway.
      let s := extDescr.toEnvExtension.getState (asyncMode := .sync) env
      -- PROTOTYPE (shared build process): an extension of a module that `env` does not import
      -- keeps its initial state; its `addImportedFn` may be code that `env` does not contain
      let foreign := match (← persistentEnvExtModulesRef.get)[i]?.join with
        | some mod => (env.getModuleIdx? mod).isNone
        | none => false
      unless foreign do
        let newState ← extDescr.addImportedFn s.importedEntries { env := env, opts := opts }
        -- unlogged: nothing has been recorded against this environment yet
        env := extDescr.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) env
          { s with state := newState }
      if extDescr.name == `Lean.regularInitAttr then
        -- Run `[init]` attributes now. We do this after `setState` so `runInitAttrs` can access
        -- `getModule(IR)Entries` but we should also do it before attempting to run user-defined
        -- extensions further down in `pExtDescrs` so they can access initialized declarations.
        runInitAttrs env opts
      loop (i + 1) pExtDescrs.size attrSize env
    else
      return env

private structure ImportedModule extends EffectiveImport where
  /-- `.olean` + `.olean.server` (optional) + `.olean.private` (optional). -/
  parts     : Array (ModuleData × CompactedRegion)
  /-- `.ir.sig` (optional) + `.ir` (optional). -/
  irParts   : Array (ModuleData × CompactedRegion)
  /-- If true, IR is loaded transitively. -/
  needsIRTrans : Bool

/-- The main module data that will eventually be used to construct the publicly accessible constants. -/
private def ImportedModule.publicModule? (self : ImportedModule) : Option ModuleData := do
  if self.hasData then
    self.parts[0]?.map (·.1)
  else
    -- (should not have any constants)
    self.irParts.back?.map (·.1)

private def ImportedModule.getData? (self : ImportedModule) (level : OLeanLevel) : Option ModuleData := do
  -- Without the module system, we only have the exported level.
  let level := if (← self.publicModule?).isModule then level else .exported
  self.parts[level.ctorIdx]?.map (·.1)

/-- The main module data that will eventually be used to construct the kernel environment. -/
private def ImportedModule.mainModule? (self : ImportedModule) : Option ModuleData :=
  if self.hasData then
    self.getData? (if self.importAll then .private else .exported)
  else
    self.irParts.back?.map (·.1)

/-- The module data that should be used for server purposes. -/
private def ImportedModule.serverData? (self : ImportedModule) (level : OLeanLevel) :
    Option ModuleData :=
  -- allow unconditional access under `import all`, otherwise fall back to `exported` outside the
  -- server
  self.getData? (if self.importAll then .private else if level ≥ .server then level else .exported)

/--
The module data that should be used for accessing IR for interpretation (lean) or compilation
(leanir; loadIRSig = true). -/
private def ImportedModule.irData? (self : ImportedModule) (loadIRSig : Bool := false) (loadCodegenIR : Bool := false) : Option ModuleData :=
  if self.irParts.isEmpty || !self.mainModule?.any (·.isModule) then
    self.mainModule?
  else
    -- leanir/in-process codegen: prefer the leaner `.ir.sig` (signatures + opaque stubs, matching the
    -- `.olean` view) for runtime-only modules; `import all` and any module needing comptime (`meta`)
    -- IR require the full `.ir`, which retains the comptime/private declarations the interpreter needs.
    -- A module loaded without its `.olean` uses its `.ir` as `mainModule?` and must do so here too.
    if (!loadIRSig && !loadCodegenIR) || self.importAll || self.irPhases != .runtime || !self.hasData then
      self.irParts.back?.map (·.1)
    else
      let sig? := self.irParts[0]?.map (·.1)
      -- A module that generated its code during elaboration has only a placeholder `.ir.sig`; its
      -- signatures are in the `.olean`.
      if !loadIRSig && sig?.any (!·.isModule) then
        self.mainModule?
      else
        sig?

structure ImportState where
  private moduleNameMap : Std.HashMap Name ImportedModule := {}
  private moduleNames   : Array Name := #[]
deriving Inhabited

/-- Bumps all modules' `isExported` flag to true, intended for use in `shake` only. -/
def ImportState.markAllExported (self : ImportState) : ImportState := Id.run do
  let mut self := self
  for (k, v) in self.moduleNameMap do
    unless v.isExported do
      self := { self with moduleNameMap := self.moduleNameMap.insert k { v with isExported := true } }
  return self

def throwAlreadyImported (s : ImportState) (prevModIdx modIdx : Nat) (cname : Name) : IO α := do
  let modName := s.moduleNames[modIdx]!
  let constModName := s.moduleNames[prevModIdx]!
  throw <| IO.userError s!"import {modName} failed, environment already contains '{cname}' from {constModName}"

abbrev ImportStateM := StateRefT ImportState IO

@[inline] nonrec def ImportStateM.run (x : ImportStateM α) (s : ImportState := default) : IO (α × ImportState) :=
  x.run s

/--
Read the module data for `mod` when the setup file does not list its artifacts.
For a module `A`, `level` determines which files to load. The levels are cumulative.

* `.exported` loads `A.olean` for exported declarations and environment extension entries.
* `.server` also loads `A.olean.server` for additional extension data such as declaration
  locations. The kernel still sees only the exported declarations.
* `.private` loads all three files, including `A.olean.private` for private declarations
  and extension entries.

In a file using `module`, both `import A` and `public import A` request `.exported` on the
command line and `.server` in the language server. `import all A` requests `.private` in both.
An importing file without `module` requests `.private` for every import. If `A` itself was
built without `module`, all its data is in `A.olean`. IR files are loaded separately.

We may encounter the same module again at a higher level. Consider this command-line example.

```lean
module
-- Re-export A's public declarations. Only A.olean is needed so far.
public import A
-- Also use A's private declarations in this file. Now we need all three parts.
import all A
```

On the first visit, `importModulesCore` passes `#[]` for `loaded` and saves the result.
On the second visit, it requests `.private` and passes the saved result as `loaded`.
We reuse the earlier regions because later parts can contain pointers into them.
Without the second import, we avoid opening two files on the command line and one in the
language server. With only `import all A`, we load all three parts in a single call.
-/
private def readModuleDataPartsOfMod (mod : Name) (level : OLeanLevel)
    (loaded : Array (ModuleData × CompactedRegion)) : IO (Array (ModuleData × CompactedRegion)) := do
  let main ← if let some main := loaded[0]? then pure main else do
    let mFile ← findOLean mod
    unless (← mFile.pathExists) do
      throw <| IO.userError s!"object file '{mFile}' of module {mod} does not exist"
    unsafe CompactedRegion.read (α := ModuleData) mFile #[]
  if !main.1.isModule || level == .exported then
    return #[main]
  let server ← if let some server := loaded[1]? then pure server else do
    let sFile := OLeanLevel.server.adjustFileName main.2.filePath
    unsafe CompactedRegion.read (α := ModuleData) sFile #[main.2]
  if level == .server then
    return #[main, server]
  let pFile := OLeanLevel.private.adjustFileName main.2.filePath
  let priv ← unsafe CompactedRegion.read (α := ModuleData) pFile #[main.2, server.2]
  return #[main, server, priv]

/--
Reads the `.ir.sig` of a module and, if `full`, its `.ir`. `loaded` is the result of a previous call
without `full`, whose `.ir.sig` must be reused as its region is the base of the `.ir`.
-/
private def readIRPartsOfMod (mod : Name) (full := true)
    (loaded : Array (ModuleData × CompactedRegion) := #[]) :
    IO (Array (ModuleData × CompactedRegion)) := do
  let mFile ← findOLean mod
  let mut irSig? := loaded[0]?
  if irSig?.isNone then
    let irSigFile := mFile.withExtension "ir.sig"
    -- TODO: we don't (necessarily) know whether the module is a `module` or not, but file existence
    -- checks are not great in the face of module-ness changes
    unless (← irSigFile.pathExists) do
      return #[]
    irSig? := some (← unsafe CompactedRegion.read (α := ModuleData) irSigFile #[])
  let some irSig := irSig? | return #[]
  unless full do
    return #[irSig]
  let irFile := mFile.withExtension "ir"
  let ir ← unsafe CompactedRegion.read (α := ModuleData) irFile #[irSig.2]
  return #[irSig, ir]

partial def importModulesCore
    (imports : Array Import) (globalLevel : OLeanLevel := .private)
    (arts : NameMap ImportArtifacts := {}) (isExported : Bool := globalLevel < .private)
    -- leanir: ensure (at least) `.ir.sig` is loaded for every module with data; also ignore `meta`
    -- on imports
    (loadIRSig : Bool := false)
    -- in-process codegen (`compiler.postponeCompile = false`): like `loadIRSig`, load `.ir.sig` for
    -- every module with data so imported LCNF signatures/bodies are available, but *keep* loading
    -- transitive `meta` IR (do not suppress `needsIRTrans`) since elaboration still runs meta code
    (loadCodegenIR : Bool := false) :
    ImportStateM Unit := do
  go imports (importAll := true) (isExported := isExported) (needsData := true) (needsIRTrans := false)
  if globalLevel < .private then
    for i in imports do
      if let some mod := (← get).moduleNameMap[i.module]?.bind (·.mainModule?) then
        if !mod.isModule then
          throw <| IO.userError s!"cannot import non-`module` {i.module} from `module`"
/-
When the module system is disabled for the root, we import all transitively referenced modules and
ignore any module system annotations on the way.

When the module system is enabled for the root, each module may need to be imported at one of the
following levels:

* all: import public information into public scope and private information into private scope
* public: import public information into public scope
* privateAll: import public and private information into private scope
* private: import public information into private scope
* none: do not import any `.olean*`

These levels form a lattice in the following way:

* all > public > private > none
* all > privateAll > private > none

The level at which a module then is to be imported based on the given `import` relations is
determined by the least fixed point of the following rules:

* Root ≥ all
* A ≥ privateAll ∧ A `import all` B → B ≥ privateAll
* A ≥ private ∧ A `public (meta)? import` B → B ≥ private
* A ≥ public ∧ A `public (meta)? import` B → B ≥ public
* A ≥ privateAll ∧ A `(meta)? import` B → B ≥ private

As imports are a DAG, we may need to visit the same module multiple times until its minimum
necessary level is established.

The `meta` flag is special in that it only affects whether IR is needed. The rules for determining
this are as follows:

* A ≥ privateAll ∧ `meta import` B → needsIRTrans(B)
* A ≥ private ∧ A `public meta import` B → needsIRTrans(B)
* needsIRTrans(A) ∧ A `(public)? (meta)? import (all)?` B → needsIRTrans(B)

Note that in particular, A `meta import` B `import` C implies A `meta import` C, but
A `import` B `meta import` C does not.

As a final special case, we also load IR for `import all`, but non-transitively, to provide the same
information as for the current module.

* A ≥ privateAll → needsIR(A)
* needsIRTrans(A) → needsIR(A)

For implementation purposes, we represent elements in the lattice using two flags as follows:

* all = isExported && importAll
* privateAll = !isExported && importAll
* private = !isExported && !importAll
* public = isExported && !importAll

When neither `needsIR(A)` nor `A != none` is true, the module is not visited at all and missing from
the module map.
-/
where
  go (imports : Array Import) (importAll isExported needsData needsIRTrans : Bool) := do
    for i in imports do
      -- `B > none`?
      let needsData := needsData && (i.isExported || importAll)
      -- `B ≥ privateAll`?
      let importAll := globalLevel == .private || importAll && i.importAll
      -- `B ≥ public`?
      let isExported := isExported && i.isExported
      -- `leanir` (`loadIRSig`) only needs `.ir.sig` of direct imports, not transitive `.ir`
      -- through `meta` imports, so ignore the `meta` modifier under `loadIRSig`.
      let needsIRTrans := needsIRTrans || (!loadIRSig && needsData && i.isMeta)
      -- `loadIRSig` only loads `.ir.sig` for modules whose `.olean` is also loaded
      -- (i.e., `needsData`), preserving the invariant that IR is never present without its olean.
      -- Otherwise at most the `.ir.sig` is needed.
      let needsFullIR := needsIRTrans || importAll || globalLevel > .exported
      let needsIR := needsFullIR || ((loadIRSig || loadCodegenIR) && needsData)
      if !needsData && !needsIR then
        continue

      let irPhases :=
        if importAll then .all
        else if needsIRTrans then .comptime  -- `globalLevel` should *not* be considered here
        else .runtime

      let goRec mod := do
        if let some mod := mod.mainModule? then
          go (importAll := importAll) (isExported := isExported) (needsData := needsData) (needsIRTrans := needsIRTrans) mod.imports

      if let some mod := (← get).moduleNameMap[i.module]? then
        -- when module is already imported, bump flags
        let importAll := importAll || mod.importAll
        let isExported := isExported || mod.isExported
        let needsData := needsData || mod.hasData
        let needsIRTrans := needsIRTrans || mod.needsIRTrans
        let needsFullIR := needsIRTrans || importAll
        let needsIR := needsFullIR || ((loadIRSig || loadCodegenIR) && needsData)
        let irPhases := if irPhases == mod.irPhases then irPhases else .all
        let parts ←
          if needsData && (mod.parts.isEmpty || (importAll && !mod.importAll)) then
            loadData i importAll mod.parts
          else
            pure mod.parts
        let irParts ←
          if needsIR && (mod.irParts.isEmpty || needsFullIR && mod.irParts.size < 2) then
            loadIR i needsFullIR mod.irParts
          else
            pure mod.irParts
        if importAll != mod.importAll || isExported != mod.isExported ||
            needsIRTrans != mod.needsIRTrans || needsData != mod.hasData || irPhases != mod.irPhases then
          modify fun s => { s with moduleNameMap := s.moduleNameMap.insert i.module { mod with
            importAll, isExported, irPhases, parts, irParts, hasData := needsData, needsIRTrans }}
          -- bump entire closure
          goRec mod
        continue

      -- newly discovered module
      let parts ← if needsData then loadData i importAll else pure #[]
      let irParts ← if needsIR then loadIR i needsFullIR else pure #[]
      let mod := { i with importAll, isExported, irPhases, parts, irParts, needsIRTrans, hasData := needsData }
      goRec mod
      modify fun s => { s with
        moduleNameMap := s.moduleNameMap.insert i.module mod
        moduleNames := s.moduleNames.push i.module
      }
  -- .olean + .olean.server (optional) + .olean.private (optional)
  loadData i (all : Bool) (loaded : Array (ModuleData × CompactedRegion) := #[]) := do
    if let some arts := arts.find? i.module then
      unless loaded.isEmpty do return loaded
      -- Opportunistically load all available parts.
      -- Producer (e.g., Lake) should limit parts to the proper import level.
      let fnames := arts.oleanParts (inServer := globalLevel ≥ .server)
      readModuleDataParts fnames
    else
      readModuleDataPartsOfMod i.module (if all then .private else globalLevel) loaded
  -- .ir.sig + .ir (optional)
  loadIR i (full : Bool) (loaded : Array (ModuleData × CompactedRegion) := #[]) := do
    if let some arts := arts.find? i.module then
      -- Opportunistically load all available parts.
      -- Producer (e.g., Lake) should limit parts to the proper import level.
      if loaded.isEmpty then readModuleDataParts arts.irParts else pure loaded
    else
      readIRPartsOfMod i.module full loaded

/--
Returns `true` if `cinfo₁` and `cinfo₂` represent the same theorem/axiom, with `cinfo₁` potentially
being a richer representation; under the module system, a theorem may be weakened to an axiom when
exported. We allow different modules to prove the same theorem.

Motivation: We want to generate equational theorems on demand and potentially
in different files, and we want them to have non-private names.
We may add support for other kinds of definitions in the future. For now, theorems are
sufficient for our purposes.

We may have to revise this design decision and eagerly generate equational theorems when
we implement the module system.

Remark: we do not check whether the theorem `value` field match. This feature is useful and
ensures the proofs for equational theorems do not need to be identical. This decision
relies on the fact that theorem types are propositions, we have proof irrelevance,
and theorems are (mostly) opaque in Lean. For `Acc.rec`, we may unfold theorems
during type-checking, but we are assuming this is not an issue in practice,
and we are planning to address this issue in the future.
-/
private def subsumesInfo (find? : Name → Option ConstantInfo) (cinfo₁ cinfo₂ : ConstantInfo) : Bool :=
  cinfo₁.name == cinfo₂.name &&
    cinfo₁.type == cinfo₂.type &&
    cinfo₁.levelParams == cinfo₂.levelParams &&
    match cinfo₁, cinfo₂ with
    | .thmInfo tval₁, .thmInfo tval₂ => tval₁.all == tval₂.all
    | .thmInfo tval₁, .axiomInfo aval₂ => tval₁.all == [aval₂.name] && !aval₂.isUnsafe
    | .axiomInfo aval₁, .axiomInfo aval₂ =>
      -- In this case, we cannot a priori assume that both axioms came from theorems and thus their
      -- former bodies are irrelevant - they could be both from definitions with different bodies
      -- that were used to derive statements that would be contradictory if the axioms were merged.
      -- Thus we do a rough, pure approximation of `Lean.Meta.isProp` that is sufficient for the
      -- restricted types we use for realizable theorems and ensures the former bodies of the two
      -- axioms must be irrelevant after all.
      aval₁.isUnsafe == aval₂.isUnsafe && isPropCheap aval₁.type
    | _, _ => false
where
  /--
  Check if `ty = ∀ ..., p xs...` and `p : ∀ args..., Prop` where `xs` and `args` are of the same
  length.
  -/
  isPropCheap (ty : Expr) : Bool := Id.run do
    let mut ty := ty
    while ty.isForall do
      let .forallE (body := body) .. := ty | return false
      ty := body
    let .const n .. := ty.getAppFn | return false
    let some decl := find? n | return false
    let mut p := decl.type
    for _ in 0...ty.getAppNumArgs do
      let .forallE (body := body) .. := p | return false
      p := body
    p.isProp

/--
Picks the entry stored for a name declared by several modules from the candidate entries, given in
module order: a later declaration replaces the first one if it subsumes it. Conflicts have been ruled out by `checkImportConflicts` before.
-/
private def resolveImportedEntry (find? : Name → Option ConstantInfo)
    (entries : Array (ConstantInfo × Nat)) : Option (ConstantInfo × Nat) := Id.run do
  let some (c₀, i₀) := entries[0]? | return none
  let mut winner := c₀
  for (c, _) in entries[1:] do
    if subsumesInfo find? c winner then
      winner := c
  return some (winner, i₀)

/--
Checks for conflicting declarations of the same name across imported modules (private view only,
which contains every name occurring in the public view). A pair of modules is exempt if one of the
current import's direct imports loaded both modules' data, at least at the current import's levels,
when it was compiled: its compilation ran this very check on the same (or a larger) name universe,
which recursively certifies every pair inside its closure down to the pair's first co-importer. The
duplicate sweep skips covered subtrees, making the check nearly free for common patterns such as
importing a single aggregator module; level escalations such as `import all` of a module that its
certifying direct import loaded only publicly are conservatively re-checked.

The exemption trusts how the direct imports were compiled: their recorded imports must be the ones
their compilation actually loaded, and a direct import's own declarations count as checked against
its imports because `addDecl` rejects names its environment already contains, not because of this
check.
-/
private def checkImportConflicts (s : ImportState) (imports : Array Import)
    (modules : Array ImportedModule) (moduleData : Array ModuleData) : IO Unit := do
  let n := moduleData.size
  let mut idxOf : Std.HashMap Name Nat := {}
  for h : i in *...modules.size do
    idxOf := idxOf.insert modules[i].module i
  -- For each of the (first 64) direct imports, replay `importModulesFrom.go`'s level propagation
  -- as it ran when that import was compiled, bit-parallel over one reverse pass of the
  -- topologically sorted module list: whether it loaded each module's data at all (`needsData`)
  -- and whether at the `importAll` level (`allOf`). The direct import's own row is seeded as the
  -- root state of its compilation; its own declarations were fully known to it, so the seed also
  -- covers them.
  let mut needsData : Array UInt64 := .replicate n 0
  let mut allOf : Array UInt64 := .replicate n 0
  -- bits of direct imports compiled without the module system: they imported everything at `all`
  let mut privGlobal : UInt64 := 0
  for h : k in *...imports.size do
    if k < 64 then
      if let some i := idxOf[imports[k].module]? then
        let bit := (1 : UInt64) <<< UInt64.ofNat k
        needsData := needsData.modify i (· ||| bit)
        allOf := allOf.modify i (· ||| bit)
        if !moduleData[i]!.isModule then
          privGlobal := privGlobal ||| bit
  for x' in *...n do
    let x := n - 1 - x'
    let nd := needsData[x]!
    if nd != 0 then
      let ao := allOf[x]!
      for i in moduleData[x]!.imports do
        if let some d := idxOf[i.module]? then
          -- `needsData_B = needsData_A && (i.isExported || importAll_A)`
          let contrib := nd &&& (if i.isExported then 0xFFFFFFFFFFFFFFFF else ao)
          if contrib != 0 then
            needsData := needsData.modify d (· ||| contrib)
          -- `importAll_B = globalLevel == .private || importAll_A && i.importAll`
          let aoContrib := (contrib &&& privGlobal) ||| (if i.importAll then ao else 0)
          if aoContrib != 0 then
            allOf := allOf.modify d (· ||| aoContrib)
  -- a certificate covers a module if it loaded its data, at `importAll` level if the current
  -- import does
  let mut covered : Array UInt64 := .replicate n 0
  for x in *...n do
    covered := covered.set! x
      (if modules[x]?.any (·.importAll) then needsData[x]! &&& allOf[x]! else needsData[x]!)
  let dups := ImportedConsts.collectDuplicates
    (moduleData.mapIdx fun modIdx data => (modIdx, data.constTrie?.get!)) covered
  unless dups.isEmpty do
    let find? := ConstTrie.findFirst?
      (moduleData.mapIdx fun modIdx data => (modIdx, data.constTrie?.get!))
    for dup in dups do
      let some (c₀, i₀) := dup.entries[0]? | continue
      let mut winner := c₀
      for (c, i) in dup.entries[1:] do
        if subsumesInfo find? c winner then
          winner := c
        else if !subsumesInfo find? winner c then
          throwAlreadyImported s i₀ i dup.name

/--
PROTOTYPE (shared build process). The environments `importModules` has created in this process, by
imports, level, trust level, IR choice, and options. Enabled by `LEAN_BUILD_WORKER_HEADER_CACHE`.
-/
builtin_initialize headerEnvCacheRef :
    IO.Ref (Std.HashMap (Array Import × Nat × UInt32 × Bool × String) (IO.Promise Environment)) ←
      IO.mkRef {}

/-- Number of `importModules` calls answered from `headerEnvCacheRef`. -/
builtin_initialize headerEnvCacheHitsRef : IO.Ref Nat ← IO.mkRef 0

/--
PROTOTYPE (shared build process). In a shared process, `env` can reach objects other threads use,
such as extension descriptors and initializer results.
-/
private def markPersistent (shared : Bool) (env : Environment) : BaseIO Environment :=
  if shared then Runtime.markPersistent env else unsafe Runtime.markPersistentUnshared env

/--
Constructs environment from `importModulesCore` results.

See also `importModules` for parameter documentation.
-/
def finalizeImport (s : ImportState) (imports : Array Import) (opts : Options) (trustLevel : UInt32 := 0)
    (leakEnv loadExts : Bool) (level := OLeanLevel.private) (isModule := level != .private)
    -- If true, prefer loading `.ir.sig` over `.ir` unless `import all`ed; used by leanir
    (loadIRSig := false)
    -- In-process native codegen: prefer `.ir.sig` for runtime-only modules, see `importModulesCore`
    (loadCodegenIR := false) :
    IO Environment := do
  let modules := s.moduleNames.filterMap (s.moduleNameMap[·]?)
  let moduleData ← modules.mapM fun mod => do
    let some data := mod.mainModule? |
      throw <| IO.userError s!"missing data file for module {mod.module}"
    return data
  let irData ← modules.mapM fun mod => do
    let some data := mod.irData? loadIRSig loadCodegenIR |
      throw <| IO.userError s!"missing IR data file for module {mod.module}"
    return data
  -- Merge the region-resident per-module prefix trees lazily; only name prefixes shared between
  -- modules get fresh nodes, on first access. Conflicts are checked separately up front, so entry
  -- resolution cannot fail.
  checkImportConflicts s imports modules moduleData
  let privTrees := moduleData.mapIdx fun modIdx data => (modIdx, data.constTrie?.get!)
  -- The `ImportedConsts` of an environment that may be freed own their lookup caches, which are
  -- thus freed together with the import set; leaked environments use the cheaper global cache.
  -- PROTOTYPE (shared build process): the global cache would keep entries of the environments of
  -- all elaborations of the process, which can be gone with their heap
  let withCache {α : Type} (t : ImportedConsts α) : BaseIO (ImportedConsts α) := do
    if leakEnv && !(← isSharedProcess) then pure t else ImportedConsts.withCache t
  let privImported ← withCache <|
    ImportedConsts.mergeModuleTreesLazy privTrees
      (resolveImportedEntry (ConstTrie.findFirst? privTrees))
  let importedExtraConsts ← withCache <|
    ImportedConsts.mergeModuleTreesLazy <|
      irData.mapIdx fun modIdx data => (modIdx, data.extraConstTrie?.get!)
  let mut publicTrees := #[]
  if isModule then
    for h : modIdx in *...modules.size do
      let mod := modules[modIdx]
      if mod.isExported then
        if let some data := mod.publicModule? then
          publicTrees := publicTrees.push (modIdx, data.constTrie?.get!)
  let publicImported ← withCache <|
    ImportedConsts.mergeModuleTreesLazy publicTrees
      (resolveImportedEntry (ConstTrie.findFirst? publicTrees))

  let shared ← isSharedProcess
  -- Take the snapshot before creating the states so that there is a state for each descriptor.
  let pExtDescrs ← persistentEnvExtensionsRef.get
  let exts ← mkInitialExtensionStates
  let privateBase : Kernel.Environment := {
    constants := { map₁ := privImported }
    importedExtraConsts
    quotInit        := !imports.isEmpty -- We assume `Init.Prelude` initializes quotient module
    extensions      := exts
    irBaseExts      := exts
    extGens         := ← EnvExtension.ensureGensArraySize #[]
    header     := {
      trustLevel, imports, moduleData, isModule
      modules          := modules.map (·.toEffectiveImport)
      regions          := modules.flatMap (·.parts.map (·.2)) ++ modules.flatMap (·.irParts.map (·.2))
      -- PROTOTYPE (shared build process): regions are never freed
      importsPermanent := leakEnv || shared
    }
  }
  let publicBase := { privateBase with constants := { map₁ := publicImported }, header.regions := #[] }
  let extensions ← setImportedEntries privateBase.extensions moduleData (extDescrs? := pExtDescrs)
  -- fall back to basic data when not in server
  let serverData := modules.mapIdx (fun idx mod => mod.serverData? level |>.getD moduleData[idx]!)
  -- `serverData?` selects a different part than `mainModule?` only at `.server`: at `.private`,
  -- `importModulesCore` loads every module as `importAll`. Assumes `level` is the `globalLevel`
  -- the modules were loaded with.
  let serverIsMain := level != .server
  let irBaseExts ← setImportedIREntries privateBase.extensions irData
  let serverBaseExts ←
    if serverIsMain then pure extensions else
      setImportedEntries privateBase.extensions serverData (extDescrs? := pExtDescrs)
  let privateBase := { privateBase with extensions, irBaseExts }
  let mut env : Environment := {
    base.private := privateBase
    base.public  := publicBase
    importRealizationCtx? := none
    serverBaseExts
  }
  if leakEnv then
    /- Mark persistent a first time before `finalizePersistentExtensions`, which
       avoids costly MT markings when e.g. an interpreter closure (which
       contains the environment) is put in an `IO.Ref`. This can happen in e.g.
       initializers of user environment extensions and is wasteful because the
       environment is marked persistent immediately afterwards anyway when the
       constructed extension including the closure is ultimately stored in the
       initialized constant. We have seen significant savings in `open Mathlib`
       timings, where we have both a big environment and interpreted environment
       extensions, from this. There is no significant extra cost to calling
       `markPersistent` multiple times like this.

       Safety: There are no concurrent accesses to `env` at this point. -/
    env ← markPersistent shared env
  if loadExts then
    env ← finalizePersistentExtensions env moduleData opts pExtDescrs.size
    if leakEnv then
      /- Ensure the final environment including environment extension states is
        marked persistent as documented.

        Safety: There are no concurrent accesses to `env` at this point, assuming
        extensions' `addImportFn`s did not spawn any unbound tasks. -/
      env ← markPersistent shared env
  requestSetEnv env opts
  return { env with importRealizationCtx? := some {
    -- safety: `RealizationContext` is private
    env := unsafe unsafeCast env
    opts
    realizeMapRef := (← IO.mkRef {})
  } }

/--
Creates environment object from given imports.

If `leakEnv` is true, we mark the environment as persistent, which means it will not be freed. We
set this when the object would survive until the end of the process anyway. In exchange, RC updates
are avoided, which is especially important when they would be atomic because the environment is
shared across threads (potentially, storing it in an `IO.Ref` is sufficient for marking it as such).

If `loadExts` is true, we initialize the environment extensions using the imported data. Doing so
may use the interpreter and thus is only safe to do after calling `enableInitializersExecution`; see
also caveats there. If not set, every extension will have its initial value as its state. While the
environment's constant map can be accessed without `loadExts`, many functions that take
`Environment` or are in a monad carrying it such as `CoreM` may not function properly without it.

If `level` is `exported`, the module to be elaborated is assumed to be participating in the module
system and imports will be restricted accordingly. If it is `server`, the data for
`getModuleEntries (includeServer := true)` is loaded as well. If it is `private`, all data is loaded
as if no `module` annotations were present in the imports.
-/
def importModules (imports : Array Import) (opts : Options) (trustLevel : UInt32 := 0)
    (plugins : Array Plugin := #[]) (leakEnv := false) (loadExts := false)
    (level := OLeanLevel.private) (arts : NameMap ImportArtifacts := {}) (loadCodegenIR := false)
    : IO Environment := profileitIO "import" opts do
  for imp in imports do
    if imp.module matches .anonymous then
      throw <| IO.userError "import failed, trying to import module with anonymous name"
  -- PROTOTYPE (shared build process): elaborations with the same imports share one environment
  let cacheKey? ← if loadExts && plugins.isEmpty && (← isSharedProcess) &&
      (← IO.getEnv "LEAN_BUILD_WORKER_HEADER_CACHE").isSome then
    pure <| some (imports, level.ctorIdx, trustLevel, loadCodegenIR, toString opts)
  else pure none
  -- The first elaboration with some imports creates the environment; the others wait for it.
  let mut promise? : Option (IO.Promise Environment) := none
  if let some key := cacheKey? then
    let new ← IO.Promise.new
    let (existing?, _) ← headerEnvCacheRef.modifyGet fun cache =>
      match cache[key]? with
      | some p => ((some p, ()), cache)
      | none => ((none, ()), cache.insert key new)
    if let some p := existing? then
      if let some env ← IO.wait p.result? then
        headerEnvCacheHitsRef.modify (· + 1)
        -- realizations are the business of each elaboration
        return { env with importRealizationCtx? :=
          ← env.importRealizationCtx?.mapM fun ctx => return { ctx with realizeMapRef := ← IO.mkRef {} } }
      -- the import failed there; report our own error
    else
      promise? := some new
  try
    let env ← withImporting do
      plugins.forM fun {path, initFn?} => Lean.loadPlugin path initFn?
      let (_, s) ← importModulesCore (globalLevel := level) (loadCodegenIR := loadCodegenIR) imports arts |>.run
      -- a cached environment lives as long as the process and is used by many threads
      finalizeImport (leakEnv := leakEnv || cacheKey?.isSome) (loadExts := loadExts) (level := level)
        (loadCodegenIR := loadCodegenIR) s imports opts trustLevel
    if let some promise := promise? then
      promise.resolve env
    return env
  catch e =>
    -- Dropping the promise wakes the elaborations that wait for it.
    if promise?.isSome then
      if let some key := cacheKey? then
        headerEnvCacheRef.modify (·.erase key)
    throw e

/--
Creates environment object from imports and frees compacted regions after calling `act`. No live
references to the environment object or imported objects may exist after `act` finishes. As this
cannot be ruled out after loading environment extensions, `importModules`'s `loadExts` is always
unset using this function.
-/
unsafe def withImportModules {α : Type} (imports : Array Import) (opts : Options)
    (act : Environment → IO α) (trustLevel : UInt32 := 0) : IO α := do
  let env ← importModules (loadExts := false) imports opts trustLevel
  try act env finally env.freeRegions

@[inherit_doc Kernel.Environment.enableDiag]
def Kernel.enableDiag (env : Lean.Environment) (flag : Bool) : Lean.Environment :=
  env.modifyCheckedAsync (·.enableDiag flag)

def Kernel.isDiagnosticsEnabled (env : Lean.Environment) : Bool :=
  env.base.private.isDiagnosticsEnabled

def Kernel.resetDiag (env : Lean.Environment) : Lean.Environment :=
  env.modifyCheckedAsync (·.resetDiag)

def Kernel.getDiagnostics (env : Lean.Environment) : Diagnostics :=
  env.checked.get.diagnostics

def Kernel.setDiagnostics (env : Lean.Environment) (diag : Diagnostics) : Lean.Environment :=
  env.modifyCheckedAsync (·.setDiagnostics diag)

namespace Environment

@[export lean_elab_environment_update_base_after_kernel_add]
private def updateBaseAfterKernelAdd (env : Environment) (kenv : Kernel.Environment) : Environment :=
  { env with checked := .pure kenv }

def displayStats (env : Environment) : IO Unit := do
  let pExtDescrs ← persistentEnvExtensionsRef.get
  IO.println ("direct imports:                        " ++ toString env.header.imports);
  IO.println ("number of imported modules:            " ++ toString env.header.regions.size);
  IO.println ("number of memory-mapped modules:       " ++ toString (env.header.regions.filter (·.isMemoryMapped) |>.size));
  IO.println ("number of imported bytes:              " ++ toString (env.header.regions.map (·.size) |>.sum));
  IO.println ("number of imported consts:             " ++ toString env.constants.map₁.size);
  IO.println ("trust level:                           " ++ toString env.header.trustLevel);
  IO.println ("number of extensions:                  " ++ toString env.base.private.extensions.size);
  pExtDescrs.forM fun extDescr => do
    IO.println ("extension '" ++ toString extDescr.name ++ "'")
    -- get state from `checked` at the end if `async`; it would otherwise panic
    let mut asyncMode := extDescr.toEnvExtension.asyncMode
    if asyncMode matches .async _ then
      asyncMode := .sync
    let s := extDescr.toEnvExtension.getState (asyncMode := asyncMode) env
    let fmt := extDescr.statsFn s.state
    unless fmt.isNil do IO.println ("  " ++ toString (Format.nest 2 (extDescr.statsFn s.state)))
    IO.println ("  number of imported entries: " ++ toString (s.importedEntries.foldl (fun sum es => sum + es.size) 0))

@[extern "lean_eval_const"]
private unsafe opaque evalConstCore (α) (env : @& Environment) (opts : @& Options) (constName : @& Name) : Except String α

@[extern "lean_eval_check_meta"]
private opaque evalCheckMeta (env : @& Environment) (constName : @& Name) : Except String Unit

/--
Evaluates the given declaration under the given environment to a value of the given type.
This function is only safe to use if the type matches the declaration's type in the environment
and if `enableInitializersExecution` has been used before importing any modules.

If `checkMeta` is true (the default), the function checks that all referenced imported constants are
marked or imported as `meta` or otherwise fails with an error. It should only be set to `false` in
cases where it is acceptable for code to work only in the language server, where more IR is loaded,
such as in `#eval`.
-/
-- `[noinline]` helps with `prefer_native` so as to avoid trying to interpret the extern function
@[noinline] unsafe def evalConst (α) (env : @& Environment) (opts : @& Options) (constName : @& Name) (checkMeta := true) : Except String α := do
  if checkMeta then
    evalCheckMeta env constName
  evalConstCore α env opts constName

private def throwUnexpectedType {α} (typeName : Name) (constName : Name) : ExceptT String Id α :=
  throw ("unexpected type at '" ++ toString constName ++ "', `" ++ toString typeName ++ "` expected")

/--
Replays the difference between `newEnv` and `oldEnv` onto `dest`: the set of constants in `newEnv`
but not `oldEnv` and the environment extension state for extensions defining `replay?`. If
`skipExisting` is true, constants that are already in `dest` are not added. If `newEnv` and `dest`
are not derived from `oldEnv`, the result is undefined.
-/
def replayConsts (dest : Environment) (oldEnv newEnv : Environment) (skipExisting := false) :
    BaseIO Environment := do
  let numNewPrivateConsts := newEnv.asyncConstsMap.private.size - oldEnv.asyncConstsMap.private.size
  let newPrivateConsts := newEnv.asyncConstsMap.private.revList.take numNewPrivateConsts |>.reverse
  let numNewPublicConsts := newEnv.asyncConstsMap.public.size - oldEnv.asyncConstsMap.public.size
  let newPublicConsts := newEnv.asyncConstsMap.public.revList.take numNewPublicConsts |>.reverse
  let exts ← EnvExtension.registeredFor dest
  return { dest with
    asyncConstsMap := {
      «private» := newPrivateConsts.foldl (init := dest.asyncConstsMap.private) fun consts c =>
        if skipExisting && (consts.find? c.constInfo.name).isSome then
          consts
        else
          consts.add c
      «public» := newPublicConsts.foldl (init := dest.asyncConstsMap.public) fun consts c =>
        if skipExisting && (consts.find? c.constInfo.name).isSome then
          consts
        else
          consts.add c
    }
    checked := dest.checked.bind (sync := true) fun kenv =>
      oldEnv.checked.bind (sync := true) fun oldKEnv =>
        newEnv.checked.map fun newKEnv =>
          replayKernel oldKEnv newKEnv exts newPrivateConsts kenv |>.toOption.getD kenv
    allRealizations := dest.allRealizations.map (sync := true) fun allRealizations =>
      newPrivateConsts.foldl (init := allRealizations) fun allRealizations c =>
        allRealizations.insert c.constInfo.name c
  }
where
  /--
  Returns `kenv` extended with the constants `consts`.

  - `doCheck = true`: the kernel type checks each constant before adding it to `kenv`.
  - `doCheck = false`: each constant is added to `kenv` as is. The kernel does not look at it.

  `oldEnv` and `newEnv` are not modified, and no constant is read from them. They are the kernel
  environments from before and after the code that created `consts` ran, and are only used to copy
  the changes that this code made to the environment extensions.
  -/
  replayKernel (oldEnv newEnv : Kernel.Environment)
      (exts : Array (EnvExtension EnvExtensionState)) (consts : List AsyncConst)
      (kenv : Kernel.Environment) (doCheck := true) :
      Except Kernel.Exception Kernel.Environment := do
    let mut kenv := kenv
    -- replay extensions first in case kernel checking needs them (`IR.declMapExt`)
    for ext in exts do
      -- PROTOTYPE (shared build process): skip extensions registered by another elaboration in
      -- this process after the environment was created
      if ext.idx ≥ kenv.extensions.size || ext.idx ≥ oldEnv.extensions.size ||
          ext.idx ≥ newEnv.extensions.size then
        continue
      if let some replay := ext.replay? then
        kenv := { kenv with
          -- safety: like in `modifyState`, but that one takes an elab env instead of a kernel env
          extensions := unsafe (ext.modifyStateImpl kenv.extensions <|
            replay
              (ext.getStateImpl oldEnv.extensions)
              (ext.getStateImpl newEnv.extensions)
              (consts.map (·.constInfo.name))) }
    for c in consts do
      if skipExisting && (kenv.find? c.constInfo.name).isSome then
        continue
      let info := c.constInfo.toConstantInfo
      if info.isUnsafe then
        -- Checking unsafe declarations is not necessary for consistency, and it is necessary to
        -- avoid checking them in the case of the old code generator, which adds ill-typed constants
        -- to the kernel environment. We can delete this branch after removing the old code
        -- generator.
        kenv := kenv.add info
        continue
      -- for panics
      let _ : Inhabited Kernel.Environment := ⟨kenv⟩
      let decl ← match info with
        | .thmInfo thm   => pure <| .thmDecl thm
        | .defnInfo defn => pure <| .defnDecl defn
        | .axiomInfo ax  => pure <| .axiomDecl ax
        | _              =>
          return panic! s!"{c.constInfo.name} must be definition/theorem"
      -- realized kernel additions cannot be interrupted - which would be bad anyway as they can be
      -- reused between snapshots
      kenv ← ofExcept <|
        if doCheck then
          -- Type check `decl`, and then add it.
          kenv.addDeclCore 0 0 decl none
        else
          -- Add `decl` without type checking it.
          kenv.addDeclWithoutChecking decl
    return kenv

/-- Like `evalConst`, but first check that `constName` indeed is a declaration of type `typeName`.
    Note that this function cannot guarantee that `typeName` is in fact the name of the type `α`. -/
unsafe def evalConstCheck (α) (env : Environment) (opts : Options) (typeName : Name) (constName : Name) : ExceptT String Id α :=
  match env.find? constName with
  | none      => throw ("Unknown constant `" ++ toString constName ++ "`")
  | some info =>
    match info.type with
    | Expr.const c _ =>
      if c != typeName then throwUnexpectedType typeName constName
      else env.evalConst α opts constName
    | _ => throwUnexpectedType typeName constName

def hasUnsafe (env : Environment) (e : Expr) : Bool :=
  -- This line should not affect the result value but it avoids potential blocking in `isUnsafe` as
  -- there is a fast path for theorems, so we want to make sure we do not perceive them merely as
  -- axioms (for imported theorems this does not matter as there is nothing to block on).
  let env := env.setExporting false
  -- Imported constants are looked up here directly, in a map computed once for the whole traversal:
  -- `findAsync?` would wrap each of them in an `AsyncConstantInfo`, allocating the wrapper, two
  -- `Task`s and a `ConstantVal`. Other constants go to `findAsyncCore?`, which skips the imported map.
  let imported := env.base.get env |>.constants.map₁
  let c? := e.find? fun e => match e with
    | Expr.const c _ =>
      if let some cinfo := imported.findConstCached? c then cinfo.isUnsafe else
      match env.findAsyncCore? c with
      | some cinfo => cinfo.isUnsafe
      | none       => false
    | _ => false;
  c?.isSome

/-- Plumbing function for `Lean.Meta.realizeValue`; see documentation there. -/
def realizeValue [BEq α] [Hashable α] [TypeName α] (env : Environment) (forConst : Name) (key : α)
    (realize : Environment → Options → BaseIO Dynamic) : IO Dynamic := do
  -- the following code is inherently non-deterministic in number of heartbeats, reset them at the
  -- end
  let heartbeats ← IO.getNumHeartbeats
  -- find `RealizationContext` for `forConst` in `importRealizationCtx?` or `localRealizationCtxMap`
  let ctx ← if env.isImportedConst forConst then
    env.importRealizationCtx?.getDM <|
      throw <| .userError s!"Environment.realizeConst: `realizedImportedConsts` is empty"
  else
    match env.localRealizationCtxMap.find? forConst with
    | some ctx => pure ctx
    | none =>
      throw <| .userError s!"trying to realize `{TypeName.typeName α}` value but \
        `enableRealizationsForConst` must be called for `{forConst}` first"
  let res ← (do
    -- First try checking for the key non-atomically as (de)allocating the promise is expensive.
    let m ← ctx.realizeMapRef.get
    if let some m' := m.find? (TypeName.typeName α) then
      -- Safety: `typeName α` should uniquely identify `PHashMap α (Task Dynamic)`; there are no other
      -- accesses to `private realizeMapRef` outside this function.
      let m' := unsafe unsafeCast (β := PHashMap α (Task Dynamic)) m'
      if let some t := m'[key] then
        return t.get

    -- Now check atomically.
    let prom ← IO.Promise.new
    let existingConsts? ← ctx.realizeMapRef.modifyGet fun m =>
      let m' := match m.find? (TypeName.typeName α) with
        | some m' => unsafe unsafeCast (β := PHashMap α (Task Dynamic)) m'
        | none    => {}
      match m'[key] with
      | some prom' => (some prom', m)
      | none =>
        let m' := m'.insert key prom.result!
        let m := m.insert (TypeName.typeName α) (unsafe unsafeCast (β := NonScalar) m')
        (none, m)
    if let some t := existingConsts? then
      pure t.get
    else
      -- safety: `RealizationContext` is private
      let realizeEnv : Environment := unsafe unsafeCast ctx.env
      let realizeEnv := { realizeEnv with
        -- allow realizations to recursively realize other constants for `forConst`. Do note that
        -- this allows for recursive realization of `α` itself, which will deadlock.
        localRealizationCtxMap := realizeEnv.localRealizationCtxMap.insert forConst ctx
        importRealizationCtx? := env.importRealizationCtx?
      }
      let res ← realize realizeEnv ctx.opts
      prom.resolve res
      pure res)
  IO.setNumHeartbeats heartbeats
  return res

private structure RealizeConstKey where
  constName : Name
deriving BEq, Hashable, TypeName

/-- Realization results, to be replayed onto other branches. -/
private structure RealizeConstResult where
  newConsts : VisibilityMap (List AsyncConst)
  /--
  `replayKernel doCheck kenv` returns `kenv` extended with the constants `newConsts`.

  - `doCheck = true`: the kernel type checks each constant before adding it to `kenv`.
  - `doCheck = false`: each constant is added to `kenv` as is. The kernel does not look at it.

  It also applies to `kenv` the changes that the realization made to the environment extensions.
  The result is a `Task` because it waits for the kernel environments of the realization.
  -/
  replayKernel : (doCheck : Bool) → Kernel.Environment →
    Task (Except Kernel.Exception Kernel.Environment)
  dyn : Dynamic
deriving Nonempty, TypeName

/-- Plumbing function for `Lean.Meta.realizeConst`; see documentation there. -/
def realizeConst (env : Environment) (forConst : Name) (constName : Name)
    (realize : Environment → Options → BaseIO (Environment × Dynamic)) :
    IO (Environment × Task (Option Kernel.Exception) × Dynamic) := do
  -- `realizeValue` checks this as well but can only name the key type in its error message
  unless env.areRealizationsEnabledForConst forConst do
    throw <| .userError s!"trying to realize `{constName}` but `enableRealizationsForConst` must \
      be called for `{forConst}` first"
  let res ← env.realizeValue forConst { constName : RealizeConstKey } fun realizeEnv realizeOpts => do
    -- ensure that environment extension modifications know they are in an async context
    let realizeEnv := realizeEnv.enterAsyncRealizing constName
    -- skip kernel in `realize`, we'll re-typecheck anyway
    let realizeOpts := debug.skipKernelTC.set realizeOpts true
    let (realizeEnv', dyn) ← realize realizeEnv realizeOpts
    -- We could check that `c` was indeed added here but in practice `realize` has already
    -- reported an error so we don't.

    -- find new constants incl. nested realizations, add current extension state, and compute
    -- closure
    let numNewPrivateConsts := realizeEnv'.asyncConstsMap.private.size - realizeEnv.asyncConstsMap.private.size
    let newPrivateConsts := realizeEnv'.asyncConstsMap.private.revList.take numNewPrivateConsts |>.reverse
    let newPrivateConsts := newPrivateConsts.map fun c =>
      let c := { c with isRealized := true }
      if c.exts?.isNone then
        { c with exts? := some <| .pure realizeEnv'.base.private.extensions }
      else c
    let numNewPublicConsts := realizeEnv'.asyncConstsMap.public.size - realizeEnv.asyncConstsMap.public.size
    let newPublicConsts := realizeEnv'.asyncConstsMap.public.revList.take numNewPublicConsts |>.reverse
    let newPublicConsts := newPublicConsts.map fun c =>
      let c := { c with isRealized := true }
      if c.exts?.isNone then
        { c with exts? := some <| .pure realizeEnv'.base.private.extensions }
      else c
    let exts ← EnvExtension.registeredFor realizeEnv'
    -- NOTE: We must ensure that `realizeEnv.localRealizationCtxMap` is not reachable via `res`
    -- (such as by storing `realizeEnv` or `realizeEnv'` in a field or the closure) as `res` will be
    -- stored in a promise in there, creating a cycle. Thus we bind only the `checked` tasks below,
    -- whose stored closures should uphold this property as they are only concerned about the
    -- kernel env, but this cannot directly be enforced or checked except through the leak sanitizer
    -- CI build.
    let oldChecked := realizeEnv.checked
    let newChecked := realizeEnv'.checked
    let replayKernel := fun doCheck kenv =>
      oldChecked.bind (sync := true) fun oldKEnv =>
        newChecked.map fun newKEnv =>
          replayConsts.replayKernel (skipExisting := true) oldKEnv newKEnv exts newPrivateConsts kenv
            doCheck
    let res : RealizeConstResult := {
      newConsts.private := newPrivateConsts
      newConsts.public := newPublicConsts
      replayKernel
      dyn
    }
    pure (.mk res)
  let some res := res.get? RealizeConstResult | unreachable!
  let exPromise ← IO.Promise.new
  -- The realized constants become observable on this branch with this merge. Constants already
  -- observable here keep their generation, including 0 for those added without registering one.
  let env := res.newConsts.private.foldl (init := env) fun env c =>
    if env.asyncConstsMap.private.find? c.constInfo.name |>.isSome then
      env
    else
      env.registerConstAdded c.constInfo.name
  let env := { env with
    asyncConstsMap := {
      «private» := res.newConsts.private.foldl (init := env.asyncConstsMap.private) fun consts c =>
        if consts.find? c.constInfo.name |>.isSome then
          consts
        else
          consts.add c
      «public»  := res.newConsts.public.foldl (init := env.asyncConstsMap.public) fun consts c =>
        if consts.find? c.constInfo.name |>.isSome then
          consts
        else
          consts.add c
    }
    /-
    Add the constants of the realization to `kenv`, the kernel environment of `env`
    (`env.checked` is a task that produces it).
    `env` is the environment that requested the realization. There are two cases.

    1. `env.isRealizing` is `false`: the request did not come from inside another realization.
       The kernel type checks the constants here.

    2. `env.isRealizing` is `true`: the request came from inside another realization `R`, and `env`
       is the environment `R` is running in. The constants are added to `kenv` without type
       checking.
       The kernel type checks them later: when `R` finishes, its result contains every constant
       added to `env` while `R` ran (see `newPrivateConsts` above), including the ones added here,
       and this code runs again for the environment that requested `R`.
    -/
    checked := (← BaseIO.bindTask (t := env.checked) (sync := true) fun kenv =>
      BaseIO.mapTask (t := res.replayKernel (doCheck := !env.isRealizing) kenv) fun
        | .ok kenv' => return kenv'
        | .error e => do
          exPromise.resolve e
          return kenv)
    allRealizations := env.allRealizations.map (sync := true) fun allRealizations =>
      res.newConsts.private.foldl (init := allRealizations) fun allRealizations c =>
        allRealizations.insert c.constInfo.name c
  }
  return (env, exPromise.result?, res.dyn)

end Environment

namespace Kernel
/-! # Kernel API -/

/--
  Kernel isDefEq predicate. We use it mainly for debugging purposes.
  Recall that the kernel type checker does not support metavariables.
  When implementing automation, consider using the `MetaM` methods. -/
-- We use `Lean.Environment` for ease of use; as this is a debugging function, we forgo a
-- `Kernel.Environment` base variant
@[extern "lean_kernel_is_def_eq"]
opaque isDefEq (env : Lean.Environment) (lctx : LocalContext) (a b : Expr) : Except Kernel.Exception Bool

def isDefEqGuarded (env : Lean.Environment) (lctx : LocalContext) (a b : Expr) : Bool :=
  if let .ok result := isDefEq env lctx a b then result else false

/--
  Kernel WHNF function. We use it mainly for debugging purposes.
  Recall that the kernel type checker does not support metavariables.
  When implementing automation, consider using the `MetaM` methods. -/
-- We use `Lean.Environment` for ease of use; as this is a debugging function, we forgo a
-- `Kernel.Environment` base variant
@[extern "lean_kernel_whnf"]
opaque whnf (env : Lean.Environment) (lctx : LocalContext) (a : Expr) : Except Kernel.Exception Expr

/--
  Kernel typecheck function. We use it mainly for debugging purposes.
  Recall that the Kernel type checker does not support metavariables.
  When implementing automation, consider using the `MetaM` methods. -/
-- We use `Lean.Environment` for ease of use; as this is a debugging function, we forgo a
-- `Kernel.Environment` base variant
@[extern "lean_kernel_check"]
opaque check (env : Lean.Environment) (lctx : LocalContext) (a : Expr) : Except Kernel.Exception Expr

end Kernel

class MonadEnv (m : Type → Type) where
  getEnv    : m Environment
  modifyEnv : (Environment → Environment) → m Unit

export MonadEnv (getEnv modifyEnv)

/-- Returns the module name of the current file. -/
def getMainModule [Monad m] [MonadEnv m] : m Name :=
  return (← getEnv).header.mainModule

@[always_inline]
instance (m n) [MonadLift m n] [MonadEnv m] : MonadEnv n where
  getEnv    := liftM (getEnv : m Environment)
  modifyEnv := fun f => liftM (modifyEnv f : m Unit)

/--
Sets `Environment.isExporting` to the given value while executing `x`. No-op if
`EnvironmentHeader.isModule` is false.
-/
def withExporting [Monad m] [MonadEnv m] [MonadFinally m] [MonadOptions m] (x : m α)
    (isExporting := true) : m α := do
  let env ← getEnv
  let old := env.isExporting
  if !env.header.isModule || old == isExporting then
    -- `setExporting` would be a no-op. We skip the `modifyEnv` calls because `modifyEnv`
    -- invalidates caches (e.g., the whole `Meta.State.cache`), which is very costly when
    -- this function is used in hot paths (e.g., equation lemma retrieval inside `grind`).
    x
  else
    modifyEnv (·.setExporting isExporting)
    try
      x
    finally
      modifyEnv (·.setExporting old)

/-- If `when` is true, sets `Environment.isExporting` to false while executing `x`. -/
def withoutExporting [Monad m] [MonadEnv m] [MonadFinally m] [MonadOptions m] (x : m α)
    (when : Bool := true) : m α :=
  if when then
    withExporting (isExporting := false) x
  else
    x

/-- Constructs a DefinitionVal, inferring the `unsafe` field -/
def mkDefinitionValInferringUnsafe [Monad m] [MonadEnv m] (name : Name) (levelParams : List Name)
    (type : Expr) (value : Expr) (hints : ReducibilityHints) : m DefinitionVal := do
  let env ← getEnv
  let safety := if env.hasUnsafe type || env.hasUnsafe value then DefinitionSafety.unsafe else DefinitionSafety.safe
  return { name, levelParams, type, value, hints, safety }

/-- Constructs a declaration from a theorem, resorting to an unsafe def if needed -/
def mkThmOrUnsafeDef [Monad m] [MonadEnv m] (thm : TheoremVal) : m Declaration := do
  let env ← getEnv
  if env.hasUnsafe thm.type || env.hasUnsafe thm.value then
    return .defnDecl { thm with safety := DefinitionSafety.unsafe, hints := .opaque }
  else
    return .thmDecl thm

/-- Environment extension for overriding the height that `getMaxHeight` assigns to a definition.
This is consulted for all definitions regardless of their reducibility hints. Currently used by
structural recursion to ensure that parent definitions get the correct height even though the
`_f` helper definitions are marked as `.abbrev` (which `getMaxHeight` would otherwise ignore). -/
builtin_initialize defHeightOverrideExt : EnvExtension (NameMap UInt32) ←
  registerEnvExtension (pure {}) (asyncMode := .local) (logWrites := true)

/-- Register a height override for a definition so that `getMaxHeight` uses it. -/
def setDefHeightOverride (env : Environment) (declName : Name) (height : UInt32) : Environment :=
  defHeightOverrideExt.modifyState (log := .decl declName) env fun m =>
    have : Inhabited (NameMap UInt32) := ⟨m⟩
    -- write-once, as for `MapDeclarationExtension.insert`
    match m.find? declName with
    | some prev =>
      if prev != height then
        panic! s!"definition height override for `{declName}` is already set"
      else
        m
    | none => m.insert declName height

def getMaxHeight (env : Environment) (e : Expr) : UInt32 :=
  let overrides := defHeightOverrideExt.getState env
  e.foldConsts 0 fun constName max =>
    match overrides.find? constName with
    | some h => if h > max then h else max
    | none =>
      match env.findAsync? constName with
      | some { kind := .defn, constInfo := info, .. } =>
        match info.get.hints with
        | ReducibilityHints.regular h => if h > max then h else max
        | _                           => max
      | _ => max

end Lean
