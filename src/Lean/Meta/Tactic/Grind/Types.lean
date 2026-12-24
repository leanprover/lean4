/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Init.Data.Queue
public import Init.Grind.Config
public import Lean.Meta.Sym.SymM
public import Lean.Meta.Sym.ObjectPtr
public import Lean.Meta.Tactic.Grind.Attr
public import Lean.Meta.Tactic.Grind.CheckResult
public import Lean.Meta.Sym.Canon
public import Lean.Meta.Sym.Simp.SimpM
public import Lean.Meta.Sym.DSimp.DSimpM
meta import Init.Data.String.Basic
import Lean.Meta.AbstractNestedProofs
import Lean.Meta.Match.MatchEqsExt
import Init.Data.Nat.Internal.Linear
import Init.Omega
import Lean.Util.ShareCommon
public section
namespace Lean.Meta.Grind
export Sym (isSameExpr hashPtrExpr ExprPtr shareCommon shareCommonInc)

/-- We use this auxiliary constant to mark delayed congruence proofs. -/
def congrPlaceholderProof := mkConst (Name.mkSimple "[congruence]")

/--
We use this auxiliary constant to mark delayed symmetric congruence proofs.
**Example:** `a = b` is symmetrically congruent to `c = d` if `a = d` and `b = c`.

**Note:** We previously used `congrPlaceholderProof` for this case, but it
caused non-termination during proof term construction when `a = b = c = d`.
The issue was that we did not have enough information to determine how
`a = b` and `c = d` became congruent. The new marker resolves this issue.

If `congrPlaceholderProof` is used, then `a = b` became congruent to `c = d`
because `a = c` and `b = d`.
If `eqCongrSymmPlaceholderProof` is used, then it was because `a = d` and `b = c`.

**Example:** suppose we have the following equivalence class:
```
{p, q, p = q, q = p, True}
```
Recall that `True` is always the root of its equivalence class.
Assume we also have the following two paths in the class:
```
1. p -> p = q -> q = p -> True
2. q -> True
```
Now suppose we try to build a proof for `p = True`.
We must construct a proof for `(p = q) = (q = p)`.
These equalities are congruent, but if we try to prove `p = q` and `q = p`
using the facts `p = True` and `q = True`, we end up trying to prove `p = True` again.
In other words, we are missing the information that `p = q` became congruent to `q = p`
because of the symmetric case. By using `eqCongrSymmPlaceholderProof`, we retain this information.
-/
def eqCongrSymmPlaceholderProof := mkConst (Name.mkSimple "[eq_congr_symm]")

/-- Checks the signed magnitude range of a fixed-width literal, excluding negative zero. -/
private def isSIntValueInRange (declName : Name) (v : Nat) (negative : Bool) : Bool :=
  let limit :=
    if declName == ``Int8 then 2 ^ 7
    else if declName == ``Int16 then 2 ^ 15
    else if declName == ``Int32 then 2 ^ 31
    else if declName == ``Int64 then 2 ^ 63
    else 0
  if negative then 0 < v && v ≤ limit else v < limit

/-- Literal applications that `internalize` handles specially. -/
inductive LitKind where
  | notLit
  /-- A `Nat`, `Int`, `Char`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Int8`, `Int16`, `Int32`, or `Int64` literal. -/
  | nonParametric
  /-- An `OfNat.ofNat` literal of type `BitVec _` or `Fin _`. -/
  | ofNatFinBitVec

/--
Classifies the application `e`. For example, `BitVec` and `Fin` are parametric literals, but `Nat` is not.
The types of nonparametric literals are reduced using `whnfD`, but `BitVec` and `Fin` must occur syntactically.
The type of a negative literal `-n` must also occur syntactically because `internalize` does not visit `n`:
the ring normalizer, used for `Int`, `Int8`, `Int16`, `Int32`, and `Int64`, treats `-n` as a constant, but
`linarith` reifies `-n : α` for `def α := Int` as the negation of the variable `n`.
`internalize` does not add literal applications to the congruence table.
-/
def getLitKind (e : Expr) : MetaM LitKind := do
  match_expr e with
  | OfNat.ofNat type n _ =>
    unless n.consumeMData.isRawNatLit do return .notLit
    match_expr type with
    | BitVec w => return if (← isNatValue (← whnfD w)) then .ofNatFinBitVec else .notLit
    | Fin k => return if (← isNonZeroNatValue (← whnfD k)) then .ofNatFinBitVec else .notLit
    | _ =>
      let .const declName _ := (← whnfD type).getAppFn | return .notLit
      if declName == ``Nat || declName == ``Int
          || declName == ``UInt8 || declName == ``UInt16 || declName == ``UInt32 || declName == ``UInt64
          || declName == ``Int8 || declName == ``Int16 || declName == ``Int32 || declName == ``Int64 then
        return .nonParametric
      return .notLit
  | Neg.neg _ _ a =>
    let_expr OfNat.ofNat type n _ ← a | return .notLit
    unless n.consumeMData.isRawNatLit do return .notLit
    let .const declName _ := type.consumeMData | return .notLit
    if declName == ``Int || declName == ``Int8 || declName == ``Int16 || declName == ``Int32 || declName == ``Int64 then
      return .nonParametric
    return .notLit
  | Char.ofNat n => return if (← isNatValue n) then .nonParametric else .notLit
  | _ => return .notLit

/--
Returns `true` if `e` is `True`, `False`, or a literal value.
See `Lean.Meta.LitValues` for supported literals.
`grind` assumes distinct interpreted terms denote distinct values, so a literal is interpreted
only if it is in normal form, and in particular its type must be structurally a supported
builtin type, with a numeral parameter for `Fin`/`BitVec`.
`LitValues` recognizes literals up to `whnfD` on their types, e.g.
`(1 : BitVec w)` for `def w := 32`, but the canonicalizer does not unfold `w`, and
`(1 : BitVec w)` and `(1 : BitVec 32)` would be distinct interpreted terms denoting the same value.

The type of a literal is read from `e` itself. For negated literals, both the outer and inner
types must be the same normal type. `Rat`, `Float`, and `Float32` literals are never interpreted.
A literal of a signed fixed-width type is interpreted only in the form produced by its `ToExpr`
instance, i.e., when it is in range: the canonicalizer reduces `OfNat` numerals modulo `2^w`, but
`(200 : Int8)` and `(-56 : Int8)` still denote the same value, as do `-0` and `0`.
Assumes `e` has no assigned metavariables.
-/
def isInterpreted (e : Expr) : MetaM Bool := do
  if e.isTrue || e.isFalse then return true
  if let .lit (.strVal _) := e then return true
  if let .lit (.byteArrayVal _) := e then return true
  if e.consumeMData.isRawNatLit then return true
  match_expr e with
  | OfNat.ofNat type n _ =>
    let .lit (.natVal v) := n.consumeMData | return false
    match type.consumeMData with
    | .const declName [] =>
      return declName == ``Nat || declName == ``Int
        || declName == ``UInt8 || declName == ``UInt16 || declName == ``UInt32 || declName == ``UInt64
        || isSIntValueInRange declName v false
    | .app (.const declName []) k =>
      unless declName == ``Fin || declName == ``BitVec do return false
      unless (← isNatValue k) do return false
      let k ← whnfD k
      if declName == ``Fin then
        isNonZeroNatValue k
      else
        isNatValue k
    | _ => return false
  | Neg.neg type _ a =>
    let_expr OfNat.ofNat innerType n _ := a | return false
    let type := type.consumeMData
    unless innerType.consumeMData == type do return false
    let .const declName [] := type | return false
    let .lit (.natVal v) := n.consumeMData | return false
    return declName == ``Int || isSIntValueInRange declName v true
  | Char.ofNat n => isNatValue n
  | BitVec.ofNat w v => isNatValue w <&&> isNatValue v
  | BitVec.ofNatLT w v _ => isNatValue w <&&> isNatValue v
  | _ => return false

register_builtin_option grind.debug : Bool := {
  defValue := false
  descr    := "check invariants after updates"
}

register_builtin_option backward.grind.normalizer : Bool := {
  defValue := true
  descr    := "use the legacy `simp`-based `grind` normalizer instead of the `Sym.simp`-based one"
}

register_builtin_option grind.debug.proofs : Bool := {
  defValue := false
  descr    := "check proofs between the elements of all equivalence classes"
}

/-!
The following options deliberately break the suggestions produced by `grind?`. They are for
debugging and testing only, e.g., for testing that `grind?` reports suggestions that fail.
-/

register_builtin_option grind.debug.badAnchors : Bool := {
  defValue := false
  descr    := "(for debugging) replace the anchors in the suggestions of `grind?` with the invalid anchor `#0000`"
}

register_builtin_option grind.debug.dropParams : Bool := {
  defValue := false
  descr    := "(for debugging) omit the theorems from the `grind only` suggestions of `grind?`"
}

register_builtin_option grind.debug.dropSteps : Bool := {
  defValue := false
  descr    := "(for debugging) omit the last step of the tactic scripts generated by `grind?`"
}

register_builtin_option grind.warning : Bool := {
  defValue := false
  descr    := "generate a warning whenever `grind` is used"
}

register_builtin_option grind.unusedLemmaThreshold : Nat := {
  defValue := 0
  descr    := "report E-matching lemmas activated at least this many times but not used in the proof (0 = disabled)"
}

register_builtin_option grind.ematch.diagnostics : Bool := {
  defValue := false
  descr    := "enable E-matching theorem instantiation diagnostics"
}

register_builtin_option grind.ematch.diagnostics.costThreshold : Nat := {
  defValue := 10
  descr    := "report E-matching instances that were at least this costly (roughly the size of their transitive closure of follow up instances)"
}

register_builtin_option grind.ematch.diagnostics.branchThreshold : Nat := {
  defValue := 10
  descr    := "report E-matching instances that participated in at least this many other instances directly"
}

/--
Anchors are used to reference terms, local theorems, and case-splits in the `grind` state.
We also use anchors to prune the search space when they are provided as `grind` parameters
and the `finish` tactic.
-/
structure AnchorRef where
  numDigits : Nat
  anchorPrefix : UInt64

/-- Opaque solver extension state. -/
opaque SolverExtensionStateSpec : (α : Type) × Inhabited α := ⟨Unit, ⟨()⟩⟩
@[expose] def SolverExtensionState : Type := SolverExtensionStateSpec.fst
instance : Inhabited SolverExtensionState := SolverExtensionStateSpec.snd

/--
Case-split source. That is, where it came from.
We store the current source in the `grind` context.
-/
inductive SplitSource where
  | /-- Generated while instantiating a theorem using E-matching. -/
    ematch (origin : Origin)
  | /-- Generated while instantiating an extensionality theorem with name `declName` -/
    ext (declName : Name)
  | /-- Model-based theory combination equality coming from the i-th argument of applications `a` and `b` -/
    mbtc (a b : Expr) (i : Nat)
  | /-- Beta-reduction. -/
    beta (e : Expr)
  | /-- Forall-propagator. -/
    forallProp (e : Expr)
  | /-- Exists-propagator. -/
    existsProp (e : Expr)
  | /-- Input goal -/
    input
  | /-- Injectivity theorem. -/
    inj (origin : Origin)
  | /-- `grind_pattern` guard -/
    guard (origin : Origin)
  deriving Inhabited

def SplitSource.toMessageData : SplitSource → MessageData
  | .ematch origin => m!"E-matching `{origin.pp}`"
  | .guard origin => m!"Theorem instantiation guard for `{origin.pp}`"
  | .ext declName => m!"Extensionality `{declName}`"
  | .mbtc a b i => m!"Model-based theory combination at argument #{i} of{indentExpr a}\nand{indentExpr b}"
  | .beta e => m!"Beta-reduction of{indentExpr e}"
  | .forallProp e => m!"Forall propagation at{indentExpr e}"
  | .existsProp e => m!"Exists propagation at{indentExpr e}"
  | .input => "Initial goal"
  | .inj origin => m!"Injectivity `{origin.pp}`"

/--
Auxiliary type used to implement `grind.ematch.instance`.
-/
inductive EMatchDiagSource where
  | ematch (origin : Origin) (inst : Expr)
  | other
  deriving Inhabited

/-- Context for `GrindM` monad. -/
structure Context where
  simp         : Simp.Context
  simpMethods  : Simp.Methods
  /-- Methods of the `Sym.simp`-based normalizer. Unused when `backward.grind.normalizer` is set. -/
  symSimpMethods  : Sym.Simp.Methods := {}
  /-- Methods of the `Sym.dsimp`-based normalizer. Unused when `backward.grind.normalizer` is set. -/
  symDSimpMethods : Sym.DSimp.Methods := {}
  config       : Grind.Config
  /-- Name of the tactic running `grind`, e.g., `lia` or `grind_order`. Each tactic sets it at startup. -/
  identity     : Name
  /-- Ids of the solver extensions that `config` enables, see `SolverExtension.enabled`. -/
  activeSolvers : Array Nat
  /--
  `true` if `config.filterFacts` is set and all active solvers implement a relevance check.
  See `SolverExtension.isRelevantAtom?`.
  -/
  filterFacts : Bool := false
  /-- Symbols of the active E-matching theorems. Facts containing them are relevant. -/
  relevantSymbols : NameSet := {}
  /--
  If `anchorRefs? := some anchorRefs`, then only local instances and case-splits in `anchorRefs`
  are considered.
  -/
  anchorRefs?  : Option (Array AnchorRef)
  /--
  `anchors := true` if anchors may be observed in this run: when generating tactic scripts,
  restricting the search using `anchorRefs?`, or in interactive mode. Otherwise, `getAnchor`
  returns `0` and local variable anchors are not assigned. It must not change during a run,
  since local variable anchors are assigned when the variables are introduced.
  -/
  anchors      : Bool := false
  /--
  If `cheapCases` is `true`, `grind` only applies `cases` to types that contain
  at most one minor premise.
  Recall that `grind` applies `cases` when introducing types tagged with `[grind cases eager]`,
  and at `Split.lean`
  Remark: We add this option to implement the `lookahead` feature, we don't want to create several subgoals
  when performing lookahead.
  -/
  cheapCases : Bool := false
  /-
  If `reportMVarIssue` is `true`, `grind` reports an issue when internalizing metavariables.
  The default value is `true`. We set it to `false` when invoking `proveEq` from the `instantiateTheorem`
  at in the E-matching module. There, the terms may contain metavariables, and we don't want to bother
  user with "false-alarms". If the instantiation fails, we produce a more informative issue anyways.
  -/
  reportMVarIssue : Bool := true
  /-- Current source of case-splits. -/
  splitSource  : SplitSource := .input
  /-- Current source of tracking E-matching theorem instantiation (see `grind.ematch.instances`). -/
  ematchDiagSource  : EMatchDiagSource := .other
  /-- Symbol priorities for inferring E-matching patterns -/
  symPrios     : SymbolPriorities
  extensions   : ExtensionStateArray := #[]
  debug        : Bool -- Cached `grind.debug (← getOptions)`
  ematchDiag   : Bool -- Cached `grind.ematch.diagnostics (← getOptions)`

export Sym (getTrueExpr getFalseExpr getBoolTrueExpr getBoolFalseExpr getNatZeroExpr getOrderingEqExpr getIntExpr isTrueExpr isFalseExpr)

/-- Key for the congruence theorem cache. -/
structure CongrTheoremCacheKey where
  f       : Expr
  numArgs : Nat

-- We manually define `BEq` because we want to use pointer equality.
instance : BEq CongrTheoremCacheKey where
  beq a b := isSameExpr a.f b.f && a.numArgs == b.numArgs

-- We manually define `Hashable` because we want to use pointer equality.
instance : Hashable CongrTheoremCacheKey where
  hash a := mixHash (hashPtrExpr a.f) (hash a.numArgs)

structure Counters where
  /-- Number of times E-match theorem has been instantiated. -/
  thm  : PHashMap Origin Nat := {}
  /--
  User names for theorem origins that are `.fvar`s. We need to store this information
  because subgoals are created while we are solving subgoals.
  -/
  fvarUserNames : PHashMap FVarId Name := {}
  /-- Number of times a `cases` has been performed on an inductive type/predicate -/
  case : PHashMap Name Nat := {}
  /-- Number of applications per function symbol. This information is only collected if `set_option diagnostics true` -/
  apps : PHashMap Name Nat := {}
  deriving Inhabited

private def emptySC : ShareCommon.State.{0} ShareCommon.objectFactory := ShareCommon.State.mk _

/-- Case-split diagnostic information -/
structure SplitDiagInfo where
  lctx        : LocalContext
  c           : Expr
  gen         : Nat
  numCases    : Nat
  splitSource : SplitSource

/--
A node in the E-matching diagnostics hyper-graph.
-/
structure EMatchDiagNode where
  origin : Origin
  proof  : Expr
  deriving Hashable, BEq, Inhabited

/--
An entry `{thm_1, ..., thm_n} => {thm}`. Each `thm_i` and `thm` is the proof of a theorem instance.
It means terms created while instantiating `thm_i` were used to create theorem `thm`.
-/
structure EMatchDiagInfo where
  lctx    : LocalContext
  sources : List EMatchDiagNode
  target  : EMatchDiagNode
  deriving Inhabited

/--
A declaration hoisted to the goal of a case split, see `hoistDecl`: the proof of a fact, or a value
such as the variable context of a solver. The subgoals of the split refer to it using `fvarId`, and
`mkHoistedDecls` declares it in the proof of the split.
-/
structure HoistedDecl where
  fvarId : FVarId
  /-- Binder name of the declaration. -/
  name   : Name := `h
  type   : Expr
  /-- `none` while the value is postponed, see `reserveHoistedDecl`. -/
  value? : Option Expr
  /-- `false` for a `let` whose value must be visible to the kernel, e.g., the variable context of a solver. -/
  nondep : Bool := true

/--
Identifies a hoisted declaration, so that it is created only once and shared by all subgoals of a
case split, see `hoistDecl`.
-/
inductive HoistKey where
  | /--
    A solver object, compared by address. The subgoals of a case split share the objects created
    before it, so they also share the declaration associated with the object.
    -/
    ptr (obj : Sym.ObjectPtr)
  | /--
    The variable context of a solver with the given atoms, e.g., a cutsat `RArray`. Proofs that use
    equal contexts share one `let` declaration, which keeps the kernel from checking copies of it.
    -/
    ctx (atoms : Array Expr)
  deriving BEq, Hashable

/--
The declarations hoisted to the goal of a case split in progress, see `Action.splitCore`.
They are shared by all subgoals of the split, and declared in the order `front.reverse ++ decls`.
-/
structure HoistedDecls where
  /-- Declarations added at the front, see `hoistDecl`. The last one is declared first. -/
  front : Array HoistedDecl := #[]
  /-- Declarations in creation order. -/
  decls : Array HoistedDecl := #[]
  /-- Maps each key to the free variable of its declaration in `front` or `decls`. -/
  keys  : Std.HashMap HoistKey FVarId := {}

/--
Summary of the instantiation of a proof, see `getProofInfo`: its free variables, and whether it
contains a synthetic `sorry`.
-/
structure ProofInfo where
  fvars    : FVarIdSet := {}
  hasSorry : Bool := false
  /--
  Whether the proof contains an unassigned metavariable of `grind`'s depth, e.g., the goal of a
  subgoal that is still open. Assigning it may change the summary.
  -/
  hasUnassigned : Bool := false
  deriving Inhabited

/-- State for the `GrindM` monad. -/
structure State where
  /--
  Congruence theorems generated so far. Recall that for constant symbols
  we rely on the reserved name feature (i.e., `mkHCongrWithArityForConst?`).
  Remark: we currently do not reuse congruence theorems
  -/
  congrThms  : PHashMap CongrTheoremCacheKey CongrTheorem := {}
  simp       : Simp.State := {}
  /-- State (cache) of the `Sym.simp`-based normalizer. -/
  symSimp    : Sym.Simp.State := {}
  /-- State (cache) of the `Sym.dsimp`-based normalizer. -/
  symDSimp   : Sym.DSimp.State := {}
  /--
  Used to generate trace messages of the for `[grind] working on <tag>`,
  and implement the macro `trace_goal`.
  -/
  lastTag    : Name := .anonymous
  /-- Performance counters -/
  counters   : Counters := {}
  /-- Split diagnostic information. This information is only collected when `set_option diagnostics true` -/
  splitDiags : PArray SplitDiagInfo := {}
  /-- E-matching theorem instantiation diagnostics -/
  ematchDiags : PArray EMatchDiagInfo := {}
  /--
  Mapping from binary functions `f` to a theorem `thm : ∀ a b, f a b = .eq → a = b`
  if it implements the `LawfulEqCmp` type class.
  -/
  lawfulEqCmpMap : PHashMap ExprPtr (Option Expr) := {}
  /--
  Mapping from binary functions `f` to a theorem `thm : ∀ a, f a a = .eq`
  if it implements the `ReflCmp` type class.
  -/
  reflCmpMap : PHashMap ExprPtr (Option Expr) := {}
  /--
  Cached anchors (aka stable hash codes) for terms in the `grind` state.
  -/
  anchors : PHashMap ExprPtr UInt64 := {}
  /--
  Anchors of the local variables introduced by `grind`. They are based on how each variable was
  introduced instead of its name or position. See `registerFVarAnchor`.
  -/
  fvarAnchors : PHashMap FVarId UInt64 := {}
  /-- Accumulated E-matching instance map for precise unused lemma tracking.
  Only populated when `config.markInstances` is `true`. -/
  instanceMap : Std.HashMap Name EMatchTheorem := {}
  /-- Declarations hoisted to the case splits in progress, indexed by the metavariable of the goal being split. -/
  hoistedDecls : Std.HashMap MVarId HoistedDecls := {}
  /--
  Cache for `getProofInfo`: maps a metavariable to its assignment and the summary of the assignment's
  instantiation. An entry is only valid while the metavariable is assigned to the same expression.
  -/
  proofInfos : Std.HashMap MVarId (Expr × ProofInfo) := {}
  /--
  Number of branches created by the case-splits performed so far, including the cases that have not
  been explored yet, but not the ones skipped by non-chronological backtracking.
  See `Grind.Config.branches` and `Action.splitCore`.
  -/
  numBranches : Nat := 0

instance : Nonempty State :=
  .intro {}

private opaque MethodsRefPointed : NonemptyType.{0}
def MethodsRef : Type := MethodsRefPointed.type
instance : Nonempty MethodsRef := by exact MethodsRefPointed.property

abbrev GrindM := ReaderT MethodsRef $ ReaderT Context $ StateRefT State Sym.SymM

@[inline] def mapGrindM [MonadControlT GrindM m] [Monad m] (f : {α : Type} → GrindM α → GrindM α) {α} (x : m α) : m α :=
  controlAt GrindM fun runInBase => f <| runInBase x

/-- Returns `true` if `grind.debug` is set -/
@[inline] def isDebugEnabled : GrindM Bool :=
  return (← readThe Context).debug

/-- Returns `true` if `grind.ematch.diagnostics` is set -/
@[inline] def isEmatchDiagEnabled : GrindM Bool :=
  return (← readThe Context).ematchDiag

/--
Backtrackable state for the `GrindM` monad.
-/
structure SavedState where
  «meta» : Meta.SavedState
  grind  : State
  deriving Nonempty

protected def saveState : GrindM SavedState :=
  return { «meta» := (← Meta.saveState), grind := (← get) }

/-- Restore backtrackable parts of the state. -/
def SavedState.restore (b : SavedState) : GrindM Unit := do
  b.meta.restore
  set b.grind

instance : MonadBacktrack SavedState GrindM where
  saveState      := Grind.saveState
  restoreState s := s.restore

/--
`withoutReportingMVarIssues x` executes `x` without reporting metavariables found during internalization.
See comment at `Grind.Context.reportMVarIssue` for additional details.
-/
def withoutReportingMVarIssues [MonadControlT GrindM m] [Monad m] : m α → m α :=
  mapGrindM <| withTheReader Grind.Context fun ctx => { ctx with reportMVarIssue := false }

/--
`withSplitSource s x` executes `x` and uses `s` as the split source for any case-split
registered.
-/
abbrev withSplitSource [MonadControlT GrindM m] [Monad m] (splitSource : SplitSource) : m α → m α :=
  mapGrindM <| withTheReader Grind.Context fun ctx => { ctx with splitSource }

/--
`withEmatchDiagSource s x` executes `x` and uses `s` as the E-matching diagnostics source for any
term created.
-/
abbrev withEmatchDiagSource [MonadControlT GrindM m] [Monad m] (ematchDiagSource : EMatchDiagSource) : m α → m α :=
  mapGrindM <| withTheReader Grind.Context fun ctx => { ctx with ematchDiagSource }

/-- Returns the user-defined configuration options -/
def getConfig : GrindM Grind.Config :=
  return (← readThe Context).config

/-- Returns the name of the tactic running `grind`. See `Context.identity`. -/
def getIdentity : GrindM Name :=
  return (← readThe Context).identity

/-- Returns extension states associate with `grind` attributes in use -/
def getExtensions : GrindM Grind.ExtensionStateArray :=
  return (← readThe Context).extensions

/--
Runs `k` with the transparency setting specified by `Config.reducible`.
Uses reducible transparency if `reducible` is `true`, otherwise default transparency.
-/
abbrev withGTransparency [MonadControlT MetaM n] [MonadLiftT GrindM n] [Monad n] (k : n α) : n α := do
  let m := if (← getConfig).reducible then .reducible else .default
  withTransparency m k

/-- Returns the anchor references (if any) being used to restrict the search. -/
def getAnchorRefs : GrindM (Option (Array AnchorRef)) := do
  return (← readThe Context).anchorRefs?

/-- See `Context.anchors`. -/
def anchorsEnabled : GrindM Bool :=
  return (← readThe Context).anchors

def resetAnchors : GrindM Unit := do
  modify fun s => { s with anchors := {} }

def cheapCasesOnly : GrindM Bool :=
  return (← readThe Context).cheapCases

def withCheapCasesOnly (k : GrindM α) : GrindM α :=
  withTheReader Grind.Context (fun ctx => { ctx with cheapCases := true }) k

def reportMVarInternalization : GrindM Bool :=
  return (← readThe Context).reportMVarIssue

/-- Returns symbol priorities for inferring E-matching patterns. -/
def getSymbolPriorities : GrindM SymbolPriorities := do
  return (← readThe Context).symPrios

/--
Returns `true` if we `declName` is tagged with `funCC` modifier.
-/
def hasFunCCModifier (declName : Name) : GrindM Bool :=
  return (← readThe Context).extensions.any fun ext => ext.funCC.contains declName

def isSplit (declName : Name) : GrindM Bool :=
  return (← readThe Context).extensions.any fun ext => ext.casesTypes.isSplit declName

def isEagerSplit (declName : Name) : GrindM Bool :=
  return (← readThe Context).extensions.any fun ext => ext.casesTypes.isEagerSplit declName

def isExtTheorem (declName : Name) : GrindM Bool :=
  return (← readThe Context).extensions.any fun ext => ext.extThms.contains declName

/--
Returns `true` if `declName` is the name of a `match` equation or a `match` congruence equation.
-/
def isMatchEqLikeDeclName (declName : Name) : CoreM Bool := do
  return (← isMatchCongrEqDeclName declName) || Match.isMatchEqnTheorem (← getEnv) declName

private def incCounter [Hashable α] [BEq α] (s : PHashMap α Nat) (k : α) : PHashMap α Nat :=
  if let some n := s.find? k then
      s.insert k (n+1)
    else
      s.insert k 1

private def saveEMatchTheorem (thm : EMatchTheorem) : GrindM Unit := do
  if let .fvar fvarId := thm.origin then
    unless (← get).counters.fvarUserNames.contains fvarId do
      let userName ← fvarId.getUserName
      modify fun s => { s with
        counters.fvarUserNames := s.counters.fvarUserNames.insert fvarId userName
      }
  modify fun s => { s with counters.thm := incCounter s.counters.thm thm.origin }

def getEMatchTheoremNumInstances (thm : EMatchTheorem) : GrindM Nat := do
  return (← get).counters.thm.find? thm.origin |>.getD 0

def saveCases (declName : Name) : GrindM Unit := do
  modify fun s => { s with counters.case := incCounter s.counters.case declName }

def saveAppOf (h : HeadIndex) : GrindM Unit := do
  if (← isDiagnosticsEnabled) then
    let .const declName := h | return ()
    modify fun s => { s with counters.apps := incCounter s.counters.apps declName }

def saveSplitDiagInfo (c : Expr) (gen : Nat) (numCases : Nat) (splitSource : SplitSource) : GrindM Unit := do
  if (← isDiagnosticsEnabled) then
    let lctx ← getLCtx
    modify fun s => { s with splitDiags := s.splitDiags.push { c, gen, lctx, numCases, splitSource } }

def saveEMatchDiagInfo (sources : List EMatchDiagNode) (target : EMatchDiagNode) : GrindM Unit := do
  if (← isEmatchDiagEnabled) then
    let lctx ← getLCtx
    modify fun s => { s with ematchDiags := s.ematchDiags.push { sources, target, lctx } }

@[inline] def getMethodsRef : GrindM MethodsRef :=
  read

/-- Returns maximum term generation that is considered during ematching. -/
def getMaxGeneration : GrindM Nat := do
  return (← getConfig).gen

/--
Abstracts nested proofs in `e`. This is a preprocessing step performed before internalization.
-/
def abstractNestedProofs (e : Expr) : GrindM Expr :=
  Meta.abstractNestedProofs e

/--
Creates a congruence theorem for a `f`-applications with `numArgs` arguments.
-/
def mkHCongrWithArity (f : Expr) (numArgs : Nat) : GrindM CongrTheorem := do
  let key := { f, numArgs }
  if let some result := (← get).congrThms.find? key then
    return result
  if let .const declName us := f then
    if let some result ← withDefault <| Meta.mkHCongrWithArityForConst? declName us numArgs then
      modify fun s => { s with congrThms := s.congrThms.insert key result }
      return result
  let result ← withDefault <| Meta.mkHCongrWithArity f numArgs
  modify fun s => { s with congrThms := s.congrThms.insert key result }
  return result


/--
Each E-node may have "solver terms" attached to them.
Each term is an element of the equivalence class that the
solver cares about. Each solver is responsible for marking the terms they care about.
The `grind` core propagates equalities and disequalities to the theory solvers
using these "marked" terms. The root of the equivalence class
contains a list of representatives sorted by solver id. Note that many E-nodes
do not have any solver terms attached to them.

A solver has one representative per type in the equivalence class. A class contains
terms of different types (e.g., `Fin n` and `Fin m`) only if it was merged via `HEq`
(see `ENode.heqProofs`). Thus, the solvers are only notified about equalities and
disequalities between terms of the same type.

"Solver terms" are referenced as "theory variables" in the SMT literature.
The SMT solver Z3 uses a similar representation.
-/
inductive SolverTerms where
  | nil
  | next (solverId : Nat) (e : Expr) (rest : SolverTerms)
  deriving Inhabited, Repr

/--
Stores information for a node in the E-graph.
Each internalized expression `e` has an `ENode` associated with it.
-/
structure ENode where
  /-- Node represented by this ENode. -/
  self : Expr
  /-- Next element in the equivalence class. -/
  next : Expr
  /-- Root (aka canonical representative) of the equivalence class -/
  root : Expr
  /--
  `congr` is the term `self` is congruent to.
  We say `self` is the congruence class root if `isSameExpr congr self`.
  This field is initialized to `self` even if `e` is not an application.
  -/
  congr : Expr
  /--
  When `e` was added to this equivalence class because of an equality `h : e = target`,
  then we store `target` here, and `h` at `proof?`.
  -/
  target? : Option Expr := none
  proof? : Option Expr := none
  /-- Proof has been flipped. -/
  flipped : Bool := false
  /-- Number of elements in the equivalence class, this field is meaningless if node is not the root. -/
  size : Nat := 1
  /-- `interpreted := true` if node should be viewed as an abstract value. -/
  interpreted : Bool := false
  /-- `ctor := true` if the head symbol is a constructor application. -/
  ctor : Bool := false
  /-- `hasLambdas := true` if the equivalence class contains lambda expressions. -/
  hasLambdas : Bool := false
  /--
  If `heqProofs := true`, then some proofs in the equivalence class are based
  on heterogeneous equality.
  -/
  heqProofs : Bool := false
  /-- Unique index used for pretty printing and debugging purposes. -/
  idx : Nat := 0
  /-- The generation in which this enode was created. -/
  generation : Nat := 0
  /-- Modification time -/
  mt : Nat := 0
  /-- Solver terms attached to this E-node. -/
  sTerms : SolverTerms := .nil
  /--
  If `funCC := true`, then the expression associated with this entry is an application, and
  function congruence closure is enabled for it.
  See `Grind.Config.funCC` for additional details.
  -/
  funCC : Bool := true
  /-- Auxiliary field used to implement `grind.ematch.diagnostics` -/
  ematchDiagSource : EMatchDiagSource
  deriving Inhabited

def ENode.isRoot (n : ENode) :=
  isSameExpr n.self n.root

def ENode.isCongrRoot (n : ENode) :=
  isSameExpr n.self n.congr

/-- Work queued for `processToDo`: equalities and facts to assert, and terms to propagate. -/
inductive ToProcessElement where
  | eq (lhs rhs proof : Expr) (isHEq : Bool)
  | fact (prop proof : Expr) (generation : Nat)
  /--
  Run the upward propagators of `e`. Internalization queues this instead of propagating
  eagerly: a propagator may internalize terms, and must not do so while the arguments of an
  enclosing application are still being internalized.
  -/
  | propagateUp (e : Expr)
  /--
  Internalize only `rhs` (`lhs` must already be internalized), and then add `lhs = rhs`. Internalization
  queues this when `rhs` may contain an application whose arguments are still being internalized.
  -/
  | internalizeRhsAddEq (lhs rhs proof : Expr) (generation : Nat)
  /--
  Run the `newEq` callback of the solver `solverId` on its terms `lhs` and `rhs`.
  `SolverExtension.markTerm` queues this instead of running the callback eagerly. `markTerm`
  runs inside the `internalize` hook of a solver, that is, while the enclosing applications of
  the term being internalized may still have unvisited arguments. The callback may internalize
  new terms containing such an application. See `GoalState.internalizing`.
  -/
  | solverEq (solverId : Nat) (lhs rhs : Expr)
  /-- Run the `newDiseq` callback of the solver `solverId`. See `solverEq`. -/
  | solverDiseq (solverId : Nat) (lhs rhs : Expr)

-- This type should be considered opaque outside this module.
@[expose]  -- for codegen
def ENodeMap := PHashMap ExprPtr ENode
instance : Inhabited ENodeMap where
  default := private (id {})  -- TODO(sullrich): `id` works around `private` not respecting the expected type

/--
Key for the congruence table.
We need access to the `enodes` to be able to retrieve the equivalence class roots.
-/
structure CongrKey (enodes : ENodeMap) where
  e : Expr

private def hashRoot (enodes : ENodeMap) (e : Expr) : UInt64 :=
  if let some node := enodes.find? { expr := e } then
    hashPtrExpr node.root
  else
    hashPtrExpr e

private def hasSameRoot (enodes : ENodeMap) (a b : Expr) : Bool := Id.run do
  if isSameExpr a b then
    return true
  else
    let some n1 := enodes.find? { expr := a } | return false
    let some n2 := enodes.find? { expr := b } | return false
    isSameExpr n1.root n2.root

private def useFunCC' (enodes : ENodeMap) (e : Expr) : Bool :=
  if let some n := enodes.find? { expr := e } then
    n.funCC
  else
    false

private def congrHash (enodes : ENodeMap) (e : Expr) : UInt64 :=
  if let .forallE _ d b _ := e then
    mixHash (hashRoot enodes d) (hashRoot enodes b)
  else match_expr e with
  | Grind.nestedProof p _ => hashRoot enodes p
  | Grind.nestedDecidable p _ => mixHash 13 (hashRoot enodes p)
  | Eq _ lhs rhs => goEq lhs rhs
  | _ =>
    match e with
    | .app f a =>
      if useFunCC' enodes e then
        mixHash (hashRoot enodes f) (hashRoot enodes a)
      else
        go f (hashRoot enodes a)
    | _ => hashRoot enodes e
where
  goEq (lhs rhs : Expr) : UInt64 :=
    let h₁ := hashRoot enodes lhs
    let h₂ := hashRoot enodes rhs
    if h₁ > h₂ then mixHash h₂ h₁ else mixHash h₁ h₂
  go (e : Expr) (r : UInt64) : UInt64 :=
    match e with
    | .app f a => go f (mixHash r (hashRoot enodes a))
    | _ => mixHash r (hashRoot enodes e)

/-!
**Note**: `congrHash` and `isCongruent` must satisfy the `BEq`/`Hashable` invariant for
`PHashSet`: if `isCongruent e₁ e₂` returns `true`, then `congrHash e₁ == congrHash e₂`.

When `funCC = true`, `congrHash` hashes only the immediate function and argument:
`mixHash (hashRoot f) (hashRoot a)`. When `funCC = false`, it recursively decomposes all
application layers. These produce fundamentally different hash values, so `isCongruent` must
require matching `funCC` flags. Here is the scenario that leads to a nondeterministic crash
if mismatched flags are allowed:

1. `e₁` (with `funCC = true`) is inserted into the congruence table.
2. `e₂` (with `funCC = false`) is inserted. Its hash is computed using the non-`funCC` path.
3. Because `hashRoot` uses pointer addresses (`ptrAddrUnsafe`), the two different hash
   computations can accidentally collide, placing `e₂` in the same bucket as `e₁`.
4. `isCongruent e₁ e₂` is called. If it used only `e₁`'s `funCC` flag (the old behavior),
   the `funCC` comparison path could declare them congruent even when they have different
   numbers of top-level arguments.
5. `addCongrTable` calls `pushEqHEq e₂ e₁ congrPlaceholderProof`, where `e₂` is the new
   node with `funCC = false`.
6. During proof reconstruction, `mkCongrProof e₂ e₁` checks `useFunCC e₂ = false`, enters
   the standard (non-`funCC`) proof path, and hits `assert! rhs.getAppNumArgs == numArgs`
   because `e₁` and `e₂` have different argument counts.

This was observed as a nondeterministic crash in Mathlib (e.g., at `Analysis/ODE/PicardLindelof.lean`).
-/
/-- Returns `true` if `e₁` and `e₂` are congruent modulo the equivalence classes in `enodes`. -/
private partial def isCongruent (enodes : ENodeMap) (e₁ e₂ : Expr) : Bool :=
  if let .forallE _ d₁ b₁ _ := e₁ then
    if let .forallE _ d₂ b₂ _ := e₂ then
      hasSameRoot enodes d₁ d₂ && hasSameRoot enodes b₁ b₂
    else
      false
  else match_expr e₁ with
  | Grind.nestedProof p₁ _ =>
    let_expr Grind.nestedProof p₂ _ := e₂ | false
    hasSameRoot enodes p₁ p₂
  | Grind.nestedDecidable p₁ _ =>
    let_expr Grind.nestedDecidable p₂ _ := e₂ | false
    hasSameRoot enodes p₁ p₂
  | Eq _ lhs₁ rhs₁ =>
    let_expr Eq _ lhs₂ rhs₂ := e₂ | false
    goEq lhs₁ rhs₁ lhs₂ rhs₂
  | _ => Id.run do
    let .app f a := e₁ | return false
    let .app g b := e₂ | return false
    if useFunCC' enodes e₁ then
      /-
      **Note**: We are not in `MetaM` here. Thus, we cannot check whether `f` and `g` have the same type.
      So, we approximate and try to handle this issue when generating the proof term.
      -/
      useFunCC' enodes e₂ && hasSameRoot enodes a b && hasSameRoot enodes f g
    else if useFunCC' enodes e₂ then
      /-
      Mismatched `funCC` flags: `e₁` uses first-order congruence, `e₂` uses higher-order.
      They hash differently (via `congrHash`), so declaring them congruent here would violate
      the `BEq`/`Hashable` consistency invariant required by `PHashSet`.
      -/
      false
    else
      hasSameRoot enodes a b && go f g
where
  goEq (lhs₁ rhs₁ lhs₂ rhs₂ : Expr) : Bool :=
    (hasSameRoot enodes lhs₁ lhs₂ && hasSameRoot enodes rhs₁ rhs₂)
    ||
    (hasSameRoot enodes lhs₁ rhs₂ && hasSameRoot enodes rhs₁ lhs₂)
  go (a b : Expr) : Bool :=
    if a.isApp && b.isApp then
      hasSameRoot enodes a.appArg! b.appArg! && go a.appFn! b.appFn!
    else if a.isApp || b.isApp then
      -- Different number of arguments: not congruent.
      false
    else
      -- Remark: we do not check whether the types of the functions are equal here
      -- because we are not in the `MetaM` monad.
      hasSameRoot enodes a b

instance : Hashable (CongrKey enodeMap) where
  hash k := private congrHash enodeMap k.e

instance : BEq (CongrKey enodeMap) where
  beq k1 k2 := private isCongruent enodeMap k1.e k2.e

abbrev CongrTable (enodeMap : ENodeMap) := PHashSet (CongrKey enodeMap)

/-
**Note**: A `ParentSet` stores its elements in a list, and uses the set `elemSet` only to detect
whether an element has already been inserted. The elements are hash-consed, so the set uses
pointer equality. A function symbol is a child of every application of it, and may have thousands
of parents.

**Note**: We used to implement `ParentSet`s as
```abbrev ParentSet := Std.TreeSet Expr Expr.quickComp```
This representation created proof stability issues.
For example, we traverse this set to implement congruence closure.
There is no non-determinism here, but the traversal depends on the `Expr`
hash code, which is very sensitive to changes in a `.lean` file.
Thus, minor changes may affect the proof found by `grind`. We found examples
where proving the same goal multiple times in the same file produced different
proofs.
When we inspected the hash codes, they were completely different.
Using `Expr.comp` does not help because it still relies on internal free variable IDs.
One might think we can just reset them at the beginning of the `grind` search, but
this is not sufficient. When tactics such as `finish?` generate the final tactic
script, we remove unnecessary case splits. Removing case splits affects the generated
free variable IDs, which in turn affects the result of Expr.comp :(
-/
structure ParentSet where
  parents : List Expr := []
  /-- The elements of `parents`. -/
  elemSet : PHashSet ExprPtr := {}
  deriving Inhabited

def ParentSet.insert (ps : ParentSet) (p : Expr) : ParentSet :=
  if ps.elemSet.contains { expr := p } then
    ps
  else
    { parents := p :: ps.parents, elemSet := ps.elemSet.insert { expr := p } }

def ParentSet.isEmpty (ps : ParentSet) : Bool :=
  ps.parents.isEmpty

def ParentSet.elems (ps : ParentSet) : List Expr :=
  ps.parents

abbrev ParentMap := PHashMap ExprPtr ParentSet

/--
The E-matching module instantiates theorems using the `EMatchTheorem proof` and a (partial) assignment.
We want to avoid instantiating the same theorem with the same assignment more than once.
Therefore, we store the (pre-)instance information in set.
Recall that the proofs of activated theorems have been hash-consed.
The assignment contains internalized expressions, which have also been hash-consed.

**Note**: We used to use pointer equality to implement `PreInstanceSet`. However,
this low-level trick was incorrect in interactive mode because we add new
`EMatchTheorem` objects using `instantiate [...]`. For example, suppose we write
```
instantiate [thm_1]; instantiate [thm_1]
```
The `EMatchTheorem` object `thm_1` is created twice. Using pointer equality will
miss instances created using the two different objects. Recall we do not use
hash-consing on proof objects. If we hash-cons the proof objects, it would be ok
to use pointer equality.
-/
structure PreInstance where
  proof      : Expr
  assignment : Array Expr

instance : Hashable PreInstance where
  hash i := Id.run do
    let mut r := hash i.proof -- **Note**: See note at `PreInstance`.
    for v in i.assignment do
      r := mixHash r (hashPtrExpr v)
    return r

instance : BEq PreInstance where
  beq i₁ i₂ := Id.run do
    unless i₁.proof == i₂.proof do return false -- **Note**: See note at `PreInstance`.
    unless i₁.assignment.size == i₂.assignment.size do return false
    for v₁ in i₁.assignment, v₂ in i₂.assignment do
      unless isSameExpr v₁ v₂ do return false
    return true

abbrev PreInstanceSet := PHashSet PreInstance

/-- New raw fact to be preprocessed, and then asserted. -/
structure NewRawFact where
  proof        : Expr
  prop         : Expr
  generation   : Nat
  /-- `splitSource` to use when internalizing this fact. -/
  splitSource  : SplitSource
  /-- `ematch -/
  ematchDiagSource : EMatchDiagSource
  deriving Inhabited

structure CanonArgKey where
  f   : Expr
  i   : Nat
  arg : Expr
  deriving BEq, Hashable

/-- Trace information for a case split. -/
structure CaseTrace where
  expr   : Expr
  i      : Nat
  num    : Nat
  source : SplitSource
  deriving Inhabited

/--
Users can attach guards to `grind_pattern`s. A guard ensures that a theorem is instantiated
 only when the guard expression becomes provably true.

If `check` is `true`, then `grind` attempts to prove `e` by asserting its negation and
checking whether this leads to a contradiction.
-/
structure TheoremGuard where
  e     : Expr
  check : Bool
  deriving Inhabited

/--
A delayed theorem instantiation is an instantiation that includes one or more guards.
See `TheoremGuard`.
-/
structure DelayedTheoremInstance where
  thm        : EMatchTheorem
  proof      : Expr
  prop       : Expr
  generation : Nat
  guards     : List TheoremGuard
  /-- Sources for `grind.ematch.diagnostics` that generated this instance. -/
  sources    : List EMatchDiagNode
  deriving Inhabited

/-- E-matching related fields for the `grind` goal. -/
structure EMatch.State where
  /--
  Inactive global theorems. As we internalize terms, we activate theorems as we find their symbols.
  Local theorem provided by users are added directly into `newThms`.
  -/
  thmMap       : EMatchTheoremsArray
  /-- Goal modification time. -/
  gmt          : Nat := 0
  /-- Active theorems that we have performed ematching at least once. -/
  thms         : PArray EMatchTheorem := {}
  /-- Active theorems that we have not performed any round of ematching yet. -/
  newThms      : PArray EMatchTheorem := {}
  /-- Number of theorem instances generated so far. -/
  numInstances : Nat := 0
  /-- Number of delayed theorem instances generated so far. We track them to decide whether E-match made progress or not. -/
  numDelayedInstances : Nat := 0
  /-- Number of E-matching rounds performed in this goal since the last case-split. -/
  num          : Nat := 0
  /-- (pre-)instances found so far. It includes instances that failed to be instantiated. -/
  preInstances : PreInstanceSet := {}
  /-- Next local E-match theorem idx. -/
  nextThmIdx   : Nat := 0
  /-- `match` auxiliary functions whose equations have already been created and activated. -/
  matchEqNames : PHashSet Name := {}
  /--
  Delayed instantiations is a mapping from guards to theorems that are waiting them
  to become `True`.
  -/
  delayedThmInsts : PHashMap ExprPtr (List DelayedTheoremInstance) := {}
  deriving Inhabited

/-- Case-split information. -/
inductive SplitInfo where
  | /--
    Term `e` may be an inductive predicate, `match`-expression, `if`-expression, implication, etc.
    -/
    default (e : Expr) (source : SplitSource)
  /-- `e` is an implication and we want to split on its antecedent. -/
  | imp (e : Expr) (h : e.isForall) (source : SplitSource)
  | /--
    Given applications `a` and `b`, case-split on whether the corresponding
    `i`-th arguments are equal or not. The split is only performed if all other
    arguments are already known to be equal or are also tagged as split candidates.
    -/
    arg (a b : Expr) (i : Nat) (eq : Expr) (source :SplitSource)
  deriving Inhabited

protected def SplitInfo.hash : SplitInfo → UInt64
 | .default e _ => hash e
 | .imp e _ _   => hash e
 | .arg _ _ _ e _ => hash e

instance : Hashable SplitInfo where
  hash := SplitInfo.hash

def SplitInfo.beq : SplitInfo → SplitInfo → Bool
 | .default e₁ _, .default e₂ _ => e₁ == e₂
 | .imp e₁ _ _, .imp e₂ _ _=> e₁ == e₂
 | .arg a₁ b₁ i₁ eq₁ _, arg a₂ b₂ i₂ eq₂ _ => a₁ == a₂ && b₁ == b₂ && i₁ == i₂ && eq₁ == eq₂
 | _, _ => false

instance : BEq SplitInfo where
  beq := SplitInfo.beq

def SplitInfo.getExpr : SplitInfo → Expr
  | .default e _ => e
  | .imp e h _ => e.forallDomain h
  | .arg _ _ _ eq _ => eq

def SplitInfo.source : SplitInfo → SplitSource
  | .default _ s   => s
  | .imp _ _ s     => s
  | .arg _ _ _ _ s => s

def SplitInfo.lt : SplitInfo → SplitInfo → Bool
  | .default e₁ _, .default e₂ _     => e₁.lt e₂
  | .imp e₁ _ _, .imp e₂ _ _         => e₁.lt e₂
  | .arg _ _ _ e₁ _, .arg _ _ _ e₂ _ => e₁.lt e₂
  | .default .., _                   => true
  | .imp .., _                       => true
  | _, _                             => false

/-- Argument `arg : type` of an application `app` in `SplitInfo`. -/
structure SplitArg where
  arg  : Expr
  type : Expr
  app  : Expr

/-- Case splitting related fields for the `grind` goal. -/
structure Split.State where
  /-- Case-split candidates. -/
  candidates   : List SplitInfo := []
  /-- Case-splits that have been inserted at `candidates` at some point. -/
  added        : Std.HashSet SplitInfo := {}
  /-- Case-splits that have already been performed, or that do not have to be performed anymore. -/
  resolved     : PHashSet ExprPtr := {}
  /-- Sequence of cases steps that generated this goal. We only use this information for diagnostics. -/
  trace        : List CaseTrace := []
  /-- Lookahead "case-splits". -/
  lookaheads   : List SplitInfo := []
  /--
  A mapping `(a, b) ↦ is` s.t. for each `SplitInfo.arg a b i eq`
  in `candidates` or `lookaheads` we have `i ∈ is`.
  We use this information to decide whether the split/lookahead is "ready"
  to be tried or not.
  -/
  argPosMap    : Std.HashMap (Expr × Expr) (List Nat) := {}
  /--
  Mapping from pairs `(f, i)` to a list of arguments.
  Each argument occurs as the `i`-th of an `f`-application.
  We use this information to add splits/lookaheads for
  triggering extensionality theorems and model-based theory combination.
  See `addSplitCandidatesForExt`.
  -/
  argsAt       : PHashMap (Expr × Nat) (List SplitArg) := {}
  deriving Inhabited

/-- Clean name generator. -/
structure Clean.State where
  used : PHashSet Name := {}
  next : PHashMap Name Nat := {}
  deriving Inhabited

/--
Cache for `Unit`-like types. It maps the type to its element.
We say a type is `Unit`-like if it is a subsingleton and is inhabited.
-/
structure UnitLike.State where
  map : PHashMap ExprPtr (Option Expr) := {}
  deriving Inhabited

structure InjectiveInfo where
  us   : List Level
  α    : Expr
  β    : Expr
  h    : Expr
  /--
  Inverse function and a proof that `∀ a, inv (f a) = a`
  **Note**: The following two fields are `none` if no `f`-application has been found yet.
  -/
  inv?  : Option (Expr × Expr) := none
  deriving Inhabited

/-- State for injective theorem support. -/
structure Injective.State where
  thms : InjectiveTheoremsArray
  fns  : PHashMap ExprPtr InjectiveInfo := {}
  deriving Inhabited

namespace Relevance

/--
A fact skipped by the relevance filter (see `Grind.Config.filterFacts`). It is asserted as soon as
one of its `keys` becomes a key of a relevant fact.
-/
structure SkippedFact where
  proof      : Expr
  prop       : Expr
  generation : Nat
  /-- Atoms of the propositional skeleton of `prop`. -/
  atoms      : Array Expr
  /-- The atoms without loose bound variables, and the free variables that are sides of equalities. -/
  keys       : Array Expr
  deriving Inhabited

structure State where
  /-- Atoms of the relevant facts and the free variables occurring in them. -/
  keys    : PHashSet Expr := {}
  skipped : List SkippedFact := []
  deriving Inhabited

end Relevance

/--
The `grind` state for a goal, excluding the metavariable.

This separation from `Goal` allows multiple goals with different metavariables to share
the same `GoalState`. This is useful for automation such as symbolic simulation, where applying
theorems create multiple goals that inherit the same E-graph, congruence closure state, and other
accumulated facts.
-/
structure GoalState where
  /-- Next local declaration index to process. -/
  nextDeclIdx  : Nat := 0
  enodeMap     : ENodeMap := default
  exprs        : PArray Expr := {}
  parents      : ParentMap := {}
  congrTable   : CongrTable enodeMap := {}
  /--
  A mapping from each function application index (`HeadIndex`) to a list of applications with that index.
  Recall that the `HeadIndex` for a constant is its constant name, and for a free variable,
  it is its unique id.
  -/
  appMap       : PHashMap HeadIndex (List Expr) := {}
  /--
  All constants (*not* in `appMap`) that have been internalized, *and*
  `appMap`'s domain. We use this collection during theorem activation.
  -/
  indicesFound : PHashSet HeadIndex := {}
  /-- Pending work for `processToDo`: equalities, facts, upward propagations, and solver callbacks. -/
  toProcess    : Array ToProcessElement := #[]
  /--
  Applications whose `ENode` exists but whose arguments are still being visited, outermost
  first. Maintained only when `isDebugEnabled` holds, and empty whenever no internalization is
  in progress. The internalizer uses it to check that solver code never internalizes one of these
  applications; see the section on re-entrant internalization in `Lean.Meta.Tactic.Grind.Internalize`.
  -/
  internalizing : Array Expr := #[]
  /-- `inconsistent := true` if `ENode`s for `True` and `False` are in the same equivalence class. -/
  inconsistent : Bool := false
  /-- Next unique index for creating ENodes -/
  nextIdx      : Nat := 0
  /-- new facts to be preprocessed and then asserted. -/
  newRawFacts  : Std.Queue NewRawFact := ∅
  /-- Asserted facts -/
  facts        : PArray Expr := {}
  /-- Cached extensionality theorems for types. -/
  extThms      : PHashMap ExprPtr (Array Ext.ExtTheorem) := {}
  /-- Number of extensionality theorem instances generated so far. See `Grind.Config.extInstances`. -/
  numExtInstances : Nat := 0
  /-- State of the E-matching module. -/
  ematch       : EMatch.State
  /-- State of the injective function procedure. -/
  inj          : Injective.State
  /-- State of the case-splitting module. -/
  split        : Split.State := {}
  /-- State of the clean name generator. -/
  clean        : Clean.State := {}
  /-- Solver states. -/
  sstates      : Array SolverExtensionState := #[]
  /--
  Goals of the enclosing case splits in progress, outermost first.
  Its size is the split depth of the goal. See `hoistDecl`.
  Remark: each case split copies the array when pushing its goal, but the split depth is small, and
  hoisting needs constant-time access by depth.
  -/
  goalStack    : Array (MVarId × GoalState) := #[]
  /--
  Provenance of the local variables introduced next: the `numIntros`-th one gets anchor
  `mixHash introBase (hash numIntros)`. Steps that introduce variables, such as case-splits,
  reset it. See `registerFVarAnchor`.
  -/
  introBase    : UInt64 := 0
  numIntros    : Nat := 0
  /-- State of the relevance filter, see `Grind.Config.filterFacts`. -/
  relevance    : Relevance.State := {}
  deriving Inhabited

/--
A `grind` goal, combining shared state with a specific metavariable.

See `GoalState` for details on why the state is factored out.
**Note**: The `Goal` internal representation is just a pair `GoalState` and `MVarId`.
-/
structure Goal extends GoalState where
  mvarId : MVarId
  deriving Inhabited

def Goal.hasSameRoot (g : Goal) (a b : Expr) : Bool :=
  Grind.hasSameRoot g.enodeMap a b

def Goal.isCongruent (g : Goal) (a b : Expr) : Bool :=
  Grind.isCongruent g.enodeMap a b

def Goal.admit (goal : Goal) : MetaM Unit :=
  goal.mvarId.admit

abbrev GoalM := StateRefT Goal GrindM

@[inline] def GoalM.runCore (goal : Goal) (x : GoalM α) : GrindM (α × Goal) :=
  StateRefT'.run x goal

@[inline] def GoalM.run (goal : Goal) (x : GoalM α) : GrindM (α × Goal) :=
  goal.mvarId.withContext do x.runCore goal

@[inline] def GoalM.run' (goal : Goal) (x : GoalM Unit) : GrindM Goal :=
  goal.mvarId.withContext do StateRefT'.run' (x *> get) goal

/-- Returns the number of enclosing case splits. -/
def getGoalStackDepth : GoalM Nat :=
  return (← get).goalStack.size

/--
Returns the goal at split depth `depth`: the goal of the enclosing case split at `depth`, or the current
goal if `depth` is its split depth.
-/
def getGoalAtDepth (depth : Nat) : GoalM Goal := do
  let goal ← get
  if depth == goal.goalStack.size then
    return goal
  let some (mvarId, s) := goal.goalStack[depth]?
    | throwError "`grind` internal error, no case split at depth {depth}"
  return { s with mvarId }

/--
Returns the free variable of the declaration registered for `key` in the goal of the enclosing case
split at `depth`, if any.
-/
def findHoistedDecl? (depth : Nat) (key : HoistKey) : GoalM (Option FVarId) := do
  let goal ← getGoalAtDepth depth
  let some decls := (← getThe State).hoistedDecls[goal.mvarId]?
    | throwError "`grind` internal error, case split at depth {depth} is not in progress"
  return decls.keys[key]?

/--
Returns the free variable of the declaration `name : type := value` hoisted to the goal of the enclosing
case split at `depth`. `value` is only executed if no declaration has been registered for `key` yet,
and it must be valid in that goal.

As with local declarations, hoisted declarations must be created in the right order: the value of a
declaration may only use declarations created before it. If `front := true`, the declaration is
added before the existing ones, and its value may only use declarations of enclosing case splits.
This is useful for values that are known only after the declarations that use them are created,
e.g., the variable context of a solver.
-/
def hoistDecl (depth : Nat) (key : HoistKey) (name : Name) (type : Expr) (value : GoalM Expr)
    (nondep := true) (front := false) : GoalM FVarId := do
  let goal ← getGoalAtDepth depth
  let some decls := (← getThe State).hoistedDecls[goal.mvarId]?
    | throwError "`grind` internal error, case split at depth {depth} is not in progress"
  if let some fvarId := decls.keys[key]? then
    return fvarId
  let fvarId ← mkFreshFVarId
  let decl := { fvarId, name, type, value? := some (← value), nondep }
  modifyThe State fun s => { s with hoistedDecls := s.hoistedDecls.modify goal.mvarId fun decls =>
    let decls := if front then { decls with front := decls.front.push decl } else { decls with decls := decls.decls.push decl }
    { decls with keys := decls.keys.insert key fvarId }
  }
  return fvarId

/--
Similar to `hoistDecl`, but postpones the value. Returns the free variable of a new declaration of type
`type` hoisted to the goal of the enclosing case split at `depth`, and its index in `HoistedDecls.decls`.
No declaration may be registered for `key` yet (see `findHoistedDecl?`). The value must be provided with
`setHoistedDeclValue` before the case split completes, and it may only use declarations created before
this one.
-/
def reserveHoistedDecl (depth : Nat) (key : HoistKey) (type : Expr) : GoalM (FVarId × Nat) := do
  let goal ← getGoalAtDepth depth
  let some decls := (← getThe State).hoistedDecls[goal.mvarId]?
    | throwError "`grind` internal error, case split at depth {depth} is not in progress"
  let fvarId ← mkFreshFVarId
  modifyThe State fun s => { s with hoistedDecls := s.hoistedDecls.modify goal.mvarId fun decls => { decls with
    decls := decls.decls.push { fvarId, type, value? := none }
    keys  := decls.keys.insert key fvarId
  } }
  return (fvarId, decls.decls.size)

/--
Sets the value of the postponed declaration at index `idx` of `HoistedDecls.decls` in the goal of the
enclosing case split at `depth`, see `reserveHoistedDecl`.
-/
def setHoistedDeclValue (depth : Nat) (idx : Nat) (value : Expr) : GoalM Unit := do
  let goal ← getGoalAtDepth depth
  modifyThe State fun s => { s with hoistedDecls := s.hoistedDecls.modify goal.mvarId fun decls => { decls with
    decls := decls.decls.modify idx ({ · with value? := some value })
  } }

/--
Executes `k`, which proves `goal` using case splits, while declarations can be hoisted to `goal`,
see `hoistDecl`. The subgoals of the split must include `goal` in their `goalStack`.
-/
def withHoistedDecls (goal : Goal) (k : GrindM α) : GrindM α := do
  modify fun s => { s with hoistedDecls := s.hoistedDecls.insert goal.mvarId {} }
  try k finally
    modify fun s => { s with hoistedDecls := s.hoistedDecls.erase goal.mvarId }

/-- Returns the declarations hoisted to `goal`, see `withHoistedDecls`. -/
def getHoistedDecls (goal : Goal) : GrindM HoistedDecls :=
  return (← get).hoistedDecls.getD goal.mvarId {}

/--
Similar to `instantiateMVars`, but also resolves the delayed assignments `?m #[xs] := ?pending`
created inside the current `withNewMCtxDepth` block, which is entered by `grind` during its startup.
`instantiateMVars` only resolves a delayed assignment when `?pending`'s assignment `val` is ground
(no unassigned expression metavariables). This ground restriction exists because `val` may contain
metavariables that have `xs` in their scope. For example, if `xs = #[x]` and `val = ?n + x` where `x`
is in the scope of `?n`, then `mkLambda` creates `fun x => ?n + x`. If `?n` is later assigned to
`f x`, the term becomes ill-formed with a dangling free variable.

This scenario cannot occur here: in a `grind` proof, `val` only contains metavariables created
before `withNewMCtxDepth`, and they cannot contain free variables created by `grind`, so the
conversion is safe. Delayed assignments created before `withNewMCtxDepth` are left untouched,
as they are meant to be resolved by other tactics.
-/
partial def instantiateMVarsResolvingDelayed (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let mctx ← getMCtx
  for mvarId in (e.collectMVars {}).result do
    if let some decl := mctx.findDecl? mvarId then
      if decl.depth == mctx.depth then
        if let some { fvars, mvarIdPending } ← getDelayedMVarAssignment? mvarId then
          if let some val ← getExprMVarAssignment? mvarIdPending then
            let pendingDecl ← mvarIdPending.getDecl
            let val ← instantiateMVarsResolvingDelayed (← instantiateMVars val)
            mvarId.assign (pendingDecl.lctx.mkLambda fvars val)
  instantiateMVars e

private def ProofInfo.union (a b : ProofInfo) : ProofInfo :=
  { fvars := b.fvars.union a.fvars
    hasSorry := a.hasSorry || b.hasSorry
    hasUnassigned := a.hasUnassigned || b.hasUnassigned }

private structure ProofInfoState where
  info    : ProofInfo := {}
  visited : Std.HashSet ExprPtr := {}

/--
Returns a `ProofInfo` summary of `e` by following metavariable assignments without constructing
the instantiated expression. Collects free variables and synthetic `sorry` occurrences, and
reports whether the traversal encounters an unassigned metavariable at the current depth.

For an ordinary metavariable application `?m as`, combines the summary of `?m`'s assignment,
if any, with the summaries of all arguments `as`, including arguments the assignment ignores.
For a delayed assignment `?d #[xs] := ?p`, summarizes `?p`'s assignment, removes `xs` from its
free variables, and combines the result with the summaries of all arguments to `?d`.
The local declarations of `xs` are not traversed, so dependencies in binder types that would
remain after resolving a partially applied delayed assignment are not included.

Unassigned metavariables contribute no free variables or synthetic `sorry` occurrences.
Only those at the current depth set `hasUnassigned`. During `grind`'s protected
`withNewMCtxDepth` block, outer-depth metavariables cannot be assigned, and their local contexts
cannot contain free variables introduced by `grind`. Their eventual assignments may change
the summary after the protected computation ends.

Summaries of assigned metavariables with `hasUnassigned = false` are cached in `State.proofInfos`.
A cached summary is reused only while the metavariable's assignment is the same expression.
This avoids repeatedly traversing shared assignments, such as proofs used by nested case splits.
-/
partial def getProofInfo (e : Expr) : GrindM ProofInfo := do
  let (_, s) ← (go e).run {}
  return s.info
where
  add (info : ProofInfo) : StateT ProofInfoState GrindM Unit :=
    modify fun s => { s with info := s.info.union info }
  mvarInfo (mvarId : MVarId) : GrindM ProofInfo := do
    let some val ← getExprMVarAssignment? mvarId
      | return { hasUnassigned := (← mvarId.isAssignable) }
    if let some (val', info) := (← get).proofInfos[mvarId]? then
      if isSameExpr val val' then return info
    let info ← getProofInfo val
    unless info.hasUnassigned do
      modify fun s => { s with proofInfos := s.proofInfos.insert mvarId (val, info) }
    return info
  goMVarApp (mvarId : MVarId) (args : Array Expr) : StateT ProofInfoState GrindM Unit := do
    if let some { fvars, mvarIdPending } ← getDelayedMVarAssignment? mvarId then
      let info ← mvarInfo mvarIdPending
      add { info with fvars := fvars.foldl (init := info.fvars) fun s x => s.erase x.fvarId! }
    else
      add (← mvarInfo mvarId)
    args.forM go
  go (e : Expr) : StateT ProofInfoState GrindM Unit := do
    if (← get).visited.contains { expr := e } then return
    modify fun s => { s with visited := s.visited.insert { expr := e } }
    if !e.hasFVar && !e.hasMVar then
      if e.hasSyntheticSorry then modify fun s => { s with info.hasSorry := true }
      return
    match e with
    | .fvar fvarId => modify fun s => { s with info.fvars := s.info.fvars.insert fvarId }
    | .mvar mvarId => goMVarApp mvarId #[]
    | .app .. => e.withApp fun f args => do
      match f with
      | .mvar mvarId => goMVarApp mvarId args
      | .const ``sorryAx _ =>
        if e.isSyntheticSorry then modify fun s => { s with info.hasSorry := true }
        args.forM go
      | _ => go f; args.forM go
    | .lam _ d b _ | .forallE _ d b _ => go d; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return

/--
Wraps `e : type` in `let` bindings for selected hoisted declarations. The proof may refer to
hoisted free variables, directly or through metavariable assignments, even when those variables
are absent from the current local context.

Declarations are ordered as `decls.front.reverse ++ decls.decls`. Using `getProofInfo`, selects
declarations referenced by `e` and recursively by the values of selected declarations. Each value
may depend only on earlier declarations in this order. If the summary of `e` has `hasUnassigned`,
keeps all declarations; if the summary of a selected value has `hasUnassigned`, keeps all earlier
declarations, since later assignments may introduce dependencies on them.

Dependency selection does not inspect `type` or declaration types. Declaration types are copied
unchanged into the `let` bindings, so they must not refer to the hoisted free variables being bound.
Every selected declaration must have a value; otherwise, throws an internal error.

The body of the `let` bindings is an application of a fresh delayed-assigned metavariable whose
pending metavariable is assigned `e`. This postpones abstraction of the selected free variables
in `e` until the delayed assignment is resolved, without instantiating `e` here.
Returns `e` unchanged if no declarations are selected.
-/
def mkHoistedDecls (decls : HoistedDecls) (e type : Expr) : GrindM Expr := do
  let all := decls.front.reverse ++ decls.decls
  if all.isEmpty then return e
  /-
  A declaration only uses the ones before it, so a reverse scan finds the used declarations. If a proof
  is incomplete, e.g., it contains the goal of a subgoal that is still open, we keep all declarations
  before it.
  -/
  let info ← getProofInfo e
  let mut used := info.fvars
  let mut keepAll := info.hasUnassigned
  let mut kept := #[]
  for decl in all.reverse do
    if keepAll || used.contains decl.fvarId then
      let some value := decl.value?
        | throwError "`grind` internal error, hoisted declaration has no value"
      let valueInfo ← getProofInfo value
      used := valueInfo.fvars.union used
      keepAll := keepAll || valueInfo.hasUnassigned
      kept := kept.push (decl, value)
  if kept.isEmpty then return e
  kept := kept.reverse
  let xs := kept.map fun (decl, _) => mkFVar decl.fvarId
  -- As in `intro`, `?pending` is declared in a context containing `xs` as local hypotheses.
  let lctx := kept.foldl (init := ← getLCtx) fun lctx (decl, _) =>
    lctx.mkLocalDecl decl.fvarId decl.name decl.type
  let pending ← mkFreshExprMVarAt lctx (← getLocalInstances) type .syntheticOpaque
  pending.mvarId!.assign e
  let d ← mkFreshExprMVar (lctx.mkForall xs type) .syntheticOpaque
  assignDelayedMVar d.mvarId! xs pending.mvarId!
  let mut e := mkAppN d ((List.range kept.size).reverse.toArray.map mkBVar)
  let mut i := kept.size
  for (decl, value) in kept.reverse do
    i := i - 1
    e := .letE decl.name decl.type (value.abstractRange i xs) e decl.nondep
  return e

/--
Sets `nextDeclIdx` to point past the last local declaration in the local context.

This marks all existing local declarations as already processed by `grind`. Use this when
initializing a goal whose hypotheses should not be processed or after internalizing all of them.
-/
def Goal.setNextDeclToEnd (g : Goal) : MetaM Goal := do
  let mvarDecl ← g.mvarId.getDecl
  return { g with nextDeclIdx := mvarDecl.lctx.decls.size }

def setNextDeclToEnd : GoalM Unit := do
  let mvarDecl ← (← get).mvarId.getDecl
  modify fun g => { g with nextDeclIdx := mvarDecl.lctx.decls.size }

/--
Returns `true` if the goal has local declarations that have not yet been processed by `grind`.

A local declaration is "pending" if its index is greater than or equal to `nextDeclIdx`.
This is used to determine whether `grind` needs to internalize new hypotheses.
-/
def Goal.hasPendingLocalDecls (g : Goal) : MetaM Bool := do
  let mvarDecl ← g.mvarId.getDecl
  return g.nextDeclIdx < mvarDecl.lctx.decls.size

/--
Sets the provenance of the local variables introduced next in `goal`. See `GoalState.introBase`.
-/
def Goal.setIntroBase (goal : Goal) (base : UInt64) : Goal :=
  { goal with introBase := base, numIntros := 0 }

/-- Assigns the anchor of a local variable just introduced in the current goal. -/
def registerFVarAnchor (fvarId : FVarId) : GoalM Unit := do
  unless (← anchorsEnabled) do return
  let goal ← get
  let anchor := mixHash goal.introBase (hash goal.numIntros)
  set { goal with numIntros := goal.numIntros + 1 }
  modifyThe Grind.State fun s => { s with fvarAnchors := s.fvarAnchors.insert fvarId anchor }

/--
Assigns the anchors of the local variables in the initial local context of a goal. Variables are
distinguished by their name and their rank among the variables with the same base name
(i.e., without macro scopes), e.g., a hidden `x✝` or a shadowed `x`. Variables that already have
an anchor keep it, since goals may be created during a run (e.g., by `vcgen`).
-/
def registerInitialFVarAnchors : GoalM Unit := do
  unless (← anchorsEnabled) do return
  let mut ranks : Std.HashMap Name Nat := {}
  for decl in (← getLCtx) do
    let baseName := decl.userName.eraseMacroScopes
    let rank := ranks.getD baseName 0
    ranks := ranks.insert baseName (rank + 1)
    unless (← getThe Grind.State).fvarAnchors.contains decl.fvarId do
      let anchor := mixHash (hash baseName) (hash rank)
      modifyThe Grind.State fun s => { s with fvarAnchors := s.fvarAnchors.insert decl.fvarId anchor }

def updateLastTag : GoalM Unit := do
  if (← isTracingEnabledFor `grind) then
    let currTag ← (← get).mvarId.getTag
    if currTag != (← getThe Grind.State).lastTag then
      trace[grind] "working on goal `{currTag}`"
      modifyThe Grind.State fun s => { s with lastTag := currTag }

/--
Macro similar to `trace[...]`, but it includes the trace message `trace[grind] "working on <current goal>"`
if the tag has changed since the last trace message.
-/
macro "trace_goal[" id:ident "]" s:(interpolatedStr(term) <|> term) : doElem => do
  let msg ← if s.raw.getKind == interpolatedStrKind then `(m! $(⟨s⟩)) else `(($(⟨s⟩) : MessageData))
  `(doElem| do
    let cls := $(quote id.getId.eraseMacroScopes)
    if (← Lean.isTracingEnabledFor cls) then
      updateLastTag
      Lean.addTrace cls $msg)

/--
A helper function used to mark a theorem instance found by the E-matching module.
It returns `true` if it is a new instance and `false` otherwise.
-/
def markTheoremInstance (proof : Expr) (assignment : Array Expr) : GoalM Bool := do
  let k := { proof, assignment }
  if (← get).ematch.preInstances.contains k then
    return false
  modify fun s => { s with ematch.preInstances := s.ematch.preInstances.insert k }
  return true

/-- Adds a new fact `prop` with proof `proof` to the queue for preprocessing and the assertion. -/
def addNewRawFact (proof : Expr) (prop : Expr) (generation : Nat) (splitSource : SplitSource) (ematchDiagSource : EMatchDiagSource) : GoalM Unit := do
  if (← isDebugEnabled) then
    unless (← withGTransparency <| isDefEq (← inferType proof) prop) do
      throwError "`grind` internal error, trying to assert{indentExpr prop}\n\
        with proof{indentExpr proof}\nwhich has type{indentExpr (← inferType proof)}\n\
        which is not definitionally equal with `reducible` transparency setting"
  modify fun s =>
    { s with newRawFacts := s.newRawFacts.enqueue { proof, prop, generation, splitSource, ematchDiagSource } }

/-- Returns the number of theorem instances generated so far. -/
def getNumTheoremInstances : GoalM Nat := do
  return (← get).ematch.numInstances

/-- Returns `true` if the maximum number of instances has been reached. -/
def checkMaxInstancesExceeded : GoalM Bool := do
  return (← get).ematch.numInstances >= (← getConfig).instances

/-- Returns `true` if the maximum number of extensionality theorem instances has been reached. -/
def checkMaxExtInstancesExceeded : GoalM Bool := do
  return (← get).numExtInstances >= (← getConfig).extInstances

/-- Returns `true` if the maximum number of branches has been reached. -/
def checkMaxCaseSplit : GoalM Bool := do
  return (← getThe State).numBranches >= (← getConfig).branches

/-- Returns `true` if the maximum number of E-matching rounds has been reached. -/
def checkMaxEmatchExceeded : GoalM Bool := do
  return (← get).ematch.num >= (← getConfig).ematch

/--
Returns `some n` if `e` has already been "internalized" into the
Otherwise, returns `none`s.
-/
def Goal.getENode? (goal : Goal) (e : Expr) : Option ENode :=
  goal.enodeMap.find? { expr := e }

@[inline, inherit_doc Goal.getENode?]
def getENode? (e : Expr) : GoalM (Option ENode) :=
  return (← get).getENode? e

def throwNonInternalizedExpr (e : Expr) : MetaM α :=
  throwError "internal `grind` error, term has not been internalized{indentExpr e}"

/-- Returns node associated with `e`. It assumes `e` has already been internalized. -/
def Goal.getENode (goal : Goal) (e : Expr) : MetaM ENode := do
  let some n := goal.enodeMap.find? { expr := e }
    | throwNonInternalizedExpr e
  return n

@[inline, inherit_doc Goal.getENode]
def getENode (e : Expr) : GoalM ENode := do
  (← get).getENode e

def Goal.getGeneration (goal : Goal) (e : Expr) : Nat :=
  if let some n := goal.getENode? e then
    n.generation
  else
    0

def SplitInfo.getGenerationCore (goal : Goal) : SplitInfo → Nat
  | .default e _ => goal.getGeneration e
  | .imp e h _ => goal.getGeneration (e.forallDomain h)
  | .arg a b _ _ _ => max (goal.getGeneration a) (goal.getGeneration b)

def SplitInfo.getGeneration (s : SplitInfo) : GoalM Nat :=
  return s.getGenerationCore (← get)

/-- Returns the generation of the given term. Is assumes it has been internalized -/
def getGeneration (e : Expr) : GoalM Nat :=
  return (← get).getGeneration e

/-- Returns `true` if `e` is in the equivalence class of `True`. -/
def isEqTrue (e : Expr) : GoalM Bool := do
  return (← isTrueExpr (← getENode e).root)

/-- Returns `true` if `e` is in the equivalence class of `False`. -/
def isEqFalse (e : Expr) : GoalM Bool := do
  return (← isFalseExpr (← getENode e).root)

/-- Returns `true` if `e` is in the equivalence class of `Bool.true`. -/
def isEqBoolTrue (e : Expr) : GoalM Bool := do
  return isSameExpr (← getENode e).root (← getBoolTrueExpr)

/-- Returns `true` if `e` is in the equivalence class of `Bool.false`. -/
def isEqBoolFalse (e : Expr) : GoalM Bool := do
  return isSameExpr (← getENode e).root (← getBoolFalseExpr)

/-- Returns `true` if `a` and `b` are in the same equivalence class. -/
def isEqv (a b : Expr) : GoalM Bool := do
  if isSameExpr a b then
    return true
  else
    let some na ← getENode? a | return false
    let some nb ← getENode? b | return false
    return isSameExpr na.root nb.root

/-- Returns `true` if the root of its equivalence class. -/
def isRoot (e : Expr) : GoalM Bool := do
  let some n ← getENode? e | return false -- `e` has not been internalized. Panic instead?
  return isSameExpr n.root e

/-- Returns the root element in the equivalence class of `e` IF `e` has been internalized. -/
def Goal.getRoot? (goal : Goal) (e : Expr) : Option Expr := Id.run do
  let some n ← goal.getENode? e | return none
  return some n.root

@[inline, inherit_doc Goal.getRoot?]
def getRoot? (e : Expr) : GoalM (Option Expr) := do
  return (← get).getRoot? e

/-- Returns the root element in the equivalence class of `e`. -/
def Goal.getRoot (goal : Goal) (e : Expr) : MetaM Expr :=
  return (← goal.getENode e).root

@[inline, inherit_doc Goal.getRoot]
def getRoot (e : Expr) : GoalM Expr := do
  (← get).getRoot e

/-- Returns the root enode in the equivalence class of `e`. -/
def getRootENode (e : Expr) : GoalM ENode := do
  getENode (← getRoot e)

/-- Returns the root enode in the equivalence class of `e` if it is in an equivalence class. -/
def getRootENode? (e : Expr) : GoalM (Option ENode) := do
  let some n ← getENode? e | return none
  getENode? n.root
/--
Returns `true` if the ENode associate with `e` has support for function equality
congruence closure. See `Grind.Config.funCC` for additional details.
-/
def useFunCC (e : Expr) : GoalM Bool :=
  return (← getENode e).funCC

/--
Returns the next element in the equivalence class of `e`
if `e` has been internalized in the given goal.
-/
def Goal.getNext? (goal : Goal) (e : Expr) : Option Expr := Id.run do
  let some n ← goal.getENode? e | return none
  return some n.next

/-- Returns the next element in the equivalence class of `e`. -/
def Goal.getNext (goal : Goal) (e : Expr) : MetaM Expr :=
  return (← goal.getENode e).next

@[inline, inherit_doc Goal.getRoot]
def getNext (e : Expr) : GoalM Expr := do
  (← get).getNext e

/-- Returns `true` if `e` has already been internalized. -/
def alreadyInternalized (e : Expr) : GoalM Bool :=
  return (← get).enodeMap.contains { expr := e }

def Goal.getTarget? (goal : Goal) (e : Expr) : Option Expr := Id.run do
  let some n ← goal.getENode? e | return none
  return n.target?

@[inline] def getTarget? (e : Expr) : GoalM (Option Expr) := do
  return (← get).getTarget? e

/--
If `isHEq` is `false`, it pushes `lhs = rhs` with `proof` to `newEqs`.
Otherwise, it pushes `lhs ≍ rhs`.
-/
def pushEqCore (lhs rhs proof : Expr) (isHEq : Bool) : GoalM Unit := do
  if (← isDebugEnabled) then
    unless (← alreadyInternalized lhs) do
      throwError "`grind` internal error, lhs of new equality has not been internalized{indentExpr lhs}"
    unless (← alreadyInternalized rhs) do
      throwError "`grind` internal error, rhs of new equality has not been internalized{indentExpr rhs}"
    if proof != congrPlaceholderProof && proof != eqCongrSymmPlaceholderProof then
      let expectedType ← if isHEq then mkHEq lhs rhs else mkEq lhs rhs
      unless (← withGTransparency <| isDefEq (← inferType proof) expectedType) do
        throwError "`grind` internal error, trying to assert equality{indentExpr expectedType}\n\
            with proof{indentExpr proof}\nwhich has type{indentExpr (← inferType proof)}\n\
            which is not definitionally equal with `reducible` transparency setting"
      trace[grind.debug] "pushEqCore: {expectedType}"
  modify fun s => { s with toProcess := s.toProcess.push <| .eq lhs rhs proof isHEq }

/-- Return `true` if `a` and `b` have the same type. -/
def hasSameType (a b : Expr) : MetaM Bool := do
  isDefEqD (← inferType a) (← inferType b)

/--
Similar to `hasSameType`, but uses `instances` transparency. `hasSameType` may be exponential when
the types are equal only modulo the E-graph, e.g., `Fin (a.set! i v).size` and `Fin a.size`. Use
`hasSameTypeI` where a `false` answer is acceptable, e.g., using `HEq`, missing a congruence, or
not propagating an equality to a solver.
-/
def hasSameTypeI (a b : Expr) : MetaM Bool := do
  isDefEqI (← inferType a) (← inferType b)

/--
Pushes `lhs = rhs` if `hasSameTypeI lhs rhs`, and `lhs ≍ rhs` otherwise. If the types are
definitionally equal only with `default` transparency, we push `lhs ≍ rhs`. This is valid, but
marks the equivalence class with `heqProofs`: its proofs use `HEq`, E-matching visits all its terms,
and solvers only receive equalities between its terms whose types pass `hasSameTypeI`.
-/
@[inline] def pushEqHEq (lhs rhs proof : Expr) : GoalM Unit := do
  if (← hasSameTypeI lhs rhs) then
    pushEqCore lhs rhs proof (isHEq := false)
  else
    pushEqCore lhs rhs proof (isHEq := true)

/-- Pushes `lhs = rhs` with `proof` to `newEqs`. -/
@[inline] def pushEq (lhs rhs proof : Expr) : GoalM Unit :=
  pushEqCore lhs rhs proof (isHEq := false)

/-- Queues the upward propagation of `e`. See `ToProcessElement.propagateUp`. -/
def pushPropagateUp (e : Expr) : GoalM Unit :=
  modify fun s => { s with toProcess := s.toProcess.push <| .propagateUp e }

/-- Queues the internalization of `rhs` and the equality `lhs = rhs`. See `ToProcessElement.internalizeRhsAddEq`. -/
def pushInternalizeRhsAddEq (lhs rhs proof : Expr) (generation : Nat) : GoalM Unit :=
  modify fun s => { s with toProcess := s.toProcess.push <| .internalizeRhsAddEq lhs rhs proof generation }

/--
Queues the fact `prop` with the given `proof`, without preprocessing it. `prop` is internalized
when the fact is processed, so this is the way to assert a fact about a term that must not be
internalized yet. See `GoalState.internalizing`.
-/
def pushNewFactCore (prop proof : Expr) (generation : Nat) : GoalM Unit :=
  modify fun s => { s with toProcess := s.toProcess.push <| .fact prop proof generation }

/-- Pushes `lhs ≍ rhs` with `proof` to `newEqs`. -/
@[inline] def pushHEq (lhs rhs proof : Expr) : GoalM Unit :=
  pushEqCore lhs rhs proof (isHEq := true)

/-- Pushes `a = True` with `proof` to `newEqs`. -/
def pushEqTrue (a proof : Expr) : GoalM Unit := do
  pushEq a (← getTrueExpr) proof

/-- Pushes `a = False` with `proof` to `newEqs`. -/
def pushEqFalse (a proof : Expr) : GoalM Unit := do
  pushEq a (← getFalseExpr) proof

/-- Pushes `a = Bool.true` with `proof` to `newEqs`. -/
def pushEqBoolTrue (a proof : Expr) : GoalM Unit := do
  pushEq a (← getBoolTrueExpr) proof

/-- Pushes `a = Bool.false` with `proof` to `newEqs`. -/
def pushEqBoolFalse (a proof : Expr) : GoalM Unit := do
  pushEq a (← getBoolFalseExpr) proof

/--
Records that `parent` is a parent of `child`. This function actually stores the
information in the root (aka canonical representative) of `child`.
-/
def registerParent (parent : Expr) (child : Expr) : GoalM Unit := do
  let childRoot := (← getRoot? child).getD child
  let parents := if let some parents := (← get).parents.find? { expr := childRoot } then parents else {}
  modify fun s => { s with parents := s.parents.insert { expr := childRoot } (parents.insert parent) }

/--
Returns the set of expressions `e` is a child of, or an expression in
`e`s equivalence class is a child of.
The information is only up to date if `e` is the root (aka canonical representative) of the equivalence class.
-/
def getParents (e : Expr) : GoalM ParentSet := do
  let some parents := (← get).parents.find? { expr := e } | return {}
  return parents

/--
Removes the entry `e ↦ parents` from the parent map.
-/
def resetParentsOf (e : Expr) : GoalM Unit := do
  modify fun s => { s with parents := s.parents.erase { expr := e } }

/--
Copy `parents` to the parents of `root`.
`root` must be the root of its equivalence class.
-/
def copyParentsTo (parents : ParentSet) (root : Expr) : GoalM Unit := do
  let mut curr := if let some parents := (← get).parents.find? { expr := root } then parents else {}
  for parent in parents.elems do
    curr := curr.insert parent
  modify fun s => { s with parents := s.parents.insert { expr := root } curr }

def mkENodeCore (e : Expr) (interpreted ctor : Bool) (generation : Nat) (funCC : Bool) : GoalM Unit := do
  let ematchDiagSource := (← readThe Context).ematchDiagSource
  let n := {
    self := e, next := e, root := e, congr := e, size := 1
    flipped := false
    heqProofs := false
    hasLambdas := e.isLambda
    mt := (← get).ematch.gmt
    idx := (← get).nextIdx
    interpreted, ctor, generation, funCC, ematchDiagSource
  }
  modify fun s => { s with
    enodeMap := s.enodeMap.insert { expr := e } n
    exprs := s.exprs.push e
    congrTable := unsafe unsafeCast s.congrTable
    nextIdx := s.nextIdx + 1
  }

/--
Creates an `ENode` for `e` if one does not already exist.
This method assumes `e` has been hash-consed.
-/
def mkENode (e : Expr) (generation : Nat) (funCC : Bool := false) : GoalM Unit := do
  if (← alreadyInternalized e) then return ()
  let ctor := (← isConstructorAppCore? e).isSome
  let interpreted ← isInterpreted e
  mkENodeCore e interpreted ctor generation funCC

def setENode (e : Expr) (n : ENode) : GoalM Unit :=
  modify fun s => { s with
    enodeMap := s.enodeMap.insert { expr := e } n
    congrTable := unsafe unsafeCast s.congrTable
  }

/--
Returns `true` if type of `t` is definitionally equal to `α`
-/
def hasType (t α : Expr) : MetaM Bool := do
  isDefEqD (← inferType t) α

/--
For each equality `b = c` in `parents`, executes `k b c` IF
- `b = c` is equal to `False`, and
-/
@[inline] def forEachDiseq (parents : ParentSet) (k : (lhs : Expr) → (rhs : Expr) → GoalM Unit) : GoalM Unit := do
  for parent in parents.elems do
    let_expr Eq _ b c := parent | continue
    if (← isEqFalse parent) then
      if (← isEqv b c) then
        /-
        Remark: if `b` and `c` are already in the same equivalence class,
        there is an inconsistency in the TODO queue already, and we can interrupt
        propagation
        -/
        return ()
      else
        k b c

/-- Returns `true` is `e` is the root of its congruence class. -/
def isCongrRoot (e : Expr) : GoalM Bool := do
  return (← getENode e).isCongrRoot

/-- Returns the root of the congruence class containing `e`. -/
partial def getCongrRoot (e : Expr) : GoalM Expr := do
  let n ← getENode e
  if isSameExpr n.congr e then return e
  getCongrRoot n.congr

/-- Return `true` if the goal is inconsistent. -/
def isInconsistent : GoalM Bool :=
  return (← get).inconsistent

/--
Returns a proof that `a = b`.
It assumes `a` and `b` are in the same equivalence class, and have the same type.
-/
-- Forward definition
@[extern "lean_grind_mk_eq_proof"]
opaque mkEqProof (a b : Expr) : GoalM Expr

/--
Returns a proof that `a ≍ b`.
It assumes `a` and `b` are in the same equivalence class.
-/
-- Forward definition
@[extern "lean_grind_mk_heq_proof"]
opaque mkHEqProof (a b : Expr) : GoalM Expr

-- Forward definition
@[extern "lean_grind_process_to_do"]
opaque processToDo : GoalM Unit

-- Forward definition
@[extern "lean_grind_internalize"]
opaque internalize (e : Expr) (generation : Nat) (parent? : Option Expr := none) : GoalM Unit

-- Forward definition
@[extern "lean_grind_preprocess"]
opaque preprocess : Expr → GoalM Simp.Result

/--
Internalizes a local declaration which is not a proposition.
**Note**: We must internalize local variables because their types may be empty, and may not be
referenced anywhere else. Example:
```
example (a : { x : Int // x < 0 ∧ x > 0 }) : False := by grind
```
`etaStruct` may also be applicable.
-/
def internalizeLocalDecl (localDecl : LocalDecl) : GoalM Unit := do
  let e ← shareCommon localDecl.toExpr
  internalize e 0
  /-
  **Note**: `internalize` may add new facts (e.g., `etaStruct` equality)
  -/
  processToDo

/--
Returns a proof that `a = b` if they have the same type. Otherwise, returns a proof of `a ≍ b`.
It assumes `a` and `b` are in the same equivalence class.
-/
def mkEqHEqProof (a b : Expr) : GoalM Expr := do
  if (← hasSameType a b) then
    mkEqProof a b
  else
    mkHEqProof a b

/--
Returns a proof that `a = True`.
It assumes `a` and `True` are in the same equivalence class.
-/
def mkEqTrueProof (a : Expr) : GoalM Expr := do
  mkEqProof a (← getTrueExpr)

/--
Returns a proof that `a = False`.
It assumes `a` and `False` are in the same equivalence class.
-/
def mkEqFalseProof (a : Expr) : GoalM Expr := do
  mkEqProof a (← getFalseExpr)

/--
Returns a proof that `a = Bool.true`.
It assumes `a` and `Bool.true` are in the same equivalence class.
-/
def mkEqBoolTrueProof (a : Expr) : GoalM Expr := do
  mkEqProof a (← getBoolTrueExpr)

/--
Returns a proof that `a = Bool.false`.
It assumes `a` and `Bool.false` are in the same equivalence class.
-/
def mkEqBoolFalseProof (a : Expr) : GoalM Expr := do
  mkEqProof a (← getBoolFalseExpr)

/-- Marks current goal as inconsistent without assigning `mvarId`. -/
def markAsInconsistent : GoalM Unit := do
  unless (← get).inconsistent do
    trace[grind] "closed `{← (← get).mvarId.getTag}`"
    modify fun s => { s with inconsistent := true }

/--
Assign the `mvarId` using the given proof of `False`.
If type of `mvarId` is not `False`, then use `False.elim`.
-/
def _root_.Lean.MVarId.assignFalseProof (mvarId : MVarId) (falseProof : Expr) : MetaM Unit := mvarId.withContext do
  let target ← mvarId.getType
  if target.isFalse then
    /-
    **Note**: We add the marker to assist `getFalseExpr?` used to implement
    non-chronological backtracking. -/
    mvarId.assign (mkExpectedPropHint falseProof (mkConst ``False))
  else
    mvarId.assign (← mkFalseElim target falseProof)

/--
`goal.withContext x` executes `x` using the given metavariable `LocalContext` and `LocalInstances`.
The type class resolution cache is flushed when executing `x` if its `LocalInstances` are
different from the current ones. -/
@[inline] def Goal.withContext [MonadControlT MetaM m] [Monad m] (goal : Goal) : m α → m α :=
  goal.mvarId.withContext

/--
Creates an auxiliary metavariable with the same type and context of `goal.mvarId`.
We use this function to perform `cases` on the current goal without eagerly assigning it.
-/
def Goal.mkAuxMVar (goal : Goal) : MetaM MVarId := goal.withContext do
  let mvarId := goal.mvarId
  let tag ← mvarId.getTag
  let type ← mvarId.getType
  let mvarNew ← mkFreshExprSyntheticOpaqueMVar type tag
  return mvarNew.mvarId!

/--
Closes the current goal using the given proof of `False` and
marks it as inconsistent if it is not already marked so.
-/
def closeGoal (falseProof : Expr) : GoalM Unit := do
  markAsInconsistent
  let mvarId := (← get).mvarId
  unless (← mvarId.isAssigned) do
    mvarId.assignFalseProof falseProof

/-- Returns all enodes in the goal -/
def getExprs : GoalM (PArray Expr) := do
  return (← get).exprs

/-- Executes `f` to each term in the equivalence class containing `e` -/
@[inline] def traverseEqc (e : Expr) (f : ENode → GoalM Unit) : GoalM Unit := do
  let mut curr := e
  repeat
    let n ← getENode curr
    f n
    if isSameExpr n.next e then return ()
    curr := n.next

/--
Executes `f` to each term in the equivalence class containing `e`, and stops as soon as `f` returns `true`.
-/
@[inline] def findEqc (e : Expr) (f : ENode → GoalM Bool) : GoalM Bool := do
  let mut curr := e
  repeat
    let n ← getENode curr
    if (← f n) then return true
    if isSameExpr n.next e then break
    curr := n.next
  return false

/-- Folds using `f` and `init` over the equivalence class containing `e` -/
@[inline] def foldEqc (e : Expr) (init : α) (f : ENode → α → GoalM α) : GoalM α := do
  let mut curr := e
  let mut r := init
  repeat
    let n ← getENode curr
    r ← f n r
    if isSameExpr n.next e then return r
    curr := n.next
  unreachable!
  return r

def forEachENode (f : ENode → GoalM Unit) : GoalM Unit := do
  for e in (← getExprs) do
    let n ← getENode e
    f n

def filterENodes (p : ENode → GoalM Bool) : GoalM (Array ENode) := do
  let ref ← IO.mkRef #[]
  forEachENode fun n => do
    if (← p n) then
      ref.modify (·.push n)
  ref.get

def forEachEqcRoot (f : ENode → GoalM Unit) : GoalM Unit := do
  for e in (← getExprs) do
    let n ← getENode e
    if n.isRoot then
      f n

abbrev Propagator := Expr → GoalM Unit
abbrev EvalTactic := Goal → TSyntax `grind → GrindM (List Goal)
def EvalTactic.skip : EvalTactic := fun goal _ => return [goal]

structure Methods where
  propagateUp   : Propagator := fun _ => return ()
  propagateDown : Propagator := fun _ => return ()
  evalTactic    : EvalTactic := EvalTactic.skip
  deriving Inhabited

def Methods.toMethodsRef (m : Methods) : MethodsRef :=
  unsafe unsafeCast m

private def MethodsRef.toMethods (m : MethodsRef) : Methods :=
  unsafe unsafeCast m

@[inline] def getMethods : GrindM Methods :=
  return (← getMethodsRef).toMethods

def propagateUp (e : Expr) : GoalM Unit := do
  (← getMethods).propagateUp e

def propagateDown (e : Expr) : GoalM Unit := do
  (← getMethods).propagateDown e

def evalTactic (goal : Goal) (stx : TSyntax `grind) : GrindM (List Goal) := do
  (← getMethods).evalTactic goal stx

/-- Returns expressions in the given expression equivalence class. -/
partial def Goal.getEqc (goal : Goal) (e : Expr) (sort := false) : List Expr :=
  let eqc := go e e #[]
  if sort then
    Array.toList <| eqc.qsort fun e₁ e₂ =>
      let g₁ := goal.getGeneration e₁
      let g₂ := goal.getGeneration e₂
      if g₁ != g₂ then g₁ < g₂ else e₁.lt e₂
  else
    eqc.toList
where
  go (first : Expr) (e : Expr) (acc : Array Expr) : Array Expr := Id.run do
    let some next := goal.getNext? e | acc
    let acc := acc.push e
    if isSameExpr first next then
      return acc
    else
      go first next acc

@[inline, inherit_doc Goal.getEqc]
partial def getEqc (e : Expr) (sort := false) : GoalM (List Expr) :=
  return (← get).getEqc e sort

/-- Returns all equivalence classes in the current goal. -/
partial def Goal.getEqcs (goal : Goal) (sort := false) : List (List Expr) := Id.run do
 let mut r : Array (Nat × Expr × List Expr) := #[]
 for e in goal.exprs do
    let some node := goal.getENode? e | pure ()
    if node.isRoot then
      let e :: es := goal.getEqc node.self sort | unreachable!
      r := r.push (goal.getGeneration e, e, es)
  if sort then
    r := r.qsort fun (g₁, e₁, _) (g₂, e₂, _) => if g₁ != g₂ then g₁ < g₂ else e₁.lt e₂
  return r.toList.map fun (_, e, es) => e::es

@[inline, inherit_doc Goal.getEqcs]
def getEqcs : GoalM (List (List Expr)) :=
  return (← get).getEqcs

/--
Returns `true` if `s` has been already added to the case-split list at one point.
Remark: this function returns `true` even if the split has already been resolved
and is not in the list anymore.
-/
def isKnownCaseSplit (s : SplitInfo) : GoalM Bool :=
  return (← get).split.added.contains s

/-- Returns `true` if `e` is a case-split that does not need to be performed anymore. -/
def isResolvedCaseSplit (e : Expr) : GoalM Bool :=
  return (← get).split.resolved.contains { expr := e }

/--
Marks `e` as a case-split that does not need to be performed anymore.
Remark: we currently use this feature to disable `match`-case-splits.
Remark: we also use this feature to record the case-splits that have already been performed.
-/
def markCaseSplitAsResolved (e : Expr) : GoalM Unit := do
  unless (← isResolvedCaseSplit e) do
    trace_goal[grind.split.resolved] "{e}"
    modify fun s => { s with split.resolved := s.split.resolved.insert { expr := e } }

private def updateSplitArgPosMap (sinfo : SplitInfo) : GoalM Unit := do
  let .arg a b i _ _ := sinfo | return ()
  let key := (a, b)
  let is := (← get).split.argPosMap[key]? |>.getD []
  modify fun s => { s with
    split.argPosMap := s.split.argPosMap.insert key (i :: is)
  }

/-- Inserts `e` into the list of case-split candidates if it was not inserted before. -/
def addSplitCandidate (sinfo : SplitInfo) : GoalM Unit := do
  unless (← isKnownCaseSplit sinfo) do
    trace_goal[grind.split.candidate] "{sinfo.getExpr}"
    modify fun s => { s with
      split.added := s.split.added.insert sinfo
      split.candidates := sinfo :: s.split.candidates
    }
    updateSplitArgPosMap sinfo

inductive ActivateNextGuardResult where
  | ready
  | next (guard : Expr) (pending : List TheoremGuard)

def activateNextGuard (thm : EMatchTheorem) (guards : List TheoremGuard) (generation : Nat) : GoalM ActivateNextGuardResult := do
  go guards
where
  go : List TheoremGuard → GoalM ActivateNextGuardResult
    | [] => return .ready
    | guard :: guards => do
      let { expr := e, .. } ← preprocess guard.e
      internalize e generation
      if (← isEqTrue e) then
        go guards
      else
        if guard.check then
          addSplitCandidate <| .default e (.guard thm.origin)
        return .next e guards

/-- Adds a new theorem instance produced using E-matching. -/
def addTheoremInstance (thm : EMatchTheorem) (proof : Expr) (prop : Expr) (generation : Nat)
    (guards : List TheoremGuard) (sources : List EMatchDiagNode) : GoalM Unit := do
  match (← activateNextGuard thm guards generation) with
  | .ready =>
    trace_goal[grind.ematch.instance] "{thm.origin.pp}: {prop}"
    saveEMatchTheorem thm
    let ematchDiagSource ← if (← isEmatchDiagEnabled) then
      saveEMatchDiagInfo sources { origin := thm.origin, proof }
      pure (.ematch thm.origin proof)
    else
      pure .other
    addNewRawFact proof prop generation (.ematch thm.origin) ematchDiagSource
    modify fun s => { s with ematch.numInstances := s.ematch.numInstances + 1 }
  | .next guard guards =>
    let thms := (← get).ematch.delayedThmInsts.find? { expr := guard } |>.getD []
    let thms := { thm, proof, prop, generation, guards, sources } :: thms
    trace_goal[grind.ematch.instance.delayed] "`{thm.origin.pp}` waiting{indentExpr guard}"
    modify fun s => { s with
      ematch.delayedThmInsts := s.ematch.delayedThmInsts.insert { expr := guard } thms
      ematch.numDelayedInstances := s.ematch.numDelayedInstances + 1
      -- Bump numInstances for delayed instances too, so that uniqueId generation
      -- in EMatch.instantiateTheorem' doesn't produce collisions.
      ematch.numInstances := s.ematch.numInstances + 1
    }

def DelayedTheoremInstance.check (delayed : DelayedTheoremInstance) : GoalM Unit := do
  addTheoremInstance delayed.thm delayed.proof delayed.prop delayed.generation delayed.guards delayed.sources

/--
Returns extensionality theorems for the given type if available.
If `Config.ext` is `false`, the result is `#[]`.
-/
def getExtTheorems (type : Expr) : GoalM (Array Ext.ExtTheorem) := do
  unless (← getConfig).ext || (← getConfig).extAll do return #[]
  if let some thms := (← get).extThms.find? { expr := type } then
    return thms
  else
    let thms ← Ext.getExtTheorems type
    let thms ← if (← getConfig).extAll then
      pure thms
    else
      thms.filterM fun thm => isExtTheorem thm.declName
    modify fun s => { s with extThms := s.extThms.insert { expr := type } thms }
    return thms

/-- Add a new lookahead candidate. -/
def addLookaheadCandidate (sinfo : SplitInfo) : GoalM Unit := do
  trace_goal[grind.lookahead.add] "{sinfo.getExpr}"
  modify fun s => { s with split.lookaheads := sinfo :: s.split.lookaheads }
  updateSplitArgPosMap sinfo

/--
Helper function for executing `x` with a fresh `toProcess` and without modifying
the goal state.
-/
def withoutModifyingState (x : GoalM α) : GoalM α := do
  let saved ← get
  modify fun goal => { goal with toProcess := {} }
  try
    x
  finally
    set saved

export Sym (canon)

/-!
`Action` is the *control interface* for `grind`’s search steps. It is defined in
Continuation-Passing Style (CPS).
See `Grind/Action.lean` for additional details.
-/

abbrev TGrind := TSyntax `grind

/-- Result type for a `grind` Action -/
inductive ActionResult where
  | /--
    The goal has been closed, and you can use `seq` to close the goal efficiently.
    -/
    closed (seq : List TGrind)
  | /--
    The action could not make further progress.
    `gs` are subgoals that could not be closed. They are used for producing error messages.
    -/
    stuck (gs : List Goal)
  deriving Inhabited

abbrev ActionCont : Type :=
  Goal → GrindM ActionResult

abbrev Action : Type :=
  Goal → (kna : ActionCont) → (kp : ActionCont) → GrindM ActionResult

@[expose] def Action.notApplicable : Action := fun goal kna _ =>
  kna goal

instance : Inhabited Action where
  default := Action.notApplicable

/-!
Solver Extensions
-/

/--
Solver extension, can only be generated by `registerSolverExtension` that allocates a unique index
for this extension into each goal's extension state's array.
-/
structure SolverExtension (σ : Type) where private mk ::
  id          : Nat
  mkInitial   : IO σ
  /--
  Returns `true` if the configuration enables the solver. `grind` only invokes the methods of
  enabled solvers. Every solver has a state, since other solvers may read it.
  -/
  enabled     : Grind.Config → Bool
  internalize : Expr → (parent? : Option Expr) → GoalM Unit
  newEq       : Expr → Expr → GoalM Unit
  newDiseq    : Expr → Expr → GoalM Unit
  mbtc        : GoalM Bool
  action      : Action
  check       : GoalM Bool -- **TODO**: Consider deleting `check` in the future.
  checkInv    : GoalM Unit
  /--
  Returns `true` if the solver processes the given atomic proposition (e.g., `a ≤ b`), which has
  not been normalized yet. `none` if the solver does not implement the check; then `filterFacts`
  is disabled whenever the solver is enabled. See `Grind.Config.filterFacts`.
  -/
  isRelevantAtom? : Option (Expr → GoalM Bool)
  deriving Inhabited

private builtin_initialize solverExtensionsRef : IO.Ref (Array (SolverExtension SolverExtensionState)) ← IO.mkRef #[]

/--
Registers a new solver extension for `grind`.
Solver extensions can only be registered during initialization.
Reason: We do not use any synchronization primitive to access `solverExtensionsRef`.
-/
def registerSolverExtension {σ : Type} (mkInitial : IO σ) : IO (SolverExtension σ) := do
  unless (← initializing) do
    throw (IO.userError "failed to register `grind` solver, extensions can only be registered during initialization")
  let exts ← solverExtensionsRef.get
  let id := exts.size
  let ext : SolverExtension σ := {
    id, mkInitial
    enabled := fun _ => true
    internalize := fun _ _ => return ()
    newEq := fun _ _ => return ()
    newDiseq := fun _ _ => return ()
    action := Action.notApplicable
    check := fun _ _ => return false
    checkInv := fun _ _ => return ()
    mbtc := fun _ _ => return false
    isRelevantAtom? := none
  }
  solverExtensionsRef.modify fun exts => exts.push (unsafe unsafeCast ext)
  return ext

/--
Sets methods/handlers for solver extension `ext`.
Solver extension methods can only be registered during initialization.
Reason: We do not use any synchronization primitive to access `solverExtensionsRef`.
-/
def SolverExtension.setMethods (ext : SolverExtension σ)
    (enabled     : Grind.Config → Bool := fun _ => true)
    (internalize : Expr → (parent? : Option Expr) → GoalM Unit := fun _ _  => return ())
    (newEq       : Expr → Expr → GoalM Unit := fun _ _ => return ())
    (newDiseq    : Expr → Expr → GoalM Unit := fun _ _ => return ())
    (mbtc        : GoalM Bool := return false)
    (action      : Action := Action.notApplicable)
    (check       : GoalM Bool := return false)
    (checkInv    : GoalM Unit := return ())
    (isRelevantAtom? : Option (Expr → GoalM Bool) := none)
    : IO Unit := do
  unless (← initializing) do
    throw (IO.userError "failed to register `grind` solver, extensions can only be registered during initialization")
  unless ext.id < (← solverExtensionsRef.get).size do
    throw (IO.userError "failed to register `grind` solver methods, invalid solver id")
  solverExtensionsRef.modify fun exts => exts.modify ext.id fun s => { s with
    enabled, internalize, newEq, newDiseq, mbtc, action, check, checkInv, isRelevantAtom?
  }

/-- Returns initial state for registered solvers. -/
def Solvers.mkInitialStates : IO (Array SolverExtensionState) := do
  let exts ← solverExtensionsRef.get
  exts.mapM fun ext => ext.mkInitial

/-- Returns `true` if all solver extensions in `ids` implement `isRelevantAtom?`. -/
def Solvers.haveRelevanceChecks (ids : Array Nat) : IO Bool := do
  let exts ← solverExtensionsRef.get
  return ids.all fun id => exts[id]!.isRelevantAtom?.isSome

/-- Returns the ids of the solver extensions that `config` enables. -/
def Solvers.activeIds (config : Grind.Config) : IO (Array Nat) := do
  return (← solverExtensionsRef.get).filterMap fun ext => if ext.enabled config then some ext.id else none

instance : Inhabited (GoalM σ) where
  default := throwError "<GoalM action default value>"

private unsafe def SolverExtension.modifyStateImpl (ext : SolverExtension σ) (f : σ → σ) : GoalM Unit := do
  modify fun s => { s with
    sstates := s.sstates.modify ext.id fun solverState => unsafeCast (f (unsafeCast solverState))
  }

@[implemented_by SolverExtension.modifyStateImpl]
opaque SolverExtension.modifyState (ext : SolverExtension σ) (f : σ → σ) : GoalM Unit

private unsafe def SolverExtension.getStateCoreImpl (ext : SolverExtension σ) (goal : Goal) : IO σ :=
  return unsafeCast goal.sstates[ext.id]!

@[implemented_by SolverExtension.getStateCoreImpl]
opaque SolverExtension.getStateCore (ext : SolverExtension σ) (goal : Goal) : IO σ

def SolverExtension.getState (ext : SolverExtension σ) : GoalM σ := do
  ext.getStateCore (← get)

/-- Internalizes given expression in all active solvers. -/
def Solvers.internalize (e : Expr) (parent? : Option Expr) : GoalM Unit := do
  let exts ← solverExtensionsRef.get
  for id in (← readThe Context).activeSolvers do
    exts[id]!.internalize e parent?

/--
Returns `true` if an active solver processes the atomic proposition `e`.
See `SolverExtension.isRelevantAtom?`.
-/
def Solvers.isRelevantAtom (e : Expr) : GoalM Bool := do
  let exts ← solverExtensionsRef.get
  for id in (← readThe Context).activeSolvers do
    if let some check := exts[id]!.isRelevantAtom? then
      if (← check e) then return true
  return false

/-- Checks invariants of all active solvers. -/
def Solvers.checkInvariants : GoalM Unit := do
  let exts ← solverExtensionsRef.get
  for id in (← readThe Context).activeSolvers do
    exts[id]!.checkInv

/--
Performs (expensive) satisfiability checks in all active solvers,
and returns the solver ids that made progress.
-/
def Solvers.check? : GoalM (Option (Array Nat)) := do
  let exts ← solverExtensionsRef.get
  let mut result := #[]
  for id in (← readThe Context).activeSolvers do
    if (← isInconsistent) then
      return some result
    if (← exts[id]!.check) then
      result := result.push id
  if !result.isEmpty then
    processToDo
    return some result
  else
    return none

def Solvers.check : GoalM Bool := do
  return !(← check?).isNone

/-- Invokes model-based theory combination extensions in all active solvers. -/
def Solvers.mbtc : GoalM Bool := do
  let exts ← solverExtensionsRef.get
  let mut result := false
  for id in (← readThe Context).activeSolvers do
    if (← exts[id]!.mbtc) then
      result := true
  return result

/--
Sequential conjunction: executes both `x` and `y`.

- Runs `x` and always runs `y` afterward, regardless of whether `x` made progress.
- It is not applicable only if both `x` and `y` are not applicable.
-/
def Action.andAlso (x y : Action) : Action := fun goal kna kp => do
  x goal (fun goal => y goal kna kp) (fun goal => y goal kp kp)

/--
Combines the active solver extensions into a single action using `Action.andAlso`.
Does not drain `newRawFacts`; use `Solvers.mkAction` (defined in `Intro.lean`) which
wraps this with `assertAll`.
-/
def Solvers.mkActionCore : IO Action := do
  let exts ← solverExtensionsRef.get
  return fun goal kna kp => do
    let action := (← readThe Context).activeSolvers.foldl (init := Action.notApplicable)
      fun acc id => acc.andAlso exts[id]!.action
    action goal kna kp

/--
Returns the representative of the solver `id` in `sTerms` whose type is the type of `e`.
`checkType := false` if the equivalence class has no heterogeneous equalities. Then,
all its terms have the same type, and the first representative of the solver is returned.
The types are compared using `hasSameTypeI`. A representative whose type is definitionally equal
only with `default` transparency is not found, and the solver does not receive the corresponding
equality or disequality.
-/
private def findSolverTerm? (id : Nat) (e : Expr) (checkType : Bool) (sTerms : SolverTerms) : GoalM (Option Expr) := do
  match sTerms with
  | .nil => return none
  | .next id' e' sTerms =>
    if id == id' then
      if (← pure !checkType <||> hasSameTypeI e e') then
        return some e'
      else
        findSolverTerm? id e checkType sTerms
    else if id < id' then
      return none
    else
      findSolverTerm? id e checkType sTerms

/--
Given a new disequality `lhs ≠ rhs`, propagates it to relevant theories.
-/
def Solvers.propagateDiseqs (lhs rhs : Expr) : GoalM Unit := do
  let lhsRoot ← getRootENode lhs
  let rhsRoot ← getRootENode rhs
  if lhsRoot.heqProofs || rhsRoot.heqProofs then
    goHEq lhsRoot rhsRoot none lhsRoot.sTerms
  else
    go lhsRoot.sTerms rhsRoot.sTerms
where
  go (lhsTerms rhsTerms : SolverTerms) : GoalM Unit := do
    match lhsTerms, rhsTerms with
    | .nil, _ => return ()
    | _, .nil => return ()
    | .next id₁ lhs lhsTerms, .next id₂ rhs rhsTerms =>
      if id₁ == id₂ then
        (← solverExtensionsRef.get)[id₁]!.newDiseq lhs rhs
        go lhsTerms rhsTerms
      else if id₁ < id₂ then
        go lhsTerms (.next id₂ rhs rhsTerms)
      else
        go (.next id₁ lhs lhsTerms) rhsTerms

  /--
  Uses the representatives with the type of `lhs` and `rhs`. A solver may have many
  representatives: `prevId?` is the solver of the previous one in `lhsRoot.sTerms`.
  -/
  goHEq (lhsRoot rhsRoot : ENode) (prevId? : Option Nat) (lhsTerms : SolverTerms) : GoalM Unit := do
    match lhsTerms with
    | .nil => return ()
    | .next id _ lhsTermsRest =>
      unless prevId? == some id do
        -- `lhsTerms` starts with the first representative of the solver `id`
        if let some lhsTerm ← findSolverTerm? id lhs lhsRoot.heqProofs lhsTerms then
          if let some rhsTerm ← findSolverTerm? id rhs rhsRoot.heqProofs rhsRoot.sTerms then
            (← solverExtensionsRef.get)[id]!.newDiseq lhsTerm rhsTerm
      goHEq lhsRoot rhsRoot (some id) lhsTermsRest

/--
If both `lhs` and `rhs` have a term of the solver `id` with their type, runs `k` on these terms.
-/
@[specialize]
private def withSolverTermsOf (id : Nat) (lhs rhs : Expr) (k : Expr → Expr → GoalM Unit) : GoalM Unit := do
  let lhsRoot ← getRootENode lhs
  if lhsRoot.heqProofs then
    let some lhsTerm ← findSolverTerm? id lhs (checkType := true) lhsRoot.sTerms | return ()
    visitRhs lhsTerm
  else
    visitLhs lhsRoot.sTerms
where
  visitLhs (sTerms : SolverTerms) : GoalM Unit := do
    match sTerms with
    | .nil => return ()
    | .next id' e sTerms =>
      if id == id' then
        visitRhs e
      else if id < id' then
        return ()
      else
        visitLhs sTerms

  visitRhs (lhsTerm : Expr) : GoalM Unit := do
    let rhsRoot ← getRootENode rhs
    if rhsRoot.heqProofs then
      let some rhsTerm ← findSolverTerm? id rhs (checkType := true) rhsRoot.sTerms | return ()
      k lhsTerm rhsTerm
    else
      visitRhsTerms lhsTerm rhsRoot.sTerms

  visitRhsTerms (lhsTerm : Expr) (sTerms : SolverTerms) : GoalM Unit := do
    match sTerms with
    | .nil => return ()
    | .next id' e sTerms =>
      if id == id' then
        k lhsTerm e
      else if id < id' then
        return ()
      else
        visitRhsTerms lhsTerm sTerms

/-- Runs the `newDiseq` callback of the solver `id` if both `lhs` and `rhs` have a term of it. -/
private def propagateDiseqOf (id : Nat) (lhs rhs : Expr) : GoalM Unit :=
  withSolverTermsOf id lhs rhs fun lhsTerm rhsTerm => do
    (← solverExtensionsRef.get)[id]!.newDiseq lhsTerm rhsTerm

/-- Queues the `newDiseq` callback of the solver `id` if both `lhs` and `rhs` have a term of it. -/
private def pushSolverDiseqOf (id : Nat) (lhs rhs : Expr) : GoalM Unit :=
  withSolverTermsOf id lhs rhs fun lhsTerm rhsTerm =>
    modify fun s => { s with toProcess := s.toProcess.push <| .solverDiseq id lhsTerm rhsTerm }

/--
Similar to `forEachDiseq`, but only for disequalities between terms of the type of `e`,
where `e` is a new representative of a solver in an equivalence class containing terms
of different types. The other disequalities were propagated when the other representatives
were added. The types are compared using `hasSameTypeI`, so the solver does not receive
disequalities between terms whose types are definitionally equal only with `default` transparency.
-/
@[inline] private def forEachDiseqOfType (parents : ParentSet) (e : Expr)
    (k : Expr → Expr → GoalM Unit) : GoalM Unit :=
  forEachDiseq parents fun lhs rhs => do
    if (← hasSameTypeI e lhs) then
      k lhs rhs

/-- Runs the queued `newEq` callback. See `ToProcessElement.solverEq`. -/
def Solvers.newEq (solverId : Nat) (lhs rhs : Expr) : GoalM Unit := do
  (← solverExtensionsRef.get)[solverId]!.newEq lhs rhs

/-- Runs the queued `newDiseq` callback. See `ToProcessElement.solverDiseq`. -/
def Solvers.newDiseq (solverId : Nat) (lhs rhs : Expr) : GoalM Unit := do
  (← solverExtensionsRef.get)[solverId]!.newDiseq lhs rhs

def isSameSolverTerms (a b : SolverTerms) : Bool :=
  unsafe ptrEq a b

/-- Inserts `e` as a representative of the solver `id`, after its existing representatives. -/
private def SolverTerms.insert (sTerms : SolverTerms) (id : Nat) (e : Expr) : SolverTerms :=
  match sTerms with
  | .nil => .next id e .nil
  | .next id' e' sTerms' => if id < id' then .next id e sTerms else .next id' e' (sTerms'.insert id e)

/--
Registers `e` as a term of the solver `ext`. If the equivalence class of `e` already has a term
`e'` of this solver with the same type, the solver learns `e = e'`. Otherwise, `e` becomes a
representative of the class, and if a class disequal to it has a term of this solver, the solver
learns that disequality. These callbacks are queued, not run here: `markTerm`
is called from `internalize` hooks, where the callbacks must not internalize new terms yet.
See `ToProcessElement.solverEq` and `GoalState.internalizing`.
-/
def SolverExtension.markTerm (ext : SolverExtension σ) (e : Expr) : GoalM Unit := do
  let root ← getRootENode e
  let id := ext.id
  let rec go (sTerms : SolverTerms) : GoalM SolverTerms := do
    match sTerms with
    | .nil => return .next id e .nil
    | .next id' e' sTerms' =>
      if id == id' then
        if (← pure !root.heqProofs <||> hasSameTypeI e e') then
          modify fun s => { s with toProcess := s.toProcess.push <| .solverEq id e e' }
          return sTerms
        /-
        `e` and `e'` have different types. Keep searching for a representative with the type of `e`.
        If the types are definitionally equal only with `default` transparency, `e` becomes another
        representative, and the solver does not receive `e = e'`.
        -/
      else if id < id' then
        return .next id e sTerms
      let sTermsNew ← go sTerms'
      if isSameSolverTerms sTermsNew sTerms' then
        return sTerms
      else
        return .next id' e' sTermsNew
  let sTermsNew ← go root.sTerms
  unless isSameSolverTerms sTermsNew root.sTerms do
    setENode root.self { root with sTerms := sTermsNew }
    if root.heqProofs then
      forEachDiseqOfType (← getParents root.self) e (pushSolverDiseqOf id)
    else
      forEachDiseq (← getParents root.self) (pushSolverDiseqOf id)

/--
Returns `some t` if `t` is the solver term for `ext` associated with `e`.
If the equivalence class of `e` contains terms of different types, `t` is one of
the representatives of `ext`.
-/
def SolverExtension.getTerm (ext : SolverExtension σ) (e : ENode) : Option Expr :=
  go ext.id e.sTerms
where
  go (solverId : Nat) : SolverTerms → Option Expr
    | .nil => none
    | .next id t rest => if id == solverId then some t else go solverId rest

/--
Returns `true` if the root of `e`s equivalence class is already attached to a term
of the given solver.
-/
def SolverExtension.hasTermAtRoot (ext : SolverExtension σ) (e : Expr) : GoalM Bool := do
  return go ext.id (← getRootENode e).sTerms
where
  go (solverId : Nat) : SolverTerms → Bool
    | .nil => false
    | .next id _ rest => id == solverId || go solverId rest

private inductive PendingSolverPropagationsData where
  | nil
  | eq (solverId : Nat) (lhs rhs : Expr) (rest : PendingSolverPropagationsData)
  | diseqs (solverId : Nat) (ps : ParentSet) (rest : PendingSolverPropagationsData)
  /--
  Similar to `diseqs`, but `e` is a new representative of the solver in an equivalence class
  containing terms of different types. See `forEachDiseqOfType`.
  -/
  | diseqsOfType (solverId : Nat) (e : Expr) (ps : ParentSet) (rest : PendingSolverPropagationsData)

structure PendingSolverPropagations where private mk ::
  private data : PendingSolverPropagationsData

/--
Merges the solver terms of `lhsRoot` into `rhsRoot`, the root of the merged class.
`heqProofs := true` if the merged class contains heterogeneous equalities.
-/
def Solvers.mergeTerms (rhsRoot lhsRoot : ENode) (heqProofs : Bool) : GoalM PendingSolverPropagations := do
  let (sTerms, data) ← if heqProofs then goHEq else go rhsRoot.sTerms lhsRoot.sTerms
  unless sTerms matches .nil do
    -- We have to retrieve the node because other fields have been updated
    let rhsRoot ← getENode rhsRoot.self
    setENode rhsRoot.self { rhsRoot with sTerms }
  return { data }
where
  toPendingDiseqs (sTerms : SolverTerms) (ps : ParentSet) : PendingSolverPropagationsData :=
    match sTerms with
    | .nil => .nil
    | .next id _ sTerms => .diseqs id ps (toPendingDiseqs sTerms ps)

  go (rhsTerms : SolverTerms) (lhsTerms : SolverTerms) : GoalM (SolverTerms × PendingSolverPropagationsData) := do
    match rhsTerms, lhsTerms with
    | .nil,     .nil     => return (.nil, .nil)
    | .nil,     .next .. => return (lhsTerms, toPendingDiseqs lhsTerms (← getParents rhsRoot.self))
    | .next .., .nil     => return (rhsTerms, toPendingDiseqs rhsTerms (← getParents lhsRoot.self))
    | .next id₁ rhs rhsTerms, .next id₂ lhs lhsTerms =>
      if id₁ == id₂ then
        let (s, p) ← go rhsTerms lhsTerms
        return (.next id₁ rhs s, .eq id₁ lhs rhs p)
      else if id₁ < id₂ then
        let (s, p) ← go rhsTerms (.next id₂ lhs lhsTerms)
        return (.next id₁ rhs s, .diseqs id₁ (← getParents lhsRoot.self) p)
      else
        let (s, p) ← go (.next id₁ rhs rhsTerms) lhsTerms
        return (.next id₂ lhs s, .diseqs id₂ (← getParents rhsRoot.self) p)

  /-- Merges the representatives by solver and type. See `SolverTerms`. -/
  goHEq : GoalM (SolverTerms × PendingSolverPropagationsData) := do
    let (sTerms, p) ← goHEqLhs lhsRoot.sTerms rhsRoot.sTerms .nil
    return (sTerms, ← goHEqRhs rhsRoot.sTerms p)

  /--
  Adds each representative in `lhsTerms` to `sTerms` unless `rhsRoot` has a representative of
  the same solver and type. In this case, the solver learns that they are equal.
  -/
  goHEqLhs (lhsTerms sTerms : SolverTerms) (p : PendingSolverPropagationsData) : GoalM (SolverTerms × PendingSolverPropagationsData) := do
    match lhsTerms with
    | .nil => return (sTerms, p)
    | .next id lhs lhsTerms =>
      if let some rhs ← findSolverTerm? id lhs (checkType := true) rhsRoot.sTerms then
        goHEqLhs lhsTerms sTerms (.eq id lhs rhs p)
      else
        goHEqLhs lhsTerms (sTerms.insert id lhs) (.diseqsOfType id lhs (← getParents rhsRoot.self) p)

  /-- Representatives in `rhsTerms` without a representative of the same solver and type in `lhsRoot`. -/
  goHEqRhs (rhsTerms : SolverTerms) (p : PendingSolverPropagationsData) : GoalM PendingSolverPropagationsData := do
    match rhsTerms with
    | .nil => return p
    | .next id rhs rhsTerms =>
      if (← findSolverTerm? id rhs (checkType := true) lhsRoot.sTerms).isSome then
        goHEqRhs rhsTerms p
      else
        goHEqRhs rhsTerms (.diseqsOfType id rhs (← getParents lhsRoot.self) p)

def PendingSolverPropagations.propagate (p : PendingSolverPropagations) : GoalM Unit := do
  go p.data
where
  go (p : PendingSolverPropagationsData) : GoalM Unit := do
    match p with
    | .nil => return ()
    | .eq solverId lhs rhs rest =>
      (← solverExtensionsRef.get)[solverId]!.newEq lhs rhs
      go rest
    | .diseqs solverId parentSet rest =>
      forEachDiseq parentSet (propagateDiseqOf solverId)
      go rest
    | .diseqsOfType solverId e parentSet rest =>
      forEachDiseqOfType parentSet e (propagateDiseqOf solverId)
      go rest

def anchorPrefixToString (numDigits : Nat) (anchorPrefix : UInt64) : String :=
  let cs := Nat.toDigits 16 anchorPrefix.toNat
  let n := cs.length
  let zs := List.replicate (numDigits - n) '0'
  let cs := zs ++ cs
  String.ofList cs

def anchorToString (numDigits : Nat) (anchor : UInt64) : String :=
  anchorPrefixToString numDigits (anchor >>> (64 - 4*numDigits.toUInt64))

def AnchorRef.toString (anchorRef : AnchorRef) : String :=
  anchorPrefixToString anchorRef.numDigits anchorRef.anchorPrefix

instance : ToString AnchorRef where
  toString := AnchorRef.toString

/--
Returns activated `match`-declaration equations.
Recall that in tactics such as `instantiate only [...]`, `match`-declarations are always instantiated.
-/
def Goal.getActiveMatchEqTheorems (goal : Goal) : CoreM (Array EMatchTheorem) := do
  let k (thms : Array EMatchTheorem) (thm : EMatchTheorem) : CoreM (Array EMatchTheorem) := do
    if (← isMatchEqLikeDeclName thm.origin.key) then
      return thms.push thm
    else
      return thms
  let result ← goal.ematch.newThms.foldlM k #[]
  goal.ematch.thms.foldlM k result

end Lean.Meta.Grind
