/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller, Sebastian Graf
-/
module

prelude
public import Lean.Meta.Check
public import Lean.ReservedNameAction
public import Lean.AddDecl
public import Lean.Meta.Transform
public import Lean.Util.CollectFVars
public import Lean.Util.CollectMVars
import Lean.Meta.Sym.ExprPtr
import Init.While

public section

/-!
# Transforming nondependent `let`s into `have`s

A `let` expression `let x : t := v; b` is *nondependent* if `fun x : t => b` is type correct.
Nondependent `let`s are those that can be transformed into `have x := v; b`.
This module has a procedure that detects which `let`s are nondependent and does the transformation,
attempting to do so efficiently.

Dependence checking is approximated using the `withTrackingZetaDelta` technique:
given `let x := v; b`, we add a `x := v` declaration to the local context,
and then type check `b` with `withTrackingZetaDelta` enabled to record whether `x` is unfolded.
If `x` is not unfolded, then we know that `b` does not depend on `v`.
This is a conservative check, since `isDefEq` may unfold local definitions unnecessarily.

The module has its own type checker, which interleaves checking and transformation. It caches its
results by the term and the binders that the term can reach, so each such pair is checked once.

This type checker adds the declaration `x := v` when it enters `let x := v; b`, but it keeps `b` in
bound-variable form. Every other binder gets a declaration in the same way. A subterm of `b` is put
into free-variable form only when the checker infers its type or compares it with `isDefEq`. Thus
entering a binder does not traverse its body.

The checker checks a subterm only if the check can unfold a dependent `let`. In
`let x := 1; fun y : Nat => f y`, the type `Nat` of `y` cannot reach `x`, so the check of `f y` is
skipped. In `let x := 1; fun y : Fin x => f y`, the type of `y` can reach `x`, so the checker
checks `f y`.

A metavariable `?m` is created outside the `let`s that we visit, so its local context contains none
of their variables. Only a delayed assignment `?m #[x₁, …, xₙ] := ?p` can depend on such a `let`
variable `y`, when `y` reaches the argument for some `let` variable `xᵢ` of `?p`. Such a `y` remains
a `let`.

The traversal is very close to the one of `Sym.letToHave`, which differs as follows:
- It requires a maximally shared input and keeps the result maximally shared.
- It keys its caches by pointer, and compares terms by pointer before it calls `isDefEq`.
- It keeps every dependent `let` whose body contains a metavariable. This module keeps such a
  `let` only if its variable reaches a delayed assignment, as described above.
- Its cache keys are pointers. The cache keys of this module are a term and the innermost binder
  that the term references, so a term that occurs under different binders shares one entry.

The trace class `trace.Meta.letToHave` reports statistics.
-/

namespace Lean.Meta

namespace LetToHave

/-- Returns `true` if there are any `letE (nondep := false)` subexpressions. -/
private def hasDepLet (e : Expr) : Bool :=
  Option.isSome <| e.find? (· matches .letE (nondep := false) ..)

private structure Context where
  /--
  Whether a candidate, that is, a dependent `let` in scope, was not unfolded at the entry into the
  innermost binder. If `checking` is `true`, the subterms that are not clean are checked.
  -/
  checking : Bool := false
  /--
  The number of innermost binders that are not dependent `let`s and whose types cannot reach one.
  Checking a subterm whose loose bound variables all refer to these binders cannot unfold a
  dependent `let`.
  -/
  cleanSuffix : Nat := 0

/--
The key under which the result and the type of a term `e` are cached: `e` together with the scratch
free variable of a binder at or inside every binder that `e` can reach, or `none` if `e` reaches no
binder. The free variable determines all binders that `e` can reach, so equal keys imply equal
free-variable forms. In `fun a => (fun b => T) (fun c => T)`, where `T` references only `a`, both
occurrences of `T` have the key `(some a, T)`.
-/
private abbrev Key := Option FVarId × ExprStructEq

/--
An approximation of the loose bound variable indices of a term: the indices below `63`, exactly, as
the bit mask `low`, and a lower bound `high` of the indices from `63` on, which is `none` if there
are none. `minIndex` is at most the smallest index.
-/
private structure LooseBVars where
  low : UInt64 := 0
  high : Option Nat := none

/-- The indices of `f a`, from the indices of `f` and `a`. -/
private def LooseBVars.union (a b : LooseBVars) : LooseBVars :=
  { low := a.low ||| b.low, high := match a.high, b.high with
      | some i, some j => some (min i j) | i, none => i | none, j => j }

/-- The indices of `fun _ => b`, from the indices of `b`. -/
private def LooseBVars.shiftOut (a : LooseBVars) : LooseBVars :=
  { low := a.low >>> 1, high := a.high.map (· - 1) }

/-- A lower bound of the smallest index. -/
private def LooseBVars.minIndex (a : LooseBVars) : Nat :=
  let lowest := if a.low == 0 then none else some (a.low &&& (0 - a.low)).toNat.log2
  match lowest, a.high with
  | some i, some j => min i j | some i, none => i | none, some j => j | none, none => 0

private structure State where
  /--
  The scratch free variables of the enclosing binders, followed by `#0`: bvar `i` is
  `xs[xs.size - i - 2]`. With the final `#0`, `xs` instantiates the body of a binder.
  -/
  xs : Array Expr := #[.bvar 0]
  /-- Results of `visit`. -/
  visited : Std.HashMap Key Expr := {}
  /-- Types, in free-variable form. -/
  types : Std.HashMap Key Expr := {}
  /-- Results of `substEnv`. -/
  subst : Std.HashMap Key Expr := {}
  /-- Results of `hasDepLetM`. -/
  hasDepLetCache : Std.HashMap Sym.ExprPtr Bool := {}
  /-- Results of `looseBVars`. -/
  looseBVarsCache : Std.HashMap Sym.ExprPtr LooseBVars := {}
  /-- The scratch free variables of the dependent `let`s in scope, innermost last. -/
  candidates : Array FVarId := #[]
  /-- The candidates below this index are unfolded. -/
  unfoldedPrefix : Nat := 0
  /-- The number of transformed `let` expressions. -/
  numConverted : Nat := 0

private abbrev M := ReaderT Context (StateRefT State MetaM)

/-- The scratch free variable of the bound variable `i`. -/
private def bvarFVar (i : Nat) : M Expr := do
  let xs := (← get).xs
  return xs[xs.size - i - 2]!

/-- The loose bound variable indices of a term `e`, as `LooseBVars`, cached for every subterm. -/
private partial def looseBVars (e : Expr) : M LooseBVars := do
  if !e.hasLooseBVars then
    return {}
  match e with
  | .bvar i => return if i < 63 then { low := 1 <<< i.toUInt64 } else { high := some i }
  | .app f a => cached do return (← looseBVars f).union (← looseBVars a)
  | .lam _ t b _ | .forallE _ t b _ =>
    cached do return (← looseBVars t).union (← looseBVars b).shiftOut
  | .letE _ t v b _ =>
    cached do return ((← looseBVars t).union (← looseBVars v)).union (← looseBVars b).shiftOut
  | .mdata _ b | .proj _ _ b => cached do looseBVars b
  | _ => return {}
where
  cached (x : M LooseBVars) : M LooseBVars := do
    if let some r := (← get).looseBVarsCache[({ expr := e } : Sym.ExprPtr)]? then
      return r
    let r ← x
    modify fun s => { s with looseBVarsCache := s.looseBVarsCache.insert { expr := e } r }
    return r

/--
The key of `e`. A term with metavariables can reach every binder in scope, through delayed
assignments and beta-reduction, so its key uses the innermost binder.
-/
private def key (e : Expr) : M Key := do
  if e.hasExprMVar then
    if (← get).xs.size < 2 then return (none, e)
    return (some (← bvarFVar 0).fvarId!, e)
  if !e.hasLooseBVars then
    return (none, e)
  let i ← if e.looseBVarRange == 1 then pure 0 else pure (← looseBVars e).minIndex
  return (some (← bvarFVar i).fvarId!, e)

/-- `hasDepLet` with a cache for every subterm. -/
private partial def hasDepLetM (e : Expr) : M Bool := do
  if e.approxDepth ≤ 5 then
    return hasDepLet e
  match e with
  | .letE (nondep := false) .. => return true
  | .letE _ t v b true => cached do hasDepLetM t <||> hasDepLetM v <||> hasDepLetM b
  | .app f a => cached do hasDepLetM f <||> hasDepLetM a
  | .lam _ t b _ | .forallE _ t b _ => cached do hasDepLetM t <||> hasDepLetM b
  | .mdata _ b | .proj _ _ b => cached do hasDepLetM b
  | _ => return false
where
  cached (k : M Bool) : M Bool := do
    if let some r := (← get).hasDepLetCache[({ expr := e } : Sym.ExprPtr)]? then
      return r
    let r ← k
    modify fun s => { s with hasDepLetCache := s.hasDepLetCache.insert { expr := e } r }
    return r

/--
Puts `e` into free-variable form. The subterms outside binder bodies have their own cache entries,
so the nested values in `let x := (let y := v; y); x` are substituted once.
-/
private partial def substEnv (e : Expr) : M Expr := do
  if !e.hasLooseBVars then
    return e
  let k ← key e
  if let some r := (← get).subst[k]? then
    return r
  let xs := (← get).xs
  let r ← match e with
    | .app f a => pure <| e.updateApp! (← substEnv f) (← substEnv a)
    | .lam _ t b _ => pure <| e.updateLambdaE! (← substEnv t) (b.instantiateRev xs)
    | .forallE _ t b _ => pure <| e.updateForallE! (← substEnv t) (b.instantiateRev xs)
    | .letE _ t v b _ => pure <| e.updateLetE! (← substEnv t) (← substEnv v) (b.instantiateRev xs)
    | .mdata _ b => pure <| e.updateMData! (← substEnv b)
    | .proj _ _ b => pure <| e.updateProj! (← substEnv b)
    | _ => pure <| e.instantiateRevRange 0 (xs.size - 1) xs
  modify fun s => { s with subst := s.subst.insert k r }
  return r

/--
Returns `true` if a candidate is live, that is, not unfolded yet. An unfolded candidate remains
unfolded, so the search starts at `unfoldedPrefix`.
-/
private def anyLiveCandidate : M Bool := do
  let zetaDeltaFVarIds ← getZetaDeltaFVarIds
  let candidates := (← get).candidates
  let mut i := (← get).unfoldedPrefix
  while h : i < candidates.size do
    unless zetaDeltaFVarIds.contains candidates[i] do
      break
    i := i + 1
  modify fun s => { s with unfoldedPrefix := i }
  return i < candidates.size

/-- Checks `t =?= s`, where both terms are in free-variable form. -/
private def checkDefEq (t s : Expr) : M Unit := do
  unless (← isDefEq t s) do
    throwError "type mismatch{indentExpr t}\nis not definitionally equal to{indentExpr s}"

/-- Puts `type`, which is in free-variable form, into the form `.forallE ..`. -/
private def ensureForall (type : Expr) : M Expr := do
  if type.isForall then
    return type
  let type' ← whnf type
  unless type'.isForall do
    throwFunctionExpected type
  return type'

/-- Checks that `type`, which is in free-variable form, is a type. -/
private def checkType (type : Expr) : M Unit := do
  unless (← whnf (← inferType type)).isSort do
    throwTypeExpected type

/-- The type of `f a`, where `fnType` is the type of `f` in the form `.forallE ..`. -/
private def appType (fnType a : Expr) : M Expr := do
  let .forallE _ _ body _ := fnType | unreachable!
  if body.hasLooseBVars then return body.instantiate1 (← substEnv a) else return body

/-- Records `type`, in free-variable form, as the type of `e`. -/
private def cacheType (e type : Expr) : M Unit := do
  let k ← key e
  modify fun s => { s with types := s.types.insert k type }

/-- The type of `e`, which is in bound-variable form, if it is already known. -/
private def cachedType? (e : Expr) : M (Option Expr) := do
  match e with
  | .bvar idx => return ((← getLCtx).getFVar! (← bvarFVar idx)).type
  | _ => return (← get).types[← key e]?

/--
Returns `true` if checking `e` cannot unfold a dependent `let` in scope. A term with metavariables
can reach every binder in scope.
-/
@[inline] private def isClean (e : Expr) (ctx : Context) : Bool :=
  !e.hasExprMVar && e.looseBVarRange ≤ ctx.cleanSuffix

/--
Marks as unfolded the `let` variables that `e` reaches through free variables, their values and
their types. `e` is in free-variable form and can be used in an unknown manner, for example through
a metavariable.
-/
private def markReachableLets (e : Expr) : M Unit := do
  let mut visited : FVarIdSet := {}
  let mut worklist := #[e]
  while !worklist.isEmpty do
    let e ← instantiateMVars worklist.back!
    worklist := worklist.pop
    for fvarId in (collectFVars {} e).fvarIds do
      unless visited.contains fvarId do
        visited := visited.insert fvarId
        let decl ← fvarId.getDecl
        if let some v := decl.value? then
          addZetaDeltaFVarId fvarId
          worklist := worklist.push v
        worklist := worklist.push decl.type

/--
Marks the `let` variables in scope on which the application `?m args` of a metavariable depends.
`args` are in free-variable form.
-/
private def checkMVar (mvarId : MVarId) (args : Array Expr) : M Unit := do
  let some { fvars, mvarIdPending } ← getDelayedMVarAssignment? mvarId | return
  unless fvars.size ≤ args.size do
    -- `?m` gets its missing arguments later, for example by beta-reduction, from any binder.
    (← get).candidates.forM fun x => addZetaDeltaFVarId x
    return
  let pendingDecl ← mvarIdPending.getDecl
  for fvar in fvars, arg in args do
    if (pendingDecl.lctx.getFVar! fvar).isLet then
      markReachableLets arg

/--
Adds the scratch declaration `x : type`, or `x : type := v` if `value?` is `some (v, nondep)`, to
the local context and to `xs`, and runs `k x`. `type` and `v` are in free-variable form.
-/
private def withScratch (n : Name) (type : Expr) (value? : Option (Expr × Bool)) (k : Expr → M α) :
    M α := do
  let fvarId ← mkFreshFVarId
  let x := mkFVar fvarId
  let lctx ← getLCtx
  let lctx := match value? with
    | some (v, nondep) => lctx.mkLetDecl fvarId n type v nondep
    | none => lctx.mkLocalDecl fvarId n type
  modify fun s => { s with xs := s.xs.pop.push x |>.push (.bvar 0) }
  try withLCtx lctx {} (k x)
  finally modify fun s => { s with xs := s.xs.pop.pop.push (.bvar 0) }

/--
Enters a binder of the visited term with the domain `t` and its free-variable form `tf`, as
`withScratch`. A dependent `let` becomes a candidate. The binder is clean unless it is a candidate
or `t` can reach one. The value of a `have` is hidden in the local context, so only a dependent
`let` can leak its value.
-/
private def withVisitBinder (n : Name) (t tf : Expr) (value? : Option (Expr × Bool))
    (k : Expr → M α) : M α := do
  let isCandidate := value? matches some (_, false)
  let clean := !isCandidate && isClean t (← read)
  withScratch n tf value? fun x => do
    if isCandidate then
      modify fun s => { s with candidates := s.candidates.push x.fvarId! }
    try
      let checking ← if isCandidate then pure true else anyLiveCandidate
      withReader (fun ctx => { ctx with
          checking
          cleanSuffix := if clean then ctx.cleanSuffix + 1 else 0 }) do
        k x
    finally
      if isCandidate then
        modify fun s => { s with candidates := s.candidates.pop }
        modify fun s => { s with unfoldedPrefix := min s.unfoldedPrefix s.candidates.size }

/-- Checks that the binder domain `t` is a type. `tf` is the free-variable form of `t`. -/
private def checkDomain (t tf : Expr) : M Unit := do
  let ctx ← read
  if ctx.checking && !isClean t ctx then
    checkType tf

mutual

/--
Checks that `e` (in bound-variable form) has type `expected` (in free-variable form). A lambda is
checked binder by binder, without inferring its type.
-/
private partial def checkAgainst (e expected : Expr) : M Unit := do
  match e with
  | .lam n t b _ =>
    let .forallE _ d body _ ← ensureForall expected | unreachable!
    let tf ← substEnv t
    checkDefEq tf d
    withScratch n tf none fun x => checkAgainst b (body.instantiate1 x)
  | _ => checkDefEq (← inferTypeBV e) expected

/-- Checks that the type of `a` is the domain of the type of `f`, and returns the type of `f a`. -/
private partial def checkApp (f a : Expr) : M Expr := do
  let fnType ← ensureForall (← inferTypeBV f)
  let .forallE _ d _ _ := fnType | unreachable!
  if a.hasLooseBVars || d.hasFVar then
    checkAgainst a d
  appType fnType a

/-- The type, in free-variable form, of `e`, which is in bound-variable form. -/
private partial def inferTypeBV (e : Expr) : M Expr := do
  if let some type ← cachedType? e then
    return type
  let type ← if !e.hasLooseBVars then inferType e else match e with
    | .mdata _ b => inferTypeBV b
    | .app f a => do appType (← ensureForall (← inferTypeBV f)) a
    | .lam .. | .letE .. => telescopeType e #[]
    | _ => do inferType (← substEnv e)
  cacheType e type
  return type

/--
The type of the telescope of `fun`s and `let`s `e` (in bound-variable form) under the scratch free
variables `ys` of the binders entered so far.
-/
private partial def telescopeType (e : Expr) (ys : Array Expr) : M Expr := do
  match e with
  | .lam n t b _ => withScratch n (← substEnv t) none fun y => telescopeType b (ys.push y)
  | .letE n t v b nondep =>
    withScratch n (← substEnv t) (some (← substEnv v, nondep)) fun y => telescopeType b (ys.push y)
  | _ => mkForallFVars ys (← inferTypeBV e) (generalizeNondepLet := false)

end

mutual

/--
Transforms the `let`s of `e`, which is in bound-variable form, and checks the subterms of `e` that
can unfold a dependent `let`.
-/
private partial def visit (e : Expr) : M Expr := do
  match e with
  | .bvar .. | .fvar .. | .sort .. | .const .. | .lit .. => return e
  | .mvar mvarId =>
    if (← read).checking then checkMVar mvarId #[]
    return e
  | _ =>
    let ctx ← read
    if !ctx.checking || isClean e ctx then
      unless (← hasDepLetM e) do
        return e
    else if e.hasExprMVar then
      if let .mvar mvarId := e.getAppFn then
        checkMVar mvarId (← e.getAppArgs.mapM substEnv)
    let k ← key e
    if let some r := (← get).visited[k]? then
      return r
    let r ← if k.1.isNone then visitClosed e else visitCore e
    modify fun s => { s with visited := s.visited.insert k r }
    return r

/--
Visits a closed term, whose result does not depend on the enclosing binders. The dependent `let`s in
scope are hidden, since no check inside the closed term can unfold them.
-/
private partial def visitClosed (e : Expr) : M Expr := do
  let (candidates, unfoldedPrefix) ← modifyGet fun s =>
    ((s.candidates, s.unfoldedPrefix), { s with candidates := #[], unfoldedPrefix := 0 })
  try withReader (fun _ => {}) do visitCore e
  finally modify fun s => { s with candidates, unfoldedPrefix }

/-- Visits the binder domain `t` and returns the result together with its free-variable form. -/
private partial def visitDomain (t : Expr) : M (Expr × Expr) := do
  let t' ← visit t
  let tf ← substEnv t'
  checkDomain t tf
  return (t', tf)

private partial def visitCore (e : Expr) : M Expr := do
  match e with
  | .app .. => visitApp e
  | .mdata _ b => return e.updateMData! (← visit b)
  | .proj _ _ b =>
    let r := e.updateProj! (← visit b)
    let ctx ← read
    if ctx.checking && !isClean b ctx then
      discard <| inferType (← substEnv e)
    return r
  | .lam n t b _ =>
    let (t', tf) ← visitDomain t
    withVisitBinder n t tf none fun _ => return e.updateLambdaE! t' (← visit b)
  | .forallE .. => visitForall e
  | .letE n t v b nondep =>
    let (t', tf) ← visitDomain t
    let v' ← visit v
    let ctx ← read
    if ctx.checking && (!isClean t ctx || !isClean v ctx) then
      checkAgainst v tf
    let k ← key e
    withVisitBinder n t tf (some (← substEnv v', nondep)) fun x => do
      let b' ← visit b
      if ctx.checking then
        if let some type ← cachedType? b then
          unless type.containsFVar x.fvarId! do
            modify fun s => { s with types := s.types.insert k type }
      let convert := !nondep && !(← getZetaDeltaFVarIds).contains x.fvarId!
      if convert then
        modify fun s => { s with numConverted := s.numConverted + 1 }
      return e.updateLet! t' v' b' (nondep || convert)
  | _ => unreachable!

/--
Visits the application `e`. `visit` checks the metavariable head of `e` together with its arguments,
so this function does not visit that head on its own.
-/
private partial def visitApp (e : Expr) : M Expr := do
  let .app f a := e | unreachable!
  let f' ← if f.isMVar then pure f
    else if f.hasExprMVar && f.getAppFn.isMVar then visitApp f
    else visit f
  let r := e.updateApp! f' (← visit a)
  let ctx ← read
  if ctx.checking && !isClean e ctx then
    cacheType e (← checkApp f a)
  return r

/-- Visits a `∀`-telescope, and checks that its domains and its body are types. -/
private partial def visitForall (e : Expr) : M Expr := do
  match e with
  | .forallE n t b _ =>
    let (t', tf) ← visitDomain t
    withVisitBinder n t tf none fun _ => return e.updateForallE! t' (← visitForall b)
  | _ =>
    let r ← visit e
    let ctx ← read
    if ctx.checking && !isClean e ctx then
      checkType (← substEnv r)
    return r

end

private def main (e : Expr) : MetaM Expr := do
  Prod.fst <$> withTraceNode `Meta.letToHave (fun
      | .ok (_, msg) => pure msg
      | .error ex => pure ex.toMessageData) do
    if e.hasLooseBVars then
      throwError "unexpected loose bound variable in{indentExpr e}"
    if hasDepLet e then
      withTrackingZetaDelta <|
      withTransparency TransparencyMode.all <|
      withInferTypeConfig do
        let (r, s) ← visit e |>.run {} |>.run {}
        if s.numConverted == 0 then
          trace[Meta.letToHave] "result: (no change)"
        else
          trace[Meta.letToHave] "result:{indentExpr r}"
        return (r, m!"transformed {s.numConverted} `let` expressions into `have` expressions")
    else
      return (e, "no `let` expressions")

end LetToHave

/--
Transforms nondependent `let` expressions into `have` expressions. `e` must be type correct.
The `Meta.letToHave` trace class logs errors and messages.
-/
def letToHave (e : Expr) : MetaM Expr := do
  profileitM Exception "let-to-have transformation" (← getOptions) do
    let e ← instantiateMVars e
    withoutExporting <| LetToHave.main e

builtin_initialize
  registerTraceClass `Meta.letToHave

end Lean.Meta
