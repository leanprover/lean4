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

We do not use `Lean.Meta.check` directly. A naive algorithm would be to do `Meta.check (b.instantiate1 x)`
for each `let` body, which would involve rechecking subexpressions multiple times when there are nested `let`s,
and furthermore we do not need to fully typecheck the body when evaluating dependence.
Instead, we re-implement a type checking algorithm here to be able to interleave checking and transformation.

The trace class `trace.Meta.letToHave` reports statistics.

A `let` remains a `let` if its variable can reach the value of a delayed-assigned metavariable.
See `checkMVar`.

Optimizations, present and future:
- We can avoid doing the transformation if the expression has no `let`s.
- We can also avoid doing the transformation to `let`-free subexpressions that are not inside a `let`,
  however checking for `let`s is O(n), so we only try this for expressions with a small `approxDepth`.
  (We can consider precomputing this somehow.)
  - The cache is currently responsible for the check.
- A dependent `let` in scope is a *candidate*. A binder is *clean* if it is not a candidate and its
  type cannot reach a candidate. We check a subterm only if one of its loose bound variables refers
  to a binder that is not clean, and only while some candidate in scope is not unfolded. In
  ```
  let x : Type := Nat; let y : Nat := 1; (fun a : x => a) ((fun c : Nat => c) y)
  ```
  `x` and `y` are candidates, `a` is not clean because its type is `x`, and `c` is clean.
  - We check the application of `fun a : x => a`. Its argument has the type `Nat`, and the
    comparison of `Nat` with the domain `x` unfolds `x`. Thus `x` remains a `let`.
  - We check the application `(fun c : Nat => c) y`, because `y` is a candidate. The type of `y` is
    `Nat`, which equals the domain `Nat` without an unfolding.
  - We skip the body `c` of `fun c : Nat => c`, because `c` is clean.
  - No check unfolds `y`, so `y` becomes a `have`.
- We keep bodies in bound-variable form and add a declaration to the local context for each binder
  that we enter. A subterm is put into free-variable form only for `inferType` and `isDefEq`.
- We cache results, types and free-variable forms by the subterm and the innermost binder that it
  references, so a subterm that occurs under several binders that it does not reference is
  processed once. In `let x := 0; T₁` with `Tₖ = let z := (let y := 0; Tₖ₊₁); z` and `Tₙ = x`, we
  enter each `let z` with the declaration `z := v`, where `v` is the free-variable form of
  `let y := 0; Tₖ₊₁`. This `v` contains the free-variable forms of all `Tⱼ` with `j > k`. Each `Tⱼ`
  references only `x`, so its free-variable form is cached under `x` and computed once.
- We try to reuse Exprs to promote subexpression sharing.
- We might consider not transforming lets to haves if we are in a proof that is not inside a `let`.
  For now we assume `abstractNestedProofs` has already been applied.

The traversal is close to the one of `Sym.letToHave`, which differs as follows:
- It requires a maximally shared input and keeps the result maximally shared.
- It keys its caches by pointer, and compares terms by pointer before it calls `isDefEq`.
- It keeps every dependent `let` whose body contains a metavariable.
-/

namespace Lean.Meta

namespace LetToHave

/--
Returns `true` if there are any `letE (nondep := false)` subexpressions.
If true, then we must be sure to visit the subexpression.
If false, then we might still need to visit the subexpression,
but if we are not currently under any nondependent lets it is safe to skip it.
-/
private def hasDepLet (e : Expr) : Bool :=
  Option.isSome <| e.find? (· matches .letE (nondep := false) ..)

private structure Context where
  /--
  `true` if a candidate in scope was live when the traversal entered the innermost binder. A
  candidate is *live* if no check unfolded it. The traversal checks a term only if `checking` is
  `true` and the term is not clean.
  -/
  checking : Bool := false
  /-- The number of innermost binders that are clean. -/
  cleanSuffix : Nat := 0

/--
The key under which the result and the type of a term `e` are cached: `e` together with the scratch
free variable of the innermost binder that `e` references, or the anonymous free variable if `e`
references no binder. The free variable determines all binders that `e` can reach, so equal keys
imply equal free-variable forms. In `fun a => (fun b => T) (fun c => T)`, where `T`
references only `a`, both occurrences of `T` have the key `(a, T)`.
-/
private abbrev Key := FVarId × ExprStructEq

/--
The loose bound variable indices of a term, as the set bits of `bits`. The body of
`fun y => Nat.add y x`, where `x` is `#1`, has the indices `0b11`, and the `fun` has `0b1`.
-/
private structure LooseBVars where
  bits : Nat := 0

/-- The indices of `f a`, from the indices of `f` and `a`. -/
private def LooseBVars.union (a b : LooseBVars) : LooseBVars :=
  ⟨a.bits ||| b.bits⟩

/-- The indices of `fun _ => b`, from the indices of `b`. -/
private def LooseBVars.shiftOut (a : LooseBVars) : LooseBVars :=
  ⟨a.bits >>> 1⟩

/-- The smallest index that is at least `d`, if any. -/
private def LooseBVars.minIndexFrom (a : LooseBVars) (d : Nat) : Option Nat :=
  let x := a.bits >>> d
  if x == 0 then none else some (d + (x &&& (x ^^^ (x - 1))).log2)

private structure State where
  /-- The scratch free variables of the enclosing binders: bvar `i` is `xs[xs.size - i - 1]`. -/
  xs : Array Expr := #[]
  /-- The scratch free variable of each binder term, by the key of the term. -/
  scratch : Std.HashMap Key FVarId := {}
  /-- The results of `visit`, by the key of the term. -/
  visited : Std.HashMap Key Expr := {}
  /-- The types of terms in bound-variable form, in free-variable form, by the key of the term. -/
  types : Std.HashMap Key Expr := {}
  /-- The results of `substEnvUnder`, by the cache key that it describes. -/
  subst : Std.HashMap (FVarId × Nat × ExprStructEq) Expr := {}
  /-- The results of `hasDepLetM`, by pointer. -/
  hasDepLetCache : Std.HashMap Sym.ExprPtr Bool := {}
  /-- The results of `looseBVars`, by pointer. -/
  looseBVarsCache : Std.HashMap Sym.ExprPtr LooseBVars := {}
  /-- The scratch free variables of the dependent `let`s in scope, innermost last. -/
  candidates : Array FVarId := #[]
  /-- The candidates below this index are unfolded. -/
  unfoldedPrefix : Nat := 0
  /-- The free variables that `markReachableLets` reached. -/
  reached : FVarIdSet := {}
  /-- The number of transformed `let` expressions. -/
  numConverted : Nat := 0

private abbrev M := ReaderT Context (StateRefT State MetaM)

/-- The scratch free variable of the bound variable `i`. -/
private def bvarFVar (i : Nat) : M Expr := do
  let xs := (← get).xs
  return xs[xs.size - i - 1]!

/-- The loose bound variable indices of `e`. -/
private partial def looseBVars (e : Expr) : M LooseBVars := do
  if !e.hasLooseBVars then
    return {}
  match e with
  | .bvar i => return ⟨1 <<< i⟩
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

/-- The `Key` of `e`, which is in bound-variable form. -/
private def key (e : Expr) : M Key := do
  if !e.hasLooseBVars then
    return (⟨.anonymous⟩, e)
  let i ← if e.looseBVarRange == 1 then pure 0 else pure (((← looseBVars e).minIndexFrom 0).getD 0)
  return ((← bvarFVar i).fvarId!, e)

/-- `hasDepLet e`, with the results for the subterms of `e` cached. -/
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
Puts `e` into free-variable form under `d` binders of `e`: replaces each loose bound variable `#i`
with `i ≥ d` by the scratch free variable of `#(i - d)`. The result is cached under `e`, the
smallest such index `m`, and the scratch free variable of `#(m - d)`. In
`fun x => f (fun y z => T) (fun w z => T)`, where `T` references only `z` and `x`, both occurrences
of `T` are substituted under `d = 1` with the cache key `(x, 2, T)`.
-/
private partial def substEnvUnder (e : Expr) (d : Nat) : M Expr := do
  if e.looseBVarRange ≤ d then
    return e
  if let .bvar i := e then
    return ← bvarFVar (i - d)
  if d == 0 && e.approxDepth ≤ 2 then
    -- A small term is cheaper to substitute than to cache.
    return e.instantiateRev (← get).xs
  let m ← if e.looseBVarRange == d + 1 then pure d
    else pure (((← looseBVars e).minIndexFrom d).getD d)
  let k := ((← bvarFVar (m - d)).fvarId!, m, (e : ExprStructEq))
  if let some r := (← get).subst[k]? then
    return r
  let r ← match e with
    | .app f a => pure <| e.updateApp! (← substEnvUnder f d) (← substEnvUnder a d)
    | .lam _ t b _ => pure <| e.updateLambdaE! (← substEnvUnder t d) (← substEnvUnder b (d + 1))
    | .forallE _ t b _ => pure <| e.updateForallE! (← substEnvUnder t d) (← substEnvUnder b (d + 1))
    | .letE _ t v b _ =>
      pure <| e.updateLetE! (← substEnvUnder t d) (← substEnvUnder v d) (← substEnvUnder b (d + 1))
    | .mdata _ b => pure <| e.updateMData! (← substEnvUnder b d)
    | .proj _ _ b => pure <| e.updateProj! (← substEnvUnder b d)
    | _ => unreachable!
  modify fun s => { s with subst := s.subst.insert k r }
  return r

/-- Puts `e` into free-variable form. -/
private def substEnv (e : Expr) : M Expr :=
  substEnvUnder e 0

/--
Returns `true` if a candidate in scope is live. Sets `unfoldedPrefix` to the index of the outermost
live candidate.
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

/-- Puts `type`, which is in free-variable form, into the form `.forallE ..`, or throws. -/
private def ensureForall (type : Expr) : M Expr := do
  if type.isForall then
    return type
  let type' ← whnf type
  unless type'.isForall do
    throwFunctionExpected type
  return type'

/-- The type of `f a`, where `fnType` is the type of `f` in the form `.forallE ..`. -/
private def appType (fnType a : Expr) : M Expr := do
  let .forallE _ _ body _ := fnType | unreachable!
  if body.hasLooseBVars then return body.instantiate1 (← substEnv a) else return body

/-- Records `type`, in free-variable form, as the type of `e`. -/
private def cacheType (e type : Expr) : M Unit := do
  let k ← key e
  modify fun s => { s with types := s.types.insert k type }

/-- Returns `true` if `e` is *clean*, that is, each loose bound variable of `e` refers to a clean
binder. -/
@[inline] private def isClean (e : Expr) (ctx : Context) : Bool :=
  e.looseBVarRange ≤ ctx.cleanSuffix

/--
Marks as unfolded each `let` variable that `e` reaches through free variables, `let` values and
types. `e` is in free-variable form.
-/
private def markReachableLets (e : Expr) : M Unit := do
  let mut visited := (← get).reached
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
  modify fun s => { s with reached := visited }

/--
Marks as unfolded the `let` variables that the application `?m args` can depend on. A metavariable
`?m` of the input has no `let` variable of the input in its local context. If `?m` has the delayed
assignment `?m #[w₁, …, wₙ] := ?p`, the value of `?p` can use the value of `wᵢ` if `wᵢ` is a `let`
variable. The function marks each `let` variable that reaches `args[i]` for such a `wᵢ`. In
`let y := 0; ?m y`, where `w₁` is a `let` variable of `?p`, `y` remains a `let`. If `w₁` is a local
hypothesis of `?p`, `y` can become a `have`. `args` are in free-variable form.
-/
private def checkMVar (mvarId : MVarId) (args : Array Expr) : M Unit := do
  let some { fvars, mvarIdPending } ← getDelayedMVarAssignment? mvarId | return
  let pendingDecl ← mvarIdPending.getDecl
  for fvar in fvars, arg in args do
    if (pendingDecl.lctx.getFVar! fvar).isLet then
      markReachableLets arg

/--
Enters the binder of the term `e`, which has the key `key`: adds the scratch declaration `x : type`,
or `x : type := v` if `value?` is `some (v, nondep)`, to the local context and to `xs`, and runs
`k x`. `type` and `v` are in free-variable form. Each key gets one scratch free variable, so the
type inference and the visit of `e` share their cache entries.
-/
private def withScratch (key : Key) (n : Name) (type : Expr) (value? : Option (Expr × Bool))
    (k : Expr → M α) : M α := do
  let fvarId ← match (← get).scratch[key]? with
    | some fvarId => pure fvarId
    | none => do
      let fvarId ← mkFreshFVarId
      modify fun s => { s with scratch := s.scratch.insert key fvarId }
      pure fvarId
  let x := mkFVar fvarId
  let lctx ← getLCtx
  let lctx := match value? with
    | some (v, nondep) => lctx.mkLetDecl fvarId n type v nondep
    | none => lctx.mkLocalDecl fvarId n type
  modify fun s => { s with xs := s.xs.push x }
  let r ← withLCtx lctx {} (k x)
  modify fun s => { s with xs := s.xs.pop }
  return r

/--
Enters a binder of the visited term with the domain `t` and its free-variable form `tf`, as
`withScratch`. A dependent `let` becomes a candidate. The binder is clean if it is not a candidate
and `t` is clean.
-/
private def withVisitBinder (key : Key) (n : Name) (t tf : Expr) (value? : Option (Expr × Bool))
    (k : Expr → M α) : M α := do
  let isCandidate := value? matches some (_, false)
  let clean := !isCandidate && isClean t (← read)
  withScratch key n tf value? fun x => do
    if isCandidate then
      modify fun s => { s with candidates := s.candidates.push x.fvarId! }
    let checking ← if isCandidate then pure true else anyLiveCandidate
    let r ← withReader (fun ctx => { ctx with
        checking
        cleanSuffix := if clean then ctx.cleanSuffix + 1 else 0 }) do
      k x
    if isCandidate then
      modify fun s => { s with candidates := s.candidates.pop }
      modify fun s => { s with unfoldedPrefix := min s.unfoldedPrefix s.candidates.size }
    return r

mutual

/--
Checks that `e`, which is in bound-variable form, has the type `expected.instantiateRev ys`. The
loose bound variables of `expected` refer to `ys`. A lambda `e` is checked binder by binder against
the binders of `expected`.
-/
private partial def checkAgainst (e expected : Expr) (ys : Array Expr := #[]) : M Unit := do
  match e with
  | .lam n t b _ =>
    let (expected, ys) ← if expected.isForall then pure (expected, ys)
      else pure (← ensureForall (expected.instantiateRev ys), #[])
    let .forallE _ d body _ := expected | unreachable!
    let tf ← substEnv t
    checkDefEq tf (d.instantiateRev ys)
    withScratch (← key e) n tf none fun x => checkAgainst b body (ys.push x)
  | _ => checkDefEq (← inferTypeBV e) (expected.instantiateRev ys)

/-- Checks that the type of `a` is the domain of the type of `f`, and returns the type of `f a`. -/
private partial def checkApp (f a : Expr) : M Expr := do
  let fnType ← ensureForall (← inferTypeBV f)
  let .forallE _ d _ _ := fnType | unreachable!
  if a.hasLooseBVars || d.hasFVar then
    checkAgainst a d
  appType fnType a

/-- The type, in free-variable form, of `e`, which is in bound-variable form. -/
private partial def inferTypeBV (e : Expr) : M Expr := do
  if let .bvar idx := e then
    return ((← getLCtx).getFVar! (← bvarFVar idx)).type
  if let some type := (← get).types[← key e]? then
    return type
  let type ← if !e.hasLooseBVars then inferType e else match e with
    | .mdata _ b => inferTypeBV b
    | .app f a => do appType (← ensureForall (← inferTypeBV f)) a
    | .lam .. | .letE .. => telescopeType e #[]
    | .forallE n t b _ => do
      let u ← sortLevel t
      withScratch (← key e) n (← substEnv t) none fun _ =>
        return mkSort (mkLevelIMax' u (← sortLevel b))
    | _ => do inferType (← substEnv e)
  cacheType e type
  return type

/-- The universe level of the type `e`, which is in bound-variable form. -/
private partial def sortLevel (e : Expr) : M Level := do
  let .sort u ← whnf (← inferTypeBV e) | throwTypeExpected (← substEnv e)
  return u

/-- Checks that `t`, which is in bound-variable form, is a type, if `checking` is `true` and `t` is
not clean. -/
private partial def checkType (t : Expr) : M Unit := do
  let ctx ← read
  if ctx.checking && !isClean t ctx then
    discard <| sortLevel t

/--
The type of `ys` followed by the telescope of `fun`s and `let`s `e`, which is in bound-variable
form. `ys` are the scratch free variables of the outer binders of this telescope.
-/
private partial def telescopeType (e : Expr) (ys : Array Expr) : M Expr := do
  match e with
  | .lam n t b _ => withScratch (← key e) n (← substEnv t) none fun y => telescopeType b (ys.push y)
  | .letE n t v b nondep =>
    withScratch (← key e) n (← substEnv t) (some (← substEnv v, nondep)) fun y =>
      telescopeType b (ys.push y)
  | _ => mkForallFVars ys (← inferTypeBV e) (generalizeNondepLet := false)

end

mutual

/--
Transforms the nondependent `let`s of `e`, which is in bound-variable form, and checks the subterms
of `e` that are not clean, if `checking` is `true`. If `mvarHead?` is `some b`, then `b` is `true`
exactly if the head of `e` is a metavariable.
-/
private partial def visit (e : Expr) (mvarHead? : Option Bool := none) : M Expr := do
  match e with
  | .bvar .. | .fvar .. | .sort .. | .const .. | .lit .. => return e
  | .mvar .. => return e
  | _ =>
    let ctx ← read
    let check := ctx.checking && !isClean e ctx
    unless check do
      unless (← hasDepLetM e) do
        return e
    let k ← key e
    if let some r := (← get).visited[k]? then
      return r
    let mvarHead := mvarHead?.getD (e.hasExprMVar && e.getAppFn.isMVar)
    if check && mvarHead then
      checkMVar e.getAppFn.mvarId! (← e.getAppArgs.mapM substEnv)
    let r ← visitCore e k mvarHead
    modify fun s => { s with visited := s.visited.insert k r }
    return r

/-- Visits the binder domain `t`, checks that `t` is a type, and returns the result of the visit
together with its free-variable form. -/
private partial def visitDomain (t : Expr) : M (Expr × Expr) := do
  let t' ← visit t
  checkType t
  return (t', ← substEnv t')

/-- Visits `e`, which has the key `k`. `mvarHead` is `true` exactly if the head of `e` is a
metavariable. -/
private partial def visitCore (e : Expr) (k : Key) (mvarHead : Bool) : M Expr := do
  match e with
  | .app .. => visitApp e mvarHead
  | .mdata _ b => return e.updateMData! (← visit b)
  | .proj _ _ b =>
    let r := e.updateProj! (← visit b)
    let ctx ← read
    if ctx.checking && !isClean b ctx then
      discard <| inferType (← substEnv e)
    return r
  | .lam n t b _ =>
    let (t', tf) ← visitDomain t
    withVisitBinder k n t tf none fun _ => return e.updateLambdaE! t' (← visit b)
  | .forallE n t b _ =>
    let (t', tf) ← visitDomain t
    withVisitBinder k n t tf none fun _ => do
      let b' ← visit b
      unless b.isForall do
        checkType b
      return e.updateForallE! t' b'
  | .letE n t v b nondep =>
    let (t', tf) ← visitDomain t
    let v' ← visit v
    let ctx ← read
    if ctx.checking && (!isClean t ctx || !isClean v ctx) then
      checkAgainst v tf
    withVisitBinder k n t tf (some (← substEnv v', nondep)) fun x => do
      let b' ← visit b
      let convert := !nondep && !(← getZetaDeltaFVarIds).contains x.fvarId!
      if convert then
        modify fun s => { s with numConverted := s.numConverted + 1 }
      return e.updateLet! t' v' b' (nondep || convert)
  | _ => unreachable!

/--
Visits the application `e`. If `mvarHead` is `true`, the head of `e` is a metavariable, which
`visit` checked together with its arguments. Then the result has the same head as `e`.
-/
private partial def visitApp (e : Expr) (mvarHead : Bool) : M Expr := do
  let .app f a := e | unreachable!
  let f' ← if !mvarHead then visit f (some false) else if f.isMVar then pure f else visitApp f true
  let r := e.updateApp! f' (← visit a)
  let ctx ← read
  if ctx.checking && !isClean e ctx then
    cacheType e (← checkApp f a)
  return r

end

/--
Returns `true` if `e` has a delayed-assigned metavariable `?m` with fewer arguments than the
variables of its delayed assignment. A beta-reduction can pass any `let` variable to `?m`, as `y` in
`(fun g => let y := v; g y) (?m a)`.
-/
private partial def hasUnderAppliedMVar (e : Expr) :
    StateRefT (Std.HashSet Sym.ExprPtr) MetaM Bool := do
  if !e.hasExprMVar || (← get).contains { expr := e } then
    return false
  modify (·.insert { expr := e })
  e.withApp fun f args => do
    if let .mvar mvarId := f then
      if let some { fvars, .. } ← getDelayedMVarAssignment? mvarId then
        if args.size < fvars.size then
          return true
    if ← args.anyM hasUnderAppliedMVar then
      return true
    match f with
    | .lam _ t b _ | .forallE _ t b _ => hasUnderAppliedMVar t <||> hasUnderAppliedMVar b
    | .letE _ t v b _ => hasUnderAppliedMVar t <||> hasUnderAppliedMVar v <||> hasUnderAppliedMVar b
    | .mdata _ b | .proj _ _ b => hasUnderAppliedMVar b
    | _ => return false

private def main (e : Expr) : MetaM Expr := do
  Prod.fst <$> withTraceNode `Meta.letToHave (fun
      | .ok (_, msg) => pure msg
      | .error ex => pure ex.toMessageData) do
    if e.hasLooseBVars then
      throwError "unexpected loose bound variable in{indentExpr e}"
    if !hasDepLet e then
      return (e, m!"no `let` expressions")
    if ← (hasUnderAppliedMVar e).run' {} then
      return (e, m!"a delayed-assigned metavariable has missing arguments")
    withTrackingZetaDelta <| withTransparency TransparencyMode.all <| withInferTypeConfig do
      let (r, s) ← visit e |>.run {} |>.run {}
      if s.numConverted == 0 then
        trace[Meta.letToHave] "result: (no change)"
      else
        trace[Meta.letToHave] "result:{indentExpr r}"
      return (r, m!"transformed {s.numConverted} `let` expressions into `have` expressions")

end LetToHave

/--
Transforms nondependent `let` expressions into `have` expressions.
If `e` is not type correct, returns `e`.
If an application of a delayed-assigned metavariable in `e` has fewer arguments than its delayed
assignment has variables, returns `e`.
The `Meta.letToHave` trace class logs errors and messages.
-/
def letToHave (e : Expr) : MetaM Expr := do
  profileitM Exception "let-to-have transformation" (← getOptions) do
    let e ← instantiateMVars e
    withoutExporting <| LetToHave.main e

builtin_initialize
  registerTraceClass `Meta.letToHave

end Lean.Meta
