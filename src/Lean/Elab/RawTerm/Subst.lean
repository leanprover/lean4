/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Expr
import Init.While

/-!
Substitution on terms with heavy sharing, for the raw term parser and delaborator.

`Expr.instantiate` lifts the substituted value separately at every occurrence of the bound
variable it replaces, so substituting an open value into a term that uses it many times copies it
many times. Here, a value is lifted at most once per binder offset, and lifting is memoized across
calls in a `LiftCache`, so that lifted copies of terms that share subterms share them as well.
Caches are keyed by pointer: callers keep the inputs alive while the cache is in use.
-/

public section

namespace Lean.Elab.RawTerm

private unsafe def exprPtrImpl (e : Expr) : USize := ptrAddrUnsafe e
/-- The address of `e`, as a key for memoization by pointer. -/
@[implemented_by exprPtrImpl] opaque exprPtr (e : Expr) : USize

/-- A call of `liftMemo`. -/
structure LiftKey where
  /-- the input, by pointer -/
  ptr : USize
  cutoff : Nat
  amount : Nat
  deriving BEq, Hashable

/-- Memoized results of `liftMemo`. -/
structure LiftCache where
  map : Std.HashMap LiftKey Expr := {}
  /-- the inputs of the entries in `map`, so that their addresses are not reused -/
  keep : Array Expr := #[]

/-- `e.liftLooseBVars s d`, memoized in the cache. -/
partial def liftMemo (e : Expr) (d : Nat) (s : Nat := 0) : StateM LiftCache Expr :=
  if d == 0 then pure e else go e s
where
  go (e : Expr) (s : Nat) : StateM LiftCache Expr := do
    if e.looseBVarRange ≤ s then return e
    let key : LiftKey := { ptr := exprPtr e, cutoff := s, amount := d }
    if let some r := (← get).map[key]? then return r
    let r ← match e with
      | .bvar i => pure (mkBVar (i + d))
      | .app f a => do pure (e.updateApp! (← go f s) (← go a s))
      | .lam _ t b _ => do pure (e.updateLambdaE! (← go t s) (← go b (s + 1)))
      | .forallE _ t b _ => do pure (e.updateForallE! (← go t s) (← go b (s + 1)))
      | .letE _ t v b _ => do pure (e.updateLetE! (← go t s) (← go v s) (← go b (s + 1)))
      | .mdata _ b => do pure (e.updateMData! (← go b s))
      | .proj _ _ b => do pure (e.updateProj! (← go b s))
      | _ => pure e
    modify fun c => { map := c.map.insert key r, keep := c.keep.push e }
    return r

mutual

/-- Like `b.instantiateRev subst`: the loose bound variable `#i` becomes `subst[n-1-i]` for
`i < n = subst.size`, and `#(i-n)` otherwise. Each value is lifted at most once per binder
offset. With `betaHead`, applications whose head becomes a `fun` are beta-reduced (like
`instantiateBetaRevRange`). -/
partial def instantiateRevMemo (b : Expr) (subst : Array Expr) (betaHead := false) :
    StateM LiftCache Expr :=
  return (← (go b 0).run {}).1
where
  go (e : Expr) (off : Nat) : StateT (Std.HashMap (USize × Nat) Expr) (StateM LiftCache) Expr := do
    if e.looseBVarRange ≤ off then return e
    let key := (exprPtr e, off)
    if let some r := (← get)[key]? then return r
    let n := subst.size
    let r ← match e with
      | .bvar i =>
        if i - off < n then liftMemo subst[n - 1 - (i - off)]! off else pure (mkBVar (i - n))
      | .app f a => do
        let mut r? := none
        if betaHead then
          if let .bvar i := e.getAppFn then
            if i ≥ off && i - off < n then
              let h ← go e.getAppFn off
              if h.isLambda then
                r? := some (← betaMemo h (← e.getAppArgs.mapM (go · off)))
        match r? with
        | some r => pure r
        | none => pure (e.updateApp! (← go f off) (← go a off))
      | .lam _ t b _ => do pure (e.updateLambdaE! (← go t off) (← go b (off + 1)))
      | .forallE _ t b _ => do pure (e.updateForallE! (← go t off) (← go b (off + 1)))
      | .letE _ t v b _ => do pure (e.updateLetE! (← go t off) (← go v off) (← go b (off + 1)))
      | .mdata _ b => do pure (e.updateMData! (← go b off))
      | .proj _ _ b => do pure (e.updateProj! (← go b off))
      | _ => pure e
    modify (·.insert key r)
    return r

/-- Like `f.beta args`, with `instantiateRevMemo` for the substitution. -/
partial def betaMemo (f : Expr) (args : Array Expr) : StateM LiftCache Expr := do
  -- closed arguments are never lifted, so `Expr.beta` shares them
  if args.all (!·.hasLooseBVars) then return f.beta args
  let mut b := f
  let mut k := 0
  repeat
    if k ≥ args.size then break
    match b with
    | .lam _ _ b' _ => b := b'; k := k + 1
    | .mdata _ b' => b := b'
    | _ => break
  if k == 0 then return mkAppN f args
  let r ← instantiateRevMemo b (args.extract 0 k)
  return mkAppN r (args.extract k args.size)

end

/-- Remove all `mdata` nodes, visiting each shared subterm once. -/
partial def stripMData (e : Expr) : Expr :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap USize Expr) Expr := do
    if let some r := (← get)[exprPtr e]? then return r
    let r ← match e with
      | .mdata _ b => go b
      | .app f a => do pure (e.updateApp! (← go f) (← go a))
      | .lam _ t b _ => do pure (e.updateLambdaE! (← go t) (← go b))
      | .forallE _ t b _ => do pure (e.updateForallE! (← go t) (← go b))
      | .letE _ t v b _ => do pure (e.updateLetE! (← go t) (← go v) (← go b))
      | .proj _ _ b => do pure (e.updateProj! (← go b))
      | _ => pure e
    modify (·.insert (exprPtr e) r)
    return r

end Lean.Elab.RawTerm
