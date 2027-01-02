module

import Lean

/-!
Test `DiscrTree` child binary search (`Key.quickCmp` vs `<`), argument push ordering on over-applied
projections in `getMatch` and `getUnify`, and preservation of typeclass postponement through local
`let` bindings.
-/

open Lean Meta DiscrTree

structure BoxFn where
  fn : Nat → Nat → Nat
  deriving Inhabited

opaque boxA : BoxFn
opaque boxB : BoxFn
opaque arg1 : Nat
opaque arg2 : Nat
opaque wrap : Nat → Nat

class AnyNat (n : Nat) where
instance anyInst (n : Nat) : AnyNat n := {}

run_meta do
  -- 1. `Key.quickCmp` and `<` define the exact same strict total order across all constructors.
  let keys : Array Key := #[
    .star,
    .other,
    .lit (.natVal 0),
    .lit (.natVal 7),
    .lit (.strVal "a"),
    .lit (.strVal "b"),
    .lit (.byteArrayVal ⟨#[1]⟩),
    .lit (.byteArrayVal ⟨#[2]⟩),
    .fvar ⟨`x⟩ 0,
    .fvar ⟨`x⟩ 2,
    .fvar ⟨`y⟩ 0,
    .const `A 0,
    .const `A 1,
    .const `B 0,
    .arrow,
    .proj `BoxFn 0 0,
    .proj `BoxFn 0 2,
    .proj `Other 0 0
  ]
  for k1 in keys do
    for k2 in keys do
      let cmp := Key.quickCmp k1 k2
      let expected : Ordering := if k1 < k2 then .lt else if k1 == k2 then .eq else .gt
      unless cmp == expected do
        throwError "Key.quickCmp mismatch on ({repr k1}, {repr k2}): got {repr cmp}, expected {repr expected}"

  -- 2. Over-applied projections at root and nested positions across suffix, chain, and branching nodes.
  let mkProjCall (b a b' : Expr) : Expr :=
    mkApp2 (Expr.proj ``BoxFn 0 b) a b'
  let pAA := mkProjCall (mkConst ``boxA) (mkConst ``arg1) (mkConst ``arg2)
  let pAB := mkProjCall (mkConst ``boxA) (mkConst ``arg2) (mkConst ``arg1)
  let pBA := mkProjCall (mkConst ``boxB) (mkConst ``arg1) (mkConst ``arg2)
  let mut t : DiscrTree Nat := {}
  t ← t.insert pAA 10
  -- `.suffix` lookup
  unless (← t.getMatch pAA) == #[10] && (← t.getMatch pAB) == #[] do
    throwError "unexpected suffix match on over-applied projection"
  unless (← t.getUnify pAA) == #[10] && (← t.getUnify pAB) == #[] do
    throwError "unexpected suffix unify on over-applied projection"
  -- Branching `.node` lookup + nested over-applied projection
  t ← t.insert pAB 20
  t ← t.insert pBA 30
  t ← t.insert (mkApp (mkConst ``wrap) pAA) 40
  t ← t.insert (mkApp (mkConst ``wrap) pAB) 50
  unless (← t.getMatch pAA) == #[10] && (← t.getMatch pAB) == #[20] && (← t.getMatch pBA) == #[30] do
    throwError "unexpected node match on root over-applied projection"
  unless (← t.getMatch (mkApp (mkConst ``wrap) pAA)) == #[40] && (← t.getMatch (mkApp (mkConst ``wrap) pAB)) == #[50] do
    throwError "unexpected match on nested over-applied projection"
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let pWild := mkProjCall (mkConst ``boxA) m (mkConst ``arg2)
  unless (← t.getUnify pWild) == #[10] do
    throwError "unexpected unify on partially wild over-applied projection"
  -- `.app` subterms mapping to 0-arity keys (`OfNat.ofNat` -> `.lit`, applied mvar -> `.other`/`.star`)
  -- must not push spurious arguments via `noArgsExpr`.
  let zeroOfNat ← mkNumeral (mkConst ``Nat) 0
  let mf ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
  let mApp := mkApp mf (mkConst ``arg1)
  t ← t.insert (mkApp (mkConst ``wrap) (mkRawNatLit 0)) 60
  t ← t.insert (mkApp (mkConst ``wrap) (mkLambda `x .default (mkConst ``Nat) (.bvar 0))) 70
  unless (← t.getMatch (mkApp (mkConst ``wrap) zeroOfNat)) == #[60] do
    throwError "unexpected match on nested OfNat.ofNat numeral"
  unless (← t.getMatch (mkApp (mkConst ``wrap) mApp)) == #[70] do
    throwError "unexpected match on nested applied metavariable (.other)"
  unless (← t.getUnify (mkApp (mkConst ``wrap) mApp)).size == 4 do
    throwError "unexpected unify count on nested applied metavariable (.star)"

  -- 3. Postponement through a local `let` binding hiding a stuck recursor matches inline behavior.
  let nat := mkConst ``Nat
  let x ← mkFreshExprMVar nat
  let stuckRec := mkApp4 (mkConst ``Nat.rec [1]) (mkLambda `n .default nat nat) (mkRawNatLit 0) (mkConst ``Nat.add) x
  withLetDecl `y nat stuckRec fun y => do
    for arg in [stuckRec, y] do
      let r ← trySynthInstance (mkApp (mkConst ``AnyNat) arg)
      unless r matches .undef do
        throwError "expected postponed (.undef) synthesis for AnyNat {arg}"
