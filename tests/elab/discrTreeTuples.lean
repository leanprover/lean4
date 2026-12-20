import Lean
/-!
Tests for indexing tuples of terms in a `DiscrTree` (`insertN`, `getMatchN`).
-/
open Lean Meta

def test : MetaM Unit := do
  let nat := mkConst ``Nat
  let optNat ← mkAppM ``Option #[nat]
  let x ← mkFreshExprMVar nat
  let y ← mkFreshExprMVar nat
  let z ← mkFreshExprMVar optNat
  let none ← mkAppOptM ``Option.none #[nat]
  let zeroEqZero ← mkEqRefl (mkNatLit 0)
  let mut d : DiscrTree Nat := {}
  d ← d.insertN #[← mkAppM ``Option.some #[x], mkNatLit 0, zeroEqZero] 0
  d ← d.insertN #[none, y, zeroEqZero] 1
  d ← d.insertN #[z, mkNatLit 1, zeroEqZero] 2
  d ← d.insertN #[none, y] 3
  withLocalDeclD `a nat fun a => withLocalDeclD `o optNat fun o => do
  withLocalDeclD `h (← mkEq (mkNatLit 0) (mkNatLit 0)) fun h => do
    let query (es : Array Expr) : MetaM Unit := do
      logInfo m!"{es}: {(← d.getMatchN es).qsort (· < ·)}"
    query #[← mkAppM ``Option.some #[a], mkNatLit 0, zeroEqZero]
    query #[none, a, zeroEqZero]
    query #[o, mkNatLit 1, zeroEqZero]
    query #[← mkAppM ``Option.some #[a], mkNatLit 1, zeroEqZero]
    -- A variable only matches wildcards.
    query #[o, a, zeroEqZero]
    -- Proofs are not indexed.
    query #[none, a, h]
    -- Tuples of different lengths do not match each other.
    query #[none, a]

/--
info: [some a, 0, Eq.refl 0]: [0]
---
info: [none, a, Eq.refl 0]: [1]
---
info: [o, 1, Eq.refl 0]: [2]
---
info: [some a, 1, Eq.refl 0]: [2]
---
info: [o, a, Eq.refl 0]: []
---
info: [none, a, h]: [1]
---
info: [none, a]: [3]
-/
#guard_msgs in
#eval test
