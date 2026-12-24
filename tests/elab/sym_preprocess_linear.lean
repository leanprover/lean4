import Lean
open Lean Meta

/-!
`Sym.preprocessType` takes time linear in the size of the type. The type `chain 2000` nests 2000
binders under applications of `Exists`, and its innermost body refers to all of them.
-/

/-- `∀ g : Nat → Prop, ∃ x₁, … ∃ xₙ, g (x₁ + … + xₙ) ∧ xₙ > 0` -/
def chain (n : Nat) : Expr := Id.run do
  let nat := mkConst ``Nat
  let gt := mkApp4 (mkConst ``GT.gt [0]) nat (mkConst ``instLTNat) (.bvar 0) (mkNatLit 0)
  let mut sum := Expr.bvar (n - 1)
  for i in [1:n] do
    sum := mkApp2 (mkConst ``Nat.add) sum (.bvar (n - 1 - i))
  let mut b := mkApp2 (mkConst ``And) (mkApp (.bvar n) sum) gt
  for _ in [0:n] do
    b := mkApp2 (mkConst ``Exists [1]) nat (.lam `x nat b .default)
  return .forallE `g (mkForall `_ .default nat (mkSort 0)) b .default

set_option maxRecDepth 100000
set_option maxHeartbeats 2000

#guard_msgs in
run_meta discard <| Sym.preprocessType (chain 2000)
