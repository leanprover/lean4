module
import Lean

/-!
Test that `unfoldDefinition?` caches missing smart unfolding auxiliaries only for imported
declarations. In a mutual block, checking whether a binder domain `f n` is a type class can
trigger a lookup of `f._sunfold` both before and after Lean adds it.
-/

open Lean Meta

private def cached (name : Name) : MetaM Bool := do
  return (← get).cache.noSmartUnfolding.contains name

run_meta do
  let nat := mkConst ``Nat
  let idNat := mkApp (mkConst ``id [1]) nat
  let one := mkRawNatLit 1
  let two := mkRawNatLit 2
  resetCache
  withOptions (smartUnfolding.set · false) do
    guard ((← unfoldDefinition? (mkApp idNat one)) == some one)
  guard (!(← cached ``id))
  guard ((← unfoldDefinition? (mkApp idNat one)) == some one)
  guard (← cached ``id)
  guard ((← unfoldDefinition? (mkApp idNat two)) == some two)

  -- An existing auxiliary can get stuck on a metavariable.
  let n ← mkFreshExprMVar nat
  let add := mkApp (mkConst ``Nat.add) one
  guard (hasSmartUnfoldingDecl (← getEnv) ``Nat.add)
  guard (← unfoldDefinition? (mkApp add n)).isNone
  guard (!(← cached ``Nat.add))
  n.mvarId!.assign (mkConst ``Nat.zero)
  guard ((← unfoldDefinition? (mkApp add n)) == some one)

private def localId (n : Nat) := n

run_meta do
  let one := mkRawNatLit 1
  let e := mkApp (mkConst ``localId) one
  guard ((← unfoldDefinition? e) == some one)
  guard (!(← cached ``localId))

mutual
  abbrev f : Nat → Type
    | 0 => Nat
    | n+1 => f n → g n
  abbrev g : Nat → Type
    | 0 => Nat
    | n+1 => f n → Nat
end
