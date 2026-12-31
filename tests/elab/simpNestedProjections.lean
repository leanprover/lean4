module

import Lean

/-!
Check how `simp` indexes and reduces nested projections, and how it handles a
shared subterm within a call and across hypotheses with different binders or rewrite rules.
-/

open Lean Meta

structure Inner where
  x : Nat
  f : Nat → Nat

structure Outer where
  inner : Inner

-- Looking for rules and simprocs should not unfold the same field at every lookup.
run_meta do
  withLocalDeclD `w (mkConst ``Outer) fun w => do
    let e := mkApp (mkConst ``Inner.x) (mkApp (mkConst ``Outer.inner) w)
    let thms ← ({} : SimpTheorems).addConst ``Nat.add_zero
    let thms ← thms.addConst ``Nat.add_zero (post := false)
    let ctx ← Simp.mkContext (simpTheorems := #[thms])
    withOptions (diagnostics.set · true) do
      let (r, _) ← simp e ctx #[{}]
      guard (r.expr == e)
      let n := (← get).diag.unfoldCounter.findD ``Inner.x 0
      unless n ≤ 1 do throwError "unfolded Inner.x {n} times"

-- While indexing, even a projection from a constructor has a projection key.
run_meta do
  let a := mkConst ``Nat.zero
  let s := mkApp2 (mkConst ``Inner.mk) a (mkConst ``Nat.succ)
  let field := mkApp (mkConst ``Inner.x) s
  let fn := mkApp (mkConst ``Inner.f) s
  let ctx ← Simp.mkContext
  withConfigWithKey ctx.indexConfig do
    let t ← ({} : DiscrTree Nat).insert (.proj ``Inner 0 s) 1
    let t ← t.insert (.proj ``Inner 1 s) 2
    guard ((← t.getMatchWithExtra field) == #[(1, 0)])
    guard ((← t.getMatchWithExtra (mkApp fn a)) == #[(2, 1)])
    let fst := mkApp2 (mkConst ``Prod.fst [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
    guard ((← DiscrTree.getMatchKeyRootFor fst).1 == .const ``Prod.fst 2)
    withCanUnfoldPred (fun _ _ => pure false) do
      guard ((← t.getMatch field).isEmpty)
  guard ((← simp field ctx).1.expr == a)
  guard ((← simp (mkApp fn a) ctx).1.expr == mkApp (mkConst ``Nat.succ) a)
  let noProj ← ctx.setConfig { proj := false }
  guard ((← simp field noProj).1.expr == field)
  withCanUnfoldPred (fun _ _ => pure false) do
    guard ((← simp field ctx).1.expr == field)

-- Sharing respects both the memoization flag and the per-hypothesis step budget.
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
    let lhs ← mkAppM ``HAdd.hAdd #[x, toExpr (0 : Nat)]
    let ty ← mkEq lhs x
    withLocalDeclsDND (Array.replicate 8 (`h, ty)) fun hs => do
      let thms ← ({} : SimpTheorems).addConst ``Nat.add_zero
      for memoize in [true, false] do
        let ctx ← Simp.mkContext { memoize, maxSteps := 32 } #[thms]
        let goal ← mkFreshExprMVar nat
        let (_, stats) ← withOptions (diagnostics.set · true) do
          simpGoal goal.mvarId! ctx (fvarIdsToSimp := hs.map (·.fvarId!))
        let n := stats.diag.usedThmCounter.findD (.decl ``Nat.add_zero) 0
        unless n == (if memoize then 1 else hs.size) do
          throwError "used Nat.add_zero {n} times with memoize := {memoize}"

-- Alpha-equivalent subterms within a hypothesis share one simplification.
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `p (← mkArrow nat (mkSort 0)) fun p => do
    let body ← withLocalDeclD `x nat fun x => do
      let lhs ← mkAppM ``HAdd.hAdd #[x, toExpr (0 : Nat)]
      pure ((mkApp p lhs).abstract #[x])
    let all := fun n => mkForall n .default nat body
    let ty := mkApp2 (mkConst ``And) (all `x) (all `y)
    let thms ← ({} : SimpTheorems).addConst ``Nat.add_zero
    let ctx ← Simp.mkContext (simpTheorems := #[thms])
    withOptions (diagnostics.set · true) do
      let (_, stats) ← simp ty ctx
      let n := stats.diag.usedThmCounter.findD (.decl ``Nat.add_zero) 0
      unless n == 1 do throwError "used Nat.add_zero {n} times"
      for (name, expected) in [(`z, 2), (`x, 1)] do
        withLocalDeclsDND #[(`h, all name), (`h', ty)] fun hs => do
          let goal ← mkFreshExprMVar nat
          let (_, stats) ← simpGoal goal.mvarId! ctx (fvarIdsToSimp := hs.map (·.fvarId!))
          let n := stats.diag.usedThmCounter.findD (.decl ``Nat.add_zero) 0
          unless n == expected do throwError "used Nat.add_zero {n} times across hypotheses"

-- The implication introduces a new rewrite rule for the previously cached conjunction.
example (p q : Prop) (_h : p ∧ q) (h' : p → p ∧ q) : p → q := by
  simp +contextual only [true_and] at _h h'
  exact h'

example (w : Outer) (h : w.inner.x = 0) (p : Nat → Prop) (hp : p w.inner.x) : p 0 := by
  simp only [*, -hp] at hp h
  guard_hyp h :ₛ w.inner.x = 0
  exact hp

example (w : Outer) (h : w.inner.x = 0) (p : Nat → Prop) (hp : p w.inner.x) : p 0 := by
  simp only [*, -hp] at h hp
  guard_hyp hp :ₛ p 0
  exact hp

-- Reusing the result for `h` would turn the explicit binder of `h'` into an implicit one.
example (P : Nat → Prop) (h : ∀ {x : Nat}, P (x + 0)) (h' : ∀ y : Nat, P (y + 0)) : P 0 ∧ P 0 := by
  fail_if_success simp only at h h'
  simp only [Nat.add_zero] at h h'
  exact ⟨h, h' 0⟩
