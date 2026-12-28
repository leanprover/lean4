module

import Lean

/-!
Benchmark `simp only [Nat.add_zero] at *` on hypotheses with shared and distinct
trees of nested record projections. No rewrite applies.
-/

open Lean Meta

structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α

private def recordType : Nat → Expr
  | 0 => mkConst ``Nat
  | n+1 => mkApp (mkConst ``Quad) (recordType n)

private def tree (g w : Expr) : Nat → Expr
  | 0 => w
  | n+1 =>
    let child := fun f => tree g (mkApp2 (mkConst f) (recordType n) w) n
    mkApp2 g (mkApp2 g (child ``Quad.a) (child ``Quad.b))
      (mkApp2 g (child ``Quad.c) (child ``Quad.d))

set_option maxHeartbeats 0

run_meta do
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 64 else 4
  let nat := mkConst ``Nat
  withLocalDeclD `g (← mkArrow nat (← mkArrow nat nat)) fun g => do
  withLocalDeclsDND (Array.replicate n (`w, recordType 4)) fun ws => do
  withLocalDeclsDND (Array.replicate n (`y, nat)) fun ys => do
    let thms ← ({} : SimpTheorems).addConst ``Nat.add_zero
    let ctx ← Simp.mkContext { failIfUnchanged := false } #[thms] (← getSimpCongrTheorems)
    for shared in [true, false] do
      let decls ← ys.mapIdxM fun i y => do
        let w := if shared then ws[0]! else ws[i]!
        return (`h, ← mkEq y (tree g w 4))
      withLocalDeclsDND decls fun hs => do
        let goal ← mkFreshExprMVar nat
        let (some (_, goal'), _) ← simpGoal goal.mvarId! ctx #[{}] (fvarIdsToSimp := hs.map (·.fvarId!))
          | throwError "unexpectedly closed the goal"
        guard (goal' == goal.mvarId!)
