import Lean

/-!
Benchmark: `grind` on a goal with `n` bounded integers, as in the verification conditions of
C programs.

```
l_j : 0 ≤ x_j      u_j : x_j < 4294967296      (j < n)
⊢ x₀ ≤ x₁ + 3
```

The goal does not hold, so `grind` fails. Every bound is an edge to or from the node `0` of the
order solver, so all variables are connected through it. The solver must not store a distance for
each of the `(n+1)²` pairs of nodes.
-/

open Lean Meta Elab Term

/-- Runs `k` on the goal above with `n` variables. -/
def withBoundsGoal [Inhabited α] (n : Nat) (k : MVarId → TermElabM α) : TermElabM α := do
  let int := Lean.mkConst ``Int
  withLocalDeclsDND (.ofFn (n := n) fun j => ((`x).appendIndexAfter j, int)) fun xs => do
  let mut facts : Array (Name × Expr) := #[]
  for x in xs do
    facts := facts.push (`l, ← mkAppM ``LE.le #[toExpr (0 : Int), x])
    facts := facts.push (`u, ← mkAppM ``LT.lt #[x, toExpr (4294967296 : Int)])
  withLocalDeclsDND facts fun _ => do
    let target ← mkAppM ``LE.le #[xs[0]!, ← mkAppM ``HAdd.hAdd #[xs[1]!, toExpr (3 : Int)]]
    k (← mkFreshExprSyntheticOpaqueMVar target).mvarId!

set_option maxHeartbeats 0 in
run_elab do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let ns := if bench then [100, 200, 300, 400, 500] else [10]
  let tac ← `(tactic| grind -verbose)
  for n in ns do
    withBoundsGoal n fun g => do
      let t0 ← IO.monoNanosNow
      let closed ← withoutModifyingState do
        try discard <| Tactic.run g (Tactic.evalTactic tac); pure true catch _ => pure false
      let t1 ← IO.monoNanosNow
      if closed then throwError "`grind` proved the goal"
      if bench then
        IO.println s!"bounds n={n}: {(t1-t0).toFloat/1e6} ms"
