import Lean

/-!
Benchmark for E-matching ground numeral patterns against unrelated numerals.

The goal has `n` bounded facts, each about its own cell `c_i`, and `n` range facts:
```
hb_i : ∀ v : Int, 1 ≤ v → v < 16 → f c_i v = 0     (i < n)
hr_j : x_j < 4294967296                            (j < n)
⊢ False
```
The facts are consistent, so `grind` fails. This is the shape of the contexts in C verification
proofs, where loop invariants are bounded quantified facts over arrays and every `unsigned` value
comes with a range fact.

Each `hb_i` contributes the patterns `-1 * #v + 1 ≤ 0` and `#v + -15 ≤ 0`, and each of them is
tried against every normalized range fact `x_j + -4294967295 ≤ 0`. So the ground numerals `1` and
`-15` are compared with `-4294967295` `n²` times each, and the benchmark measures the cost of
these comparisons. It reports the `grind` runtime for several values of `n`.
-/

-- The goal at `n = 2`.
set_option linter.unusedVariables false in
example (f : Int → Int → Int) (c₀ c₁ x₀ x₁ : Int)
    (hb₀ : ∀ v : Int, 1 ≤ v → v < 16 → f c₀ v = 0)
    (hb₁ : ∀ v : Int, 1 ≤ v → v < 16 → f c₁ v = 0)
    (hr₀ : x₀ < 4294967296)
    (hr₁ : x₁ < 4294967296) : True := by
  fail_if_success have : False := by grind
  trivial

namespace GrindEMatchGroundNumerals
open Lean Meta Elab Term Tactic

set_option maxHeartbeats 0

def bounded (f : Int → Int → Int) (c : Int) : Prop := ∀ v : Int, 1 ≤ v → v < 16 → f c v = 0
def range (x : Int) : Prop := x < 4294967296

/--
Runs `k` on the goal `False` with `f`, `c₀ … c_{n-1}`, `x₀ … x_{n-1}`, `hb_i : bounded f c_i`, and
`hr_j : range x_j` in the context, with the two definitions unfolded as in the example above.
-/
def withGoal (n : Nat) (k : MVarId → TermElabM Unit) : TermElabM Unit := do
  let int := Lean.mkConst ``Int
  let unfold (d : Name) (args : Array Expr) : MetaM Expr :=
    return (← getConstInfoDefn d).value.beta args
  withLocalDeclD `f (← mkArrow int (← mkArrow int int)) fun f => do
  withLocalDeclsDND (.ofFn (n := n) fun i => ((`c).appendIndexAfter i, int)) fun cs => do
  withLocalDeclsDND (.ofFn (n := n) fun j => ((`x).appendIndexAfter j, int)) fun xs => do
  let hbs ← cs.mapM fun c => return (`hb, ← unfold ``bounded #[f, c])
  let hrs ← xs.mapM fun x => return (`hr, ← unfold ``range #[x])
  withLocalDeclsDND (hbs ++ hrs) fun _ => do
  k (← mkFreshExprMVar (Lean.mkConst ``False)).mvarId!

/-- Runs `grind` on `g`, which must fail. -/
def grindFails (g : MVarId) : TermElabM Unit := do
  let closed ← try discard <| Tactic.run g (evalTactic (← `(tactic| grind))); pure true
    catch _ => pure false
  if closed then throwError "`grind` refuted consistent facts"

run_elab do
  for n in #[50, 100, 200, 400] do
    let start ← IO.monoNanosNow
    withGoal n grindFails
    let stop ← IO.monoNanosNow
    IO.println s!"measurement: grind_{n} {(stop - start).toFloat / 1e9} s"

end GrindEMatchGroundNumerals
