module

public import Lean

/-!
Benchmark for LEAN-14. A hypothesis with nested `List.foldl` calls should not slow down
`grind` on unrelated goals or exhaust its instance budget.

`gen_foldl name b n erase` generates `b` goals about `max` with `n` nested folds in scope.
With `b = 0`, it instead proves a chain of five implications. Use `erase = 1` to disable
`List.foldl_append` for comparison.
-/

open Lean Elab Command

set_option Elab.async false
set_option maxHeartbeats 0

elab "gen_foldl " id:ident b:num n:num erase:num : command => do
  let xs := (Array.range n.getNat).map fun i => mkIdent (.mkSimple s!"l{i}")
  let mut chain ← `(s0)
  for x in xs do
    chain ← `(List.foldl f $chain $x)
  let tac ← if erase.getNat == 0 then `(tactic| grind) else `(tactic| grind [-List.foldl_append])
  if b.getNat == 0 then
    elabCommand (← `(theorem $id : ∀ ($xs* : List Nat) (P1 P2 P3 P4 P5 : Nat → Prop)
        (_ : ∀ k, 0 < k → P1 k) (_ : ∀ k, P1 k → P2 k) (_ : ∀ k, P2 k → P3 k)
        (_ : ∀ k, P3 k → P4 k) (_ : ∀ k, P4 k → P5 k)
        (a s0 r : Nat) (f : Nat → Nat → Nat), $chain = r → P5 (a + 1) := by
      intros
      $tac:tactic))
  else
    let tag := mkIdent (id.getId.eraseMacroScopes.appendAfter "_Tag")
    let ctors ← (Array.range b.getNat).mapM fun i =>
      `(Lean.Parser.Command.ctor| | $(mkIdent (.mkSimple s!"c{i}")):ident)
    elabCommand (← `(inductive $tag where $ctors*))
    elabCommand (← `(theorem $id : ∀ ($xs* : List Nat) (t : $tag) (g : $tag → Nat → Nat)
        (a s0 r : Nat) (f : Nat → Nat → Nat),
        $chain = r → g t (max a 1) = g t a ∨ g t (max a 1) = g t 1 := by
      intros
      cases ‹$tag› <;> $tac:tactic))

run_cmd do
  if (← IO.getEnv "TEST_BENCH") == some "1" then
    elabCommand (← `(gen_foldl control 0 35 1))
    let start ← IO.getNumHeartbeats
    elabCommand (← `(gen_foldl maxCases 16 20 0))
    IO.println s!"measurement: max_cases_heartbeats {(← IO.getNumHeartbeats) - start}"
  else
    elabCommand (← `(gen_foldl implications 0 35 0))
    elabCommand (← `(gen_foldl maxCases 2 4 0))
