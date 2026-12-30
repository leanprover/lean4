import Lean
/-!
Tests that the kernel compares `(S u).re =?= (S ()).re` by comparing `S u` with `S ()`: unfolding
`C.re` leaves the projection `(S u).1` alone instead of reducing it.

Here `S 24 x n` is a structure whose field is a tree with `2^24` different leaves, so evaluating the
field does not finish. The two structures are equal by their arguments.
-/

open Lean Meta Elab Command

structure C where
  re : Nat
  im : Nat

def u : Unit := ()

opaque leaf (x : Unit) (n : Nat) : Nat

noncomputable def S0 (x : Unit) (n : Nat) : C := ⟨leaf x n, 0⟩

/- `S(i+1) x n` is `⟨(Si x (2 * n)).re + (Si x (2 * n + 1)).re, 0⟩`. -/
run_cmd
  for i in [0:24] do
    let prev := mkIdent (.mkSimple s!"S{i}")
    let next := mkIdent (.mkSimple s!"S{i+1}")
    elabCommand (← `(noncomputable def $next (x : Unit) (n : Nat) : C :=
      ⟨Nat.add ($prev x (Nat.add n n)).re ($prev x (Nat.succ (Nat.add n n))).re, 0⟩))

set_option maxHeartbeats 2000 in
run_meta do
  let S24 := mkConst `S24
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let lhs := mkApp (mkConst ``C.re) (mkApp2 S24 (mkConst ``u) n)
    let rhs := mkApp (mkConst ``C.re) (mkApp2 S24 (mkConst ``Unit.unit) n)
    let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) lhs
    let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) lhs rhs
    addDecl <| .thmDecl {
      name := `pair, levelParams := []
      type := ← mkForallFVars #[n] type, value := ← mkLambdaFVars #[n] refl }
