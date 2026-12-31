module
import Lean

/-! Regression tests for #17244. Check that `simp` rewrites matches on computed values
and leaves irrelevant discriminants alone. -/

open Lean Meta Simp

-- `isDefEqNat` also reduces comparisons to Boolean constructors.
abbrev same := Nat.beq (nat_lit 1) (nat_lit 1)
abbrev ordered := Nat.ble (nat_lit 0) (nat_lit 1)

def flag : Nat → Bool → Nat
  | 1, true => 10
  | _, _ => 11

example : flag 1 same = 10 := by simp only [flag]
example : flag (0 + 1) ordered = 10 := by simp only [flag]

-- An offset of one rules out zero without reducing the base.
noncomputable abbrev inc :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun _ n => Nat.rec (motive := fun _ => Nat) 1 (fun _ _ => 0) n) (nat_lit 1500) + 1

def demand : Nat → Bool → Nat
  | 0, _ => 1
  | _, true => 2
  | _, false => 3

example (b : Bool) : demand inc b = demand inc b := by simp only [demand.eq_def]

-- Each unfolding exposes one more offset. The first is already sufficient.
abbrev count : Nat → Nat
  | 0 => 0
  | n+1 => count n + 1

example (b : Bool) : demand (count 500) b = demand (count 500) b := by
  simp only [demand.eq_def]

-- Call `simpMatchCore` directly to isolate equation selection from argument simplification.
def checkRewrite (a : Expr) (expected : Nat) : MetaM Unit := do
  let some e ← withDefault <| unfoldDefinition? a | throwError "expected definition"
  let ctx ← Simp.Context.mkDefault
  let (.visit r, _) ← SimpM.run ctx {} (mkDefaultMethodsCore #[]) (simpMatchCore e.getAppFn.constName! e)
    | throwError "expected {a} to reduce to {expected}"
  guard (← isDefEq r.expr (mkNatLit expected))

-- The unifier sees an assigned metavariable inside a primitive operation.
run_meta do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  m.mvarId!.assign (mkRawNatLit 1)
  let x := mkApp2 (mkConst ``Nat.gcd) m (mkRawNatLit 2)
  let a := mkApp2 (mkConst ``flag) x (mkConst ``true)
  checkRewrite (← instantiateMVars a) 10
  checkRewrite a 10

noncomputable abbrev forceBool (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun _ b => Bool.rec (motive := fun _ => Bool) true false b) n

def pick : Nat → Bool → Nat
  | 0, true => 1
  | _, _ => 2

-- The first discriminant rules out the only row that inspects the second.
def checkDiscarded (n : Expr) : MetaM Unit := do
  let one := mkApp2 (mkConst ``Nat.add) (mkNatLit 0) (mkNatLit 1)
  let a := mkApp2 (mkConst ``pick) one (mkApp (mkConst ``forceBool) n)
  checkRewrite a 2

run_meta checkDiscarded (mkRawNatLit 1500)

#guard_msgs in
run_meta checkDiscarded (mkApp2 (mkConst ``Nat.pow) (mkRawNatLit 2) (mkRawNatLit 257))

#guard_msgs in
run_meta checkDiscarded (mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit 2) (mkRawNatLit 65537))
