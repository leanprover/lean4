import Lean
/-!
The equation theorems of a `match` are realized one at a time, so `simp` only realizes the
equation theorems of the alternatives that may rewrite a `match` application.
-/
open Lean

set_option Elab.async false

def realizedEqns (matcher : Name) (numAlts : Nat) : CoreM (List Nat) := do
  let env ← getEnv
  return (List.range numAlts).filter fun i =>
    env.contains (Name.str (mkPrivateName env matcher) "eq" |>.appendIndexAfter (i + 1))

inductive Op where
  | inc | dbl | neg

def Op.cost (op : Op) (n : Nat) : Nat :=
  match op with
  | .inc => n + 1
  | .dbl => n * 2
  | _ => n

/-! A `match` stuck on a variable: only the wildcard alternative may apply. -/

theorem cost_eq (op : Op) (n : Nat) (h₁ : op ≠ .inc) (h₂ : op ≠ .dbl) : op.cost n = n := by
  simp only [Op.cost.eq_def]

/-- info: [2] -/
#guard_msgs in
#eval realizedEqns ``Op.cost.match_1 3

/-! A `match` on a literal: only the catch-all alternative may apply. -/

def greet (s : String) : Nat :=
  match s with
  | "a" => 1
  | "b" => 2
  | _ => 3

theorem greet_c : greet "c" = 3 := by
  simp [greet]

/-- info: [2] -/
#guard_msgs in
#eval realizedEqns ``greet.match_1 3

/-! Referring to an equation theorem by name only realizes that one. -/

def pick (n : Nat) : Nat :=
  match n with
  | 0 => 10
  | 1 => 20
  | _ => 30

theorem uses_eq_2 : True := by
  have := @pick.match_1.eq_2 (fun _ => Nat)
  trivial

/-- info: [1] -/
#guard_msgs in
#eval realizedEqns ``pick.match_1 3

/-! `split` only uses the equation of an alternative if the `match` does not reduce in its goal. -/

def Op.code (op : Op) : Nat :=
  match op with
  | .inc => 1
  | .dbl => 2
  | .neg => 3

theorem code_pos (op : Op) : 0 < op.code := by
  unfold Op.code
  split <;> decide

/-- info: [] -/
#guard_msgs in
#eval realizedEqns ``Op.code.match_1 3

def Op.kind (op : Op) : Nat :=
  match op with
  | .inc => 1
  | _ => 2

theorem kind_pos (op : Op) : 0 < op.kind := by
  unfold Op.kind
  split <;> decide

/-- info: [1] -/
#guard_msgs in
#eval realizedEqns ``Op.kind.match_1 2

/-! Standard instances can give different spellings of the same literal. -/

def floatKey : Float → Nat
  | 1.5 => 1
  | 2.5 => 2
  | _ => 3

def bitVecKey : BitVec 8 → Nat
  | 1#8 => 1
  | 2#8 => 2
  | _ => 3

def byteKey : UInt8 → Nat
  | 1 => 1
  | 2 => 2
  | _ => 3

open Lean.Meta Lean.Meta.Simp in
def checkLookup (fn arg : Expr) : MetaM Unit := do
  let some e ← withDefault <| unfoldDefinition? (mkApp fn arg) | failure
  let name := e.getAppFn.constName!
  let ctx ← Simp.Context.mkDefault
  discard <| SimpM.run ctx {} (mkDefaultMethodsCore #[]) (simpMatchCore name e)
  let eqns ← realizedEqns name 3
  guard (!eqns.contains 0 && eqns.contains 1)

def flt : Float := 2.5
def bits : BitVec 8 := 2
def byte : UInt8 := 258

run_meta do
  checkLookup (mkConst ``floatKey) (← getConstInfo ``flt).value!
  checkLookup (mkConst ``bitVecKey) (← getConstInfo ``bits).value!
  checkLookup (mkConst ``byteKey) (← getConstInfo ``byte).value!
