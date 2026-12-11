/-! Regression test for non eta-long matcher applications in ToLCNF conversion. -/

def f : Nat × Nat → Nat
  | (a, b) => a + b

def f1 (p : Nat × Nat) : Nat :=
  f.match_1 (fun _ => Nat) p (fun a => Nat.add a)

theorem f1_val : (f1 (3, 4) == 7) = true := by decide

/-- info: true -/
#guard_msgs in
#eval f1 (3, 4) == 7
