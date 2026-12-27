/-! Regression test for #17447. A captured local definition introduces a `let`
before the motive in the matcher's type. -/

def testLet (n : Nat) (P : Fin (n + 1) → Prop) : Option {i // P i} → Nat := by
  let k := n + 1
  exact fun (x : Option {i : Fin k // P i}) => match x with
    | none => 0
    | _ => 1

example (n : Nat) (P : Fin (n + 1) → Prop) (x : Option {i // P i}) (h : x ≠ none) :
    testLet n P x = 1 := by
  simp [testLet.eq_def]
