module

public import Repro.A

/-! `B1` and `B2` both split on `IsSquare.match_1` in an exposed definition; `C` imports both. -/

@[expose] public section

def decSquare1 (s : Shape) : Decidable (IsSquare s) := by
  unfold IsSquare
  split <;> infer_instance
