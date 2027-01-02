module

/-! A failing `by` block in an exposed definition must not also cause a kernel error about
metavariables, and the definition must still be usable afterwards. -/

public structure S where
  n : Nat
  h : n = n

/-- error: boom
⊢ 0 = 0 -/
#guard_msgs in
@[expose] public def exposedFail : S := ⟨0, by fail "boom"⟩

/-- error: No goals to be solved -/
#guard_msgs in
@[expose] public def exposedNoGoals : S := ⟨0, by simp; omega⟩

#guard_msgs in
public theorem usesExposedFail : exposedFail.n = 0 := rfl

public structure S2 where
  n : Nat
  h : n = 2

/-- error: boom
b : Bool
⊢ 1 = 2 -/
#guard_msgs in
@[expose] public def viaMatch (b : Bool) : S2 :=
  match b with
  | true => ⟨1, by fail "boom"⟩
  | false => ⟨2, rfl⟩

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem usesViaMatch : (viaMatch true).1 = 1 := by simp [viaMatch]

public theorem ex (_ : 1 = 2) : ∃ x : Nat, x = 1 := ⟨1, rfl⟩

/-- error: boom
⊢ 1 = 2 -/
#guard_msgs in
@[expose] public noncomputable def viaHave : Nat :=
  have h := ex (by fail "boom")
  h.choose

/--
warning: declaration uses `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
theorem usesViaHave : viaHave = viaHave + 0 := by simp [viaHave]

/-! The type of a public definition is always exposed, so a failing `by` there had the same
problem. The definition was then missing. -/

/-- error: boom
⊢ 0 = 0 -/
#guard_msgs in
public def inType : Fin ((S.mk 0 (by fail "boom")).n + 1) := 0

/-- warning: declaration uses `sorry` -/
#guard_msgs in
public theorem usesInType : inType.val = 0 := rfl
