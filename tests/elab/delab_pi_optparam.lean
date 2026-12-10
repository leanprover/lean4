/-!
# Delaboration of optParam/autoParam in pi types
-/

universe u

/-!
Basic tests
-/

/-- info: (a : Nat := 0) → Nat : Type -/
#guard_msgs in
#check (a : Nat := 0) → Nat

/-- info: (a b : Nat := 0) → Nat : Type -/
#guard_msgs in
#check (a b : Nat := 0) → Nat

/-- info: (a : Nat) → (h : a = 0 := by rfl) → Nat : Type -/
#guard_msgs in
#check (a : Nat) → (h : a = 0 := by rfl) → Nat

/-!
Currently unused optparams with macro scope print the inaccessible name (rather than with `_`).
-/

structure S where
  f : Nat → optParam Nat 0 → Nat

/-- info: S.f (self : S) : Nat → (a✝ : Nat := 0) → Nat -/
#guard_msgs in
#check S.f
