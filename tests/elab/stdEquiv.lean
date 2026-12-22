module

/-! Test transitivity, equivalence instances, and the setoid relation used by quotients. -/

variable {α : Sort u} {r : α → α → Prop}

example [Trans r r r] : Std.Trans r := inferInstance
example [Std.Trans r] : Trans r r r := inferInstance
example [Std.Symm r] {a b : α} (h : r a b) : r b a := Std.Symm.symm h

example : True := by
  fail_if_success have _ := Std.Trans (fun _ _ : Nat => Nat)
  trivial

section
variable [Std.Equiv r]

example : Std.Refl r := inferInstance
example : Std.Symm r := inferInstance
example : Std.Trans r := inferInstance
example {a b c : α} (h : r a b) (k : r b c) : r a c := by
  calc
    r a b := h
    r b c := k

end

example : Std.Equiv (fun _ _ : α => True) := inferInstance
example {β : Type u} : Std.Equiv (@List.Perm β) := inferInstance

example : Setoid α where
  Rel := Eq
  equiv := {
    refl := Eq.refl
    symm := Eq.symm
    trans := Eq.trans
  }

variable [s : Setoid α]

example : Std.Equiv s.Rel := inferInstance
example : Std.Equiv (· ≈ · : α → α → Prop) := inferInstance
example {a b : α} (h : s.Rel a b) : Quotient.mk s a = Quotient.mk s b :=
  Quotient.sound h

example {a b c : α} (h : a ≈ b) (k : c ≈ b) : a ≈ c := by
  calc
    a ≈ b := h
    _ ≈ c := s.equiv.symm k

open Std in
example := @Trans
