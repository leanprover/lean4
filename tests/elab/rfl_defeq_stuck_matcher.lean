/-!
A theorem whose value is the term `rfl` gets the `defeq` attribute, and the attribute is validated
with `smartUnfolding` off. `whnf` must not reduce the discriminant of a stuck matcher twice in
this mode. Otherwise, `a - k` takes `2^k` steps.
-/

set_option linter.defProp false

theorem termRfl (a : Nat) : a - 15 - 1 = a - 16 := rfl

theorem termRfl' (a : Nat) : a - 63 - 1 = a - 64 := rfl

@[defeq] theorem byRfl (a : Nat) : a - 63 - 1 = a - 64 := by rfl

def subRfl (a : Nat) : a - 63 - 1 = a - 64 := rfl
