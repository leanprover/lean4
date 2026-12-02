/-!
Tests `-Dmeta.restrict.notation=true`: modules elaborated with `-Dmeta.restrict=true` can declare
and use notations, including local ones, while other metaprograms remain rejected.
-/

def myAdd (a b : Nat) : Nat := a + b

notation "ℕ'" => Nat

infixl:65 " +' " => myAdd

example : ℕ' := 1 +' 2

/-! The unexpander works as well. -/

#check (1 +' 2 : ℕ')

section
variable (n : Nat)
local notation "n!" => n
example : n! = n := rfl
end

namespace N
scoped prefix:max "√'" => Nat.succ
example : √'1 = 2 := rfl
end N

/-! Other metaprograms are still rejected. -/

macro "my_term" : term => `(1)

#eval 1 +' 2

/-! The options cannot be changed from within the file. -/

set_option meta.restrict.notation false

set_option meta.restrict.notation.local false in
notation "ℤ'" => Int
