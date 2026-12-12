/-!
Tests `-Dmeta.restrict.notation.local=true`: modules elaborated with `-Dmeta.restrict=true` can
declare and use `local` notations but no other ones.
-/

local notation "ℕ'" => Nat

local infixl:65 " +' " => Nat.add

example : ℕ' := 1 +' 2

#check (1 +' 2 : ℕ')

notation "ℤ'" => Int

infixl:65 " +'' " => Nat.add

namespace N
scoped prefix:max "√'" => Nat.succ
end N
