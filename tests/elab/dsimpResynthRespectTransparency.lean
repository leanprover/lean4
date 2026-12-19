/-!
`backward.dsimp.preventMistypedInstances` adopts a resynthesized instance when it is defeq to the old one at
`.implicit`, or at `.default` under `backward.isDefEq.respectTransparency false`.

Here `dsimp only [myid]` rewrites the explicit argument `myid x` of `instC`. The resynthesized
`instC x` and the old `instC (myid x)` agree only after unfolding the semireducible `myid`.
-/

-- The defaults that the strict instance checks will have once they are enabled.
set_option backward.isDefEq.preventMistypedInstances true
set_option backward.dsimp.preventMistypedInstances true

class C (n : Nat) where v : Nat
instance instC (n : Nat) : C n := ⟨0⟩
def myid (n : Nat) : Nat := n
def f (a : Nat) [inst : C a] : Nat := inst.v

/-! By default, `dsimp` refuses the rewrite. -/

/--
warning: The simplifier did not simplify the argument
  myid x
to
  x
inside
  f (myid x)
because the instance argument
  instC (myid x)
would then not have the expected type at `.instances` transparency, and no usable replacement instance was found.

Note: Disable this warning with `set_option warning.simp.mistypedInstance false`, or the whole check with `set_option backward.dsimp.preventMistypedInstances false`.
---
error: `dsimp` made no progress
-/
#guard_msgs in
example (x : Nat) : @f (myid x) (instC (myid x)) = 0 := by
  dsimp only [myid]

/-! Under `respectTransparency false`, `dsimp` adopts `instC x`. -/

set_option backward.isDefEq.respectTransparency false in
example (x : Nat) : @f (myid x) (instC (myid x)) = 0 := by
  dsimp only [myid]
  guard_target =ₛ @f x (instC x) = 0
  rfl
