import Std.WP

set_option sym.debug true

/-!
# `vcgen` on programs that are projections of an instance

A spec for a projection, such as the argument `C.f` of `vcgen [C.f]`, unfolds the instance at
instance transparency. Without such a spec, `vcgen` unfolds only `@[reducible]` instances.
-/

set_option experimental.vcgen true

open Std.WP

def g (n : Nat) : Except String Nat := pure n

@[spec] theorem g_spec (n : Nat) : ⦃ True ⦄ g n ⦃ fun r => r = n ⦄ :=
  Triple.intro fun _ => rfl

/-! ## A class -/

class C where
  f : Nat → Except String Nat

instance : C where f := g

example (n : Nat) : ⦃ True ⦄ C.f n ⦃ fun r => r = n ⦄ := by
  vcgen [C.f] with finish

/-- error: No spec found for program C.f n. -/
#guard_msgs in
example (n : Nat) : ⦃ True ⦄ C.f n ⦃ fun r => r = n ⦄ := by
  vcgen with finish

-- The instance is a variable.
/--
error: No spec applicable to program C.f n in monad Except String. Candidates were [SpecProof.global C.f.eq_def].
-/
#guard_msgs in
example [C] (n : Nat) : ⦃ True ⦄ C.f n ⦃ fun r => r = n ⦄ := by
  vcgen [C.f] with finish

/-! ## A structure -/

structure S where
  f : Nat → Except String Nat

@[instance_reducible] def inst : S := { f := g }

theorem inst_spec (s : S) (h : s = inst) (n : Nat) : ⦃ True ⦄ s.f n ⦃ fun r => r = n ⦄ := by
  subst h
  exact g_spec n

example (n : Nat) : ⦃ True ⦄ inst.f n ⦃ fun r => r = n ⦄ := by
  vcgen [S.f] with finish

example (n : Nat) : ⦃ True ⦄ inst.f n ⦃ fun r => r = n ⦄ := by
  vcgen [inst_spec inst rfl n] with finish

/-- error: No spec found for program inst.f n. -/
#guard_msgs in
example (n : Nat) : ⦃ True ⦄ inst.f n ⦃ fun r => r = n ⦄ := by
  vcgen with finish

@[reducible] def instR : S := { f := g }

example (n : Nat) : ⦃ True ⦄ instR.f n ⦃ fun r => r = n ⦄ := by
  vcgen with finish

/-! ## The unfold equation as a term -/

example (n : Nat) : ⦃ True ⦄ C.f n ⦃ fun r => r = n ⦄ := by
  vcgen [@C.f.eq_def] with finish

/-! ## Assertions

`vcgen` contracts the class projection `EPostSlot.set` in an exception postcondition. -/

/--
trace: case vc1
R : String → Prop
h : R "x"
⊢ R "x"
-/
#guard_msgs in
example (R : String → Prop) (h : R "x") :
    ⦃ True ⦄ (throw "x" : ExceptT String Id Nat) ⦃ fun _ => False; EPostSlot.set R Lean.Order.bot ⦄ := by
  vcgen -simp
  trace_state
  exact h
