import Std.WP

/-!
`Sym.unfoldReducible` contracts the projection `inst.f n` of a reducible instance `inst := { f := g }`
to `g n`, just as it contracts the application `h n` of a reducible function `h := g` to `g n`.
-/

namespace Apply

opaque P : Nat → Prop
opaque g : Nat → Nat

structure S where
  f : Nat → Nat

@[reducible] def h (n : Nat) : Nat := g n
@[reducible] def inst : S := { f := g }

example (hP : ∀ n, P (h n)) : P (g 0) := by
  sym => apply hP

example (hP : ∀ n, P (g n)) : P (h 0) := by
  sym => apply hP

example (hP : ∀ n, P (inst.f n)) : P (g 0) := by
  sym => apply hP

example (hP : ∀ n, P (g n)) : P (inst.f 0) := by
  sym => apply hP

end Apply

namespace VCGen

open Std.WP

set_option experimental.vcgen true

abbrev M := Except String

def g (n : Nat) : M Nat := pure n

structure S where
  f : Nat → M Nat

@[reducible] def inst : S := { f := g }

theorem inst_spec (n : Nat) : ⦃ True ⦄ inst.f n ⦃ fun r => r = n ⦄ := by
  vcgen [g] with finish

example (n : Nat) : ⦃ True ⦄ g n ⦃ fun r => r = n ⦄ := by
  vcgen [inst_spec] with finish

example (n : Nat) : ⦃ True ⦄ inst.f n ⦃ fun r => r = n ⦄ := by
  vcgen [inst_spec] with finish

end VCGen
