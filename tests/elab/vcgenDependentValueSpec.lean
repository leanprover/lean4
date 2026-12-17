import Std.WP
import Std.WP.Triple.SpecLemmas

set_option sym.debug true

/-!
# `vcgen` applies a spec whose value type depends on a spec parameter

`readReg r : M (T r)` reads a register file over the type family `T`. The `WP` instance of
`readReg_spec` is `EStateM.wpInst Unit σ (T r)` and depends on `r`, and the postcondition of a goal
about `readReg R.a` fixes its value type to `Nat` (#16905). A bind at `Nat` uses `readReg R.a` at
value type `Nat`, where no spec about `readReg r` applies. The `DefT` section repeats the first
example with `T` a `def`.
-/

open Std.WP

set_option experimental.vcgen true

inductive R where | a | b | c

abbrev T : R → Type | .a => Nat | .b => Bool | .c => Nat

abbrev M := EStateM Unit ((r : R) → T r)

def readReg (r : R) : M (T r) := do
  return (← get) r

@[spec] theorem readReg_spec (r : R) (Q : T r → ((r : R) → T r) → Prop)
    (E : Unit → ((r : R) → T r) → Prop) :
    Triple (readReg r) (fun s => Q (s r) s) Q E :=
  ⟨fun _ h => h⟩

example : ⦃fun s => s .a = 0⦄ readReg .a ⦃fun v _ => v = (0 : Nat)⦄ := by
  vcgen
  all_goals simp_all

example : ⦃fun s => s .a = 1 ∧ s .c = 2⦄ do let x ← readReg .a; let y ← readReg .c; return x + y
    ⦃fun v _ => v = (3 : Nat)⦄ := by
  vcgen
  all_goals simp_all

/--
error: No spec applicable to program readReg R.a in monad EStateM PUnit
  ((r : R) →
    match r with
    | R.a => Nat
    | R.b => Bool
    | R.c => Nat). Candidates were [SpecProof.global readReg_spec].
-/
#guard_msgs in
example : ⦃fun s => s .a = 0⦄ (do let x : Nat ← readReg .a; pure (x + 1) : M Nat)
    ⦃fun v _ => v = 1⦄ := by
  vcgen

namespace DefT

def T : R → Type | .a => Nat | .b => Bool | .c => Nat

abbrev M := EStateM Unit ((r : R) → T r)

def readReg (r : R) : M (T r) := do
  return (← get) r

@[spec] theorem readReg_spec (r : R) (Q : T r → ((r : R) → T r) → Prop)
    (E : Unit → ((r : R) → T r) → Prop) :
    Triple (readReg r) (fun s => Q (s r) s) Q E :=
  ⟨fun _ h => h⟩

example : ⦃fun s => s .a = (0 : Nat)⦄ readReg .a ⦃fun v _ => v = (0 : Nat)⦄ := by
  vcgen
  all_goals simp_all

end DefT
