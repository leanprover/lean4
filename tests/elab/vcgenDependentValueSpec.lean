import Std.WP
import Std.WP.Triple.SpecLemmas

set_option sym.debug true

/-!
# `vcgen` applies a spec whose value type depends on a spec parameter

`readReg r : M (T r)` reads a register file over the type family `T`. The goal for `readReg R.a`
carries the value type `Nat`, which `T R.a` reduces to.
-/

open Std.WP

set_option experimental.vcgen true

inductive R where | a | b

abbrev T : R → Type | .a => Nat | .b => Bool

abbrev M := EStateM Unit ((r : R) → T r)

def readReg (r : R) : M (T r) := do
  return (← get) r

def resultPost {σ α ε : Type} (Q : α → σ → Prop) (E : ε → σ → Prop) :
    EStateM.Result ε σ α → Prop
  | .ok a s => Q a s
  | .error e s => E e s

@[spec] theorem readReg_spec (r : R) (Q : T r → ((r : R) → T r) → Prop)
    (E : Unit → ((r : R) → T r) → Prop) :
    Triple (readReg r) (fun s => resultPost Q E (readReg r s)) Q E :=
  ⟨fun _ h => h⟩

example : ⦃fun s => s .a = 0⦄ readReg .a ⦃fun v _ => v = (0 : Nat)⦄ := by
  vcgen
  all_goals simp_all [readReg, resultPost, bind, EStateM.bind, get, getThe, MonadState.get,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

example : ⦃fun s => s .b = false⦄ readReg .b ⦃fun v _ => v = false⦄ := by
  vcgen
  all_goals simp_all [readReg, resultPost, bind, EStateM.bind, get, getThe, MonadState.get,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

def readReg' (r : R) : M (T r) := readReg r

@[spec] theorem readReg'_spec (r : R) (Q : T r → ((r : R) → T r) → Prop)
    (E : Unit → ((r : R) → T r) → Prop) :
    Triple (readReg' r) (fun s => Q (s r) s) Q E :=
  ⟨fun _ h => h⟩

example : ⦃fun s => s .a = 0⦄ do let x ← readReg' .a; let y ← readReg' .a; return x + y
    ⦃fun v _ => v = (0 : Nat)⦄ := by
  vcgen
  all_goals simp_all
