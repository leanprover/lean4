import Std.WP
import Std.WP.Triple.SpecLemmas

set_option sym.debug true

/-!
# `vcgen` gives a `wp` application the type of its program

`readReg r : M (T r)` reads a register file over the type family `T`. A spec about `readReg r` has
value type `T r`. The last example binds `readReg' R.a` at `Nat`, which `T R.a` unfolds to, and
`vcgen` retypes that `wp` application to value type `T R.a` before it applies the spec.
-/

open Std.WP

set_option experimental.vcgen true

inductive R where | a | b | c

def T : R → Type | .a => Nat | .b => Bool | .c => Nat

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

def readReg' (r : R) : M (T r) := readReg r

@[spec] theorem readReg'_spec (r : R) (Q : T r → ((r : R) → T r) → Prop)
    (E : Unit → ((r : R) → T r) → Prop) :
    Triple (readReg' r) (fun s => Q (s r) s) Q E :=
  ⟨fun _ h => h⟩

-- 1: the issue's form at `R.a`
example : ⦃fun s => s .a = (0 : Nat)⦄ readReg .a ⦃fun v _ => v = (0 : Nat)⦄ := by
  vcgen
  all_goals simp_all [readReg, resultPost, bind, EStateM.bind, get, getThe, MonadState.get,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

-- 2: `R.b`
example : ⦃fun s => s .b = false⦄ readReg .b ⦃fun v _ => v = false⦄ := by
  vcgen
  all_goals simp_all [readReg, resultPost, bind, EStateM.bind, get, getThe, MonadState.get,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

-- 3: `R.c`, also `Nat`
example : ⦃fun s => s .c = (0 : Nat)⦄ readReg .c ⦃fun v _ => v = (0 : Nat)⦄ := by
  vcgen
  all_goals simp_all [readReg, resultPost, bind, EStateM.bind, get, getThe, MonadState.get,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

-- 4: local register
example (r : R) : ⦃fun s => s r = s r⦄ readReg' r ⦃fun v s => v = s r⦄ := by
  vcgen
  all_goals simp_all

-- 5: bind chain, result read at `Nat`
example : ⦃fun s => s .a = (1 : Nat) ∧ s .c = (2 : Nat)⦄
    (do
      let x ← readReg' .a
      let y ← readReg' .c
      pure ((show Nat from x) + (show Nat from y)) : M Nat)
    ⦃fun v _ => v = 3⦄ := by
  vcgen
  all_goals simp_all

-- 6: bind with the bound variable at `Nat`
example : ⦃fun s => s .a = (1 : Nat) ∧ s .c = (2 : Nat)⦄
    (do
      let x ← (show M Nat from readReg' .a)
      let y ← (show M Nat from readReg' .c)
      pure (x + y) : M Nat)
    ⦃fun v _ => v = 3⦄ := by
  vcgen
  all_goals simp_all
