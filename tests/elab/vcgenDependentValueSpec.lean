import Std.WP
import Std.WP.Triple.SpecLemmas

set_option sym.debug true

/-!
# `vcgen` applies a spec whose value type depends on a spec parameter

`readReg r : M (T r)` reads a register file over the type family `T`. The goal for `readReg R.a`
carries the value type `Nat`, which `T R.a` reduces to. `T R.c` reduces to `Nat` as well, so a
rule for `readReg R.a` at value type `Nat` must not serve `readReg R.c` (#16905). A bind at `Nat`
uses `readReg' R.a` at value type `Nat`, and no spec about `readReg' r` applies there.

The `DefT` section repeats the examples with `T` a `def`.

The `Tagged` section abuses definitional equality in the manner of `vcgenDefeqAbuseProg`: the
programs have type `Exp`, and the instance for `Tagged n Exp` reads `n`. `Spec.litK` is about
`Exp.lit k` at `Tagged k Exp`, so it applies to `Exp.lit 1` at `Tagged 1 Exp` and not at
`Tagged 3 Exp`.
-/

open Std.WP

set_option experimental.vcgen true

inductive R where | a | b | c

abbrev T : R → Type | .a => Nat | .b => Bool | .c => Nat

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

example : ⦃fun s => s .c = 0⦄ readReg .c ⦃fun v _ => v = (0 : Nat)⦄ := by
  vcgen
  all_goals simp_all [readReg, resultPost, bind, EStateM.bind, get, getThe, MonadState.get,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure]

example (r : R) : ⦃fun s => s r = s r⦄ readReg' r ⦃fun v s => v = s r⦄ := by
  vcgen
  all_goals simp_all

/--
error: No spec applicable to program readReg' R.a in monad EStateM PUnit
  ((r : R) →
    match r with
    | R.a => Nat
    | R.b => Bool
    | R.c => Nat). Candidates were [SpecProof.global readReg'_spec].
-/
#guard_msgs in
example : ⦃fun s => s .a = 0⦄ (do let x : Nat ← readReg' .a; pure (x + 1) : M Nat)
    ⦃fun v _ => v = 1⦄ := by
  vcgen

namespace Tagged

open Lean.Order

inductive Exp where
  | lit (k : Nat)

def Exp.eval : Exp → Nat
  | .lit k => k

def Tagged (_n : Nat) (α : Type) := α

instance : WP (Tagged n Exp) Nat Prop EStack⟨⟩ where
  trans e := Lean.Order.PredTrans.mk (fun Q _ => Q (Exp.eval e + n)) fun hQ _ h => hQ _ h

variable {Q : Nat → Prop} {eposts : EStack⟨⟩}

@[spec] theorem Spec.litK (k : Nat) :
    Triple (Prog := Tagged k Exp) (Exp.lit k) (Q (k + k)) Q eposts :=
  Triple.iff.mpr fun h => h

example : Triple (Prog := Tagged 1 Exp) (Exp.lit 1) True (fun r => r = 2) ⊥ := by
  vcgen

/--
error: No spec applicable to program Exp.lit 1 in monad Tagged 3. Candidates were [SpecProof.global Tagged.Spec.litK].
-/
#guard_msgs in
example : Triple (Prog := Tagged 3 Exp) (Exp.lit 1) True (fun r => r = 4) ⊥ := by
  vcgen

end Tagged

namespace DefT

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

end DefT
