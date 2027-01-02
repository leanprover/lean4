/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from leanprover/con-leche. See README.md for the source revision.
-/
module

@[expose] public section

/-!
The model assumes a set theory with a countable chain of Grothendieck universes.
All operations used by `Expr.eval` are defined from these assumptions.
-/

namespace Lean.Semantics

universe u

def Equinumerous {V : Type u} (mem : V → V → Prop) (y u : V) : Prop :=
  ∃ f : V → V,
    (∀ z, mem z y → mem (f z) u) ∧
    (∀ z z', mem z y → mem z' y → f z = f z' → z = z') ∧
    (∀ w, mem w u → ∃ z, mem z y ∧ f z = w)

def IsTGUniverse {V : Type u} (mem : V → V → Prop) (u : V) : Prop :=
  (∀ y z, mem y u → mem z y → mem z u) ∧
  (∀ y z, mem y u → (∀ w, mem w z → mem w y) → mem z u) ∧
  (∀ y, mem y u → ∃ p, mem p u ∧ ∀ z, (∀ w, mem w z → mem w y) → mem z p) ∧
  (∀ y, (∀ w, mem w y → mem w u) → Equinumerous mem y u ∨ mem y u)

class SetTheory (V : Type u) where
  Mem : V → V → Prop
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  upair : V → V → V
  mem_upair : ∀ {z a b : V}, Mem z (upair a b) ↔ z = a ∨ z = b
  sUnion : V → V
  mem_sUnion : ∀ {z x : V}, Mem z (sUnion x) ↔ ∃ y, Mem y x ∧ Mem z y
  power : V → V
  mem_power : ∀ {z x : V}, Mem z (power x) ↔ ∀ w, Mem w z → Mem w x
  regularity : ∀ x : V, (∃ y, Mem y x) → ∃ y, Mem y x ∧ ¬ ∃ z, Mem z y ∧ Mem z x
  image : (V → V) → V → V
  mem_image : ∀ {f : V → V} {a z : V}, Mem z (image f a) ↔ ∃ w, Mem w a ∧ z = f w
  univChain : Nat → V
  univChain_mem : ∀ n : Nat, Mem (univChain n) (univChain (n + 1))
  univChain_tg : ∀ n : Nat, IsTGUniverse Mem (univChain n)

namespace SetTheory

scoped infix:50 " ∈ˢ " => Mem

variable {V : Type u} [SetTheory V]

theorem empty_exists : ∃ e : V, ∀ z, ¬ z ∈ˢ e := by
  obtain ⟨htrans, -, -, -⟩ := univChain_tg (V := V) 1
  obtain ⟨y, hy, hmin⟩ :=
    regularity (univChain (V := V) 1) ⟨univChain 0, univChain_mem 0⟩
  exact ⟨y, fun z hz => hmin ⟨z, hz, htrans y z hy hz⟩⟩

noncomputable def empty : V := Classical.choose empty_exists

open Classical

noncomputable def sep (a : V) (p : V → Prop) : V :=
  if h : ∃ x, x ∈ˢ a ∧ p x then
    image (fun x => if p x then x else Classical.choose h) a
  else empty

noncomputable def sing (a : V) : V := upair a a

noncomputable def kpair (a b : V) : V := upair (sing a) (upair a b)

/- All proofs denote `pt`. Its tag is chosen so that `pt` is neither a
Kuratowski pair nor a function graph. -/
noncomputable def ptTag : V := upair empty (sing (sing empty))

noncomputable def pt : V := sing ptTag

noncomputable def unitSet : V := sing pt

noncomputable def univZero : V := power unitSet

noncomputable def truthVal (p : Prop) : V := if p then unitSet else empty

noncomputable def sfst (p : V) : V :=
  if h : ∃ a b, p = kpair a b then Classical.choose h else pt

noncomputable def ssnd (p : V) : V :=
  if h : ∃ a b, p = kpair a b then Classical.choose (Classical.choose_spec h)
  else pt

noncomputable def graph (F : V → V) (A : V) : V :=
  image (fun x => kpair x (F x)) A

noncomputable def app (f a : V) : V :=
  if f = pt then pt else sUnion (sep (sUnion (sUnion f)) (fun y => kpair a y ∈ˢ f))

noncomputable def sigmaPairs (A : V) (B : V → V) : V :=
  sUnion (image (fun x => image (fun y => kpair x y) (B x)) A)

noncomputable def piSet (A : V) (B : V → V) : V :=
  sep (power (sigmaPairs A B))
    (fun f => ∀ x, x ∈ˢ A → ∃ y, kpair x y ∈ˢ f ∧ ∀ y', kpair x y' ∈ˢ f → y' = y)

/- `Sort 0` contains the two subsets of `{pt}`. At higher levels, a type
is either a truth value or a set distinct from `pt` that excludes `pt`. -/
noncomputable def tg : Nat → V
  | 0 => univZero
  | n + 1 => univChain (n + 2)

def Strict (X : V) : Prop := X ≠ pt ∧ ¬ pt ∈ˢ X

def IsTy (X : V) : Prop := X ∈ˢ univZero ∨ Strict X

noncomputable def tyU (n : Nat) : V := if n = 0 then tg 0 else sep (tg n) IsTy

noncomputable def univ : Nat → V := tyU

/- A dependent product of propositions is a proposition. A function
whose values are all proofs denotes `pt`. -/
noncomputable def piR (v : Nat) (A : V) (B : V → V) : V :=
  if v = 0 then truthVal (∀ x, x ∈ˢ A → ∃ y, y ∈ˢ B x) else piSet A B

noncomputable def lamR (v : Nat) (A : V) (F : V → V) : V :=
  if v = 0 then pt else graph F A

noncomputable def propN (A : V) (B : V → V) : Nat :=
  if ∀ x, x ∈ˢ A → B x ∈ˢ (univZero : V) then 0 else 1

noncomputable def ptN (A : V) (F : V → V) : Nat :=
  if ∀ x, x ∈ˢ A → F x = pt then 0 else 1

noncomputable def piV (A : V) (B : V → V) : V := piR (propN A B) A B

noncomputable def lamV (A : V) (F : V → V) : V := lamR (ptN A F) A F

end SetTheory

end Lean.Semantics
