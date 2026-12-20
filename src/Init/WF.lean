/-
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
public import Init.BinderNameHint
public import Init.Grind.Tactics
public import Init.Data.Prod.Lex
import Init.Data.Nat.Basic

public section

@[expose] section

universe u v

/--
A value `x` is *accessible* under `r` if every `y` with `r y x` is accessible.
This is an inductive definition. A value which is minimal with respect to `r` is immediately
accessible.

Accessibility rules out an infinite descending sequence starting at `x`, with
`r y₀ x`, `r y₁ y₀`, and so on. Classically, the absence of such a sequence also implies
accessibility.
-/
inductive Acc {α : Sort u} (r : α → α → Prop) : α → Prop where
  /-- Proves accessibility of `x` from accessibility of all its predecessors. -/
  | intro (x : α) (h : (y : α) → r y x → Acc r y) : Acc r x

/-- Non-dependent `Acc.rec`. For motives that are not propositions, use `Acc.ndrec'`. -/
theorem Acc.ndrec {α : Sort u} {r : α → α → Prop} {C : α → Prop}
    (m : (x : α) → ((y : α) → r y x → Acc r y) → ((y : α) → (a : r y x) → C y) → C x)
    {a : α} (n : Acc r a) : C a :=
  n.rec m

/-- Non-dependent `Acc.recOn`. For motives that are not propositions, use `Acc.ndrecOn'`. -/
theorem Acc.ndrecOn {α : Sort u} {r : α → α → Prop} {C : α → Prop}
    {a : α} (n : Acc r a)
    (m : (x : α) → ((y : α) → r y x → Acc r y) → ((y : α) → (a : r y x) → C y) → C x)
    : C a :=
  n.rec m

namespace Acc
variable {α : Sort u} {r : α → α → Prop}

/-- Every predecessor of an accessible value is accessible. -/
theorem inv {x y : α} (h₁ : Acc r x) (h₂ : r y x) : Acc r y :=
  match h₁ with
  | .intro _ h => h y h₂

end Acc

/--
A relation `r` is *well-founded* if every value is accessible under `r`.

A function terminates if each recursive call decreases its argument according to such a relation.

Well-founded relations are sometimes called *Artinian* or said to satisfy the descending chain
condition.
-/
structure WellFounded {α : Sort u} (r : α → α → Prop) : Prop where
  intro ::
  /-- Every value is accessible under a well-founded relation. -/
  acc : ∀ a, Acc r a

attribute [deprecated_arg h acc (since := "2026-12-15")] WellFounded.intro

/--
The default well-founded relation for termination measures of type `α`.

For a recursive call from measure `x` to measure `y`, Lean asks for a proof of
`WellFoundedRelation.Rel y x`. Use `WellFounded.wrap` to select a different relation.
-/
class WellFoundedRelation (α : Sort u) where
  /-- A well-founded relation on `α`. -/
  Rel : α → α → Prop
  /-- A proof that `Rel` is well-founded. -/
  wellFounded : WellFounded Rel

attribute [deprecated_arg rel Rel (since := "2026-12-15")] WellFoundedRelation.mk
attribute [deprecated_arg wf wellFounded (since := "2026-12-15")] WellFoundedRelation.mk

@[deprecated WellFoundedRelation.Rel (since := "2026-12-15")]
abbrev WellFoundedRelation.rel := @WellFoundedRelation.Rel

@[deprecated WellFoundedRelation.wellFounded (since := "2026-12-15")]
abbrev WellFoundedRelation.wf := @WellFoundedRelation.wellFounded

namespace WellFounded

@[deprecated WellFounded.acc (since := "2026-12-15")]
theorem apply {α : Sort u} {r : α → α → Prop} (wf : WellFounded r) (a : α) : Acc r a :=
  wf.acc a

/--
Graph of a well-founded fixpoint: `FixGraph F x c` holds when `c : C x` is the value
obtained by unfolding `F` along the accessibility tree. This recursive `Prop` inductive
is used to define `WellFounded.fix` without large elimination of `Acc`.
-/
inductive FixGraph {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) : (x : α) → C x → Prop where
  | mk (x : α) (g : (y : α) → r y x → C y)
       (ih : ∀ (y : α) (h : r y x), FixGraph F y (g y h))
       : FixGraph F x (F x g)

theorem FixGraph.nonempty
    {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) {x : α} (acx : Acc r x) :
    Nonempty {c : C x // FixGraph F x c} := by
  induction acx with
  | intro x' _ ih =>
    refine ⟨?_⟩
    refine ⟨F x' (fun y h => (Classical.choice (ih y h)).val),
            FixGraph.mk x' _ (fun y h => ?_)⟩
    exact (Classical.choice (ih y h)).property

theorem FixGraph.unique
    {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x)
    {x : α} {c₁ c₂ : C x} (h₁ : FixGraph F x c₁) (h₂ : FixGraph F x c₂) : c₁ = c₂ := by
  induction h₁ with
  | mk x _ _ ih =>
    cases h₂ with
    | mk _ _ h =>
      exact congrArg (F x) (funext fun y => funext fun p => ih y p (h y p))

/--
Evaluates the recursive step `F` at an accessible input `x`. Each recursive call to a
predecessor `y` obtains its accessibility proof from `Acc.inv`. Use `WellFounded.fix` when
the relation is well-founded on the entire domain.
-/
noncomputable def fixF
    {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (a : Acc r x) : C x :=
  (Classical.choice (FixGraph.nonempty F a)).val

theorem fixGraph_fixF
    {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α) (acx : Acc r x) :
    FixGraph F x (fixF F x acx) :=
  (Classical.choice (FixGraph.nonempty F acx)).property

section
variable {α : Sort u} {r : α → α → Prop}

/--
Well-founded induction on `a`. To prove `C x`, the step `h` may assume `C y` for every
predecessor `y` with `r y x`. With `hwf : WellFounded r`, use
`induction a using WellFounded.induction hwf` to apply this principle.
-/
theorem induction (hwf : WellFounded r) {C : α → Prop} (a : α)
    (h : ∀ x, (∀ y, r y x → C y) → C x) : C a :=
  (hwf.acc a).ndrecOn fun x _ ih => h x ih

variable {C : α → Sort v}
variable (F : ∀ x, (∀ y, r y x → C y) → C x)

theorem fixF_eq (x : α) (acx : Acc r x) :
    fixF F x acx = F x (fun (y : α) (p : r y x) => fixF F y (Acc.inv acx p)) := by
  have h1 : FixGraph F x (fixF F x acx) := fixGraph_fixF F x acx
  have h2 : FixGraph F x (F x (fun y p => fixF F y (Acc.inv acx p))) :=
    FixGraph.mk x _ (fun y h => fixGraph_fixF F y (Acc.inv acx h))
  exact FixGraph.unique F h1 h2

/--
Pairs `x` with a proof of `Acc r x`. In a `termination_by` clause, `h.wrap x` selects
the relation `r` proved well-founded by `h`.

For example, the first component of the pair grows at each recursive call to `transfer`.
Wrapping the pair lets us compare only its second component.

```
theorem bySecond : WellFounded (fun p q : Nat × Nat => p.2 < q.2) :=
  WellFounded.invImage Prod.snd Nat.wellFoundedRelation.wellFounded

def transfer (p : Nat × Nat) : Nat :=
  match p with
  | (n, 0) => n
  | (n, k + 1) => transfer (n + 1, k)
termination_by bySecond.wrap p
decreasing_by exact Nat.lt_succ_self _
```
-/
def wrap {α : Sort u} {r : α → α → Prop} (h : WellFounded r) (x : α) : {x : α // Acc r x} :=
  ⟨_, h.acc x⟩

@[simp]
theorem val_wrap {α : Sort u} {r : α → α → Prop} (h : WellFounded r) (x : α) :
    (h.wrap x).val = x := (rfl)

end

variable {α : Sort u} {C : α → Sort v} {r : α → α → Prop}

/--
Defines a function by well-founded recursion. To compute `hwf.fix F x`, the step `F` receives
`x` and a function that supplies the result at each `y` given a proof of `r y x`.

Lean uses this operator to elaborate well-founded recursive definitions. Use
`WellFounded.fix_eq` to unfold a call in a proof.
-/
noncomputable def fix (hwf : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : C x :=
  fixF F x (hwf.acc x)

theorem fix_eq (hwf : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) :
    fix hwf F x = F x (fun y _ => fix hwf F y) :=
  fixF_eq F x (hwf.acc x)

@[deprecated "Use `hwf.fix h a` instead of `hwf.recursion a h`." (since := "2026-12-15")]
noncomputable def recursion (hwf : WellFounded r) {C : α → Sort v} (a : α)
    (h : ∀ x, (∀ y, r y x → C y) → C x) : C a :=
  hwf.fix h a

end WellFounded

namespace Acc
variable {α : Sort u} {r : α → α → Prop}

/--
A replacement for `Acc.rec` at motives that are not propositions.

`Acc.rec` only eliminates into `Prop`, so that the kernel never has to reduce a proof.
`Acc.rec'` has the signature `Acc.rec` would have with large elimination — any motive in
`Sort v`, including one that mentions the accessibility proof — but obtains its result from
`Classical.choice` rather than by recursion, and is `@[irreducible]`. Compiled code is unaffected:
the `@[csimp]` lemma `Acc.rec'_eq_recC` rewrites it to a directly recursive implementation.

What such a move costs is the iota rule: `Acc.rec' intro (Acc.intro x h)` is only propositionally
equal to `intro x h …`, via `Acc.rec'_intro`. To port code that uses `Acc.rec` at a non-`Prop`
motive:

* rewrite `Acc.rec`, `Acc.recOn`, `Acc.ndrec` and `Acc.ndrecOn` to `Acc.rec'`, `Acc.recOn'`,
  `Acc.ndrec'` and `Acc.ndrecOn'`, and `induction h with | intro ..` to
  `induction h using Acc.rec' with | intro ..`;
* prove unfolding equations with `Acc.rec'_eq` where `rfl` used to work. Since `rw` matches on
  the head symbol, `Acc.recOn'` and friends have to be unfolded first, as in
  `rw [myDef, Acc.recOn', Acc.rec'_eq]`.
-/
@[irreducible, elab_as_elim] noncomputable def rec'.{v', u'} {α : Sort u'} {r : α → α → Prop}
    {motive : (a : α) → Acc r a → Sort v'}
    (intro : (x : α) → (h : (y : α) → r y x → Acc r y) →
      ((y : α) → (hy : r y x) → motive y (h y hy)) → motive x (Acc.intro x h))
    {a : α} (t : Acc r a) : motive a t :=
  -- The motive is closed over the accessibility proof so that it fits `fixF`'s
  -- proof-independent `C`; this stays in `Sort v` because `Acc r x` is a proposition.
  WellFounded.fixF (C := fun x => (h : Acc r x) → motive x h)
    (fun x ih h => intro x (fun _ hy => h.inv hy) (fun y hy => ih y hy (h.inv hy)))
    a t t

unseal rec' in
/-- The propositional replacement for the iota rule of `Acc.rec`. -/
theorem rec'_intro {motive : (a : α) → Acc r a → Sort v}
    (intro : (x : α) → (h : (y : α) → r y x → Acc r y) →
      ((y : α) → (hy : r y x) → motive y (h y hy)) → motive x (Acc.intro x h))
    (x : α) (h : (y : α) → r y x → Acc r y) :
    -- `motive` is passed explicitly: `rec'` is `@[elab_as_elim]`, and letting the eliminator
    -- elaborator infer it here yields a motive that ignores its `Acc` argument, which no
    -- longer matches actual `Acc.rec'` applications.
    rec' (motive := motive) intro (Acc.intro x h)
      = intro x h (fun y hy => rec' (motive := motive) intro (h y hy)) := by
  let C : α → Sort v := fun x => (h : Acc r x) → motive x h
  let F : (x : α) → ((y : α) → r y x → C y) → C x :=
    fun x ih h => intro x (fun _ hy => h.inv hy) (fun y hy => ih y hy (h.inv hy))
  exact congrFun (WellFounded.fixF_eq F x (Acc.intro x h)) (Acc.intro x h)

/--
Unfolds `Acc.rec'` at an arbitrary accessibility proof, which is what proofs that used to close
an unfolding equation by `rfl` need. Unlike `Acc.rec'_intro` this matches any `Acc.rec' intro t`,
since `t` need not be in `Acc.intro _ _` form.
-/
theorem rec'_eq {motive : (a : α) → Acc r a → Sort v}
    (intro : (x : α) → (h : (y : α) → r y x → Acc r y) →
      ((y : α) → (hy : r y x) → motive y (h y hy)) → motive x (Acc.intro x h))
    {a : α} (t : Acc r a) :
    rec' (motive := motive) intro t
      = intro a (fun _ hy => t.inv hy) (fun _ hy => rec' (motive := motive) intro (t.inv hy)) :=
  rec'_intro intro a fun _ hy => t.inv hy

/-- `Acc.recOn` at motives that are not propositions. See `Acc.rec'`. -/
@[elab_as_elim, reducible] noncomputable def recOn'.{v', u'} {α : Sort u'}
    {r : α → α → Prop} {motive : (a : α) → Acc r a → Sort v'} {a : α} (t : Acc r a)
    (intro : (x : α) → (h : (y : α) → r y x → Acc r y) →
      ((y : α) → (hy : r y x) → motive y (h y hy)) → motive x (Acc.intro x h)) : motive a t :=
  rec' intro t

/-- `Acc.ndrec` at motives that are not propositions. See `Acc.rec'`. -/
@[reducible] noncomputable def ndrec'.{v', u'} {α : Sort u'} {r : α → α → Prop} {C : α → Sort v'}
    (m : (x : α) → ((y : α) → r y x → Acc r y) → ((y : α) → r y x → C y) → C x)
    {a : α} (n : Acc r a) : C a :=
  rec' m n

/-- `Acc.ndrecOn` at motives that are not propositions. See `Acc.rec'`. -/
@[reducible] noncomputable def ndrecOn'.{v', u'} {α : Sort u'} {r : α → α → Prop}
    {C : α → Sort v'} {a : α} (n : Acc r a)
    (m : (x : α) → ((y : α) → r y x → Acc r y) → ((y : α) → r y x → C y) → C x) : C a :=
  rec' m n

end Acc

/-- The empty relation makes every element accessible. -/
@[instance_reducible]
def WellFoundedRelation.empty {α : Sort u} : WellFoundedRelation α where
  Rel := emptyRelation
  wellFounded.acc a := .intro a fun _ h => False.elim h

section
variable {α : Sort u} {r q : α → α → Prop}

theorem Acc.subrelation {a : α} (h₁ : Subrelation q r) (ac : Acc r a) : Acc q a := by
  induction ac with
  | intro x _ ih => exact .intro x fun y h => ih y (h₁ h)

theorem WellFounded.subrelation (h₁ : Subrelation q r) (h₂ : WellFounded r) : WellFounded q :=
  ⟨fun a => (h₂.acc a).subrelation @h₁⟩

end

section
variable {α : Sort u} {β : Sort v} {r : β → β → Prop}

theorem Acc.invImage {a : α} (f : α → β) (ac : Acc r (f a)) : Acc (InvImage r f) a :=
  aux f ac a rfl
where
  aux (f : α → β) {b : β} (ac : Acc r b) : (x : α) → f x = b → Acc (InvImage r f) x :=
    Acc.recOn ac fun _ _ ih => fun _ e => Acc.intro _ (fun y lt => ih (f y) (e ▸ lt) y rfl)


theorem WellFounded.invImage (f : α → β) (h : WellFounded r) : WellFounded (InvImage r f) :=
  ⟨fun a => (h.acc (f a)).invImage f⟩

end

/--
Compares values by applying `f` to both of them.

The resulting relation holds between `x` and `y` exactly when `h.Rel (f x) (f y)` holds.
-/
@[reducible] def WellFoundedRelation.invImage (f : α → β) (h : WellFoundedRelation β) : WellFoundedRelation α where
  Rel := InvImage h.Rel f
  wellFounded := h.wellFounded.invImage f

open Relation

theorem Acc.transGen (h : Acc r a) : Acc (TransGen r) a := by
  induction h with
  | intro x _ H =>
    refine Acc.intro x fun y hy ↦ ?_
    cases hy with
    | single hyx => exact H y hyx
    | tail hyz hzx => exact (H _ hzx).inv hyz

theorem acc_transGen_iff : Acc (TransGen r) a ↔ Acc r a :=
  ⟨Acc.subrelation TransGen.single, Acc.transGen⟩

/--
If `Acc r x` holds and `y` is transitively related to `x`, then `Acc r y` holds, too.
-/
theorem Acc.inv_of_transGen {x y : α} (h₁ : Acc r x) (h₂ : Relation.TransGen r y x) : Acc r y :=
  acc_transGen_iff.mp (h₁.transGen.inv h₂)

theorem WellFounded.transGen (h : WellFounded r) : WellFounded (TransGen r) :=
  ⟨fun a ↦ (h.acc a).transGen⟩

namespace Nat

/-- The well-founded strict order on natural numbers. -/
@[instance_reducible]
def wellFoundedRelation : WellFoundedRelation Nat where
  Rel := (· < ·)
  wellFounded.acc n := by
    induction n with
    | zero => exact .intro 0 fun m h => absurd h (Nat.not_lt_zero m)
    | succ n ih =>
      refine .intro (n + 1) fun m h => ?_
      match Nat.lt_succ_iff_lt_or_eq.mp h with
      | .inl h => exact ih.inv h
      | .inr e => exact e ▸ ih

/--
Strong induction on the natural numbers.

To construct `motive n`, the step `ind` may use a value of `motive m` for every `m < n`.
-/
@[elab_as_elim] protected noncomputable def strongRecOn
    {motive : Nat → Sort u}
    (n : Nat)
    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n :=
  Nat.wellFoundedRelation.wellFounded.fix ind n

/--
Strong induction with a separate zero case. At `n + 1`, the step `ind` may use a value of
`motive m` for every `m ≤ n`.
-/
@[elab_as_elim] protected noncomputable def caseStrongRecOn
    {motive : Nat → Sort u}
    (a : Nat)
    (zero : motive 0)
    (ind : ∀ n, (∀ m, m ≤ n → motive m) → motive (succ n)) : motive a :=
  Nat.strongRecOn a fun n =>
    match n with
    | 0   => fun _  => zero
    | n+1 => fun h₁ => ind n (λ _ h₂ => h₁ _ (lt_succ_of_le h₂))

end Nat

/-- Compares `x` and `y` by `f x < f y`. A recursive call must strictly decrease `f`. -/
abbrev WellFoundedRelation.measure {α : Sort u} (f : α → Nat) : WellFoundedRelation α :=
  WellFoundedRelation.invImage f Nat.wellFoundedRelation

/--
Compares `x` and `y` by `sizeOf x < sizeOf y`. This low-priority instance supplies a termination
relation for types with a `SizeOf` instance when no more specific instance takes precedence.
-/
abbrev WellFoundedRelation.sizeOf {α : Sort u} [SizeOf α] : WellFoundedRelation α :=
  WellFoundedRelation.measure SizeOf.sizeOf

attribute [instance low] WellFoundedRelation.sizeOf

namespace Prod

section
variable {α : Type u} {β : Type v}
variable (ra  : α → α → Prop)
variable (rb  : β → β → Prop)

/-- Two pairs are related when both corresponding components are related. -/
inductive Rel : α × β → α × β → Prop where
  | intro {a₁ b₁ a₂ b₂} (h₁ : ra a₁ a₂) (h₂ : rb b₁ b₂) : Rel (a₁, b₁) (a₂, b₂)

theorem Rel.left {ra rb} {p₁ p₂ : α × β} : Rel ra rb p₁ p₂ → ra p₁.1 p₂.1
  | ⟨h, _⟩ => h

theorem Rel.right {ra rb} {p₁ p₂ : α × β} : Rel ra rb p₁ p₂ → rb p₁.2 p₂.2
  | ⟨_, h⟩ => h

end

section

variable {α : Type u} {β : Type v}
variable {ra  : α → α → Prop} {rb  : β → β → Prop}

theorem acc_lex {a : α} (aca : Acc ra a) (acb : (b : β) → Acc rb b) (b : β) :
    Acc (Prod.Lex ra rb) (a, b) := by
  induction aca generalizing b with
  | intro xa _ iha =>
    induction (acb b) with
    | intro xb _ ihb =>
      refine .intro (xa, xb) fun (a, b) lt => ?_
      match lt with
      | .inl h => exact iha _ h _
      | .inr ⟨e, h⟩ => subst e; exact ihb b h

theorem wellFounded_lex (ha : WellFounded ra) (hb : WellFounded rb) :
    WellFounded (Prod.Lex ra rb) :=
  ⟨fun (a, b) => acc_lex (ha.acc a) hb.acc b⟩

/--
The default well-founded relation on pairs is lexicographic. A recursive call must decrease
the first component according to `ha`, or keep it fixed and decrease the second according to `hb`.
-/
@[reducible] def _root_.WellFoundedRelation.prodLex
    (ha : WellFoundedRelation α) (hb : WellFoundedRelation β) : WellFoundedRelation (α × β) where
  Rel := Prod.Lex ha.Rel hb.Rel
  wellFounded := wellFounded_lex ha.wellFounded hb.wellFounded

instance [ha : WellFoundedRelation α] [hb : WellFoundedRelation β] : WellFoundedRelation (α × β) :=
  ha.prodLex hb

theorem Rel.lex (a b : α × β) (h : Rel ra rb a b) : Prod.Lex ra rb a b := by
  cases h with
  | intro h₁ _ => exact Prod.Lex.left _ _ h₁

theorem wellFounded_rel_of_left (ha : WellFounded ra) : WellFounded (Rel ra rb) :=
  WellFounded.subrelation Rel.left (ha.invImage Prod.fst)

theorem wellFounded_rel_of_right (hb : WellFounded rb) : WellFounded (Rel ra rb) :=
  WellFounded.subrelation Rel.right (hb.invImage Prod.snd)

/-- The relational product is well-founded if its first component is. -/
@[instance_reducible]
def _root_.WellFoundedRelation.prodRelLeft (ha : WellFoundedRelation α) (rb : β → β → Prop) :
    WellFoundedRelation (α × β) where
  Rel := Rel ha.Rel rb
  wellFounded := wellFounded_rel_of_left ha.wellFounded

/-- The relational product is well-founded if its second component is. -/
@[instance_reducible]
def _root_.WellFoundedRelation.prodRelRight (ra : α → α → Prop) (hb : WellFoundedRelation β) :
    WellFoundedRelation (α × β) where
  Rel := Rel ra hb.Rel
  wellFounded := wellFounded_rel_of_right hb.wellFounded

@[deprecated "Use `ha.prodRelLeft hb.Rel` or `hb.prodRelRight ha.Rel`." (since := "2026-12-15")]
abbrev rprod (ha : WellFoundedRelation α) (hb : WellFoundedRelation β) : WellFoundedRelation (α × β) :=
  ha.prodRelLeft hb.Rel

end

end Prod

namespace PSigma
section
variable {α : Sort u} {β : α → Sort v}
variable  (r  : α → α → Prop)
variable  (s  : ∀ a, β a → β a → Prop)

/--
Lexicographic order on dependent pairs. The first components are compared using `r`.
When both first components are `a`, the second components can be compared using `s a`.
-/
inductive Lex : PSigma β → PSigma β → Prop where
  | left  : ∀ {a₁ : α} (b₁ : β a₁) {a₂ : α} (b₂ : β a₂), r a₁ a₂ → Lex ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  | right : ∀ (a : α)  {b₁ b₂ : β a}, s a b₁ b₂ → Lex ⟨a, b₁⟩ ⟨a, b₂⟩

end

section
variable {α : Sort u} {β : α → Sort v}
variable {r  : α → α → Prop} {s : ∀ (a : α), β a → β a → Prop}

theorem acc_lex {a} (aca : Acc r a) (acb : (a : α) → WellFounded (s a)) (b : β a) : Acc (Lex r s) ⟨a, b⟩ := by
  induction aca with
  | intro xa _ iha =>
    induction ((acb xa).acc b) with
    | intro xb _ ihb =>
      refine .intro _ fun _ lt => ?_
      cases lt with
      | left b _ h => exact iha _ h b
      | right _ h => exact ihb _ h

theorem wellFounded_lex (ha : WellFounded r) (hb : ∀ a, WellFounded (s a)) :
    WellFounded (Lex r s) :=
  ⟨fun ⟨a, b⟩ => acc_lex (ha.acc a) hb b⟩

/-- The default well-founded relation on dependent pairs uses `PSigma.Lex`. -/
@[reducible] def _root_.WellFoundedRelation.pSigmaLex (ha : WellFoundedRelation α)
    (hb : ∀ a, WellFoundedRelation (β a)) : WellFoundedRelation (PSigma β) where
  Rel := Lex ha.Rel (fun a => (hb a).Rel)
  wellFounded := wellFounded_lex ha.wellFounded (fun a => (hb a).wellFounded)

instance [ha : WellFoundedRelation α] [hb : ∀ a, WellFoundedRelation (β a)] :
    WellFoundedRelation (PSigma β) :=
  ha.pSigmaLex hb

end

section
variable {α : Sort u} {β : Sort v}

/-- Specializes `PSigma.Lex` to pairs whose second component has a fixed type. -/
def LexNDep (r : α → α → Prop) (s : β → β → Prop) :=
  Lex r (fun _ => s)

theorem wellFounded_lexNDep {r : α → α → Prop} {s : β → β → Prop}
    (ha : WellFounded r) (hb : WellFounded s) : WellFounded (LexNDep r s) :=
  wellFounded_lex ha (fun _ => hb)

end

section
variable {α : Sort u} {β : Sort v}

/--
Reverse lexicographic order on pairs with a fixed second component type. Compare the second
components using `s`, and use `r` to compare the first components when the second components agree.
-/
inductive RevLex (r  : α → α → Prop) (s  : β → β → Prop) : @PSigma α (fun _ => β) → @PSigma α (fun _ => β) → Prop where
  | left  : {a₁ a₂ : α} → (b : β) → r a₁ a₂ → RevLex r s ⟨a₁, b⟩ ⟨a₂, b⟩
  | right : (a₁ : α) → {b₁ : β} → (a₂ : α) → {b₂ : β} → s b₁ b₂ → RevLex r s ⟨a₁, b₁⟩ ⟨a₂, b₂⟩

end

section
variable {α : Sort u} {β : Sort v}
variable {r  : α → α → Prop} {s : β → β → Prop}

theorem acc_revLex {b} (acb : Acc s b) (aca : (a : α) → Acc r a) :
    (a : α) → Acc (RevLex r s) ⟨a, b⟩ := by
  induction acb with
  | intro xb _ ihb =>
    intro a
    induction (aca a) with
    | intro xa _ iha =>
      refine .intro _ fun _ lt => ?_
      cases lt with
      | left _ h => exact iha _ h
      | right a _ h => exact ihb _ h a

theorem wellFounded_revLex (ha : WellFounded r) (hb : WellFounded s) : WellFounded (RevLex r s) :=
  ⟨fun ⟨a, b⟩ => acc_revLex (hb.acc b) ha.acc a⟩

/-- Combines two well-founded relations using `PSigma.RevLex`, comparing second components first. -/
@[reducible] def _root_.WellFoundedRelation.pSigmaRevLex
    (ha : WellFoundedRelation α) (hb : WellFoundedRelation β) :
    WellFoundedRelation (PSigma fun _ : α => β) where
  Rel := RevLex ha.Rel hb.Rel
  wellFounded := wellFounded_revLex ha.wellFounded hb.wellFounded

end

section

/-- Compares only the second components of pairs, allowing the first components to vary freely. -/
def SkipLeft (α : Type u) {β : Type v} (s : β → β → Prop) : @PSigma α (fun _ => β) → @PSigma α (fun _ => β) → Prop :=
  RevLex emptyRelation s

/-- Uses `hb` to compare the second components of pairs and ignores the first components. -/
@[instance_reducible]
def _root_.WellFoundedRelation.pSigmaSkipLeft (α : Type u) {β : Type v} (hb : WellFoundedRelation β) :
    WellFoundedRelation (PSigma fun _ : α => β) where
  Rel := SkipLeft α hb.Rel
  wellFounded := wellFounded_revLex WellFoundedRelation.empty.wellFounded hb.wellFounded

theorem SkipLeft.intro {α : Type u} {β : Type v} {b₁ b₂ : β} {s : β → β → Prop}
    (a₁ a₂ : α) (h : s b₁ b₂) : SkipLeft α s ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ :=
  RevLex.right _ _ h

end

end PSigma

@[deprecated WellFoundedRelation.empty (since := "2026-12-15")]
abbrev emptyWf := @WellFoundedRelation.empty

@[deprecated Acc.subrelation (since := "2026-12-15")]
abbrev Subrelation.accessible := @Acc.subrelation

@[deprecated WellFounded.subrelation (since := "2026-12-15")]
abbrev Subrelation.wf := @WellFounded.subrelation

@[deprecated Acc.invImage (since := "2026-12-15")]
abbrev InvImage.accessible := @Acc.invImage

@[deprecated WellFounded.invImage (since := "2026-12-15")]
abbrev InvImage.wf := @WellFounded.invImage

@[deprecated WellFoundedRelation.invImage (since := "2026-12-15")]
abbrev invImage := @WellFoundedRelation.invImage

@[deprecated Nat.wellFoundedRelation (since := "2026-12-15")]
abbrev Nat.lt_wfRel := @Nat.wellFoundedRelation

@[deprecated WellFoundedRelation.measure (since := "2026-12-15")]
abbrev measure := @WellFoundedRelation.measure

@[deprecated WellFoundedRelation.sizeOf (since := "2026-12-15")]
abbrev sizeOfWFRel := @WellFoundedRelation.sizeOf

@[deprecated Prod.Rel (since := "2026-12-15")]
abbrev Prod.RProd := @Prod.Rel

@[deprecated Prod.Rel.intro (since := "2026-12-15")]
abbrev Prod.RProd.intro := @Prod.Rel.intro

@[deprecated Prod.acc_lex (since := "2026-12-15")]
abbrev Prod.lexAccessible := @Prod.acc_lex

@[deprecated WellFoundedRelation.prodLex (since := "2026-12-15")]
abbrev Prod.lex := @WellFoundedRelation.prodLex

@[deprecated Prod.Rel.lex (since := "2026-12-15")]
abbrev Prod.RProdSubLex := @Prod.Rel.lex

@[deprecated PSigma.acc_lex (since := "2026-12-15")]
abbrev PSigma.lexAccessible := @PSigma.acc_lex

@[deprecated WellFoundedRelation.pSigmaLex (since := "2026-12-15")]
abbrev PSigma.lex := @WellFoundedRelation.pSigmaLex

@[deprecated PSigma.LexNDep (since := "2026-12-15")]
abbrev PSigma.lexNdep := @PSigma.LexNDep

@[deprecated PSigma.wellFounded_lexNDep (since := "2026-12-15")]
abbrev PSigma.lexNdepWf := @PSigma.wellFounded_lexNDep

@[deprecated PSigma.acc_revLex (since := "2026-12-15")]
abbrev PSigma.revLexAccessible := @PSigma.acc_revLex

@[deprecated PSigma.wellFounded_revLex (since := "2026-12-15")]
abbrev PSigma.revLex := @PSigma.wellFounded_revLex

@[deprecated WellFoundedRelation.pSigmaSkipLeft (since := "2026-12-15")]
abbrev PSigma.skipLeft := @WellFoundedRelation.pSigmaSkipLeft

@[deprecated PSigma.SkipLeft.intro (since := "2026-12-15")]
abbrev PSigma.mkSkipLeft := @PSigma.SkipLeft.intro

namespace WellFounded

variable {α : Sort u}
variable {motive : α → Sort v}
variable (h : α → Nat)
variable (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → motive y) → motive x)

/--
Returns `n` after comparing it with itself. This delays reduction of `WellFounded.Nat.fix`
until its fuel evaluates to a numeral. Without the comparison, the outer successor of
`h x + 1` would let the kernel unfold a recursive step even when `h x` is unknown.
-/
@[implicit_reducible]
def Nat.eager (n : Nat) : Nat :=
  if Nat.beq n n = true then n else n

theorem Nat.eager_eq (n : Nat) : Nat.eager n = n := ite_self n

/--
Defines a function by recursion on a natural number measure `h`. The step `F` may call the
function at `y` given a proof of `h y < h x`.

The kernel can reduce a call when `h x` evaluates to a numeral, even if `x` itself contains
variables. `WellFounded.Nat.eager` delays unfolding until the initial fuel `h x + 1` is known.

Each recursive call consumes one unit of fuel. Since the measure can decrease by more than
one, the remaining fuel may exceed the initial fuel for a fresh call at `y`.
`WellFounded.Nat.fix.go_congr` shows that any sufficient amount of fuel gives the same result,
which yields the unfolding equation `WellFounded.Nat.fix_eq`.
-/
@[implicit_reducible]
def Nat.fix : (x : α) → motive x :=
  let rec go : ∀ (fuel : Nat) (x : α), (h x < fuel) → motive x :=
    Nat.rec
      (fun _ hfuel => (Nat.not_succ_le_zero _ hfuel).elim)
      (fun _ ih x hfuel => F x (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hfuel))))
  fun x => go (Nat.eager (h x + 1)) x (Nat.eager_eq _ ▸ Nat.lt_add_one _)

attribute [implicit_reducible] Nat.fix.go

protected theorem Nat.fix.go_congr (x : α) (fuel₁ fuel₂ : Nat) (h₁ : h x < fuel₁) (h₂ : h x < fuel₂) :
    Nat.fix.go h F fuel₁ x h₁ = Nat.fix.go h F fuel₂ x h₂ := by
  induction fuel₁ generalizing x fuel₂ with
  | zero => contradiction
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => contradiction
    | succ fuel₂ =>
      exact congrArg (F x) (funext fun y => funext fun hy => ih y fuel₂ _ _ )

theorem Nat.fix_eq (x : α) :
    Nat.fix h F x = F x (fun y _ => Nat.fix h F y) := by
  unfold Nat.fix
  simp [Nat.eager_eq]
  exact congrArg (F x) (funext fun _ => funext fun _ => Nat.fix.go_congr ..)

end WellFounded

/--
Marks a parameter during preprocessing for well-founded recursion. The preprocessor uses this
marker to identify where to insert `List.attach` or a similar operation.
-/
@[instance_reducible] def wfParam {α : Sort u} (a : α) : α := a

/--
Reverse direction of `dite_eq_ite`. Used by the well-founded definition preprocessor to extend the
context of a termination proof inside `if-then-else` with the condition.
-/
@[wf_preprocess] theorem ite_eq_dite [Decidable P] :
    ite P a b = (dite P (fun h => binderNameHint h () a) (fun h => binderNameHint h () b)) := rfl

/--
Unfolds `Prod.map` during well-founded recursion preprocessing so that recursive calls applied to
either component retain the component's relationship to the original pair.
-/
@[wf_preprocess] theorem Prod.map_wfParam {x : α × β} {f : α → γ} {g : β → δ} :
    Prod.map f g (wfParam x) =
      (f (wfParam x.1), g (wfParam x.2)) := rfl

/-- Unfolds `Prod.map` on an explicit pair during well-founded recursion preprocessing. -/
@[wf_preprocess] theorem Prod.map_mk_wf {a : α} {b : β} {f : α → γ} {g : β → δ} :
    Prod.map f g (a, b) = (f a, g b) := rfl
