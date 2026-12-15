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
`Acc` is the accessibility predicate. Given some relation `r` (e.g. `<`) and a value `x`,
`Acc r x` means that `x` is accessible through `r`:

`x` is accessible if there exists no infinite sequence `... < y₂ < y₁ < y₀ < x`.
-/
inductive Acc {α : Sort u} (r : α → α → Prop) : α → Prop where
  /--
  A value is accessible if for all `y` such that `r y x`, `y` is also accessible.
  Note that if there exists no `y` such that `r y x`, then `x` is accessible. Such an `x` is called a
  _base case_.
  -/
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

theorem inv {x y : α} (h₁ : Acc r x) (h₂ : r y x) : Acc r y :=
  h₁.recOn (fun _ ac₁ _ h₂ => ac₁ y h₂) h₂

end Acc

/--
A relation `r` is `WellFounded` if all elements of `α` are accessible within `r`.
If a relation is `WellFounded`, it does not allow for an infinite descent along the relation.

If the arguments of the recursive calls in a function definition decrease according to
a well founded relation, then the function terminates.
Well-founded relations are sometimes called _Artinian_ or said to satisfy the “descending chain condition”.
-/
inductive WellFounded {α : Sort u} (r : α → α → Prop) : Prop where
  /--
  If all elements are accessible via `r`, then `r` is well-founded.
  -/
  | intro (h : ∀ a, Acc r a) : WellFounded r

/--
A type that has a standard well-founded relation.

Instances are used to prove that functions terminate using well-founded recursion by showing that
recursive calls reduce some measure according to a well-founded relation. This relation can combine
well-founded relations on the recursive function's parameters.
-/
class WellFoundedRelation (α : Sort u) where
  /-- A well-founded relation on `α`. -/
  Rel : α → α → Prop
  /-- A proof that `Rel` is, in fact, well-founded. -/
  wellFounded : WellFounded Rel

attribute [deprecated_arg rel Rel (since := "2026-12-15")] WellFoundedRelation.mk
attribute [deprecated_arg wf wellFounded (since := "2026-12-15")] WellFoundedRelation.mk

@[deprecated WellFoundedRelation.Rel (since := "2026-12-15")]
abbrev WellFoundedRelation.rel := @WellFoundedRelation.Rel

@[deprecated WellFoundedRelation.wellFounded (since := "2026-12-15")]
abbrev WellFoundedRelation.wf := @WellFoundedRelation.wellFounded

namespace WellFounded

theorem apply {α : Sort u} {r : α → α → Prop} (wf : WellFounded r) (a : α) : Acc r a :=
  wf.rec (fun p => p) a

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

theorem induction (hwf : WellFounded r) {C : α → Prop} (a : α)
    (h : ∀ x, (∀ y, r y x → C y) → C x) : C a :=
  (hwf.apply a).ndrecOn fun x _ ih => h x ih

variable {C : α → Sort v}
variable (F : ∀ x, (∀ y, r y x → C y) → C x)

theorem fixF_eq (x : α) (acx : Acc r x) :
    fixF F x acx = F x (fun (y : α) (p : r y x) => fixF F y (Acc.inv acx p)) := by
  have h1 : FixGraph F x (fixF F x acx) := fixGraph_fixF F x acx
  have h2 : FixGraph F x (F x (fun y p => fixF F y (Acc.inv acx p))) :=
    FixGraph.mk x _ (fun y h => fixGraph_fixF F y (Acc.inv acx h))
  exact FixGraph.unique F h1 h2

/-- Attaches to `x` the proof that `x` is accessible in the given well-founded relation.
This can be used in recursive function definitions to explicitly use a different relation
than the one inferred by default:

```
def otherWF : WellFounded Nat := …
def foo (n : Nat) := …
termination_by otherWF.wrap n
```
-/
def wrap {α : Sort u} {r : α → α → Prop} (h : WellFounded r) (x : α) : {x : α // Acc r x} :=
  ⟨_, h.apply x⟩

@[simp]
theorem val_wrap {α : Sort u} {r : α → α → Prop} (h : WellFounded r) (x : α) :
    (h.wrap x).val = x := (rfl)

end

variable {α : Sort u} {C : α → Sort v} {r : α → α → Prop}

/--
A well-founded fixpoint. If satisfying the motive `C` for all values that are smaller according to a
well-founded relation allows it to be satisfied for the current value, then it is satisfied for all
values.

This function is used as part of the elaboration of well-founded recursion.
-/
-- Well-founded fixpoint
noncomputable def fix (hwf : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : C x :=
  fixF F x (apply hwf x)

-- Well-founded fixpoint satisfies fixpoint equation
theorem fix_eq (hwf : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) :
    fix hwf F x = F x (fun y _ => fix hwf F y) :=
  fixF_eq F x (apply hwf x)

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
  wellFounded := by
    apply WellFounded.intro
    intro a
    apply Acc.intro a
    intro b h
    cases h

-- Subrelation of a well-founded relation is well-founded
section
variable {α : Sort u} {r q : α → α → Prop}

theorem Acc.subrelation {a : α} (h₁ : Subrelation q r) (ac : Acc r a) : Acc q a := by
  induction ac with
  | intro x _ ih =>
    apply Acc.intro
    intro y h
    exact ih y (h₁ h)

theorem WellFounded.subrelation (h₁ : Subrelation q r) (h₂ : WellFounded r) : WellFounded q :=
  ⟨fun a => (h₂.apply a).subrelation @h₁⟩

end

-- The inverse image of a well-founded relation is well-founded
section
variable {α : Sort u} {β : Sort v} {r : β → β → Prop}

private theorem InvImage.accAux (f : α → β) {b : β} (ac : Acc r b) : (x : α) → f x = b → Acc (InvImage r f) x :=
  Acc.recOn ac fun _ _ ih => fun _ e => Acc.intro _ (fun y lt => ih (f y) (e ▸ lt) y rfl)

theorem Acc.invImage {a : α} (f : α → β) (ac : Acc r (f a)) : Acc (InvImage r f) a :=
  InvImage.accAux f ac a rfl

theorem WellFounded.invImage (f : α → β) (h : WellFounded r) : WellFounded (InvImage r f) :=
  ⟨fun a => (h.apply (f a)).invImage f⟩

end

/--
The inverse image of a well-founded relation is well-founded.
-/
@[reducible] def WellFoundedRelation.invImage (f : α → β) (h : WellFoundedRelation β) : WellFoundedRelation α where
  Rel := InvImage h.Rel f
  wellFounded := h.wellFounded.invImage f

-- The transitive closure of a well-founded relation is well-founded
open Relation

theorem Acc.transGen (h : Acc r a) : Acc (TransGen r) a := by
  induction h with
  | intro x _ H =>
    refine Acc.intro x fun y hy ↦ ?_
    cases hy with
    | single hyx =>
      exact H y hyx
    | tail hyz hzx =>
      exact (H _ hzx).inv hyz

theorem acc_transGen_iff : Acc (TransGen r) a ↔ Acc r a :=
  ⟨Acc.subrelation TransGen.single, Acc.transGen⟩

/--
If `Acc r x` holds and `y` is transitively related to `x`, then `Acc r y` holds, too.
-/
theorem Acc.inv_of_transGen {x y : α} (h₁ : Acc r x) (h₂ : Relation.TransGen r y x) : Acc r y := by
  simpa [acc_transGen_iff] using h₁.transGen.inv h₂

theorem WellFounded.transGen (h : WellFounded r) : WellFounded (TransGen r) :=
  ⟨fun a ↦ (h.apply a).transGen⟩

namespace Nat

/-- The well-founded strict order on natural numbers. -/
@[instance_reducible]
def wellFoundedRelation : WellFoundedRelation Nat where
  Rel := (· < ·)
  wellFounded := by
    apply WellFounded.intro
    intro n
    induction n with
    | zero      =>
      apply Acc.intro 0
      intro _ h
      apply absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      apply Acc.intro (Nat.succ n)
      intro m h
      have : m = n ∨ m < n := Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h)
      match this with
      | Or.inl e => subst e; assumption
      | Or.inr e => exact Acc.inv ih e

/--
Strong induction on the natural numbers.

The induction hypothesis is that all numbers less than a given number satisfy the motive, which
should be demonstrated for the given number.
-/
@[elab_as_elim] protected noncomputable def strongRecOn
    {motive : Nat → Sort u}
    (n : Nat)
    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n :=
  Nat.wellFoundedRelation.wellFounded.fix ind n

/--
Case analysis based on strong induction for the natural numbers.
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

/-- Compare values by their natural number measures. -/
abbrev WellFoundedRelation.measure {α : Sort u} (f : α → Nat) : WellFoundedRelation α :=
  WellFoundedRelation.invImage f Nat.wellFoundedRelation

/-- The default well-founded relation compares structural sizes. -/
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
      apply Acc.intro (xa, xb)
      intro ⟨_, _⟩ lt
      cases lt with
      | inl h => exact iha _ h _
      | inr h => cases h with | intro e h => subst e; exact ihb _ h

theorem wellFounded_lex (ha : WellFounded ra) (hb : WellFounded rb) :
    WellFounded (Prod.Lex ra rb) :=
  ⟨fun (a, b) => acc_lex (ha.apply a) hb.apply b⟩

@[reducible] def _root_.WellFoundedRelation.prodLex
    (ha : WellFoundedRelation α) (hb : WellFoundedRelation β) : WellFoundedRelation (α × β) where
  Rel := Prod.Lex ha.Rel hb.Rel
  wellFounded := wellFounded_lex ha.wellFounded hb.wellFounded

instance [ha : WellFoundedRelation α] [hb : WellFoundedRelation β] : WellFoundedRelation (α × β) :=
  ha.prodLex hb

theorem lex_of_rel (a b : α × β) (h : Rel ra rb a b) : Prod.Lex ra rb a b := by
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

-- Lexicographical order based on r and s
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
    induction (WellFounded.apply (acb xa) b) with
    | intro xb _ ihb =>
      apply Acc.intro
      intro p lt
      cases lt with
      | left  => apply iha; assumption
      | right => apply ihb; assumption

theorem wellFounded_lex (ha : WellFounded r) (hb : ∀ a, WellFounded (s a)) :
    WellFounded (Lex r s) :=
  ⟨fun ⟨a, b⟩ => acc_lex (ha.apply a) hb b⟩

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

def LexNDep (r : α → α → Prop) (s : β → β → Prop) :=
  Lex r (fun _ => s)

theorem wellFounded_lexNDep {r : α → α → Prop} {s : β → β → Prop}
    (ha : WellFounded r) (hb : WellFounded s) : WellFounded (LexNDep r s) :=
  wellFounded_lex ha (fun _ => hb)

end

section
variable {α : Sort u} {β : Sort v}

-- Reverse lexicographical order based on r and s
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
      apply Acc.intro
      intro p lt
      cases lt with
      | left  => apply iha; assumption
      | right => apply ihb; assumption

theorem wellFounded_revLex (ha : WellFounded r) (hb : WellFounded s) : WellFounded (RevLex r s) :=
  ⟨fun ⟨a, b⟩ => acc_revLex (hb.apply b) ha.apply a⟩

@[reducible] def _root_.WellFoundedRelation.pSigmaRevLex
    (ha : WellFoundedRelation α) (hb : WellFoundedRelation β) :
    WellFoundedRelation (PSigma fun _ : α => β) where
  Rel := RevLex ha.Rel hb.Rel
  wellFounded := wellFounded_revLex ha.wellFounded hb.wellFounded

end

section

def SkipLeft (α : Type u) {β : Type v} (s : β → β → Prop) : @PSigma α (fun _ => β) → @PSigma α (fun _ => β) → Prop :=
  RevLex emptyRelation s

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

@[deprecated Prod.lex_of_rel (since := "2026-12-15")]
abbrev Prod.RProdSubLex := @Prod.lex_of_rel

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

/-- Helper gadget that prevents reduction of `Nat.eager n` unless `n` evaluates to a ground term. -/
@[implicit_reducible]
def Nat.eager (n : Nat) : Nat :=
  if Nat.beq n n = true then n else n

theorem Nat.eager_eq (n : Nat) : Nat.eager n = n := ite_self n

/--
A well-founded fixpoint operator specialized for `Nat`-valued measures. Given a measure `h`, it expects
its higher order function argument `F` to invoke its argument only on values `y` that are smaller
than `x` with regard to `h`.

In contrast to `WellFounded.fix`, this fixpoint operator reduces on closed terms. (More precisely:
when `h x` evaluates to a ground value)

-/
@[implicit_reducible]
def Nat.fix : (x : α) → motive x :=
  let rec go : ∀ (fuel : Nat) (x : α), (h x < fuel) → motive x :=
    Nat.rec
      (fun _ hfuel => (Nat.not_succ_le_zero _ hfuel).elim)
      (fun _ ih x hfuel => F x (fun y hy => ih y (by exact Nat.lt_of_lt_of_le hy (Nat.le_of_lt_add_one hfuel))))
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
The `wfParam` gadget is used internally during the construction of recursive functions by
wellfounded recursion, to keep track of the parameter for which the automatic introduction
of `List.attach` (or similar) is plausible.
-/
@[instance_reducible] def wfParam {α : Sort u} (a : α) : α := a

/--
Reverse direction of `dite_eq_ite`. Used by the well-founded definition preprocessor to extend the
context of a termination proof inside `if-then-else` with the condition.
-/
@[wf_preprocess] theorem ite_eq_dite [Decidable P] :
    ite P a b = (dite P (fun h => binderNameHint h () a) (fun h => binderNameHint h () b)) := rfl
