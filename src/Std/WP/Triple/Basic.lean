/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Gladshtein, Sebastian Graf
-/
module

prelude
public import Std.WP.Basic
public import Std.WP.EStack
@[expose] public section

set_option linter.missingDocs true

open Lean.Order

/-!
# Hoare triples

Hoare triples form the basis for compositional functional correctness proofs about programs.

As usual, `Triple x pre post eposts` holds iff the precondition `pre` entails the weakest
precondition `wp x post eposts` of `x : Prog` for the postcondition `post` and error
postcondition `eposts`.
It is thus defined in terms of an instance `WP Prog Value Pred EPosts`.

The triples for the monadic combinators are in `Std.WP.Triple.Monad`.
-/

namespace Std.WP

universe u v w w'
variable {Pred : Type w} {EPosts : Type w'}

/-- A Hoare triple for reasoning about programs. A Hoare triple `Triple x pre post eposts`
is a *specification* for `x`: if assertion `pre` holds before `x`, then postcondition `post` holds
after running `x` (and `eposts` handles any errors). -/
structure Triple {Prog : Type u} {Value : Type v} [PartialOrder Pred] [PartialOrder EPosts]
    (x : Prog) [WP Prog Value Pred EPosts] (pre : Pred) (post : Value → Pred) (eposts : EPosts) :
    Prop where
  /-- Construct a triple from a weakest precondition entailment. -/
  intro ::
  /-- The weakest precondition entailment witnessing the triple. -/
  le_wp : pre ⊑ wp x post eposts

open Lean in
/-- A program whose `match`/`if`/`do` elaboration postpones on a metavariable expected type and so
needs the monadic-application hint `(_ : _ → _) _` to recover its monad by first-order unification. -/
private meta partial def isSplitProgram (c : Syntax) : Bool :=
  if c.isOfKind `Lean.Parser.Term.paren then
    isSplitProgram c[1]
  else
    c.isOfKind `Lean.Parser.Term.match ||
    c.isOfKind `termIfThenElse ||
    c.isOfKind `termDepIfThenElse ||
    c.isOfKind `Lean.Parser.Term.do

open Lean in
/-- Ascribe the program so its monad can be recovered during elaboration. An explicit `(m := …)`
ascribes the program to `… _`, supplying the monad head directly. Otherwise a `match`/`if`/`do`
program gets the monadic-application hint `(_ : _ → _) _`, recovering its monad by first-order
unification. Other programs are untouched. -/
private meta def hintProgram (c : Term) (m? : Option Term) : MacroM Term :=
  match m? with
  | some m => `(($c : $m _))
  | none => if isSplitProgram c.raw then `(($c : (_ : _ → _) _)) else pure c

-- Make `CompleteLattice → CCPO` (hence `⊥` / `Lean.Order.bot`) available under
-- `open Std.WP`, so Hoare triple notation does not require `open Lean.Order`.
attribute [scoped instance] Lean.Order.instCCPOOfCompleteLattice

/-- Hoare triple notation without exception postcondition (defaults to `⊥`). An optional `(m := …)`
after the precondition ascribes the program to monad `…`. -/
scoped syntax:60 (name := tripleNotation)
  "⦃ " term " ⦄ " (atomic("(" ident " := ") term ")")? term " ⦃ " term " ⦄" : term
/-- Hoare triple notation with an exception postcondition:
`⦃ P ⦄ x ⦃ Q; E ⦄ := Triple x P Q E`. -/
scoped syntax:60 (name := tripleExceptPost)
  "⦃ " term " ⦄ " (atomic("(" ident " := ") term ")")? term " ⦃ " term "; " term " ⦄" : term

macro_rules (kind := tripleNotation)
  | `(⦃ $P ⦄ $[(m := $m)]? $c ⦃ $Q ⦄) => do `(Triple $(← hintProgram c m) $P $Q Lean.Order.bot)
macro_rules (kind := tripleExceptPost)
  | `(⦃ $P ⦄ $[(m := $m)]? $c ⦃ $Q; $E ⦄) => do `(Triple $(← hintProgram c m) $P $Q $E)

/-- Pretty-print `Triple` applications back as `⦃ … ⦄` notation. -/
@[app_unexpander Triple]
meta def unexpandTriple : Lean.PrettyPrinter.Unexpander
  | `($(_) $c $P $Q ⊥) => `(⦃ $P ⦄ $c ⦃ $Q ⦄)
  | `($(_) $c $P $Q Lean.Order.bot) => `(⦃ $P ⦄ $c ⦃ $Q ⦄)
  | `($(_) $c $P $Q $E) => `(⦃ $P ⦄ $c ⦃ $Q; $E ⦄)
  | _ => throw ()

namespace Triple

variable {Prog : Type u} {Value : Type v} [PartialOrder Pred] [PartialOrder EPosts]
  [WP Prog Value Pred EPosts]

theorem iff {x : Prog} {pre : Pred} {post : Value → Pred} {eposts : EPosts} :
    Triple x pre post eposts ↔ (pre ⊑ wp x post eposts) :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩

theorem le_of_imp {x : Prog} {pre : Pred} {post : Value → Pred} {eposts : EPosts} {p : Prop}
    (h : p → Triple x pre post eposts) : p ⊑ Triple x pre post eposts :=
  h

theorem iff_conseq {x : Prog} {pre : Pred} {post : Value → Pred} {eposts : EPosts} :
    Triple x pre post eposts ↔
    (∀ pre' post', (pre' ⊑ pre) → (post ⊑ post') → pre' ⊑ wp x post' eposts) := by
  constructor
  · intro ⟨h⟩ pre' post' hpre hpost
    exact PartialOrder.rel_trans hpre (PartialOrder.rel_trans h (WP.wp_mono_post hpost))
  · intro h
    exact ⟨h _ _ PartialOrder.rel_refl (fun _ => PartialOrder.rel_refl)⟩

theorem le_wp_of_pre_post {x : Prog} {pre pre' : Pred} {post post' : Value → Pred} {eposts : EPosts}
    (h : Triple x pre' post' eposts) (hpre : pre ⊑ pre') (hpost : post' ⊑ post) :
    pre ⊑ wp x post eposts :=
  iff_conseq.mp h _ _ hpre hpost

theorem le_wp_of_pre {x : Prog} {pre pre' : Pred} {post : Value → Pred} {eposts : EPosts}
    (h : Triple x pre' post eposts) (hpre : pre ⊑ pre') :
    pre ⊑ wp x post eposts :=
  iff_conseq.mp h _ _ hpre (fun _ => PartialOrder.rel_refl)

theorem le_wp_of_post {x : Prog} {pre : Pred} {post post' : Value → Pred} {eposts : EPosts}
    (h : Triple x pre post' eposts) (hpost : post' ⊑ post) :
    pre ⊑ wp x post eposts :=
  iff_conseq.mp h _ _ PartialOrder.rel_refl hpost

section Deprecated
set_option linter.missingDocs false

@[deprecated le_wp_of_pre_post (since := "2026-12-17")]
theorem entails_wp_of_pre_post {x : Prog} {pre pre' : Pred} {post post' : Value → Pred}
    {eposts : EPosts} (h : Triple x pre' post' eposts) (hpre : pre ⊑ pre')
    (hpost : post' ⊑ post) : pre ⊑ wp x post eposts :=
  le_wp_of_pre_post h hpre hpost

@[deprecated le_wp_of_pre (since := "2026-12-17")]
theorem entails_wp_of_pre {x : Prog} {pre pre' : Pred} {post : Value → Pred} {eposts : EPosts}
    (h : Triple x pre' post eposts) (hpre : pre ⊑ pre') : pre ⊑ wp x post eposts :=
  le_wp_of_pre h hpre

@[deprecated le_wp_of_post (since := "2026-12-17")]
theorem entails_wp_of_post {x : Prog} {pre : Pred} {post post' : Value → Pred} {eposts : EPosts}
    (h : Triple x pre post' eposts) (hpost : post' ⊑ post) : pre ⊑ wp x post eposts :=
  le_wp_of_post h hpost

end Deprecated

end Triple

end Std.WP
