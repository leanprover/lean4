module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM

/-!
Specifications of `mapM` in state-and-reader monads (including monads over `CompilerM`), generic in
the monad, the state type, and the exception postcondition.

The assertions of these monads are functions of reader values `Rd` and a state `St`, and their walks
are specified in post-passing form: a precondition `P` on the reader values and the state, and a
relation `Q` between the state before, the result and the state after (`StateAssn.pp P Q post`).
`List.mapM_pp` threads such step specifications through a list, with an invariant `I` indexed by the
remaining elements, into a relation `R` for the whole list that is built by its closure rules.
-/

@[expose] public section

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF

/-- A relation on elements threaded through a list, with intermediate values in `σ`. -/
def Chain {α β σ : Type} (P : α → β → σ → σ → Prop) : List α → List β → σ → σ → Prop
  | [], [], g, g' => g' = g
  | a :: as, b :: bs, g, g' => ∃ g₁, P a b g g₁ ∧ Chain P as bs g₁ g'
  | _, _, _, _ => False

/-- Assertions that are functions of reader values `Rd` and a state `St`. -/
class StateAssn (Pred : Type) [PartialOrder Pred] (Rd : outParam Type) (St : outParam Type) where
  /-- `P` holds now, and `post y` holds after every move `Q` to a result `y`; the readers stay. -/
  pp
    {β : Type}
    (P : Rd → St → Prop) (Q : Rd → St → β → St → Prop)
    (post : β → Pred)
    : Pred
  pp_mono
    {β γ : Type} {P P' : Rd → St → Prop}
    {Q : Rd → St → γ → St → Prop}
    {Q' : Rd → St → β → St → Prop} {post : γ → Pred} {g : β → γ}
    (hP : ∀ r s, P r s → P' r s) (hQ : ∀ r s y s', P r s → Q' r s y s' → Q r s (g y) s')
    : pp P Q post ⊑ pp P' Q' (fun y => post (g y))
  pp_ret
    {β : Type} {P : Rd → St → Prop}
    {Q : Rd → St → β → St → Prop} {post : β → Pred} {b : β}
    (h : ∀ r s, P r s → Q r s b s)
    : pp P Q post ⊑ post b
  pp_seq
    {β γ δ : Type} {P P₁ : Rd → St → Prop}
    {Q : Rd → St → δ → St → Prop}
    {Q₁ : Rd → St → β → St → Prop} {P₂ : β → Rd → St → Prop}
    {Q₂ : β → Rd → St → γ → St → Prop} {post : δ → Pred} {g : β → γ → δ}
    (h₁ : ∀ r s, P r s → P₁ r s) (h₂ : ∀ r s y s₁, P r s → Q₁ r s y s₁ → P₂ y r s₁)
    (h₃ : ∀ r s y s₁ z s', P r s → Q₁ r s y s₁ → Q₂ y r s₁ z s' → Q r s (g y z) s')
    : pp P Q post ⊑ pp P₁ Q₁ (fun y => pp (P₂ y) (Q₂ y) (fun z => post (g y z)))
  pp_elim
    {β : Type} {P : Rd → St → Prop}
    {Q : Rd → St → β → St → Prop} {post : β → Pred} {p : Prop} {X : Pred}
    (hp : ∀ r s, P r s → p) (h : p → pp P Q post ⊑ X)
    : pp P Q post ⊑ X

instance (priority := high) {St : Type} : StateAssn (St → Prop) Unit St where
  pp P Q post := fun s => P () s ∧ ∀ y s', Q () s y s' → post y s'
  pp_mono hP hQ := fun s h => ⟨hP () s h.1, fun y s' hq => h.2 _ s' (hQ () s y s' h.1 hq)⟩
  pp_ret h := fun s hs => hs.2 _ _ (h () s hs.1)
  pp_seq h₁ h₂ h₃ := fun s h => ⟨
    h₁ () s h.1,
    fun y s₁ hq => ⟨h₂ () s y s₁ h.1 hq, fun z s' hq' => h.2 _ _ (h₃ () s y s₁ z s' h.1 hq hq')⟩
  ⟩
  pp_elim hp h := fun s hs => h (hp () s hs.1) s hs

instance {ρ Pred Rd St : Type} [PartialOrder Pred] [StateAssn Pred Rd St]
    : StateAssn (ρ → Pred) (ρ × Rd) St where
  pp P Q post := fun r =>
    StateAssn.pp (fun rd s => P (r, rd) s) (fun rd s => Q (r, rd) s) (fun y => post y r)
  pp_mono hP hQ := fun r => StateAssn.pp_mono (fun rd s => hP (r, rd) s) (fun rd s => hQ (r, rd) s)
  pp_ret h := fun r => StateAssn.pp_ret (fun rd s => h (r, rd) s)
  pp_seq h₁ h₂ h₃ := fun r =>
    StateAssn.pp_seq
      (fun rd s => h₁ (r, rd) s)
      (fun rd s => h₂ (r, rd) s)
      (fun rd s => h₃ (r, rd) s)
  pp_elim hp h := fun r => StateAssn.pp_elim (fun rd s => hp (r, rd) s) fun hp' => h hp' r

theorem StateAssn.pp_state
    {St β : Type} {P : Unit → St → Prop}
    {Q : Unit → St → β → St → Prop} {post : β → St → Prop}
    : StateAssn.pp P Q post = fun s => P () s ∧ ∀ y s', Q () s y s' → post y s' :=
  rfl

theorem StateAssn.pp_fun
    {ρ Pred Rd St β : Type} [PartialOrder Pred] [StateAssn Pred Rd St]
    {P : ρ × Rd → St → Prop}
    {Q : ρ × Rd → St → β → St → Prop} {post : β → ρ → Pred}
    : StateAssn.pp P Q post
      = fun r =>
        StateAssn.pp (fun rd s => P (r, rd) s) (fun rd s => Q (r, rd) s) (fun y => post y r) :=
  rfl

/-- Unfolds `StateAssn.pp` to the post-passing assertions of the concrete monad. -/
macro "unfold_pp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateAssn.pp_fun, StateAssn.pp_state, and_true, true_and, and_imp, id_eq,
    Array.map_id] $[$loc]?)

section

variable
  {m : Type → Type} {Pred EPosts Rd St : Type} [Monad m] [LawfulMonad m] [PartialOrder Pred]
  [PartialOrder EPosts] [MonadicWP m Pred EPosts] [MonadicWP.IsLaxDistrib m] [StateAssn Pred Rd St]

theorem List.mapM_pp
    {α β : Type} (f : α → m β)
    (E : EPosts)
    (I : List α → Rd → St → Prop) (Pre : α → Rd → St → Prop)
    (Q : α → Rd → St → β → St → Prop)
    (R : List α → Rd → St → List β → St → Prop)
    (hP : ∀ x xs r s, I (x :: xs) r s → Pre x r s)
    (hI : ∀ x xs r s y s₁, I (x :: xs) r s → Q x r s y s₁ → I xs r s₁)
    (hnil : ∀ r s, I [] r s → R [] r s [] s)
    (hcons : ∀ x xs r s y s₁ ys s',
      I (x :: xs) r s → Q x r s y s₁ → R xs r s₁ ys s' → R (x :: xs) r s (y :: ys) s')
    : ∀ xs : List α,
      (∀ x ∈ xs, ∀ post, Triple (f x) (StateAssn.pp (Pre x) (Q x) post) post E)
        → ∀ post, Triple (xs.mapM f) (StateAssn.pp (I xs) (R xs) post) post E
  | [], _, post => by
    rw [List.mapM_nil]
    exact Triple.pure _ (StateAssn.pp_ret hnil)
  | x :: xs, hf, post => by
    rw [List.mapM_cons]
    refine Triple.bind _ _ _
      ⟨PartialOrder.rel_trans (StateAssn.pp_seq (g := List.cons) (hP x xs) (hI x xs) (hcons x xs))
        (hf x (by simp) _).le_wp⟩
      fun y =>
        Triple.bind _ _ _
          (List.mapM_pp f E I Pre Q R hP hI hnil hcons xs (fun x' hx' => hf x' (by simp [hx'])) _)
          fun _ => Triple.pure _ PartialOrder.rel_refl

theorem Array.mapM_pp
    {α β : Type} (f : α → m β)
    (E : EPosts)
    (I : List α → Rd → St → Prop)
    (Pre : α → Rd → St → Prop)
    (Q : α → Rd → St → β → St → Prop)
    (R : List α → Rd → St → List β → St → Prop)
    (hP : ∀ x xs r s, I (x :: xs) r s → Pre x r s)
    (hI : ∀ x xs r s y s₁, I (x :: xs) r s → Q x r s y s₁ → I xs r s₁)
    (hnil : ∀ r s, I [] r s → R [] r s [] s)
    (hcons : ∀ x xs r s y s₁ ys s',
      I (x :: xs) r s → Q x r s y s₁ → R xs r s₁ ys s' → R (x :: xs) r s (y :: ys) s')
    (xs : Array α) (hf : ∀ x ∈ xs, ∀ post, Triple (f x) (StateAssn.pp (Pre x) (Q x) post) post E)
    (post : Array β → Pred)
    : Triple (xs.mapM f)
      (StateAssn.pp (I xs.toList) (fun r s ys s' => R xs.toList r s ys.toList s') post) post E := by
  rw [Array.mapM_eq_mapM_toList]
  exact Triple.map _ _
    ⟨PartialOrder.rel_trans (StateAssn.pp_mono (fun _ _ h => h) fun _ _ _ _ _ h => h)
      (List.mapM_pp f E I Pre Q R hP hI hnil hcons xs.toList
        (fun x hx => hf x (Array.mem_toList_iff.1 hx))
        _).le_wp⟩

/-- `mapM` threads a relation on a projection `π` of the state through the elements. -/
theorem Array.mapM_chain
    {σ α β : Type} (f : α → m β)
    (E : EPosts) (π : St → σ) (P : α → β → σ → σ → Prop) (xs : Array α)
    (hf : ∀ x ∈ xs, ∀ post,
      Triple (f x) (StateAssn.pp (fun _ _ => True) (fun _ s y s' => P x y (π s) (π s')) post) post
        E)
    (post : Array β → Pred)
    : Triple (xs.mapM f)
      (StateAssn.pp
        (fun _ _ => True)
        (fun _ s ys s' => Chain P xs.toList ys.toList (π s) (π s'))
        post)
      post E :=
  Array.mapM_pp f E
    (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun x _ s y s' => P x y (π s) (π s'))
    (fun l _ s ys s' => Chain P l ys (π s) (π s'))
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ h h' => ⟨_, h, h'⟩)
    xs hf post

/-- `Array.mapM_chain` with the specification of the mapped function in the precondition. -/
theorem Array.mapM_chain'
    {σ α β : Type} (f : α → m β)
    (E : EPosts) (π : St → σ) (P : α → β → σ → σ → Prop) (xs : Array α)
    (post : Array β → Pred)
    : Triple (xs.mapM f)
      (StateAssn.pp
        (fun _ _ =>
          ∀ x ∈ xs, ∀ post,
            Triple (f x) (StateAssn.pp (fun _ _ => True) (fun _ s y s' => P x y (π s) (π s')) post)
              post E)
        (fun _ s ys s' => Chain P xs.toList ys.toList (π s) (π s'))
        post)
      post E :=
  ⟨StateAssn.pp_elim
    (fun _ _ h => h)
    fun hf =>
      PartialOrder.rel_trans
        (StateAssn.pp_mono (g := id) (fun _ _ _ => trivial) fun _ _ _ _ _ h => h)
        (Array.mapM_chain f E π P xs hf post).le_wp⟩

end

/-!
`Array.mapM_chain'` in `CompilerM` and in `ReaderT ρ CompilerM`, unfolded so that `vcgen` uses
them directly, e.g. `vcgen [Array.mapM_chainC (π := (·.ngen)) (P := Step)]`.
-/

theorem Array.mapM_chainC
    {σ α β : Type} (f : α → CompilerM β)
    (E : Exception → Prop) (π : CompilerM.State → σ) (P : α → β → σ → σ → Prop) (xs : Array α)
    (post : Array β → CompilerM.Assn)
    : ⦃fun c s =>
      (∀ x ∈ xs, ∀ post : β → CompilerM.Assn,
          ⦃fun c s => ∀ y s', P x y (π s) (π s') → post y c s'⦄ f x ⦃post; E⦄)
        ∧ ∀ ys s', Chain P xs.toList ys.toList (π s) (π s') → post ys c s'⦄
      xs.mapM f
      ⦃post; E⦄ := by
  have h := Array.mapM_chain' f E π P xs post
  unfold_pp at h
  exact h

theorem Array.mapM_chainR
    {ρ σ α β : Type} (f : α → ReaderT ρ CompilerM β)
    (E : Exception → Prop) (π : CompilerM.State → σ) (P : α → β → σ → σ → Prop) (xs : Array α)
    (post : Array β → ρ → CompilerM.Assn)
    : ⦃fun r c s =>
      (∀ x ∈ xs, ∀ post : β → ρ → CompilerM.Assn,
          ⦃fun r c s => ∀ y s', P x y (π s) (π s') → post y r c s'⦄ f x ⦃post; E⦄)
        ∧ ∀ ys s', Chain P xs.toList ys.toList (π s) (π s') → post ys r c s'⦄
      xs.mapM f
      ⦃post; E⦄ := by
  have h := Array.mapM_chain' f E π P xs post
  unfold_pp at h
  exact h

end Lean.Compiler.LCNF
