module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Spec
import all Lean.Compiler.LCNF.Basic

/-!
Structural facts about `Code.RRCore` / `Code.RR` and `IsReconstruct`: soundness of
`reconstructsDiscr`, monotonicity in the resettable variables and tokens, reflexivity,
composition, and preservation of `NoRC`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

/-- Inclusion of predicates on variables and constructors. -/
def Le (P Q : FVarId → CtorInfo → Prop) : Prop := ∀ y i, P y i → Q y i

attribute [grind] Tokens.add Resettable.add

theorem Le.refl (P : FVarId → CtorInfo → Prop) : Le P P := fun _ _ h => h

theorem Le.add {P Q : FVarId → CtorInfo → Prop} (h : Le P Q) (x : FVarId) (info : CtorInfo)
    : Le (Tokens.add P x info) (Tokens.add Q x info) := fun _ _ h' =>
  h'.imp id (h _ _)

theorem Le.add_right {P Q : FVarId → CtorInfo → Prop} (h : Le P Q) (x : FVarId) (info : CtorInfo)
    : Le P (Tokens.add Q x info) := fun _ _ h' =>
  Or.inr (h _ _ h')

theorem Le.addR {P Q : FVarId → CtorInfo → Prop} (h : Le P Q) (x : FVarId) (info : CtorInfo)
    : Le (Resettable.add P x info) (Resettable.add Q x info) := fun _ _ h' =>
  h'.imp id (h _ _)

/-! ## `reconstructsDiscr` and `IsReconstruct` -/

theorem CtorInfo.eq_of_beq {c₁ c₂ : CtorInfo} (h : (c₁ == c₂) = true) : c₁ = c₂ := by
  cases c₁; cases c₂
  simp only [BEq.beq, instBEqCtorInfo.beq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1 : _ = _ := LawfulBEq.eq_of_beq (α := Name) h1
  have h2 : _ = _ := LawfulBEq.eq_of_beq (α := Nat) h2
  have h3 : _ = _ := LawfulBEq.eq_of_beq (α := Nat) h3
  have h4 : _ = _ := LawfulBEq.eq_of_beq (α := Nat) h4
  have h5 : _ = _ := LawfulBEq.eq_of_beq (α := Nat) h5
  subst h1; subst h2; subst h3; subst h4; subst h5
  rfl

theorem Arg.eq_of_beq_impure {a₁ a₂ : Arg .impure} (h : (a₁ == a₂) = true) : a₁ = a₂ := by
  cases a₁ with
  | erased =>
    cases a₂ with
    | erased => rfl
    | fvar _ => cases h
    | type _ hh => exact nomatch hh
  | fvar x =>
    cases a₂ with
    | erased => cases h
    | fvar y =>
      have : x = y := eq_of_beq (α := FVarId) h
      rw [this]
    | type _ hh => exact nomatch hh
  | type _ hh => exact nomatch hh

theorem Array.eq_of_beq_arg_impure {a₁ a₂ : Array (Arg .impure)} (h : (a₁ == a₂) = true)
    : a₁ = a₂ := by
  have hlaw : LawfulBEq (Arg .impure) :=
    { eq_of_beq := Arg.eq_of_beq_impure
      rfl := by
        intro a
        cases a
        · rfl
        · exact BEq.rfl (α := FVarId)
        · exact nomatch ‹Purity.impure = Purity.pure› }
  exact eq_of_beq h

theorem Code.isReturnOf_eq {c : Code .impure} {x : FVarId} (h : c.isReturnOf x = true)
    : c = .return x := by
  cases c <;> simp [Code.isReturnOf] at h
  rw [h]

private def reconstructStep (x : FVarId) (i : Nat)
    (r : Option Bool × Code .impure × Array (Arg .impure))
    : Id (ForInStep (Option Bool × Code .impure × Array (Arg .impure))) :=
  match r.2.1 with
  | .let d next =>
    match d.value with
    | .oproj j y _ =>
      if (i == j && y == x) = true then
        pure (ForInStep.yield (none, next, r.2.2.push (.fvar d.fvarId)))
      else
        pure (ForInStep.done (some false, r.2.1, r.2.2))
    | _ => pure (ForInStep.done (some false, r.2.1, r.2.2))
  | _ => pure (ForInStep.done (some false, r.2.1, r.2.2))

private theorem reconstructStep_forIn_false (x : FVarId)
    : ∀ (l : List Nat) (st : Code .impure × Array (Arg .impure)) (b : Bool)
        (st' : Code .impure × Array (Arg .impure)),
      (forIn l (none, st) (reconstructStep x) : Id _).run = (some b, st') → b = false
  | [], _, _, _, h => by simp [Id.run, pure] at h
  | i :: l, (k, fields), b, st', h => by
    rw [List.forIn_cons] at h
    unfold reconstructStep at h
    cases k with
    | «let» d next =>
      cases hv : d.value with
      | oproj j y hh =>
        simp only [hv] at h
        split at h
        · simp only [Id.run_bind, Id.run_pure] at h
          exact reconstructStep_forIn_false x l (next, fields.push (.fvar d.fvarId)) b st' h
        · simp only [Id.run_bind, Id.run_pure, Prod.mk.injEq, Option.some.injEq] at h
          exact h.1.symm
      | _ =>
        simp only [hv, Id.run_bind, Id.run_pure, Prod.mk.injEq, Option.some.injEq] at h
        exact h.1.symm
    | _ =>
      simp only [Id.run_bind, Id.run_pure, Prod.mk.injEq, Option.some.injEq] at h
      exact h.1.symm

private theorem reconstructStep_forIn_sound (x : FVarId) (info : CtorInfo)
    : ∀ (n : Nat) (acc : List FVarId) (k k' : Code .impure) (fields : Array (Arg .impure)),
      (forIn (List.range' acc.length n 1) (none, k, (acc.map Arg.fvar).toArray)
        (reconstructStep x) : Id _).run = (none, k', fields) →
      (∃ d r, k' = .let d (.return r) ∧ d.value = .ctor info fields ∧ r = d.fvarId) →
      IsReconstructGo x info n acc k
  | 0, acc, k, k', fields, h, hk' => by
    simp only [List.range'_zero, List.forIn_nil, Id.run_pure, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨d, r, rfl, hv, hr⟩ := hk'
    exact ⟨hv, hr⟩
  | n + 1, acc, k, k', fields, h, hk' => by
    rw [List.range'_succ, List.forIn_cons] at h
    unfold reconstructStep at h
    cases k with
    | «let» d next =>
      cases hv : d.value with
      | oproj j y hh =>
        simp only [hv] at h
        split at h
        · rename_i hc
          simp only [Id.run_bind, Id.run_pure] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          have hpush : (acc.map (Arg.fvar (pu := .impure))).toArray.push (Arg.fvar d.fvarId) =
              ((acc ++ [d.fvarId]).map (Arg.fvar (pu := .impure))).toArray := by simp
          rw [hpush] at h
          have hlen : (acc ++ [d.fvarId]).length = acc.length + 1 := by simp
          rw [← hlen] at h
          exact ⟨hv, reconstructStep_forIn_sound y info n (acc ++ [d.fvarId]) next k' fields h hk'⟩
        · simp only [Id.run_bind, Id.run_pure, Prod.mk.injEq,
            reduceCtorEq, false_and] at h
      | _ =>
        simp only [hv, Id.run_bind, Id.run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at h
    | _ =>
      simp only [Id.run_bind, Id.run_pure, Prod.mk.injEq, reduceCtorEq, false_and] at h

theorem reconstructsDiscr_sound {x : FVarId} {info : CtorInfo} {code : Code .impure}
    (h : reconstructsDiscr x info code = true) : IsReconstruct x info code := by
  unfold reconstructsDiscr at h
  dsimp only [Id.run] at h
  split at h
  · cases h
  rename_i hsz
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hsz
  obtain ⟨⟨hsize, husize⟩, hssize⟩ := hsz
  have hpos : 0 < info.size := Nat.pos_of_ne_zero hsize
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  have hmain :
      ∀ (f : Nat → Option Bool × Code .impure × Array (Arg .impure) →
          Id (ForInStep (Option Bool × Code .impure × Array (Arg .impure))))
        (after : Option Bool × Code .impure × Array (Arg .impure) → Id Bool),
      (∀ i s, f i s = reconstructStep x i s) →
      (∀ r st, after (some r, st) = pure r) →
      (∀ k' fields, after (none, k', fields) = true →
        ∃ d r, k' = .let d (.return r) ∧ d.value = .ctor info fields ∧ r = d.fvarId) →
      (forIn (List.range' 0 info.size 1) (none, code, #[]) f >>= after : Id Bool) = true →
      IsReconstruct x info code := by
    intro f after hf hsome hnone hbind
    have hfeq : f = reconstructStep x := funext fun i => funext (hf i)
    subst hfeq
    have hloop_eq :
        (forIn (List.range' 0 info.size 1) (none, code, #[]) (reconstructStep x) : Id _).run =
        forIn (List.range' 0 info.size 1) (none, code, #[]) (reconstructStep x) := rfl
    generalize hloop :
      (forIn (List.range' 0 info.size 1) (none, code, #[]) (reconstructStep x) : Id _) = res
      at hbind
    rcases res with ⟨opt, k', fields⟩
    have hrun :
        (forIn (List.range' 0 info.size 1) (none, code, #[]) (reconstructStep x) : Id _).run =
        (opt, k', fields) := hloop_eq.trans hloop
    cases opt with
    | some b =>
      have hb := reconstructStep_forIn_false x _ (code, #[]) b (k', fields) hrun
      change after (some b, k', fields) = true at hbind
      rw [hsome, hb] at hbind
      cases hbind
    | none =>
      refine ⟨hpos, Classical.not_not.1 husize, Classical.not_not.1 hssize, ?_⟩
      apply reconstructStep_forIn_sound x info info.size [] code k' fields
      · exact hrun
      · exact hnone k' fields hbind
  refine hmain _ _ ?_ (fun _ _ => rfl) ?_ h
  · intro i ⟨o, k, f⟩
    unfold reconstructStep
    cases k with
    | «let» d next => rcases d with ⟨_, _, _, v⟩; cases v <;> rfl
    | _ => rfl
  · intro k' fields hk'
    cases k' with
    | «let» d next =>
      cases hv : d.value with
      | ctor info' args hh =>
        simp only [hv] at hk'
        change (info == info' && fields == args && next.isReturnOf d.fvarId) = true at hk'
        simp only [Bool.and_eq_true] at hk'
        obtain ⟨⟨hi, ha⟩, hr⟩ := hk'
        obtain rfl := CtorInfo.eq_of_beq hi
        obtain rfl := Array.eq_of_beq_arg_impure ha
        obtain rfl := Code.isReturnOf_eq hr
        exact ⟨d, d.fvarId, rfl, hv, rfl⟩
      | _ => simp [hv, pure] at hk'
    | _ => simp [pure] at hk'

theorem IsReconstruct.isRef {x : FVarId} {info : CtorInfo} {c : Code .impure}
    (h : IsReconstruct x info c) : info.isRef = true := by
  simp only [CtorInfo.isRef, Bool.or_eq_true, decide_eq_true_eq]
  exact .inl (.inl h.1)

theorem IsReconstruct.fv_discr {x : FVarId} {info : CtorInfo} {c : Code .impure}
    (h : IsReconstruct x info c) : Code.fv c x := by
  obtain ⟨hpos, _, _, hgo⟩ := h
  rcases hsz : info.size with _ | n
  · omega
  · rw [hsz] at hgo
    cases c with
    | «let» d next =>
      obtain ⟨hv, _⟩ := hgo
      simp only [Code.fv, hv, LetValue.fv]
      exact .inl trivial
    | _ => exact hgo.elim

/-! ## Structural lemmas for `Code.RRCore` -/

theorem Code.RRCore.mono
    {b : Bool} {R R' : Resettable} {W W' : Tokens} {c₁ c₂ : Code .impure}
    (h : Code.RRCore b R W c₁ c₂) (hR : Le R R') (hW : Le W W')
    : Code.RRCore b R' W' c₁ c₂ := by
  induction h using
        Code.RRCore.rec
          (motive_2 := fun R W d alts₁ alts₂ _ =>
            ∀ {R' W'}, Le R R' → Le W W' → Alts.RRCore b R' W' d alts₁ alts₂)
      generalizing R' W'
    <;> grind [Code.RRCore, Alts.RRCore, Le, Le.add, Le.addR]

theorem Code.RRCore.mono_rec
    {b₁ b₂ : Bool} (hb : b₁ = true → b₂ = true)
    {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure}
    (h : Code.RRCore b₁ R W c₁ c₂)
    : Code.RRCore b₂ R W c₁ c₂ := by
  induction h using
      Code.RRCore.rec
        (motive_2 := fun R W d alts₁ alts₂ _ => Alts.RRCore b₂ R W d alts₁ alts₂)
    <;> grind [Code.RRCore, Alts.RRCore]

mutual

theorem Code.RRCore.refl {b : Bool} {R : Resettable} {W : Tokens}
    : ∀ c : Code .impure, Code.NoRC c → Code.RRCore b R W c c
  | .let decl k, h => .let decl (Code.RRCore.refl k h.2)
  | .letValues ps f as k _, h => .letValues ps f as (Code.RRCore.refl k h.2)
  | .jp ⟨j, bn, ps, t, b⟩ k, h =>
    .jp j bn ps ps t (Params.BorrowEq.refl ps) (Code.RRCore.refl b h.2.1) (Code.RRCore.refl k h.2.2)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, h =>
    .cases tn rt d (Alts.RRCore.refl alts h.2)
  | .sset x i o y t k _, h =>
    .sset x i o y t (Code.RRCore.refl k h.2)
  | .uset x i y k _, h =>
    .uset x i y (Code.RRCore.refl k h.2)
  | .return x, _ =>
    .return x
  | .returnValues as _, _ =>
    .returnValues as
  | .jmp j as, _ =>
    .jmp j as
  | .unreach t, _ =>
    .unreach t
  | .oset .., h
  | .setTag .., h
  | .inc .., h
  | .dec .., h
  | .del .., h =>
    nomatch h.root

theorem Alts.RRCore.refl {b : Bool} {R : Resettable} {W : Tokens} {d : FVarId}
    : ∀ alts : List (Alt .impure), Alts.NoRC alts → Alts.RRCore b R W d alts alts
  | [], _ => .nil
  | .ctorAlt info k _ :: alts, h => .ctorAlt info (Code.RRCore.refl k h.1) (Alts.RRCore.refl alts h.2)
  | .default k :: alts, h => .default (Code.RRCore.refl k h.1) (Alts.RRCore.refl alts h.2)

end

theorem Code.RR.refl {R : Resettable} {W : Tokens} (c : Code .impure) (h : Code.NoRC c)
    : Code.RR R W c c :=
  Code.RRCore.refl c h

mutual

theorem Code.RRCore.noRC_right
    {b : Bool} {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} (h : Code.RRCore b R W c₁ c₂)
    : Code.NoRC c₂ :=
  match h with
  | .reset _ _ _ _ _ _ h => ⟨trivial, h.noRC_right⟩
  | .let _ h | .letValues _ _ _ h | .reuse _ _ _ _ _ _ _ _ h | .sset _ _ _ _ _ h | .uset _ _ _ h =>
    ⟨trivial, h.noRC_right⟩
  | .reconstruct .. => trivial
  | .jp _ _ _ _ _ _ hb hk => ⟨trivial, hb.noRC_right, hk.noRC_right⟩
  | .cases _ _ _ h => ⟨trivial, h.noRC_right⟩
  | .return _ | .returnValues _ | .jmp _ _ | .unreach _ => trivial

theorem Alts.RRCore.noRC_right
    {b : Bool} {R : Resettable} {W : Tokens} {d : FVarId} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RRCore b R W d alts₁ alts₂)
    : Alts.NoRC alts₂ :=
  match h with
  | .nil => trivial
  | .ctorAlt _ hk ha | .default hk ha => ⟨hk.noRC_right, ha.noRC_right⟩

end

theorem Code.RRCore.eq_of_isReconstructGo
    {R : Resettable} {W : Tokens} {x : FVarId} {info : CtorInfo}
    : ∀ {n : Nat} {acc : List FVarId} {a b : Code .impure},
      Code.RRCore false R W a b → IsReconstructGo x info n acc b → a = b
  | 0, acc, a, .let d (.return r), h, ⟨hv, hr⟩ => by
    cases h with
    | reset => simp at hv
    | reuse => simp at hv
    | «let» _ hk =>
      cases hk with
      | «return» => rfl
      | reconstruct _ _ hrec _ _ => cases hrec
  | n + 1, acc, a, .let d next, h, ⟨hv, hgo⟩ => by
    cases h with
    | reset => simp at hv
    | reuse => simp at hv
    | «let» _ hk =>
      exact congrArg (Code.let d) (Code.RRCore.eq_of_isReconstructGo hk hgo)
  | 0, _, _, .let _ (.let ..), _, h => h.elim
  | 0, _, _, .let _ (.jp ..), _, h => h.elim
  | 0, _, _, .let _ (.cases ..), _, h => h.elim
  | 0, _, _, .let _ (.sset ..), _, h => h.elim
  | 0, _, _, .let _ (.uset ..), _, h => h.elim
  | 0, _, _, .let _ (.oset ..), _, h => h.elim
  | 0, _, _, .let _ (.setTag ..), _, h => h.elim
  | 0, _, _, .let _ (.inc ..), _, h => h.elim
  | 0, _, _, .let _ (.dec ..), _, h => h.elim
  | 0, _, _, .let _ (.del ..), _, h => h.elim
  | 0, _, _, .let _ (.jmp ..), _, h => h.elim
  | 0, _, _, .let _ (.letValues ..), _, h => h.elim
  | 0, _, _, .let _ (.returnValues ..), _, h => h.elim
  | 0, _, _, .let _ (.unreach ..), _, h => h.elim
  | 0, _, _, .letValues .., _, h | 0, _, _, .returnValues .., _, h
  | 0, _, _, .jp .., _, h | 0, _, _, .cases .., _, h | 0, _, _, .sset .., _, h
  | 0, _, _, .uset .., _, h | 0, _, _, .oset .., _, h | 0, _, _, .setTag .., _, h
  | 0, _, _, .inc .., _, h | 0, _, _, .dec .., _, h | 0, _, _, .del .., _, h
  | 0, _, _, .jmp .., _, h | 0, _, _, .return .., _, h | 0, _, _, .unreach .., _, h => h.elim
  | _ + 1, _, _, .letValues .., _, h | _ + 1, _, _, .returnValues .., _, h
  | _ + 1, _, _, .jp .., _, h | _ + 1, _, _, .cases .., _, h | _ + 1, _, _, .sset .., _, h
  | _ + 1, _, _, .uset .., _, h | _ + 1, _, _, .oset .., _, h | _ + 1, _, _, .setTag .., _, h
  | _ + 1, _, _, .inc .., _, h | _ + 1, _, _, .dec .., _, h | _ + 1, _, _, .del .., _, h
  | _ + 1, _, _, .jmp .., _, h | _ + 1, _, _, .return .., _, h | _ + 1, _, _, .unreach .., _, h =>
    h.elim

theorem Code.RRCore.eq_of_isReconstruct
    {R : Resettable} {W : Tokens} {x : FVarId} {info : CtorInfo} {a b : Code .impure}
    (h : Code.RRCore false R W a b) (hr : IsReconstruct x info b) : a = b :=
  Code.RRCore.eq_of_isReconstructGo h hr.2.2.2

mutual

/--
Composition: the `reset`s and `reuse`s introduced by the first step are ordinary `let`s for the
second one. At most one of the two steps may perform `reconstruct`.
-/
theorem Code.RRCore.trans
    {b₁ b₂ : Bool} (hb : b₁ = false ∨ b₂ = false)
    {R : Resettable} {W₁ W₂ W₃ : Tokens} {a b c : Code .impure}
    (h₁ : Code.RRCore b₁ R W₁ a b) (h₂ : Code.RRCore b₂ R W₂ b c)
    (hW₁ : Le W₁ W₃) (hW₂ : Le W₂ W₃)
    : Code.RRCore (b₁ || b₂) R W₃ a c :=
  match h₂ with
  | .reset w bn x info hx hi h₂ =>
    .reset w bn x info hx hi (h₁.trans hb h₂ (hW₁.add_right w info) (hW₂.add w info))
  | .let decl h₂ =>
    match h₁ with
    | .reset w bn x info hx hi h₁ =>
      .reset w bn x info hx hi (h₁.trans hb h₂ (hW₁.add w info) (hW₂.add_right w info))
    | .let _ h₁ =>
      .let decl (h₁.trans hb h₂ hW₁ hW₂)
    | .reuse d w info i ys hw hv hl h₁ =>
      .reuse d w info i ys (hW₁ _ _ hw) hv hl (h₁.trans hb h₂ hW₁ hW₂)
  | .letValues ps f as h₂ =>
    match h₁ with
    | .letValues _ _ _ h₁ => .letValues ps f as (h₁.trans hb h₂ hW₁ hW₂)
  | .reuse decl w info i ys hw hv hl h₂ =>
    match h₁, hv with
    | .reset .., hv => nomatch hv
    | .let _ h₁, hv => .reuse decl w info i ys (hW₂ _ _ hw) hv hl (h₁.trans hb h₂ hW₁ hW₂)
    | .reuse .., hv => nomatch hv
  | .reconstruct x info hrec hx hr => by
    have hb₁ : b₁ = false := by
      rcases hb with h | h
      · exact h
      · rw [h] at hrec; cases hrec
    subst hb₁
    have heq := Code.RRCore.eq_of_isReconstruct h₁ hr
    subst heq
    exact .reconstruct x info (by simp [hrec]) hx hr
  | .jp j bn ps₂ ps₃ t hp₂ hb₂ hk₂ =>
    match h₁ with
    | .jp _ _ ps₁ _ _ hp₁ hb₁ hk₁ =>
      .jp j bn ps₁ ps₃ t (hp₁.trans hp₂) (hb₁.trans hb hb₂ hW₁ hW₂) (hk₁.trans hb hk₂ hW₁ hW₂)
  | .cases tn rt d h₂ =>
    match h₁ with
    | .cases _ _ _ h₁ => .cases tn rt d (h₁.trans hb h₂ hW₁ hW₂)
  | .sset x i o y t h₂ =>
    match h₁ with
    | .sset _ _ _ _ _ h₁ => .sset x i o y t (h₁.trans hb h₂ hW₁ hW₂)
  | .uset x i y h₂ =>
    match h₁ with
    | .uset _ _ _ h₁ => .uset x i y (h₁.trans hb h₂ hW₁ hW₂)
  | .return x =>
    match h₁ with
    | .return _ => .return x
    | .reconstruct _ info hrec hx hr => .reconstruct x info (by simp [hrec]) hx hr
  | .returnValues as =>
    match h₁ with
    | .returnValues _ => .returnValues as
  | .jmp j as =>
    match h₁ with
    | .jmp _ _ => .jmp j as
  | .unreach t =>
    match h₁ with
    | .unreach _ => .unreach t

theorem Alts.RRCore.trans
    {b₁ b₂ : Bool} (hb : b₁ = false ∨ b₂ = false)
    {R : Resettable} {W₁ W₂ W₃ : Tokens} {d : FVarId} {a b c : List (Alt .impure)}
    (h₁ : Alts.RRCore b₁ R W₁ d a b) (h₂ : Alts.RRCore b₂ R W₂ d b c)
    (hW₁ : Le W₁ W₃) (hW₂ : Le W₂ W₃)
    : Alts.RRCore (b₁ || b₂) R W₃ d a c :=
  match h₂ with
  | .nil =>
    match h₁ with
    | .nil => .nil
  | .ctorAlt info hk₂ ha₂ =>
    match h₁ with
    | .ctorAlt _ hk₁ ha₁ =>
      .ctorAlt info (hk₁.trans hb hk₂ hW₁ hW₂) (ha₁.trans hb ha₂ hW₁ hW₂)
  | .default hk₂ ha₂ =>
    match h₁ with
    | .default hk₁ ha₁ =>
      .default (hk₁.trans hb hk₂ hW₁ hW₂) (ha₁.trans hb ha₂ hW₁ hW₂)

end

theorem Code.RRCore.trans'
    {b₁ b₂ : Bool} (hb : b₁ = false ∨ b₂ = false)
    {R : Resettable} {W : Tokens} {a b c : Code .impure}
    (h₁ : Code.RRCore b₁ R W a b) (h₂ : Code.RRCore b₂ R W b c)
    : Code.RRCore (b₁ || b₂) R W a c :=
  h₁.trans hb h₂ (Le.refl W) (Le.refl W)

end Lean.Compiler.LCNF.ResetReuseSpec
