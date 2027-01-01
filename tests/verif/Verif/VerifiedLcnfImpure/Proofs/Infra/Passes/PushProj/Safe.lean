module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Code
import all Lean.Compiler.LCNF.Basic

/-!
The result of the pure projection pushing on a well-formed declaration satisfies
`InternalizeSpec.Decl.Safe`, so internalizing it renames it consistently.

A pushed projection is bound again in every alternative that uses it, so the result is not hygienic.
It still has no free variable that is bound anywhere in it (its free variables and binders come
from the input), and no variable is bound twice on one path (`Code.PathOK`), which implies
`Code.Safe`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec.SafeProof

open Sem InternalizeSpec AlphaEqv

/-! ## No variable bound twice on a path -/

mutual

/-- No binder of `c` is in `O` or bound again below it; `O` are the binders above `c`. -/
def Code.PathOK : List FVarId → Code .impure → Prop
  | O, .let d k => d.fvarId ∉ O ∧ Code.PathOK (d.fvarId :: O) k
  | O, .letValues ps _ _ k _ =>
    (∀ p ∈ ps.toList, p.fvarId ∉ O) ∧ Code.PathOK (ps.toList.map (·.fvarId) ++ O) k
  | O, .jp ⟨j, _, ps, _, b⟩ k =>
    j ∉ O ∧ (∀ p ∈ ps.toList, p.fvarId ∉ j :: O)
      ∧ Code.PathOK (ps.toList.map (·.fvarId) ++ j :: O) b ∧ Code.PathOK (j :: O) k
  | O, .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.PathOK O alts
  | O, .oset _ _ _ k _
  | O, .uset _ _ _ k _
  | O, .sset _ _ _ _ _ k _
  | O, .setTag _ _ k _
  | O, .inc _ _ _ _ k _
  | O, .dec _ _ _ _ _ k _
  | O, .del _ k _ =>
    Code.PathOK O k
  | _, .jmp ..
  | _, .return ..
  | _, .returnValues ..
  | _, .unreach ..
  | _, .fun .. =>
    True

def Alts.PathOK : List FVarId → List (Alt .impure) → Prop
  | _, [] => True
  | O, .ctorAlt _ k _ :: alts
  | O, .default k :: alts
  | O, .alt _ _ k _ :: alts =>
    Code.PathOK O k ∧ Alts.PathOK O alts

end

mutual

theorem Code.PathOK.not_mem
    : ∀ {O : List FVarId} (c : Code .impure), Code.PathOK O c → ∀ y ∈ Code.binders c, y ∉ O
  | O, .let d k, h, y, hy => by
    simp only [Code.binders, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h.1
    · exact fun hm => Code.PathOK.not_mem k h.2 y hy (List.mem_cons_of_mem _ hm)
  | O, .letValues ps _ _ k _, h, y, hy => by
    simp only [Code.binders, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact h.1 p hp
    · exact fun hm => Code.PathOK.not_mem k h.2 y hy (List.mem_append_right _ hm)
  | O, .jp ⟨j, _, ps, _, b⟩ k, h, y, hy => by
    simp only [Code.binders, List.mem_cons, List.mem_append] at hy
    rcases hy with ((rfl | hy) | hy) | hy
    · exact h.1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact fun hm => h.2.1 p hp (List.mem_cons_of_mem _ hm)
    · exact fun hm =>
        Code.PathOK.not_mem b h.2.2.1 y hy (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    · exact fun hm => Code.PathOK.not_mem k h.2.2.2 y hy (List.mem_cons_of_mem _ hm)
  | O, .cases ⟨_, _, _, ⟨alts⟩⟩, h, y, hy =>
    Alts.PathOK.not_mem alts h y hy
  | O, .oset _ _ _ k _, h, y, hy
  | O, .uset _ _ _ k _, h, y, hy
  | O, .sset _ _ _ _ _ k _, h, y, hy
  | O, .setTag _ _ k _, h, y, hy
  | O, .inc _ _ _ _ k _, h, y, hy
  | O, .dec _ _ _ _ _ k _, h, y, hy
  | O, .del _ k _, h, y, hy =>
    Code.PathOK.not_mem k h y hy
  | _, .jmp .., _, _, hy
  | _, .return .., _, _, hy
  | _, .returnValues .., _, _, hy
  | _, .unreach .., _, _, hy
  | _, .fun .., _, _, hy => by
    simp [Code.binders] at hy

theorem Alts.PathOK.not_mem
    : ∀ {O : List FVarId} (alts : List (Alt .impure)),
      Alts.PathOK O alts → ∀ y ∈ Alts.binders alts, y ∉ O
  | _, [], _, _, hy => by simp at hy
  | O, .ctorAlt _ k _ :: alts, h, y, hy
  | O, .default k :: alts, h, y, hy
  | O, .alt _ _ k _ :: alts, h, y, hy => by
    simp only [Alts.binders, List.mem_append] at hy
    rcases hy with hy | hy
    · exact Code.PathOK.not_mem k h.1 y hy
    · exact Alts.PathOK.not_mem alts h.2 y hy

end

theorem Alts.pathOK_iff (O : List FVarId) (alts : List (Alt .impure))
    : Alts.PathOK O alts ↔ ∀ a ∈ alts, Code.PathOK O a.getCode := by
  induction alts with
  | nil => simp [Alts.PathOK]
  | cons a alts ih => cases a <;> simp [Alts.PathOK, Alt.getCode, ih]

/-! ## Safety from `PathOK` -/

mutual

/--
Code in which no variable is bound twice on one path, whose free variables are free in a root code
or bound above it (`O`), and whose binders are binders of the root, is safe, provided the root's
free variables are distinct from its binders.
-/
theorem safe_of_pathOK {F B : FVarId → Prop} (hFB : ∀ y, F y → ¬ B y)
    : ∀ {O : List FVarId} (c : Code .impure),
      Code.PathOK O c → (∀ y, FV c y → F y ∨ y ∈ O) → (∀ y ∈ Code.binders c, B y) → Code.Safe c
  | O, .let d k, h, hf, hb => by
    refine safe_of_pathOK hFB k h.2 (fun y hy => ?_) (fun y hy => hb y (by simp [Code.binders, hy]))
    by_cases he : y = d.fvarId
    · exact .inr (he ▸ List.mem_cons_self)
    · rcases hf y (by
          rcases hy with hy | hy
          · exact Or.inl (Or.inr ⟨he, hy⟩)
          · exact Or.inr hy)
        with h' | h'
      · exact .inl h'
      · exact .inr (List.mem_cons_of_mem _ h')
  | O, .letValues ps _ _ k _, h, hf, hb => by
    refine safe_of_pathOK hFB k h.2 (fun y hy => ?_) (fun y hy => hb y (by simp [Code.binders, hy]))
    by_cases hp : y ∈ ps.toList.map (·.fvarId)
    · exact .inr (List.mem_append_left _ hp)
    · rcases hf y (by
          rcases hy with hy | hy
          · exact Or.inl (Or.inr ⟨hp, hy⟩)
          · exact Or.inr hy)
        with h' | h'
      · exact .inl h'
      · exact .inr (List.mem_append_right _ h')
  | O, .jp ⟨j, n, ps, t, b⟩ k, h, hf, hb => by
    obtain ⟨hj, hps, hbody, hk⟩ := h
    have hbj : ∀ y, y ∈ ps.toList.map (·.fvarId) ∨ y ∈ Code.binders b ∨ y ∈ Code.binders k → B y :=
      fun y hy =>
        hb y (by
          simp only [Code.binders, List.mem_cons, List.mem_append]
          rcases hy with hy | hy | hy <;> simp [hy])
    refine ⟨
      safe_of_pathOK hFB b hbody (fun y hy => ?_) (fun y hy => hbj y (.inr (.inl hy))),
      safe_of_pathOK hFB k hk (fun y hy => ?_) (fun y hy => hbj y (.inr (.inr hy))),
      fun y hy => ?_
    ⟩
    · by_cases hp : y ∈ ps.toList.map (·.fvarId)
      · exact .inr (List.mem_append_left _ hp)
      · rcases hf y (by
            rcases hy with hy | hy
            · exact Or.inl (Or.inl ⟨hp, hy⟩)
            · exact Or.inr (Or.inl hy))
          with h' | h'
        · exact .inl h'
        · exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _ h'))
    · by_cases he : y = j
      · exact .inr (he ▸ List.mem_cons_self)
      · rcases hf y (by
            rcases hy with hy | hy
            · exact Or.inl (Or.inr hy)
            · exact Or.inr (Or.inr ⟨he, hy⟩))
          with h' | h'
        · exact .inl h'
        · exact .inr (List.mem_cons_of_mem _ h')
    · have hnb := Code.PathOK.not_mem b hbody
      by_cases he : y = j
      · grind
      · have hy' : FV (.jp ⟨j, n, ps, t, b⟩ k) y := by
          rcases hy with hy | hy
          · exact Or.inl (Or.inr hy)
          · exact Or.inr (Or.inr ⟨he, hy⟩)
        refine ⟨fun hm => ?_, fun hm => ?_⟩
        · grind
        · rcases hf y hy' with h' | h'
          · exact hFB y h' (hbj y (.inr (.inl hm)))
          · exact hnb y hm (List.mem_append_right _ (List.mem_cons_of_mem _ h'))
  | O, .cases ⟨tn, rt, d, ⟨alts⟩⟩, h, hf, hb =>
    alts_safe_of_pathOK hFB alts h (fun y hy => hf y (hy.imp Or.inr id)) hb
  | O, .oset x i a k hh, h, hf, hb
  | O, .uset x i z k hh, h, hf, hb
  | O, .sset x i o z t k hh, h, hf, hb =>
    safe_of_pathOK hFB k h (fun y hy => hf y (hy.imp (Or.inr ∘ Or.inr) id)) hb
  | O, .setTag x ci k hh, h, hf, hb
  | O, .inc x n ch p k hh, h, hf, hb
  | O, .dec x n ch p o k hh, h, hf, hb
  | O, .del x k hh, h, hf, hb =>
    safe_of_pathOK hFB k h (fun y hy => hf y (hy.imp Or.inr id)) hb
  | _, .jmp .., _, _, _
  | _, .return .., _, _, _
  | _, .returnValues .., _, _, _
  | _, .unreach .., _, _, _
  | _, .fun .., _, _, _ =>
    trivial

theorem alts_safe_of_pathOK {F B : FVarId → Prop} (hFB : ∀ y, F y → ¬ B y)
    : ∀ {O : List FVarId} (alts : List (Alt .impure)),
      Alts.PathOK O alts → (∀ y, Alts.fv alts y ∨ Alts.jfv alts y → F y ∨ y ∈ O)
        → (∀ y ∈ Alts.binders alts, B y)
        → Alts.Safe alts
  | _, [], _, _, _ => trivial
  | O, .ctorAlt _ k _ :: alts, h, hf, hb
  | O, .default k :: alts, h, hf, hb
  | O, .alt _ _ k _ :: alts, h, hf, hb => by
    simp only [Alts.binders, List.mem_append] at hb
    refine ⟨
      safe_of_pathOK hFB k h.1
        (fun y hy => hf y (hy.imp Or.inl Or.inl))
        (fun y hy => hb y (.inl hy)),
      alts_safe_of_pathOK hFB alts h.2
        (fun y hy => hf y (hy.imp Or.inr Or.inr))
        (fun y hy => hb y (.inr hy)),
      fun y hy hfv => ?_
    ⟩
    rcases hf y (hfv.imp Or.inr Or.inr) with h' | h'
    · exact hFB y h' (hb y (.inl hy))
    · exact Code.PathOK.not_mem k h.1 y hy h'

end

/-! ## Binders of declarations -/

/-- The binders that `attachCodeDecl e` adds. -/
def declBinders : CodeDecl .impure → List FVarId
  | .let d => [d.fvarId]
  | .letValues ps _ _ => ps.toList.map (·.fvarId)
  | .jp ⟨j, _, ps, _, b⟩ => j :: (ps.toList.map (·.fvarId) ++ Code.binders b)
  | _ => []

/-- The variables that `attachCodeDecl e` binds in its continuation. -/
def contVars : CodeDecl .impure → List FVarId
  | .let d => [d.fvarId]
  | .letValues ps _ _ => ps.toList.map (·.fvarId)
  | .jp d => [d.fvarId]
  | _ => []

theorem contVars_sublist (e : CodeDecl .impure) : (contVars e).Sublist (declBinders e) := by
  cases e with
  | jp d => rcases d with ⟨j, n, ps, t, b⟩; simp [contVars, declBinders, FunDecl.fvarId]
  | «let» d => exact List.Sublist.refl _
  | letValues => exact List.Sublist.refl _
  | _ => exact List.nil_sublist _

theorem binders_attachCodeDecl (e : CodeDecl .impure) (k : Code .impure)
    : Code.binders (attachCodeDecl e k) = declBinders e ++ Code.binders k := by
  cases e with
  | jp d => rcases d with ⟨j, n, ps, t, b⟩; simp [attachCodeDecl, declBinders, Code.binders]
  | letValues => rfl
  | «fun» d h => cases h
  | _ => rfl

theorem binders_foldr (ds : List (CodeDecl .impure)) (k : Code .impure)
    : Code.binders (ds.foldr attachCodeDecl k) = ds.flatMap declBinders ++ Code.binders k := by
  induction ds with
  | nil => simp
  | cons e ds ih => simp [binders_attachCodeDecl, ih]

theorem _root_.List.Sublist.flatMap' {l₁ l₂ : List α} (h : l₁.Sublist l₂) (f : α → List β)
    : (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih => simpa using ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => simpa using ih.append_left (f a)

theorem flatMap_contVars_sublist (l : List (CodeDecl .impure))
    : (l.flatMap contVars).Sublist (l.flatMap declBinders) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons e l ih => simpa using (contVars_sublist e).append ih

theorem Alts.mem_binders {alts : List (Alt .impure)} {y : FVarId}
    : y ∈ Alts.binders alts ↔ ∃ a ∈ alts, y ∈ Code.binders a.getCode := by
  induction alts with
  | nil => simp
  | cons a alts ih => simp [Alts.binders_cons, ih]

theorem pathOK_cases (O : List FVarId) (c : Cases .impure)
    : Code.PathOK O (.cases c) ↔ Alts.PathOK O c.alts.toList := by
  rcases c with ⟨_, _, _, ⟨alts⟩⟩; exact Iff.rfl

/-! ## Processed declarations -/

/-- After pushing projections, the body `b'` of a join point is `PathOK` and has fewer binders. -/
def BodyOK (b b' : Code .impure) : Prop :=
  ∀ O : List FVarId,
    (Code.binders b).Nodup → (∀ y ∈ Code.binders b, y ∉ O)
      → Code.PathOK O b' ∧ ∀ y ∈ Code.binders b', y ∈ Code.binders b

/-- `e'` is `e`, or the join point `e` with the projections in its body pushed. -/
def ProcRel (e e' : CodeDecl .impure) : Prop :=
  (e' = e ∧ ∀ f, e ≠ .jp f)
    ∨ ∃ j n ps t b b', e = .jp ⟨j, n, ps, t, b⟩ ∧ e' = .jp ⟨j, n, ps, t, b'⟩ ∧ BodyOK b b'

theorem ProcRel.contVars_eq {e e' : CodeDecl .impure} (h : ProcRel e e')
    : contVars e' = contVars e := by
  rcases h with ⟨rfl, -⟩ | ⟨j, n, ps, t, b, b', rfl, rfl, -⟩
  · rfl
  · rfl

theorem ProcRel.declBinders_mem
    {e e' : CodeDecl .impure} (h : ProcRel e e') (hn : (declBinders e).Nodup)
    : ∀ y ∈ declBinders e', y ∈ declBinders e := by
  rcases h with ⟨rfl, -⟩ | ⟨j, n, ps, t, b, b', rfl, rfl, hb⟩
  · exact fun _ => id
  · simp only [declBinders, List.nodup_cons, List.nodup_append] at hn
    have := (hb [] hn.2.2.1 (by simp)).2
    simp only [declBinders, List.mem_cons, List.mem_append]
    intro y hy
    rcases hy with hy | hy | hy
    · exact .inl hy
    · exact .inr (.inl hy)
    · exact .inr (.inr (this y hy))

theorem _root_.Lean.Compiler.LCNF.AlphaEqv.ListRel.flatMap_contVars
    {l₁ l₂ : List (CodeDecl .impure)} (h : ListRel ProcRel l₁ l₂)
    : l₂.flatMap contVars = l₁.flatMap contVars := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons x l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons y l₂ => simp only [ListRel.cons_cons] at h; simp [h.1.contVars_eq, ih h.2]

theorem _root_.Lean.Compiler.LCNF.AlphaEqv.ListRel.flatMap_declBinders_mem
    {l₁ l₂ : List (CodeDecl .impure)}
    (h : ListRel ProcRel l₁ l₂) (hn : (l₁.flatMap declBinders).Nodup)
    : ∀ y ∈ l₂.flatMap declBinders, y ∈ l₁.flatMap declBinders := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons x l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons e l₂ =>
      simp only [ListRel.cons_cons] at h
      simp only [List.flatMap_cons, List.nodup_append] at hn
      simp only [List.flatMap_cons, List.mem_append]
      intro y hy
      rcases hy with hy | hy
      · exact .inl (h.1.declBinders_mem hn.1 y hy)
      · exact .inr (ih h.2 hn.2.1 y hy)

theorem _root_.Lean.Compiler.LCNF.AlphaEqv.ListRel.sublist
    {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : ListRel R l₁ l₂)
    : ∀ {m₂ : List β}, m₂.Sublist l₂ → ∃ m₁, m₁.Sublist l₁ ∧ ListRel R m₁ m₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => intro m₂ hm; exact ⟨[], List.nil_sublist _, by rw [List.sublist_nil.1 hm]; trivial⟩
    | cons => simp at h
  | cons x l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons y l₂ =>
      simp only [ListRel.cons_cons] at h
      intro m₂ hm
      cases hm with
      | cons _ hm =>
        obtain ⟨m₁, h₁, h₂⟩ := ih h.2 hm
        exact ⟨m₁, h₁.cons _, h₂⟩
      | cons_cons _ hm =>
        obtain ⟨m₁, h₁, h₂⟩ := ih h.2 hm
        exact ⟨x :: m₁, h₁.cons_cons _, ⟨h.1, h₂⟩⟩

theorem _root_.Lean.Compiler.LCNF.AlphaEqv.ListRel.refl_lets
    {l : List (CodeDecl .impure)} (h : ∀ e ∈ l, ∃ d, e = .let d)
    : ListRel ProcRel l l := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    obtain ⟨d, rfl⟩ := h e (by simp)
    exact ⟨.inl ⟨rfl, fun _ => nofun⟩, ih fun e he => h e (by simp [he])⟩

theorem flatMap_declBinders_lets {l : List (CodeDecl .impure)} (h : ∀ e ∈ l, ∃ d, e = .let d)
    : l.flatMap declBinders = l.flatMap contVars := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d, rfl⟩ := h e (by simp)
    simp [declBinders, contVars, ih fun e he => h e (by simp [he])]

/-! ## Attaching declarations -/

theorem pathOK_attach
    : ∀ (ods ds : List (CodeDecl .impure)),
      ListRel ProcRel ods ds
        → ∀ (t t' : Code .impure) (O : List FVarId),
          (ods.flatMap declBinders ++ Code.binders t).Nodup
            → (∀ y ∈ ods.flatMap declBinders ++ Code.binders t, y ∉ O)
            → (∀ O' : List FVarId,
              (∀ y ∈ O', y ∈ O ∨ y ∈ ods.flatMap contVars) → (∀ y ∈ Code.binders t, y ∉ O')
                → Code.PathOK O' t')
            → Code.PathOK O (ds.foldr attachCodeDecl t')
  | [], [], _, t, t', O, _, hO, ht => ht O (fun y hy => .inl hy) (fun y hy => hO y (by simp [hy]))
  | [], _ :: _, h, _, _, _, _, _, _
  | _ :: _, [], h, _, _, _, _, _, _ => by
    simp at h
  | e :: ods, e' :: ds, h, t, t', O, hn, hO, ht => by
    simp only [ListRel.cons_cons] at h
    obtain ⟨he, hr⟩ := h
    simp only [List.flatMap_cons, List.append_assoc] at hn hO
    have hn' := List.nodup_append.1 hn
    have hrest := fun O₁ hO₁ => pathOK_attach ods ds hr t t' O₁ hn'.2.1 hO₁
    simp only [List.foldr_cons]
    rcases he with ⟨rfl, hnj⟩ | ⟨j, n, ps, ty, b, b', rfl, rfl, hb⟩
    · cases e' with
      | «let» d =>
        refine ⟨hO _ (by simp [declBinders]), hrest _ (fun y hy hm => ?_) (fun O' hO' hb' => ?_)⟩
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact hn'.2.2 _ (by simp [declBinders]) _ hy rfl
          · exact hO y (List.mem_append_right _ hy) hm
        · refine ht O' (fun y hy => ?_) hb'
          rcases hO' y hy with hy | hy
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact .inr (by simp [contVars])
            · exact .inl hy
          · exact .inr (by simp [contVars, hy])
      | letValues ps f args =>
        refine ⟨
          fun p hp => hO p.fvarId (List.mem_append_left _ (List.mem_map_of_mem hp)),
          hrest _ (fun y hy hm => ?_) (fun O' hO' hb' => ?_)
        ⟩
        · rcases List.mem_append.1 hm with hm | hm
          · exact hn'.2.2 _ hm _ hy rfl
          · exact hO y (List.mem_append_right _ hy) hm
        · refine ht O' (fun y hy => ?_) hb'
          rcases hO' y hy with hy | hy
          · rcases List.mem_append.1 hy with hy | hy
            · exact .inr (List.mem_append_left _ hy)
            · exact .inl hy
          · exact .inr (List.mem_append_right _ hy)
      | jp f =>
        exact absurd rfl (hnj f)
      | «fun» f hh =>
        cases hh
      | _ =>
        exact hrest O
          (fun y hy => hO y (List.mem_append_right _ hy))
          (fun O' hO' hb' => ht O' (fun y hy => (hO' y hy).imp id (by simp [contVars])) hb')
    · obtain ⟨hd1, -, hn₃⟩ := hn'
      simp only [declBinders, List.nodup_cons, List.nodup_append, List.mem_append] at hd1
      have hjO : j ∉ O := hO j (by simp [declBinders])
      refine ⟨hjO, fun p hp => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨fun he => hd1.1 (.inl (he ▸ List.mem_map_of_mem hp)), fun hm => ?_⟩
        exact hO _ (by simp [declBinders, List.mem_map_of_mem hp]) hm
      · refine (hb _ hd1.2.2.1 fun y hy hm => ?_).1
        simp only [List.mem_append, List.mem_cons] at hm
        rcases hm with hm | rfl | hm
        · exact hd1.2.2.2 y hm y hy rfl
        · exact hd1.1 (.inr hy)
        · exact hO y (by simp [declBinders, hy]) hm
      · refine hrest _ (fun y hy hm => ?_) (fun O' hO' hb' => ?_)
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact hn₃ _ (by simp [declBinders]) _ hy rfl
          · exact hO y (List.mem_append_right _ hy) hm
        · refine ht O' (fun y hy => ?_) hb'
          rcases hO' y hy with hy | hy
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact .inr (by simp [contVars, FunDecl.fvarId])
            · exact .inl hy
          · exact .inr (by simp [contVars, hy])

/-! ## Where `pushProjsGo` puts the declarations -/

theorem pushProjsGo_sublist
    (sinkPaps : Bool)
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ pushed altsUsed ctx ctxUsed firstPap adjacent (D : List (CodeDecl .impure)),
          (decls.toList ++ ctx.toList.reverse).Sublist D
            → (∀ i,
              i < pushed.size
                → ∃ l : List (CodeDecl .impure),
                  l.Perm (decls.toList ++ ctx.toList.reverse ++ pushed[i]!.toList) ∧ l.Sublist D)
            → (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).1.toList.Sublist D
              ∧ ∀ i,
                i < pushed.size
                  → ∃ l : List (CodeDecl .impure),
                    l.Perm
                        ((pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).1.toList
                          ++ (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).2[i]!.toList)
                      ∧ l.Sublist D := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro decls hn pushed altsUsed ctx ctxUsed firstPap adjacent D hA hB
    cases he : decls.isEmpty
    · have hd : decls = decls.pop.push decls.back! :=
        Array.eq_push_pop_back!_of_size_ne_zero (by
          have := Array.size_pos_of_isEmpty_false he; omega)
      have hlt : decls.pop.size < n := by have := Array.size_pos_of_isEmpty_false he; simp; omega
      have hdl : decls.toList = decls.pop.toList ++ [decls.back!] := by
        conv => lhs; rw [hd]
        simp
      rw [pushProjsGo_eq_step he]
      split
      · split
        · refine (fun h => ⟨h.1, fun i hi => h.2 i (by simpa using hi)⟩) (ih _ hlt _ rfl _ _ _ _ _ _ D
            ?_ ?_)
          · exact (List.Sublist.append_right (List.sublist_append_left _ _) _).trans (hdl ▸ hA)
          · intro i hi
            simp only [Array.size_mapIdx] at hi
            obtain ⟨l, hl, hlD⟩ := hB i hi
            rw [Refine.getElem!_mapIdx_of_lt hi]
            have h2 : l.Perm
                (decls.back! :: (decls.pop.toList ++ ctx.toList.reverse ++ pushed[i]!.toList)) := by
              refine hl.trans ?_
              rw [hdl]
              simp
            split
            · refine ⟨l, h2.trans ?_, hlD⟩
              simpa using
                (List.perm_middle (l₁ := decls.pop.toList ++ ctx.toList.reverse)
                  (l₂ := pushed[i]!.toList) (a := decls.back!)).symm
            · classical
              refine ⟨l.erase decls.back!, ?_, (List.erase_sublist).trans hlD⟩
              simpa using h2.erase decls.back!
        · refine ih _ hlt _ rfl _ _ _ _ _ _ D ?_ ?_
          · rw [hdl] at hA; simpa using hA
          · intro i hi
            obtain ⟨l, hl, hlD⟩ := hB i hi
            exact ⟨l, by rw [hdl] at hl; simpa using hl, hlD⟩
      · split
        · refine ⟨by rw [Array.toList_append, ← hd, Array.toList_reverse]; exact hA, fun i hi => ?_⟩
          obtain ⟨l, hl, hlD⟩ := hB i hi
          exact ⟨l, by rw [Array.toList_append, ← hd, Array.toList_reverse]; simpa using hl, hlD⟩
        · refine ih _ hlt _ rfl _ _ _ _ _ _ D ?_ ?_
          · rw [hdl] at hA; simpa using hA
          · intro i hi
            obtain ⟨l, hl, hlD⟩ := hB i hi
            exact ⟨l, by rw [hdl] at hl; simpa using hl, hlD⟩
    · rw [pushProjsGo]
      simp only [he, ↓ reduceIte]
      have h0 : decls.toList = [] := by simpa using he
      refine ⟨by simpa [h0] using hA, fun i hi => ?_⟩
      obtain ⟨l, hl, hlD⟩ := hB i hi
      exact ⟨l, by simpa [h0] using hl, hlD⟩

/-! ## The projection pushing -/

/-- What `Code.pushProjGo c decls` preserves, where `ods` are the original declarations. -/
abbrev GoSafe (c : Code .impure) (decls : Array (CodeDecl .impure)) (out : Code .impure) : Prop :=
  ∀ (ods : List (CodeDecl .impure)) (O : List FVarId),
    ListRel ProcRel ods decls.toList → (ods.flatMap declBinders ++ Code.binders c).Nodup
      → (∀ y ∈ ods.flatMap declBinders ++ Code.binders c, y ∉ O)
      → Code.PathOK O out ∧ ∀ y ∈ Code.binders out, y ∈ ods.flatMap declBinders ++ Code.binders c

theorem goSafe_push'
    {c k : Code .impure} {decls : Array (CodeDecl .impure)} {e e' : CodeDecl .impure}
    (hp : ProcRel e e') (hc : Code.binders c = declBinders e ++ Code.binders k)
    {out : Code .impure} (ih : GoSafe k (decls.push e') out)
    : GoSafe c decls out := by
  intro ods O hr hn hO
  have e1
      : (ods ++ [e]).flatMap declBinders ++ Code.binders k
        = ods.flatMap declBinders ++ Code.binders c := by
    simp [hc]
  have h :=
    ih (ods ++ [e]) O (by rw [Array.toList_push]; exact hr.append_singleton hp)
      (by rw [e1]; exact hn) (by rw [e1]; exact hO)
  rw [e1] at h
  exact h

theorem goSafe_push
    {c k : Code .impure} {decls : Array (CodeDecl .impure)} {e : CodeDecl .impure}
    (hnj : ∀ f, e ≠ .jp f) (hc : Code.binders c = declBinders e ++ Code.binders k)
    {out : Code .impure} (ih : GoSafe k (decls.push e) out)
    : GoSafe c decls out :=
  goSafe_push' (.inl ⟨rfl, hnj⟩) hc ih

theorem goSafe_attach
    {decls : Array (CodeDecl .impure)} (c : Code .impure) (hc : ∀ O, Code.PathOK O c)
    : GoSafe c decls (attachCodeDecls decls c) := by
  intro ods O hr hn hO
  rw [attachCodeDecls_eq_foldr]
  refine ⟨pathOK_attach ods decls.toList hr _ _ O hn hO fun O' _ _ => hc O', ?_⟩
  rw [binders_foldr]
  have hn₁ := (List.nodup_append.1 hn).1
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact List.mem_append_left _ (hr.flatMap_declBinders_mem hn₁ y hy)
  · exact List.mem_append_right _ hy

theorem pushProjGo_safe (sinkPaps : Bool)
    : ∀ (c : Code .impure) (decls : Array (CodeDecl .impure)),
      GoSafe c decls (Code.pushProjGo sinkPaps c decls) := by
  apply Code.pushProjGo.induct (sinkPaps := sinkPaps)
    (motive2 := fun c decls => GoSafe (.cases c) decls (Cases.pushProjs sinkPaps c decls))
  case case1 =>
    intro decls ps f args k _ ih
    rw [Code.pushProjGo]
    exact goSafe_push (e := .letValues ps f args) (fun _ => nofun) rfl ih
  case case2 =>
    intro decls d k ih
    rw [Code.pushProjGo]
    exact goSafe_push (e := .let d) (fun _ => nofun) rfl ih
  case case3 =>
    intro decls decl k ihv ihk
    rcases decl with ⟨j, n, ps, t, b⟩
    simp only [FunDecl.fvarId, FunDecl.binderName, FunDecl.params, FunDecl.type, FunDecl.value]
      at ihv ihk
    rw [Code.pushProjGo]
    have hbody : BodyOK b (Code.pushProjGo sinkPaps b #[]) := fun O' hn' hO' => by
      simpa using ihv [] O' trivial (by simpa using hn') (by simpa using hO')
    have hc
        : Code.binders (.jp ⟨j, n, ps, t, b⟩ k)
          = declBinders (.jp ⟨j, n, ps, t, b⟩) ++ Code.binders k := by
      simp [Code.binders, declBinders]
    exact goSafe_push' (.inr ⟨j, n, ps, t, b, _, rfl, rfl, hbody⟩) hc ihk
  case case11 =>
    intro decls c ih
    rw [Code.pushProjGo]
    exact ih
  case case16 =>
    intro c decls altsUsed ctxUsed r ih ods O hr hn hO
    have hr'
        : r
          = pushProjsGo sinkPaps decls (c.alts.map fun _ => #[])
            (c.alts.map (·.getCode.collectUsed)) #[] (({} : FVarIdHashSet) |>.insert c.discr)
            (firstPapIdx sinkPaps decls) true := by
      simp only [r, altsUsed, ctxUsed, Array.map_attach_eq_pmap, Array.pmap_eq_map]
    clear_value r
    rw [Cases.pushProjs]
    dsimp only
    rw [← hr']
    have hmem
        : ∀ a
            ∈ Array.mapIdx
              (fun i x => x.val.updateCode (Code.pushProjGo sinkPaps x.val.getCode r.snd[i]!))
              c.alts.attach,
          ∃ i, ∃ hi : i < c.alts.size,
            a.getCode = Code.pushProjGo sinkPaps c.alts[i].getCode r.2[i]! := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.1 ha
      simp only [Array.size_attach] at hi
      exact ⟨i, hi, by simp [Alt.getCode_updateCode]⟩
    generalize Array.mapIdx
          (fun i x => x.val.updateCode (Code.pushProjGo sinkPaps x.val.getCode r.snd[i]!))
          c.alts.attach
        = alts'
      at hmem
    -- where the declarations end up
    obtain ⟨hs1, hs2⟩ :=
      pushProjsGo_sublist sinkPaps _ decls rfl (c.alts.map fun _ => #[])
        (c.alts.map (·.getCode.collectUsed)) #[] (({} : FVarIdHashSet) |>.insert c.discr)
        (firstPapIdx sinkPaps decls) true decls.toList (by simp)
        (fun i hi => ⟨
          decls.toList,
          by simp [Refine.getElem!_map_of_lt (by simpa using hi)],
          List.Sublist.refl _
        ⟩)
    rw [← hr'] at hs1 hs2
    have hsz : r.2.size = c.alts.size := by
      rw [hr']; exact (pushProjsGo_size sinkPaps _ decls rfl _ _ _ _ _ _).trans (by simp)
    have hall0 : ∀ ds ∈ r.2, AllLets ds := by
      rw [hr']
      refine pushProjsGo_allLets sinkPaps _ _ rfl _ _ _ _ _ _ ?_
      intro ds hds
      simp only [Array.mem_map] at hds
      obtain ⟨_, _, rfl⟩ := hds
      simp [AllLets]
    have hall : ∀ i, i < c.alts.size → ∀ e ∈ r.2[i]!.toList, ∃ d, e = .let d := by
      intro i hi e he
      rw [getElem!_pos _ i (by omega)] at he
      exact hall0 _ (Array.getElem_mem _) e (Array.mem_def.2 he)
    obtain ⟨ods₁, hods₁, hrel₁⟩ := hr.sublist hs1
    have hcv : decls.toList.flatMap contVars = ods.flatMap contVars := hr.flatMap_contVars
    have hcv₁ : r.1.toList.flatMap contVars = ods₁.flatMap contVars := hrel₁.flatMap_contVars
    have hnCK : (ods.flatMap contVars ++ Code.binders (.cases c)).Nodup :=
      hn.sublist ((flatMap_contVars_sublist ods).append (List.Sublist.refl _))
    have hCsub : ∀ y ∈ ods.flatMap contVars, y ∈ ods.flatMap declBinders := fun y hy =>
      (flatMap_contVars_sublist ods).subset hy
    -- the alternatives
    have halt
        : ∀ i (hi : i < c.alts.size),
          (r.1.toList.flatMap contVars ++ r.2[i]!.toList.flatMap contVars
              ++ Code.binders c.alts[i].getCode).Nodup
            ∧ ∀ y ∈ r.2[i]!.toList.flatMap contVars, y ∈ ods.flatMap contVars := by
      intro i hi
      obtain ⟨l, hl, hlD⟩ := hs2 i (by simpa using hi)
      have hp := (hl.flatMap_right contVars).symm
      rw [List.flatMap_append] at hp
      have hsubl : (l.flatMap contVars).Sublist (ods.flatMap contVars) :=
        hcv ▸ hlD.flatMap' contVars
      have hk := Code.binders_sublist_of_mem (Array.getElem_mem hi)
      refine ⟨(hp.append_right _).nodup_iff.2 (hnCK.sublist (hsubl.append hk)), fun y hy => ?_⟩
      exact hsubl.subset (hp.mem_iff.1 (List.mem_append_right _ hy))
    have hk_in
        : ∀ i (hi : i < c.alts.size) y,
          y ∈ Code.binders c.alts[i].getCode → y ∈ Code.binders (.cases c) := fun i hi y hy =>
      (Code.binders_sublist_of_mem (Array.getElem_mem hi)).subset hy
    have hih
        : ∀ i (hi : i < c.alts.size) (O' : List FVarId),
          (∀ y ∈ O', y ∈ O ∨ y ∈ ods₁.flatMap contVars)
            → Code.PathOK O' (Code.pushProjGo sinkPaps c.alts[i].getCode r.2[i]!)
              ∧ ∀ y ∈ Code.binders (Code.pushProjGo sinkPaps c.alts[i].getCode r.2[i]!),
                y ∈ ods.flatMap declBinders ++ Code.binders (.cases c) := by
      intro i hi O' hO'
      obtain ⟨hnd, hsubC⟩ := halt i hi
      have hlets := hall i hi
      have hnd' : (r.2[i]!.toList.flatMap contVars ++ Code.binders c.alts[i].getCode).Nodup := by
        rw [List.append_assoc] at hnd; exact (List.nodup_append.1 hnd).2.1
      have h :=
        ih i c.alts[i] (Array.getElem_mem hi) r.2[i]!.toList O' (ListRel.refl_lets hlets)
          (by rw [flatMap_declBinders_lets hlets]; exact hnd')
          (by
            rw [flatMap_declBinders_lets hlets]
            intro y hy hm
            rcases hO' y hm with hm | hm
            · rcases List.mem_append.1 hy with hy | hy
              · exact hO y (List.mem_append_left _ (hCsub y (hsubC y hy))) hm
              · exact hO y (List.mem_append_right _ (hk_in i hi y hy)) hm
            · rw [← hcv₁] at hm
              rw [List.append_assoc] at hnd
              exact (List.nodup_append.1 hnd).2.2 y hm y hy rfl)
      refine ⟨h.1, fun y hy => ?_⟩
      have h2 := h.2 y hy
      rw [flatMap_declBinders_lets hlets] at h2
      rcases List.mem_append.1 h2 with hy | hy
      · exact List.mem_append_left _ (hCsub y (hsubC y hy))
      · exact List.mem_append_right _ (hk_in i hi y hy)
    rw [attachCodeDecls_eq_foldr]
    have hn₁ : (ods₁.flatMap declBinders ++ Code.binders (.cases c)).Nodup :=
      hn.sublist ((hods₁.flatMap' declBinders).append (List.Sublist.refl _))
    refine ⟨
      pathOK_attach ods₁ r.1.toList hrel₁ (.cases c) _ O hn₁
        (fun y hy => hO y (((hods₁.flatMap' declBinders).append (List.Sublist.refl _)).subset hy))
        (fun O' hO' _ => ?_),
      ?_
    ⟩
    · rw [pathOK_cases, Alts.pathOK_iff]
      intro a ha
      obtain ⟨i, hi, he⟩ := hmem a (by simpa [Cases.alts_updateAlts] using ha)
      rw [he]
      exact (hih i hi O' hO').1
    · rw [binders_foldr]
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _
          ((hods₁.flatMap' declBinders).subset
            (hrel₁.flatMap_declBinders_mem (List.nodup_append.1 hn₁).1 y hy))
      · rw [Code.binders_cases, Alts.mem_binders] at hy
        obtain ⟨a, ha, hy⟩ := hy
        obtain ⟨i, hi, he⟩ := hmem a (by simpa [Cases.alts_updateAlts] using ha)
        rw [he] at hy
        exact (hih i hi O (fun y hy => .inl hy)).2 y hy
  case case4 | case5 | case6 | case7 | case8 | case9 | case10 =>
    intros
    rename_i ih
    rw [Code.pushProjGo]
    exact goSafe_push (by intro f h; cases h) rfl ih
  case case12 | case13 | case14 | case15 =>
    intros
    rw [Code.pushProjGo]
    exact goSafe_attach _ fun _ => trivial

/--
The result of pushing projections in a well-formed declaration with closed types is safe to
internalize.
-/
theorem safe_pushProj
    (sinkPaps : Bool) {decl : Decl .impure} (hwf : Decl.WF decl) (htc : Decl.TypesClosed decl)
    : InternalizeSpec.Decl.Safe (Decl.pushProj sinkPaps decl) := by
  unfold InternalizeSpec.Decl.Safe Decl.pushProj
  unfold Decl.TypesClosed Decl.AllH Decl.All at htc
  cases hv : decl.value with
  | extern e => simp [DeclValue.mapCode]
  | code c =>
    simp only [hv, DeclValue.mapCode] at htc ⊢
    have hyg := hwf.hygienic hv
    have hR := Refine.Code.pushProj_preserves (sinkPaps := sinkPaps) hyg htc
    obtain ⟨hp, hb⟩ := pushProjGo_safe sinkPaps c #[] [] [] trivial (by simpa using hyg.1) (by simp)
    exact safe_of_pathOK
      (F := fun y => FV c y)
      (B := fun y => y ∈ Code.binders c)
      (fun y hf hb' => hyg.2 y hf hb')
      _ hp
      (fun y hy => .inl (hy.imp (hR.fv y) (hR.jfv y)))
      (fun y hy => by simpa using hb y hy)

end Lean.Compiler.LCNF.PushProjSpec.SafeProof

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem Std.WP

/-- The result of a successful run of `pushProj` is related to its input by `Rel`. -/
theorem pushProj_run_rel
    {occurrence : Nat} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (h : (pushProj occurrence).run decls ctx s = .ok (decls', s'))
    (hwf : Decls.WF decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    : AlphaEqv.ListRel (Rel (occurrence == 0)) decls.toList decls'.toList :=
  pushProj_run_rel_of_safe h fun decl hd =>
    SafeProof.safe_pushProj (occurrence == 0) (hwf.decls decl hd) (htc decl hd)

end Lean.Compiler.LCNF.PushProjSpec
