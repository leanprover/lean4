module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Internalize
public import Lean.Compiler.LCNF.Semantics.Impure.Wp
public import Lean.Compiler.LCNF.Semantics.Heap.Wp
import all Lean.Compiler.LCNF.Basic

/-!
Consistent renamings to pairwise distinct new variables (`InternalizeSpec.Code.Renames`): the
invariants of the simulation and an induction principle for its soundness with respect to
`Impure.Code.Wp` (`WpRenames.lean`), the transport of syntactic properties, and modules related
declaration by declaration. The original code may bind the same variable several times (e.g. in
different alternatives of a `cases`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InternalizeSpec

open Sem AlphaEqv
open Sem.Impure

/-! ## Renamings -/

theorem Ren.set_apply (σ : Ren) (x y z : FVarId) : σ.set x y z = if z = x then y else σ z := rfl

theorem Ren.setParams_of_not_mem (σ : Ren)
    : ∀ {ps₁ ps₂ : List (Param .impure)} {y : FVarId},
      y ∉ ps₁.map (·.fvarId) → σ.setParams ps₁ ps₂ y = σ y
  | p₁ :: ps₁, p₂ :: ps₂, y, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [Ren.setParams, Ren.setParams_of_not_mem _ h.2, Ren.set_ne _ _ h.1]
  | [], _, _, _
  | _ :: _, [], _, _ =>
    rfl

theorem Ren.setParams_mem (σ : Ren)
    : ∀ {ps₁ ps₂ : List (Param .impure)},
      ps₁.length = ps₂.length
        → ∀ {y : FVarId}, y ∈ ps₁.map (·.fvarId) → σ.setParams ps₁ ps₂ y ∈ ps₂.map (·.fvarId)
  | p₁ :: ps₁, p₂ :: ps₂, hlen, y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [Ren.setParams]
    by_cases hy : y ∈ ps₁.map (·.fvarId)
    · exact List.mem_cons_of_mem _ (Ren.setParams_mem _ hlen hy)
    · simp_all [List.map_cons, List.mem_cons, Ren.setParams_of_not_mem]
  | [], [], _, _, h => by
    simp at h
  | [], _ :: _, hlen, _, _
  | _ :: _, [], hlen, _, _ => by
    simp at hlen

theorem Ren.setParams_inj (σ : Ren)
    : ∀ {ps₁ ps₂ : List (Param .impure)},
      ps₁.length = ps₂.length → (ps₂.map (·.fvarId)).Nodup
        → ∀ {y z : FVarId},
          y ∈ ps₁.map (·.fvarId) → z ∈ ps₁.map (·.fvarId)
            → σ.setParams ps₁ ps₂ y = σ.setParams ps₁ ps₂ z
            → y = z
  | p₁ :: ps₁, p₂ :: ps₂, hlen, hnd, y, z, hy, hz, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.mem_cons] at hy hz
    rw [Ren.setParams] at h
    have key
        : ∀ {y z : FVarId},
          y ∈ ps₁.map (·.fvarId) → z ∉ ps₁.map (·.fvarId) → z = p₁.fvarId
            → Ren.setParams (σ.set p₁.fvarId p₂.fvarId) ps₁ ps₂ y
              ≠ Ren.setParams (σ.set p₁.fvarId p₂.fvarId) ps₁ ps₂ z := by
      intro y z hy hz hz' he
      rw [Ren.setParams_of_not_mem _ hz, hz', Ren.set_same] at he
      exact hnd.1 (he ▸ Ren.setParams_mem _ hlen hy)
    by_cases hy' : y ∈ ps₁.map (·.fvarId) <;> by_cases hz' : z ∈ ps₁.map (·.fvarId)
    · exact Ren.setParams_inj _ hlen hnd.2 hy' hz' h
    · exact absurd h (key hy' hz' (hz.resolve_right hz'))
    · exact absurd h.symm (key hz' hy' (hy.resolve_right hy'))
    · rw [hy.resolve_right hy', hz.resolve_right hz']
  | [], _, _, _, _, _, hy, _, _ => by simp at hy
  | _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen

/--
Binding the parameters relates environments that were related outside of the parameters, if the
renamed variables are not new parameters.
-/
theorem bindAll_setParams {σ : Ren}
    : ∀ {ps₁ ps₂ : List (Param .impure)} {vs : List Val} {ρ₁ ρ₂ : ValEnv},
      ps₁.length = ps₂.length → vs.length = ps₂.length → (ps₂.map (·.fvarId)).Nodup
        → ∀ y,
          (y ∉ ps₁.map (·.fvarId) → ρ₂ (σ y) = ρ₁ y ∧ σ y ∉ ps₂.map (·.fvarId))
            → ρ₂.bindAll ps₂ vs (σ.setParams ps₁ ps₂ y) = ρ₁.bindAll ps₁ vs y
  | p₁ :: ps₁, p₂ :: ps₂, v :: vs, ρ₁, ρ₂, hlen, hvs, hnd, y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen hvs
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [ValEnv.bindAll_cons, Ren.setParams]
    refine bindAll_setParams (σ := σ.set p₁.fvarId p₂.fvarId) hlen hvs hnd.2 y fun hy => ?_
    by_cases he : y = p₁.fvarId
    · subst he; refine ⟨by simp, ?_⟩; rw [Ren.set_same]; exact hnd.1
    · rw [Ren.set_ne _ _ he]
      have := h (by simp [he, hy])
      simp only [List.map_cons, List.mem_cons, not_or] at this
      rw [ValEnv.set_ne _ _ this.2.1, ValEnv.set_ne _ _ he, this.1]
      exact ⟨rfl, this.2.2⟩
  | [], [], vs, ρ₁, ρ₂, _, _, _, y, h => by
    simpa [Ren.setParams] using (h (by simp)).1
  | [], _ :: _, _, _, _, hlen, _, _, _, _
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by
    simp at hlen
  | _ :: _, _ :: _, [], _, _, _, hvs, _, _, _ => by simp at hvs

theorem Params.Renames.length_eq {ps₁ ps₂ : List (Param .impure)} (h : Params.Renames ps₁ ps₂)
    : ps₁.length = ps₂.length :=
  ListRel.length_eq h

theorem Params.Renames.types_eq
    : {ps₁ ps₂ : List (Param .impure)} → Params.Renames ps₁ ps₂
      → ps₂.map (·.type) = ps₁.map (·.type)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.map_cons, h.1.2.1, types_eq h.2]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem Params.Renames.borrows_eq
    : {ps₁ ps₂ : List (Param .impure)} → Params.Renames ps₁ ps₂
      → ps₂.map (·.borrow) = ps₁.map (·.borrow)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.map_cons, h.1.2.2, borrows_eq h.2]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

/-! ## Unfolding `Code.Renames` -/

theorem Code.renames_jp (σ : Ren) (decl₁ decl₂ : FunDecl .impure) (k₁ k₂ : Code .impure)
    : Code.Renames σ (.jp decl₁ k₁) (.jp decl₂ k₂)
      ↔ BinderName decl₁.binderName decl₂.binderName ∧ decl₂.type = decl₁.type
        ∧ Params.Renames decl₁.params.toList decl₂.params.toList
        ∧ Code.Renames (σ.setParams decl₁.params.toList decl₂.params.toList) decl₁.value decl₂.value
        ∧ Code.Renames (σ.set decl₁.fvarId decl₂.fvarId) k₁ k₂ := by
  cases decl₁; cases decl₂; simp only [Code.Renames]; rfl

theorem Alts.renames_iff (σ : Ren)
    : ∀ {alts₁ alts₂ : List (Alt .impure)},
      Alts.Renames σ alts₁ alts₂ ↔ AltsRel (fun _ => Code.Renames σ) alts₁ alts₂
  | [], [] => by simp [Alts.Renames, AltsRel]
  | .ctorAlt .. :: _, .ctorAlt .. :: _ => by
    simp only [Alts.Renames, AltsRel, AltRel, Alts.renames_iff σ]
    constructor
    · rintro ⟨rfl, h₁, h₂⟩; exact ⟨⟨rfl, h₁⟩, h₂⟩
    · rintro ⟨⟨rfl, h₁⟩, h₂⟩; exact ⟨rfl, h₁, h₂⟩
  | .default _ :: _, .default _ :: _ => by
    simp only [Alts.Renames, AltsRel, AltRel, Alts.renames_iff σ]
  | .ctorAlt .. :: _, .default _ :: _
  | .default _ :: _, .ctorAlt .. :: _ => by
    simp [Alts.Renames, AltsRel, AltRel]
  | [], _ :: _
  | _ :: _, [] => by
    simp [Alts.Renames, AltsRel]
  | .alt _ _ _ h :: _, _
  | _, .alt _ _ _ h :: _ =>
    nomatch h

theorem Code.renames_cases (σ : Ren) (cs₁ cs₂ : Cases .impure)
    : Code.Renames σ (.cases cs₁) (.cases cs₂)
      ↔ cs₂.typeName = cs₁.typeName ∧ cs₂.resultType = cs₁.resultType ∧ cs₂.discr = σ cs₁.discr
        ∧ AltsRel (fun _ => Code.Renames σ) cs₁.alts.toList cs₂.alts.toList := by
  rcases cs₁ with ⟨_, _, _, ⟨_⟩⟩
  rcases cs₂ with ⟨_, _, _, ⟨_⟩⟩
  simp only [Code.Renames, Alts.renames_iff]
  rfl

theorem Code.kindsSep_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.KindsSep (.jp decl k)
      ↔ (∀ y, Code.jfv decl.value y → y ≠ decl.fvarId ∧ y ∉ decl.params.toList.map (·.fvarId))
        ∧ ¬ Code.fv k decl.fvarId ∧ Code.KindsSep decl.value ∧ Code.KindsSep k := by
  cases decl; rfl

theorem Alts.kindsSep_iff (alts : List (Alt .impure))
    : Alts.KindsSep alts ↔ ∀ a ∈ alts, Code.KindsSep a.getCode := by
  induction alts with
  | nil => simp [Alts.KindsSep]
  | cons a alts ih => cases a <;> simp [Alts.KindsSep, Alt.getCode, ih]

theorem Code.kindsSep_cases (cs : Cases .impure)
    : Code.KindsSep (.cases cs) ↔ ∀ a ∈ cs.alts, Code.KindsSep a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.KindsSep, Alts.kindsSep_iff, Cases.alts, List.mem_toArray]

theorem Code.Hygienic.kindsSep : (c : Code .impure) → Code.Hygienic c → Code.KindsSep c
  | .let decl k, h => ⟨
    fun hj => h.2 decl.fvarId (.inr hj) (by simp [Code.binders]),
    Code.Hygienic.kindsSep k h.let_cont
  ⟩
  | .letValues ps f as k p, h => ⟨
    fun y hj hp => h.2 y (.inr hj) (by simp [Code.binders, hp]),
    Code.Hygienic.kindsSep k h.letValues_cont
  ⟩
  | .jp decl k, h => by
    rw [Code.kindsSep_jp]
    have hb := Code.binders_jp decl k
    refine ⟨
      fun y hy => ⟨?_, fun hp => ?_⟩,
      fun hf => ?_,
      Code.Hygienic.kindsSep _ h.jp_value,
      Code.Hygienic.kindsSep k h.jp_cont
    ⟩
    · rintro rfl
      exact h.2 _ (.inr ((Code.jfv_jp _ _ _).2 (.inl hy))) (by rw [hb]; exact List.mem_cons_self)
    · exact h.2 _ (.inr ((Code.jfv_jp _ _ _).2 (.inl hy))) (by rw [hb]; simp [hp])
    · exact h.2 _ (.inl ((Code.fv_jp _ _ _).2 (.inr hf))) (by rw [hb]; exact List.mem_cons_self)
  | .cases cs, h => by
    rw [Code.kindsSep_cases]
    intro a ha
    exact Code.Hygienic.kindsSep _ (h.alt ha)
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h =>
    Code.Hygienic.kindsSep k (h.cont rfl (fun x hx => by simp [Code.fv, hx]) fun _ => id)
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _ =>
    trivial
  | .fun _ _ h, _ => nomatch h
termination_by c => sizeOf c

theorem Decl.WF.kindsSep {decl : Decl .impure} (h : Decl.WF decl) : Decl.KindsSep decl := by
  unfold Decl.KindsSep
  split
  · next c hc => exact Code.Hygienic.kindsSep c (h.hygienic hc)
  · trivial

open Sem AlphaEqv

/-! ## Atoms -/

theorem Arg.evalArg_rename
    {σ : Ren} {ρ₁ ρ₂ : ValEnv} {a : Arg .impure} (h : ∀ y, a = .fvar y → ρ₂ (σ y) = ρ₁ y)
    : ρ₂.evalArg (Arg.rename σ a) = ρ₁.evalArg a := by
  cases a with
  | erased => rfl
  | fvar y => exact h y rfl
  | type _ h => nomatch h

theorem Arg.rename_eq_fvar {σ : Ren} {a : Arg .impure} {z : FVarId} (h : Arg.rename σ a = .fvar z)
    : ∃ y, a = .fvar y ∧ σ y = z := by
  cases a with
  | erased => cases h
  | fvar y => cases h; exact ⟨y, rfl, rfl⟩
  | type _ h => nomatch h

theorem evalArgs_rename
    {σ : Ren} {ρ₁ ρ₂ : ValEnv} {as : Array (Arg .impure)}
    (h : ∀ y, Arg.fvar y ∈ as → ρ₂ (σ y) = ρ₁ y)
    : ρ₂.evalArgs (as.map (Arg.rename σ)) = ρ₁.evalArgs as := by
  rcases as with ⟨as⟩
  simp only [ValEnv.evalArgs, List.map_toArray, List.mem_toArray] at *
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha : ρ₂.evalArg (Arg.rename σ a) = ρ₁.evalArg a :=
      Arg.evalArg_rename fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.mapM_cons, ha, ih fun y hy => h y (by simp [hy])]

theorem mem_map_rename
    {σ : Ren} {as : Array (Arg .impure)} {z : FVarId} (h : Arg.fvar z ∈ as.map (Arg.rename σ))
    : ∃ y, Arg.fvar y ∈ as ∧ σ y = z := by
  obtain ⟨a, ha, he⟩ := Array.mem_map.1 h
  obtain ⟨y, rfl, rfl⟩ := Arg.rename_eq_fvar he
  exact ⟨y, ha, rfl⟩

theorem LetValue.noMemory_rename {σ : Ren} {v : LetValue .impure}
    : LetValue.NoMemory (LetValue.rename σ v) ↔ LetValue.NoMemory v := by
  cases v <;> simp [LetValue.NoMemory, LetValue.rename]

theorem LetValue.fv_rename
    {σ : Ren} {v : LetValue .impure} {z : FVarId} (h : LetValue.fv (LetValue.rename σ v) z)
    : ∃ y, LetValue.fv v y ∧ σ y = z := by
  cases v <;> simp only [LetValue.rename, LetValue.fv] at h ⊢
  all_goals
    first
    | exact ⟨_, rfl, h.symm⟩
    | exact mem_map_rename h
    | (
        rcases h with rfl | h
        · exact ⟨_, .inl rfl, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := mem_map_rename h; exact ⟨y, .inr hy, rfl⟩
      )
    | exact h.elim

/-! ## Invariants of the simulation -/

/--
Syntactic invariant for relating `c₁` to its renaming `c₂` under `σ`: the binders of `c₂` are
pairwise distinct, `σ` maps the free variables of `c₁` injectively to variables that `c₂` does not
bind, and `c₁` keeps value variables and join points apart (`Code.KindsSep`).
-/
structure RenInv (σ : Ren) (c₁ c₂ : Code .impure) : Prop where
  nodup : (Code.binders c₂).Nodup
  fresh : ∀ y, Code.fv c₁ y ∨ Code.jfv c₁ y → σ y ∉ Code.binders c₂
  inj : ∀ y z, Code.fv c₁ y → Code.fv c₁ z → σ y = σ z → y = z
  sep : Code.KindsSep c₁

/-- The environments of `c₁` and `c₂` agree on the free variables of `c₁` up to `σ`. -/
structure RenEnv (σ : Ren) (c₁ : Code .impure) (ρ₁ ρ₂ : ValEnv) (J₁ J₂ : JEnv) : Prop where
  val : ∀ y, Code.fv c₁ y → ρ₂ (σ y) = ρ₁ y
  jmp : ∀ y t vs, Code.jfv c₁ y → J₁ y t vs → J₂ (σ y) t vs

theorem RenInv.sub
    {σ : Ren} {c₁ c₂ k₁ k₂ : Code .impure} (hi : RenInv σ c₁ c₂)
    (hb : (Code.binders k₂).Sublist (Code.binders c₂)) (hfv : ∀ y, Code.fv k₁ y → Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv k₁ y → Code.jfv c₁ y) (hs : Code.KindsSep k₁)
    : RenInv σ k₁ k₂ where
  nodup := hi.nodup.sublist hb
  fresh y hy hm := hi.fresh y (hy.imp (hfv y) (hjfv y)) (hb.subset hm)
  inj y z hy hz := hi.inj y z (hfv y hy) (hfv z hz)
  sep := hs

theorem RenInv.ne
    {σ : Ren} {c₁ c₂ : Code .impure} (hi : RenInv σ c₁ c₂)
    {x y : FVarId} (hx : x ∈ Code.binders c₂) (hy : Code.fv c₁ y ∨ Code.jfv c₁ y)
    : σ y ≠ x := fun he =>
  hi.fresh y hy (he ▸ hx)

theorem RenInv.bind
    {σ : Ren} {c₁ c₂ k₁ k₂ : Code .impure} {x₁ x₂ : FVarId}
    (hi : RenInv σ c₁ c₂) (hb : (x₂ :: Code.binders k₂).Sublist (Code.binders c₂))
    (hfv : ∀ y, Code.fv k₁ y → y ≠ x₁ → Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv k₁ y → y ≠ x₁ → Code.jfv c₁ y) (hs : Code.KindsSep k₁)
    : RenInv (σ.set x₁ x₂) k₁ k₂ := by
  have hn := hi.nodup.sublist hb
  rw [List.nodup_cons] at hn
  have hx₂ : x₂ ∈ Code.binders c₂ := hb.subset List.mem_cons_self
  refine ⟨hn.2, fun y hy hm => ?_, fun y z hy hz he => ?_, hs⟩
  · by_cases he : y = x₁
    · subst he; rw [Ren.set_same] at hm; exact hn.1 hm
    · rw [Ren.set_ne _ _ he] at hm
      exact hi.fresh y (hy.imp (hfv y · he) (hjfv y · he)) (hb.subset (List.mem_cons_of_mem _ hm))
  · by_cases hy' : y = x₁ <;> by_cases hz' : z = x₁
    · rw [hy', hz']
    · rw [hy', Ren.set_same, Ren.set_ne _ _ hz'] at he
      exact absurd he.symm (hi.ne hx₂ (.inl (hfv z hz hz')))
    · rw [hz', Ren.set_same, Ren.set_ne _ _ hy'] at he
      exact absurd he (hi.ne hx₂ (.inl (hfv y hy hy')))
    · rw [Ren.set_ne _ _ hy', Ren.set_ne _ _ hz'] at he
      exact hi.inj y z (hfv y hy hy') (hfv z hz hz') he

theorem RenInv.params
    {σ : Ren} {c₁ c₂ b₁ b₂ : Code .impure} {ps₁ ps₂ : List (Param .impure)}
    (hi : RenInv σ c₁ c₂) (hlen : ps₁.length = ps₂.length)
    (hb : (ps₂.map (·.fvarId) ++ Code.binders b₂).Sublist (Code.binders c₂))
    (hfv : ∀ y, Code.fv b₁ y → y ∉ ps₁.map (·.fvarId) → Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv b₁ y → y ∉ ps₁.map (·.fvarId) → Code.jfv c₁ y) (hs : Code.KindsSep b₁)
    : RenInv (σ.setParams ps₁ ps₂) b₁ b₂ := by
  have hn := hi.nodup.sublist hb
  rw [List.nodup_append] at hn
  have hps : ∀ x ∈ ps₂.map (·.fvarId), x ∈ Code.binders c₂ := fun x hx =>
    hb.subset (List.mem_append_left _ hx)
  refine ⟨hn.2.1, fun y hy hm => ?_, fun y z hy hz he => ?_, hs⟩
  · by_cases hp : y ∈ ps₁.map (·.fvarId)
    · exact hn.2.2 _ (Ren.setParams_mem σ hlen hp) _ hm rfl
    · rw [Ren.setParams_of_not_mem σ hp] at hm
      exact hi.fresh y (hy.imp (hfv y · hp) (hjfv y · hp)) (hb.subset (List.mem_append_right _ hm))
  · by_cases hy' : y ∈ ps₁.map (·.fvarId) <;> by_cases hz' : z ∈ ps₁.map (·.fvarId)
    · exact Ren.setParams_inj σ hlen hn.1 hy' hz' he
    · rw [Ren.setParams_of_not_mem σ hz'] at he
      exact absurd he.symm (hi.ne (hps _ (Ren.setParams_mem σ hlen hy')) (.inl (hfv z hz hz')))
    · rw [Ren.setParams_of_not_mem σ hy'] at he
      exact absurd he (hi.ne (hps _ (Ren.setParams_mem σ hlen hz')) (.inl (hfv y hy hy')))
    · rw [Ren.setParams_of_not_mem σ hy', Ren.setParams_of_not_mem σ hz'] at he
      exact hi.inj y z (hfv y hy hy') (hfv z hz hz') he

theorem RenEnv.sub
    {σ : Ren} {c₁ k₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv} (h : RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂)
    (hfv : ∀ y, Code.fv k₁ y → Code.fv c₁ y) (hjfv : ∀ y, Code.jfv k₁ y → Code.jfv c₁ y)
    : RenEnv σ k₁ ρ₁ ρ₂ J₁ J₂ :=
  ⟨fun y hy => h.val y (hfv y hy), fun y t vs hy => h.jmp y t vs (hjfv y hy)⟩

/-- An update of a variable that both codes read. -/
theorem RenEnv.set
    {σ : Ren} {c₁ c₂ k₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv} {x : FVarId}
    (h : RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ c₁ c₂) (hx : Code.fv c₁ x)
    (hfv : ∀ y, Code.fv k₁ y → Code.fv c₁ y) (hjfv : ∀ y, Code.jfv k₁ y → Code.jfv c₁ y)
    (v : Val)
    : RenEnv σ k₁ (ρ₁.set x v) (ρ₂.set (σ x) v) J₁ J₂ := by
  refine ⟨fun y hy => ?_, fun y t vs hy => h.jmp y t vs (hjfv y hy)⟩
  by_cases he : y = x
  · subst he; simp
  · have hne : σ y ≠ σ x := fun he' => he (hi.inj y x (hfv y hy) hx he')
    rw [ValEnv.set_ne _ _ he, ValEnv.set_ne _ _ hne, h.val y (hfv y hy)]

theorem RenEnv.bindVal
    {σ : Ren} {c₁ c₂ k₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv} {x₁ x₂ : FVarId}
    (h : RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ c₁ c₂) (hx₂ : x₂ ∈ Code.binders c₂)
    (hfv : ∀ y, Code.fv k₁ y → y ≠ x₁ → Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv k₁ y → y ≠ x₁ ∧ Code.jfv c₁ y)
    (r : Val)
    : RenEnv (σ.set x₁ x₂) k₁ (ρ₁.set x₁ r) (ρ₂.set x₂ r) J₁ J₂ := by
  refine ⟨fun y hy => ?_, fun y t vs hy hJ => ?_⟩
  · by_cases he : y = x₁
    · subst he; simp
    · have hy' := hfv y hy he
      rw [Ren.set_ne _ _ he, ValEnv.set_ne _ _ he, ValEnv.set_ne _ _ (hi.ne hx₂ (.inl hy')),
        h.val y hy']
  · obtain ⟨hne, hy'⟩ := hjfv y hy
    rw [Ren.set_ne _ _ hne]
    exact h.jmp y t vs hy' hJ

theorem RenEnv.bindJp
    {σ : Ren} {c₁ c₂ k₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv} {j₁ j₂ : FVarId}
    (h : RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ c₁ c₂) (hj₂ : j₂ ∈ Code.binders c₂)
    (hfv : ∀ y, Code.fv k₁ y → y ≠ j₁ ∧ Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv k₁ y → y ≠ j₁ → Code.jfv c₁ y)
    (X : Impure.Trace → List Val → Prop)
    : RenEnv (σ.set j₁ j₂) k₁ ρ₁ ρ₂ (J₁.set j₁ X) (J₂.set j₂ X) := by
  refine ⟨fun y hy => ?_, fun y t vs hy hJ => ?_⟩
  · obtain ⟨hne, hy'⟩ := hfv y hy
    rw [Ren.set_ne _ _ hne]
    exact h.val y hy'
  · by_cases he : y = j₁
    · simp_all [Ren.set_same, JEnv.set_same]
    · have hy' := hjfv y hy he
      rw [Ren.set_ne _ _ he, JEnv.set_ne _ _ (hi.ne hj₂ (.inr hy'))]
      rw [JEnv.set_ne _ _ he] at hJ
      exact h.jmp y t vs hy' hJ

theorem RenEnv.params
    {σ : Ren} {c₁ c₂ b₁ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv}
    {ps₁ ps₂ : List (Param .impure)} {vs : List Val} {j₁ j₂ : FVarId}
    (h : RenEnv σ c₁ ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ c₁ c₂) (hlen : ps₁.length = ps₂.length)
    (hvs : vs.length = ps₂.length) (hb : (j₂ :: ps₂.map (·.fvarId)).Sublist (Code.binders c₂))
    (hfv : ∀ y, Code.fv b₁ y → y ∉ ps₁.map (·.fvarId) → Code.fv c₁ y)
    (hjfv : ∀ y, Code.jfv b₁ y → y ≠ j₁ ∧ y ∉ ps₁.map (·.fvarId) ∧ Code.jfv c₁ y)
    (X : Impure.Trace → List Val → Prop)
    : RenEnv (σ.setParams ps₁ ps₂) b₁ (ρ₁.bindAll ps₁ vs) (ρ₂.bindAll ps₂ vs) (J₁.set j₁ X)
      (J₂.set j₂ X) := by
  have hn := hi.nodup.sublist hb
  rw [List.nodup_cons] at hn
  refine ⟨fun y hy => ?_, fun y t vs hy hJ => ?_⟩
  · refine bindAll_setParams hlen hvs hn.2 y fun hp => ⟨h.val y (hfv y hy hp), fun hm => ?_⟩
    exact hi.fresh y (.inl (hfv y hy hp)) (hb.subset (List.mem_cons_of_mem _ hm))
  · obtain ⟨hne, hp, hy'⟩ := hjfv y hy
    rw [Ren.setParams_of_not_mem σ hp,
      JEnv.set_ne _ _ (hi.ne (hb.subset List.mem_cons_self) (.inr hy'))]
    rw [JEnv.set_ne _ _ hne] at hJ
    exact h.jmp y t vs hy' hJ

/-! ## The invariants along a renaming -/

section Steps

variable {σ : Ren} {k₁ k₂ : Code .impure} {ρ₁ ρ₂ : ValEnv} {J₁ J₂ : JEnv}

theorem RenInv.let_ {d₁ d₂ : LetDecl .impure} (hi : RenInv σ (.let d₁ k₁) (.let d₂ k₂))
    : RenInv (σ.set d₁.fvarId d₂.fvarId) k₁ k₂ :=
  hi.bind (.refl _) (fun _ hy hne => .inr ⟨hne, hy⟩) (fun _ hy _ => hy) hi.sep.2

theorem RenInv.letValues
    {ps₁ ps₂ : Array (Param .impure)} {f₁ f₂ : Name} {as₁ as₂ : Array (Arg .impure)} {p₁ p₂}
    (hi : RenInv σ (.letValues ps₁ f₁ as₁ k₁ p₁) (.letValues ps₂ f₂ as₂ k₂ p₂))
    (hlen : ps₁.toList.length = ps₂.toList.length)
    : RenInv (σ.setParams ps₁.toList ps₂.toList) k₁ k₂ :=
  hi.params hlen (.refl _) (fun _ hy hp => .inr ⟨hp, hy⟩) (fun _ hy _ => hy) hi.sep.2

theorem RenInv.jpCont {decl₁ decl₂ : FunDecl .impure} (hi : RenInv σ (.jp decl₁ k₁) (.jp decl₂ k₂))
    : RenInv (σ.set decl₁.fvarId decl₂.fvarId) k₁ k₂ := by
  refine hi.bind ?_
    (fun _ hy _ => (Code.fv_jp ..).2 (.inr hy))
    (fun _ hy hne => (Code.jfv_jp ..).2 (.inr ⟨hne, hy⟩))
    ((Code.kindsSep_jp ..).1 hi.sep).2.2.2
  rw [Code.binders_jp]
  exact .cons_cons _ (List.sublist_append_right _ _)

theorem RenInv.jpBody
    {decl₁ decl₂ : FunDecl .impure} (hi : RenInv σ (.jp decl₁ k₁) (.jp decl₂ k₂))
    (hlen : decl₁.params.toList.length = decl₂.params.toList.length)
    : RenInv (σ.setParams decl₁.params.toList decl₂.params.toList) decl₁.value decl₂.value := by
  refine hi.params hlen ?_
    (fun _ hy hp => (Code.fv_jp ..).2 (.inl ⟨hp, hy⟩))
    (fun _ hy _ => (Code.jfv_jp ..).2 (.inl hy))
    ((Code.kindsSep_jp ..).1 hi.sep).2.2.1
  rw [Code.binders_jp]
  exact (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)

theorem RenInv.alt
    {cs₁ cs₂ : Cases .impure} (hi : RenInv σ (.cases cs₁) (.cases cs₂))
    {a b : Alt .impure} (ha : a ∈ cs₁.alts) (hb : b ∈ cs₂.alts)
    : RenInv σ a.getCode b.getCode :=
  hi.sub (Code.binders_sublist_of_mem hb)
    (fun _ hy => (Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩))
    (fun _ hy => (Code.jfv_cases _ _).2 ⟨a, ha, hy⟩)
    ((Code.kindsSep_cases cs₁).1 hi.sep a ha)

theorem RenEnv.let_
    {d₁ d₂ : LetDecl .impure}
    (hr : RenEnv σ (.let d₁ k₁) ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ (.let d₁ k₁) (.let d₂ k₂))
    (r : Val)
    : RenEnv (σ.set d₁.fvarId d₂.fvarId) k₁ (ρ₁.set d₁.fvarId r) (ρ₂.set d₂.fvarId r) J₁ J₂ :=
  hr.bindVal hi List.mem_cons_self
    (fun y hy hne => .inr ⟨hne, hy⟩)
    (fun y hy => ⟨by rintro rfl; exact hi.sep.1 hy, hy⟩)
    r

theorem RenEnv.letValues
    {ps₁ ps₂ : Array (Param .impure)} {f₁ f₂ : Name} {as₁ as₂ : Array (Arg .impure)} {p₁ p₂}
    (hr : RenEnv σ (.letValues ps₁ f₁ as₁ k₁ p₁) ρ₁ ρ₂ J₁ J₂)
    (hi : RenInv σ (.letValues ps₁ f₁ as₁ k₁ p₁) (.letValues ps₂ f₂ as₂ k₂ p₂))
    (hlen : ps₁.toList.length = ps₂.toList.length)
    {vs : List Val} (hvs : vs.length = ps₂.toList.length)
    : RenEnv (σ.setParams ps₁.toList ps₂.toList) k₁ (ρ₁.bindAll ps₁.toList vs)
      (ρ₂.bindAll ps₂.toList vs) J₁ J₂ := by
  have hn := hi.nodup
  simp only [Code.binders, List.nodup_append] at hn
  refine ⟨fun y hy => ?_, fun y t vs hy hJ => ?_⟩
  · refine bindAll_setParams hlen hvs hn.1 y fun hp =>
      ⟨hr.val y (.inr ⟨hp, hy⟩), fun hm =>
        hi.fresh y (.inl (.inr ⟨hp, hy⟩)) (List.mem_append_left _ hm)⟩
  · rw [Ren.setParams_of_not_mem σ (hi.sep.1 y hy)]
    exact hr.jmp y t vs hy hJ

theorem RenEnv.jpCont
    {decl₁ decl₂ : FunDecl .impure}
    (hr : RenEnv σ (.jp decl₁ k₁) ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ (.jp decl₁ k₁) (.jp decl₂ k₂))
    (X : Impure.Trace → List Val → Prop)
    : RenEnv (σ.set decl₁.fvarId decl₂.fvarId) k₁ ρ₁ ρ₂ (J₁.set decl₁.fvarId X)
      (J₂.set decl₂.fvarId X) :=
  hr.bindJp hi (by rw [Code.binders_jp]; exact List.mem_cons_self)
    (fun y hy =>
      ⟨by rintro rfl; exact ((Code.kindsSep_jp ..).1 hi.sep).2.1 hy, (Code.fv_jp ..).2 (.inr hy)⟩)
    (fun _ hy hne => (Code.jfv_jp ..).2 (.inr ⟨hne, hy⟩))
    X

theorem RenEnv.jpBody
    {decl₁ decl₂ : FunDecl .impure}
    (hr : RenEnv σ (.jp decl₁ k₁) ρ₁ ρ₂ J₁ J₂) (hi : RenInv σ (.jp decl₁ k₁) (.jp decl₂ k₂))
    (hlen : decl₁.params.toList.length = decl₂.params.toList.length)
    {vs : List Val} (hvs : vs.length = decl₂.params.toList.length)
    (X : Impure.Trace → List Val → Prop)
    : RenEnv (σ.setParams decl₁.params.toList decl₂.params.toList) decl₁.value
      (ρ₁.bindAll decl₁.params.toList vs) (ρ₂.bindAll decl₂.params.toList vs)
      (J₁.set decl₁.fvarId X) (J₂.set decl₂.fvarId X) := by
  have hs := (Code.kindsSep_jp decl₁ k₁).1 hi.sep
  refine hr.params hi hlen hvs ?_
    (fun _ hy hp => (Code.fv_jp ..).2 (.inl ⟨hp, hy⟩))
    (fun y hy => ⟨(hs.1 y hy).1, (hs.1 y hy).2, (Code.jfv_jp ..).2 (.inl hy)⟩)
    X
  rw [Code.binders_jp]
  exact .cons_cons _ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

theorem RenEnv.alt
    {cs₁ : Cases .impure} (hr : RenEnv σ (.cases cs₁) ρ₁ ρ₂ J₁ J₂)
    {a : Alt .impure} (ha : a ∈ cs₁.alts)
    : RenEnv σ a.getCode ρ₁ ρ₂ J₁ J₂ :=
  hr.sub
    (fun _ hy => (Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩))
    (fun _ hy => (Code.jfv_cases _ _).2 ⟨a, ha, hy⟩)

end Steps

/-! ## Induction over a renaming -/

theorem Code.renames_jp_left
    {σ : Ren} {decl : FunDecl .impure} {k c : Code .impure} (h : Code.Renames σ (.jp decl k) c)
    : ∃ decl' k', c = .jp decl' k' := by
  cases decl; cases c <;> first | exact ⟨_, _, rfl⟩ | simp only [Code.Renames] at h

theorem Code.renames_cases_left
    {σ : Ren} {cs : Cases .impure} {c : Code .impure} (h : Code.Renames σ (.cases cs) c)
    : ∃ cs', c = .cases cs' := by
  rcases cs with ⟨_, _, _, ⟨_⟩⟩
  cases c <;> first | exact ⟨_, rfl⟩ | simp only [Code.Renames] at h

section Induction

variable
  {motive : (σ : Ren) → (c₁ c₂ : Code .impure) → Code.Renames σ c₁ c₂ → Prop}
  (let_ : ∀ σ d₁ k₁ d₂ k₂ h,
    BinderName d₁.binderName d₂.binderName → d₂.type = d₁.type
      → d₂.value = LetValue.rename σ d₁.value
      → ∀ hk : Code.Renames (σ.set d₁.fvarId d₂.fvarId) k₁ k₂,
        motive _ k₁ k₂ hk → motive σ (.let d₁ k₁) (.let d₂ k₂) h)
  (letValues : ∀ σ ps₁ f as k₁ p₁ ps₂ k₂ p₂ h,
    Params.Renames ps₁.toList ps₂.toList
      → ∀ hk : Code.Renames (σ.setParams ps₁.toList ps₂.toList) k₁ k₂,
        motive _ k₁ k₂ hk
          → motive σ (.letValues ps₁ f as k₁ p₁) (.letValues ps₂ f (as.map (Arg.rename σ)) k₂ p₂) h)
  (jp : ∀ σ decl₁ k₁ decl₂ k₂ h,
    BinderName decl₁.binderName decl₂.binderName → decl₂.type = decl₁.type
      → Params.Renames decl₁.params.toList decl₂.params.toList
      → ∀ (hb : Code.Renames (σ.setParams decl₁.params.toList decl₂.params.toList) decl₁.value
          decl₂.value)
          (hk : Code.Renames (σ.set decl₁.fvarId decl₂.fvarId) k₁ k₂),
        motive _ _ _ hb → motive _ k₁ k₂ hk → motive σ (.jp decl₁ k₁) (.jp decl₂ k₂) h)
  (cases : ∀ σ cs₁ cs₂ h,
    cs₂.typeName = cs₁.typeName → cs₂.resultType = cs₁.resultType → cs₂.discr = σ cs₁.discr
      → AltsRel (fun _ => Code.Renames σ) cs₁.alts.toList cs₂.alts.toList
      → (∀ a ∈ cs₁.alts, ∀ k₂ (hk : Code.Renames σ a.getCode k₂), motive σ a.getCode k₂ hk)
      → motive σ (.cases cs₁) (.cases cs₂) h)
  (jmp : ∀ σ j as h, motive σ (.jmp j as) (.jmp (σ j) (as.map (Arg.rename σ))) h)
  (ret : ∀ σ x h, motive σ (.return x) (.return (σ x)) h)
  (returnValues : ∀ σ as p₁ p₂ h,
    motive σ (.returnValues as p₁) (.returnValues (as.map (Arg.rename σ)) p₂) h)
  (unreach : ∀ σ t h, motive σ (.unreach t) (.unreach t) h)
  (oset : ∀ σ x i y k₁ k₂ p₁ p₂ h (hk : Code.Renames σ k₁ k₂),
    motive σ k₁ k₂ hk → motive σ (.oset x i y k₁ p₁) (.oset (σ x) i (Arg.rename σ y) k₂ p₂) h)
  (uset : ∀ σ x i y k₁ k₂ p₁ p₂ h (hk : Code.Renames σ k₁ k₂),
    motive σ k₁ k₂ hk → motive σ (.uset x i y k₁ p₁) (.uset (σ x) i (σ y) k₂ p₂) h)
  (sset : ∀ σ x i o y t k₁ k₂ p₁ p₂ h (hk : Code.Renames σ k₁ k₂),
    motive σ k₁ k₂ hk → motive σ (.sset x i o y t k₁ p₁) (.sset (σ x) i o (σ y) t k₂ p₂) h)
  (setTag : ∀ σ x c k₁ k₂ p₁ p₂ h (hk : Code.Renames σ k₁ k₂),
    motive σ k₁ k₂ hk → motive σ (.setTag x c k₁ p₁) (.setTag (σ x) c k₂ p₂) h)
  (inc : ∀ σ x n c p k₁ k₂ p₁ p₂ h (hk : Code.Renames σ k₁ k₂),
    motive σ k₁ k₂ hk → motive σ (.inc x n c p k₁ p₁) (.inc (σ x) n c p k₂ p₂) h)
  (dec : ∀ σ x n c p o k₁ k₂ p₁ p₂ h (hk : Code.Renames σ k₁ k₂),
    motive σ k₁ k₂ hk → motive σ (.dec x n c p o k₁ p₁) (.dec (σ x) n c p o k₂ p₂) h)
  (del : ∀ σ x k₁ k₂ p₁ p₂ h (hk : Code.Renames σ k₁ k₂),
    motive σ k₁ k₂ hk → motive σ (.del x k₁ p₁) (.del (σ x) k₂ p₂) h)
include let_ letValues jp cases jmp ret returnValues unreach oset uset sset setTag inc dec del

/--
Induction over a renaming `h : Code.Renames σ c₁ c₂`, with one case per head constructor. In the
case of a `cases`, the induction hypothesis holds for every renaming of an alternative.
-/
theorem Code.Renames.induction {σ : Ren} {c₁ c₂ : Code .impure} (h : Code.Renames σ c₁ c₂)
    : motive σ c₁ c₂ h := by
  suffices ∀ n σ c₁ c₂ (h : Code.Renames σ c₁ c₂), sizeOf c₁ < n → motive σ c₁ c₂ h from
    this _ _ _ _ h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ _ _ hn => absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro σ c₁ c₂ h hn
    replace ih {σ k₁ k₂} (hk : Code.Renames σ k₁ k₂) (hlt : sizeOf k₁ < sizeOf c₁) :=
      ih σ k₁ k₂ hk (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn))
    clear hn
    have h' := h
    cases c₁ <;> cases c₂
    all_goals
      first
      | rw [Code.renames_jp] at h'
      | rw [Code.renames_cases] at h'
      | simp only [Code.Renames] at h'
      | (obtain ⟨_, _, he⟩ := Code.renames_jp_left h'; nomatch he)
      | (obtain ⟨_, he⟩ := Code.renames_cases_left h'; nomatch he)
    case let.let =>
      exact let_ _ _ _ _ _ h h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 (ih _ (by decreasing_tactic))
    case letValues.letValues =>
      obtain ⟨rfl, rfl, hps, hk⟩ := h'
      exact letValues _ _ _ _ _ _ _ _ _ h hps hk (ih hk (by decreasing_tactic))
    case jp.jp =>
      exact jp _ _ _ _ _ h h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2 (ih _ (by decreasing_tactic))
        (ih _ (by decreasing_tactic))
    case cases.cases =>
      exact cases _ _ _ h h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 fun a ha k₂ hk =>
        ih hk (by decreasing_tactic)
    case jmp.jmp => obtain ⟨rfl, rfl⟩ := h'; exact jmp ..
    case return.return => subst h'; exact ret ..
    case returnValues.returnValues => subst h'; exact returnValues ..
    case unreach.unreach => subst h'; exact unreach ..
    all_goals
      obtain ⟨rfl, h'⟩ := h'
      repeat obtain ⟨rfl, h'⟩ := h'
      first
      | exact oset _ _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact uset _ _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact sset _ _ _ _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact setTag _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact inc _ _ _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact dec _ _ _ _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact del _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))

end Induction

/-! ## Transport of syntactic properties -/

theorem Code.Renames.fv_bwd
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    (hs : Code.KindsSep c₁)
    {z : FVarId} (hz : Code.fv c₂ z)
    : ∃ y, Code.fv c₁ y ∧ σ y = z := by
  induction h using Code.Renames.induction generalizing z
    <;> grind [Code.fv, Code.KindsSep, Code.fv_jp, Code.fv_cases, Code.kindsSep_jp,
      Code.kindsSep_cases, Ren.set_apply, LetValue.fv_rename, Arg.rename_eq_fvar, mem_map_rename,
      Ren.setParams_mem, Ren.setParams_of_not_mem, Params.Renames.length_eq]

theorem Code.Renames.jfv_bwd
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    (hs : Code.KindsSep c₁)
    {z : FVarId} (hz : Code.jfv c₂ z)
    : ∃ y, Code.jfv c₁ y ∧ σ y = z := by
  induction h using Code.Renames.induction generalizing z
    <;> grind [Code.jfv, Code.KindsSep, Code.jfv_jp, Code.jfv_cases, Code.kindsSep_jp,
      Code.kindsSep_cases, Ren.set_apply, Ren.setParams_of_not_mem]

/-! ## Modules related declaration by declaration -/

section Modules

variable {R : Decl .impure → Decl .impure → Prop} {decls decls' : Array (Decl .impure)}

theorem _root_.Lean.Compiler.LCNF.Sem.Decls.WF.of_listRel
    (hwf : Decls.WF decls) (hrel : ListRel R decls.toList decls'.toList)
    (hn : ∀ d d', R d d' → d'.name = d.name) (hR : ∀ d ∈ decls, ∀ d', R d d' → Decl.WF d')
    : Decls.WF decls' := by
  refine ⟨hrel.map_eq (g := (·.name)) hn ▸ hwf.namesNodup, fun d' hd' => ?_⟩
  obtain ⟨d, hd, hr⟩ := hrel.exists_of_mem_array hd'
  exact hR d hd d' hr

end Modules

/-- A renaming preserves `Code.All P` if it preserves `P`. -/
theorem Code.Renames.all
    {P : Code .impure → Prop} (hP : ∀ σ c₁ c₂, Code.Renames σ c₁ c₂ → P c₁ → P c₂)
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    (hc : Code.All P c₁)
    : Code.All P c₂ := by
  induction h using Code.Renames.induction <;> grind [Code.All.root]

/--
A renaming preserves a condition on the `cases` instructions that does not depend on the
discriminant.
-/
theorem Code.Renames.allH_cases
    {H : Head → Prop} (hH : ∀ i, (∀ tn rt d cs, i ≠ .cases tn rt d cs) → H i)
    (hd : ∀ tn rt d d' cs, H (.cases tn rt d cs) → H (.cases tn rt d' cs))
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    : Code.AllH H c₁ → Code.AllH H c₂ := by
  refine Code.Renames.all (fun σ c₁ c₂ h => ?_) c₁ c₂ σ h
  cases h using Code.Renames.induction with
  | cases _ _ _ _ htn hrt _ halts =>
    simp only [Head.lift_cases, htn, hrt, halts.infos]
    exact hd _ _ _ _ _
  | _ => exact fun _ => hH _ (by simp [Code.head])

theorem Code.Renames.casesWF (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    : Code.CasesWF c₁ → Code.CasesWF c₂ :=
  Code.Renames.allH_cases
    (fun i hi => by cases i <;> first | trivial | exact (hi _ _ _ _ rfl).elim)
    (fun _ _ _ _ _ => id)
    c₁ c₂ σ h

/-! ## Declarations -/

theorem Decl.Renames.code
    {d₁ d₂ : Decl .impure} (h : Decl.Renames d₁ d₂) {c₁ : Code .impure} (hc : d₁.value = .code c₁)
    : ∃ c₂,
      d₂.value = .code c₂
        ∧ Code.Renames (Ren.setParams id d₁.params.toList d₂.params.toList) c₁ c₂ := by
  have hv := h.value
  rw [hc] at hv
  cases hv₂ : d₂.value with
  | code c₂ => rw [hv₂] at hv; exact ⟨c₂, rfl, hv⟩
  | extern => rw [hv₂] at hv; exact hv.elim

theorem Decl.Renames.extern
    {d₁ d₂ : Decl .impure} (h : Decl.Renames d₁ d₂) {e : ExternAttrData} (hc : d₁.value = .extern e)
    : d₂.value = .extern e := by
  have hv := h.value
  rw [hc] at hv
  cases hv₂ : d₂.value with
  | code => rw [hv₂] at hv; exact hv.elim
  | extern e' => rw [hv₂] at hv; rw [hv]

theorem Decl.Renames.name_eq {d₁ d₂ : Decl .impure} (h : Decl.Renames d₁ d₂)
    : d₂.name = d₁.name := by
  grind [Decl.Renames]

theorem Decl.Renames.params_size {d₁ d₂ : Decl .impure} (h : Decl.Renames d₁ d₂)
    : d₂.params.size = d₁.params.size := by
  simpa using h.params.length_eq.symm

theorem Decl.Renames.type_eq {d₁ d₂ : Decl .impure} (h : Decl.Renames d₁ d₂)
    : d₂.type = d₁.type := by
  grind [Decl.Renames]

theorem Decl.Renames.impureSigAgrees
    {d₁ d₂ : Decl .impure} {sig : Signature .impure}
    (h : Decl.Renames d₁ d₂) (hs : Impure.Decl.SigAgrees sig d₁)
    : Impure.Decl.SigAgrees sig d₂ :=
  ⟨hs.1.trans h.type_eq.symm, hs.2.trans h.params.types_eq.symm⟩

theorem Decl.Renames.heapSigAgrees
    {d₁ d₂ : Decl .impure} {sig : Signature .impure}
    (h : Decl.Renames d₁ d₂) (hs : Heap.Decl.SigAgrees sig d₁)
    : Heap.Decl.SigAgrees sig d₂ := ⟨
  hs.1.trans h.type_eq.symm,
  hs.2.1.trans h.params.types_eq.symm,
  hs.2.2.trans h.params.borrows_eq.symm
⟩

theorem Decl.Renames.closed
    {d₁ d₂ : Decl .impure} (h : Decl.Renames d₁ d₂) (hc : Decl.Closed d₁) (hs : Decl.KindsSep d₁)
    : Decl.Closed d₂ := by
  unfold Decl.Closed Decl.KindsSep at *
  rcases hv₁ : d₁.value with c₁ | e
  · rw [hv₁] at hc hs
    obtain ⟨c₂, hv₂, hr⟩ := h.code hv₁
    simp only [hv₂]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Code.Renames.fv_bwd c₁ c₂ _ hr hs hx
      exact Ren.setParams_mem id h.params.length_eq (hc.1 y hy)
    · obtain ⟨y, hy, -⟩ := Code.Renames.jfv_bwd c₁ c₂ _ hr hs hx
      exact hc.2 y hy
  · simp only [h.extern hv₁]

theorem Decl.Renames.casesWF {d₁ d₂ : Decl .impure} (h : Decl.Renames d₁ d₂) (hc : Decl.CasesWF d₁)
    : Decl.CasesWF d₂ := by
  unfold Decl.CasesWF Decl.AllH Decl.All at *
  rcases hv₁ : d₁.value with c₁ | e
  · rw [hv₁] at hc
    obtain ⟨c₂, hv₂, hr⟩ := h.code hv₁
    simp only [hv₂]
    exact Code.Renames.casesWF c₁ c₂ _ hr hc
  · simp only [h.extern hv₁]

/-- A renaming of a closed declaration is well-formed if the original satisfies the invariants. -/
theorem Decl.Renames.wf
    {d₁ d₂ : Decl .impure}
    (h : Decl.Renames d₁ d₂) (hc : Decl.Closed d₁) (hs : Decl.KindsSep d₁) (hw : Decl.CasesWF d₁)
    : Decl.WF d₂ :=
  ⟨h.fresh, h.closed hc hs, h.casesWF hw⟩

end Lean.Compiler.LCNF.InternalizeSpec

namespace Lean.Compiler.LCNF.Sem

/--
If `decls'` is pointwise related to `decls` by `R` preserving names and a signature predicate `Ag`,
then matching signatures carry over from `decls` to `decls'`.
-/
theorem Decls.sigAgrees_of_listRel
    {Sig : Type} {S : Name → Option Sig} {Ag : Sig → Decl .impure → Prop}
    {R : Decl .impure → Decl .impure → Prop} {decls decls' : Array (Decl .impure)}
    (hrel : AlphaEqv.ListRel R decls.toList decls'.toList)
    (hR : ∀ d ∈ decls, ∀ d', R d d' → d'.name = d.name ∧ ∀ s, Ag s d → Ag s d')
    (h : ∀ d ∈ decls, ∃ s, S d.name = some s ∧ Ag s d)
    : ∀ d' ∈ decls', ∃ s, S d'.name = some s ∧ Ag s d' := by
  intro d' hd'
  obtain ⟨d, hd, hr⟩ := hrel.exists_of_mem_array hd'
  obtain ⟨hn, hs⟩ := hR d hd d' hr
  obtain ⟨s, hsd, hag⟩ := h d hd
  exact ⟨s, hn ▸ hsd, hs s hag⟩

/--
Generic `ModuleOk` transfer along a pointwise declaration relation `R` (shared by Impure and Heap).
-/
theorem Decls.moduleOk_of_listRel
    {Sig Ctx : Type} {S : Name → Option Sig} {Ag : Sig → Decl .impure → Prop}
    {Δ : Name → Ctx → Prop} {Wp : Decl .impure → Ctx → Prop}
    {R : Decl .impure → Decl .impure → Prop} {decls decls' : Array (Decl .impure)}
    (hrel : AlphaEqv.ListRel R decls.toList decls'.toList)
    (hR : ∀ d ∈ decls, ∀ d', R d d' → d'.name = d.name ∧ ∀ c, Wp d c → Wp d' c)
    (hsig : ∀ d ∈ decls, ∀ d', R d d' → ∀ s, Ag s d → Ag s d')
    (h₁ : ∀ d ∈ decls, ∀ c, Δ d.name c → Wp d c)
    (h₂ : ∀ d ∈ decls, ∃ s, S d.name = some s ∧ Ag s d)
    : (∀ d' ∈ decls', ∀ c, Δ d'.name c → Wp d' c)
      ∧ ∀ d' ∈ decls', ∃ s, S d'.name = some s ∧ Ag s d' :=
  ⟨
    fun d' hd' c hΔ =>
      let ⟨d, hd, hr⟩ := hrel.exists_of_mem_array hd'
      let ⟨hn, hw⟩ := hR d hd d' hr
      hw c (h₁ d hd c (hn ▸ hΔ)),
    Decls.sigAgrees_of_listRel hrel (fun d hd d' hr => ⟨(hR d hd d' hr).1, hsig d hd d' hr⟩) h₂
  ⟩

end Lean.Compiler.LCNF.Sem
