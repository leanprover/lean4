module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimUpdate
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The binders of the alternatives of a `cases` in the simulation, and the refinement of the context in
an alternative.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem Impure.Val.boxKind_of_scalar {sv : ScalarVal} (h : ¬(Impure.Val.scalar sv).IsPtrKind)
    : (Impure.Val.scalar sv).IsBoxKind := by
  rcases sv with ⟨t, b⟩
  cases t <;> simp_all [Impure.Val.IsPtrKind, Impure.Val.IsBoxKind]

/-- A discriminant in the alternative of a constructor without fields is not a pointer. -/
theorem ValRep.not_ptr_of_shape
    {σ : Heap.State} {dv : Impure.Val} {hv : Heap.Val} {info : CtorInfo} {tn : Name} {tag : Nat}
    (h : ValRep σ dv hv) (hsh : dv.HasShape info) (hscr : dv.DiscrOk tn tag)
    (hr : info.isRef = false)
    : ∀ a, hv ≠ .ptr a := by
  rintro a rfl
  simp only [CtorInfo.isRef, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero]
    at hr
  cases dv with
  | ctor c =>
    obtain ⟨h1, h2, h3⟩ := hsh
    rcases h with ⟨sv, h, -⟩ | h
    · cases h
    · refine h.not_ptr_of_boxKind ?_
      simp only [Impure.Val.IsBoxKind]
      exact ⟨
        List.eq_nil_of_length_eq_zero (by omega),
        List.eq_nil_of_length_eq_zero (by omega),
        by omega
      ⟩
  | scalar sv =>
    rcases h with ⟨sv', -, h⟩ | h
    · cases h
    · exact h.not_ptr_of_boxKind (Impure.Val.boxKind_of_scalar hscr.not_ptr)
  | _ => exact hsh.elim

/-- The tag the heap sees is the tag of the Impure-level value. -/
theorem ValRep.tag
    {σ : Heap.State} {dv : Impure.Val} {hv : Heap.Val} {tn : Name} {tag : Nat}
    (h : ValRep σ dv hv) (hscr : dv.DiscrOk tn tag)
    : σ.tag? hv = some tag := by
  have ht := hscr.tag
  cases dv with
  | ctor c =>
    simp only [Impure.Val.tag?, Option.some.injEq] at ht
    subst ht
    have hobj : ObjRep σ (.ctor c) hv := by
      rcases h with ⟨sv, h, -⟩ | h
      · cases h
      · exact h
    by_cases hn : c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0
    · simp only [ObjRep.ctor_def, hn, and_self, ↓ reduceIte] at hobj
      rw [hobj.1]
      rfl
    · obtain ⟨a, rc, c, rfl, ha, htag, -⟩ := hobj.ctor_ptr hn
      simp [Heap.State.tag?, ha, Heap.ObjData.tag?, htag]
  | scalar sv =>
    rcases sv with ⟨t, b⟩
    simp only [Impure.Val.tag?, Option.some.injEq] at ht
    subst ht
    rcases h with ⟨sv', h, rfl⟩ | h
    · cases h; rfl
    · have hb := Impure.Val.boxKind_of_scalar hscr.not_ptr
      cases t <;> simp only [Impure.Val.IsBoxKind] at hb <;> simp only [ObjRep, BoxRep] at h
      all_goals
        first
        | (rw [h]; simp [Heap.State.tag?])
        | (simp only [hb, ↓ reduceIte] at h; rw [h]; simp [Heap.State.tag?])
        | exact hb.elim
  | _ => simp [Impure.Val.tag?] at ht

/-- The information of a discriminant in the alternative for `info`. -/
def VarInfo.refined (i : VarInfo) (info : CtorInfo) : VarInfo := {
  i with
  mode := (if info.isRef then i.mode else .nonref)
  ctor? := i.ctor?.or (some info)
}

section

variable
  {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr}

theorem FrameOk.refine_set
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {x : FVarId} {i : VarInfo} {info : CtorInfo} {dv : Impure.Val} {tn : Name} {tag : Nat}
    (hx : Γ x = some i) (ht : i.mode ≠ .token) (hig : ¬ IsIgnoredTy i.ty) (hdv : ρp x = some dv)
    (hsh : dv.HasShape info) (hscr : dv.DiscrOk tn tag) (hwf : (Γ.set x (some (i.refined info))).WF)
    : FrameOk S σ Fp (Γ.set x (some (i.refined info))) ρp ρh E := by
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hF.vars x i hx)
  have hpv := hf.hp
  rw [hdv] at hpv
  cases hpv
  have hrep := hf.rep
  obtain ⟨xs, hc, -⟩ := hF.covers
  have hxs : x ∈ xs := hc.2 x (by simp [hx])
  have hnp : info.isRef = false → ∀ a, hv ≠ .ptr a := fun hr => hrep.not_ptr_of_shape hsh hscr hr
  have hset : ∀ y, y ≠ x → (Γ.set x (some (i.refined info))) y = Γ y := fun y hy =>
    RcCtx.set_ne _ _ hy
  have hc' : Covers (Γ.set x (some (i.refined info))) xs := ⟨
    hc.1,
    fun y hy => by
      by_cases hyx : y = x
      · subst hyx; exact hxs
      · rw [hset y hyx] at hy; exact hc.2 y hy
  ⟩
  refine FrameOk.of_covers hc' ?_ (fun y j hy => ?_) (hwf.ptrWF ρh) ?_ ?_
  · rw [frameHandles_congr (Γ' := Γ) (ρh' := ρh) fun y _ => ?_]
    · exact hF.heap_of_covers hc
    · by_cases hyx : y = x
      · subst hyx
        rw [varHandles_set_same', hf.hh, varHandles_of_eq hx hf.hh]
        show infoHandles (i.refined info) hv = infoHandles i hv
        cases hr : info.isRef
        · rw [infoHandles_of_not_ptr (hnp hr), infoHandles_of_not_ptr (hnp hr)]
        · simp [infoHandles, VarInfo.refined, hr]
      · simp only [varHandles, hset y hyx]
  · by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      refine VarOk.of_facts ⟨
        hf.hp,
        hf.hh,
        hrep,
        hf.ty,
        hf.hty,
        fun h => absurd h hig,
        fun c hc => by
          cases e : i.ctor? with
          | none =>
            simp only [VarInfo.refined, e, Option.none_or, Option.some.injEq] at hc
            exact hc ▸ hsh
          | some c' =>
            simp only [VarInfo.refined, e, Option.some_or] at hc
            exact hf.shape c (e.trans hc),
        hf.fp,
        ?_
      ⟩
      cases hr : info.isRef <;> simp only [VarInfo.refined, hr, Bool.false_eq_true, ↓ reduceIte]
      · exact hnp hr
      · exact hf.mode
    · rw [hset y hyx] at hy; exact hF.vars y j hy
  · obtain ⟨rk, hrk⟩ := hF.ranked
    refine ⟨rk, fun y j n e ps a hy hm ha p hp => ?_⟩
    by_cases hyx : y = x
    · grind [RcCtx.set_same, Option.some.injEq, VarInfo.refined, Bool.false_eq_true]
    · rw [hset y hyx] at hy; exact hrk y j n e ps a hy hm ha p hp
  · intro y j a hy hex hya z k hzy hz hki
    have hz' : ∃ k', Γ z = some k' ∧ k'.ty = k.ty := by
      by_cases hzx : z = x
      · subst hzx
        simp only [RcCtx.set_same, Option.some.injEq] at hz
        subst hz
        exact ⟨i, hx, rfl⟩
      · rw [hset z hzx] at hz; exact ⟨k, hz, rfl⟩
    obtain ⟨k', hk', hkt⟩ := hz'
    by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      refine hF.noAlias y i a hx ?_ hya z k' hzy hk' (hkt ▸ hki)
      rcases hex with ⟨n, b, hb⟩ | hb <;> cases hr : info.isRef
        <;> simp only [VarInfo.refined, hr, Bool.false_eq_true, ↓ reduceIte] at hb
      all_goals first | cases hb | exact .inl ⟨n, b, hb⟩ | exact .inr hb
    · rw [hset y hyx] at hy
      exact hF.noAlias y j a hy hex hya z k' hzy hk' (hkt ▸ hki)

theorem FrameOk.refine
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {x : FVarId} {i : VarInfo} {info : CtorInfo} {dv : Impure.Val} {tn : Name} {tag : Nat}
    (hx : Γ x = some i) (hl : i.IsLive) (hig : ¬ IsIgnoredTy i.ty) (hdv : ρp x = some dv)
    (hsh : dv.HasShape info) (hscr : dv.DiscrOk tn tag) (hwf : (Γ.refine x info).WF)
    : FrameOk S σ Fp (Γ.refine x info) ρp ρh E := by
  unfold RcCtx.refine at hwf ⊢
  rw [hx] at hwf ⊢
  rcases i with ⟨m, ty, c⟩
  cases m with
  | nonref => exact hF
  | token => exact absurd hl (by simp [VarInfo.IsLive])
  | obj n e b => exact hF.refine_set hx (by simp) hig hdv hsh hscr hwf
  | persistent => exact hF.refine_set hx (by simp) hig hdv hsh hscr hwf

end

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {J : RcJCtx}

theorem Alts.binders_of_mem {k : Code .impure}
    : ∀ {alts : List (Alt .impure)},
      (∃ info h, Alt.ctorAlt info k h ∈ alts) ∨ Alt.default k ∈ alts
        → (Code.binders k).Sublist (Alts.binders alts)
          ∧ (Alts.NullaryIn (NullaryOk S consts Init) alts
            → Code.NullaryIn (NullaryOk S consts Init) k)
  | [], h => by simp at h
  | a :: alts, h => by
    have rest
        : (∃ info h, Alt.ctorAlt info k h ∈ alts) ∨ Alt.default k ∈ alts
          → (Code.binders k).Sublist (Alts.binders (a :: alts))
            ∧ (Alts.NullaryIn (NullaryOk S consts Init) (a :: alts)
              → Code.NullaryIn (NullaryOk S consts Init) k) := fun h' => by
      obtain ⟨h1, h2⟩ := Alts.binders_of_mem h'
      rcases a with ⟨_, _, k', _⟩ | ⟨_, k', _⟩ | k' <;> simp only [Alts.binders, Alts.NullaryIn]
        <;> exact ⟨h1.trans (List.sublist_append_right _ _), fun hn => h2 hn.2⟩
    rcases h with ⟨info, hh, hm⟩ | hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · simp only [Alts.binders, Alts.NullaryIn]
        exact ⟨List.sublist_append_left _ _, fun hn => hn.1⟩
      · exact rest (.inl ⟨info, hh, hm⟩)
    · rcases List.mem_cons.1 hm with rfl | hm
      · simp only [Alts.binders, Alts.NullaryIn]
        exact ⟨List.sublist_append_left _ _, fun hn => hn.1⟩
      · exact rest (.inr hm)

end

end Lean.Compiler.LCNF.Sem
