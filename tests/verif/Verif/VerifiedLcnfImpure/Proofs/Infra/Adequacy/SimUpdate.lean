module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimCode
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Scalars
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The steps of the in-place updates `uset` and `sset` of exclusive constructor objects in the
simulation.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr}

/-- Nothing else in the frame reaches the object of an exclusive variable. -/
theorem FrameOk.excl_unreached
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {xs : List FVarId} (hc : Covers Γ xs)
    {x : FVarId} {ix : VarInfo} {a : Addr} {d : Heap.ObjData} (hx : Γ x = some ix)
    (hm : ix.mode = .obj 1 true none) (hxa : ρh x = some (.ptr a)) (ha : σ.heap a = some ⟨1, d⟩)
    : (∀ y j v,
        Γ y = some j → y ≠ x → ¬ IsIgnoredTy j.ty → j.mode ≠ .token → ρh y = some v
          → ∀ b, σ.Reaches v b → b ≠ a)
      ∧ (∀ v ∈ d.children, ∀ b, σ.Reaches v b → b ≠ a) := by
  have hok := hF.heap_of_covers hc
  have ham : a ∈ E ++ frameHandles Γ ρh xs :=
    List.mem_append_right _
      (mem_frameHandles (hc.2 x (by simp [hx]))
        (by rw [varHandles_of_eq hx hxa]; simp [infoHandles, hm]))
  have hpa := hF.prot hc hx (by rw [hm]; simp) hxa
  refine ⟨fun y j v hy hyx hig ht hv b hr hba => ?_, fun v hv b hr hba => ?_⟩
  · subst hba
    obtain ⟨c, rfl⟩ := hr.isPtr
    by_cases hn : j.mode = .nonref
    · obtain ⟨pv, hv', hf⟩ := (VarOk_ne ht).1 (hF.vars y j hy)
      have := hf.mode
      rw [hn] at this
      rw [hf.hh] at hv
      cases hv
      exact (this) c rfl
    · have hca : c ≠ b := fun h => by
        subst h; exact hF.noAlias x ix c hx (.inl ⟨1, none, hm⟩) hxa y j hyx hy hig hv
      exact hok.unreached ham ha (hF.prot hc hy hn hv) hca hr
  · subst hba
    obtain ⟨c, rfl⟩ := hr.isPtr
    have hpc : σ.Prot (E ++ frameHandles Γ ρh xs) c := by
      have hcs :=
        (hok.children b _ _ ha
          (by
            rcases hpa with hp | hl
            · exact absurd (hp.rc ha) (by simp)
            · exact .inl hl)
          hv).2 c rfl
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hcs
      exact hpa.reaches hok (.child ha hv (.refl ho))
    have hca : c ≠ b := fun h => by subst h; exact hok.not_child_of_prot hpa ha ham ha hv
    exact hok.unreached ham ha hpc hca hr

/--
Changing the data, but not the children, of the object of an exclusive variable `x`, whose
Impure-level value becomes `xv'`.
-/
theorem FrameOk.update_excl
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {x : FVarId} {ix : VarInfo} {a : Addr} {d d' : Heap.ObjData}
    (hx : Γ x = some ix) (hm : ix.mode = .obj 1 true none) (hxa : ρh x = some (.ptr a))
    (ha : σ.heap a = some ⟨1, d⟩) (hch : d'.children = d.children) (hcl : d'.CloOk S)
    {xv' : Impure.Val} (hrep : ValRep (σ.set a ⟨1, d'⟩) xv' (.ptr a)) (hty : xv'.HasTy ix.ty)
    (hshape : ∀ c, ix.ctor? = some c → xv'.HasShape c)
    : FrameOk S (σ.set a ⟨1, d'⟩) Fp Γ (ρp.set x xv') ρh E ∧ Preserve σ (σ.set a ⟨1, d'⟩) E := by
  obtain ⟨xs, hc, -⟩ := hF.covers
  have hxs : x ∈ xs := hc.2 x (by simp [hx])
  have hok := hF.heap_of_covers hc
  obtain ⟨hun, -⟩ := hF.excl_unreached hc hx hm hxa ha
  have hu :=
    frameHandles_update (Γ := Γ) (Γ' := Γ.set x none) (ρh := ρh) (ρh' := ρh) (x := x)
      (fun z hz => by simp only [varHandles, RcCtx.set_ne _ _ hz])
      hc.1 hxs
  rw [show varHandles (Γ.set x none) ρh x = [] by simp [varHandles], varHandles_of_eq hx hxa,
      List.append_nil]
    at hu
  simp only [infoHandles, hm, List.replicate_one] at hu
  have hok1 : HeapOk S σ (E ++ frameHandles (Γ.set x none) ρh xs ++ [a]) :=
    hok.perm (by rw [List.append_assoc]; exact List.Perm.append_left _ hu)
  obtain ⟨hok', hpres⟩ := HeapOk.update hok1 ha hch hcl
  have hpresE : Preserve σ (σ.set a ⟨1, d'⟩) E := hpres.mono fun _ h => List.mem_append_left _ h
  refine ⟨
    FrameOk.of_covers hc
      (hok'.perm (by rw [List.append_assoc]; exact List.Perm.append_left _ hu.symm))
      (fun y j hy => ?_)
      hF.wf hF.ranked hF.noAlias,
    hpresE
  ⟩
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by rw [hm]; simp)).1 (hF.vars x ix hx)
  have hig : ¬ IsIgnoredTy ix.ty := fun h => by have := hf.ign h; rw [hm] at this; cases this
  by_cases hyx : y = x
  · subst hyx
    rw [hx] at hy
    cases hy
    rw [hf.hh] at hxa
    cases hxa
    refine VarOk.of_facts ⟨by simp, hf.hh, hrep, hty, hf.hty, hf.ign, hshape, ?_, ?_⟩
    · intro b hb
      cases hb
      rcases (hf.fp) _ rfl with h | h
      · exact .inl h
      · exact absurd (h.rc ha) (by simp)
    · rw [hm]
      exact ⟨
        fun _ => by omega,
        fun _ => ⟨rfl, rfl, fun b hb => by cases hb; exact ⟨d', by simp⟩⟩,
        fun _ _ h => by cases h
      ⟩
  · refine ((hF.vars y j hy).heap
        (fun hig' ht v hv' => Heap.State.Keeps.of_unreached (hun y j v hy hyx hig' ht hv'))
        (fun b hb => ?_)
        (fun hex b db hyb hbd => ?_)
        (fun b hb => hb.preserve hpresE)
        (fun _ _ _ _ _ _ pb b _ _ hr => ?_)).congr (Impure.ValEnv.set_ne _ _ hyx) rfl
      fun _ _ _ _ _ _ _ _ => rfl
    · obtain ⟨db, hdb⟩ := hb
      have hba : b ≠ a := by rintro rfl; rw [ha] at hdb; cases hdb
      exact ⟨db, by simp [hba, hdb]⟩
    · have hba : b ≠ a := by
        rintro rfl
        have h2 :=
          frameHandles_count_two hyx (hF.excl_obj hy hex hyb).2
            (by rw [varHandles_of_eq hx hxa]; simp [infoHandles, hm]) (hc.2 y (by simp [hy])) hxs
        have h1 :=
          (hok.unique
            (List.mem_append_right _
              (mem_frameHandles hxs (by rw [varHandles_of_eq hx hxa]; simp [infoHandles, hm])))
            ha).1
        rw [List.count_append] at h1
        omega
      simp [hba, hbd]
    · refine hr.frame_children fun c o _ hco => ?_
      by_cases hca : c = a
      · subst hca; rw [ha] at hco; cases hco; exact ⟨⟨1, d'⟩, by simp, hch⟩
      · exact ⟨o, by simp [hca, hco], rfl⟩

end

theorem Impure.Val.HasTy.ctor_congr
    {ty : Expr} {c c' : Impure.Ctor}
    (h : (Impure.Val.ctor c).HasTy ty) (hn : ¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0))
    (hn' : ¬(c'.objs = [] ∧ c'.usizes = [] ∧ c'.scalars.size = 0))
    : (Impure.Val.ctor c').HasTy ty := by
  unfold Impure.Val.HasTy at h ⊢
  split at h <;> simp_all [Impure.Val.IsPtrKind, Impure.Val.IsBoxKind]

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr} {J : RcJCtx}

theorem FieldsKept.set_objs
    {Γ : RcCtx} {ρh : Heap.ValEnv} {σ : Heap.State} {a : Addr} {rc : Nat} {c c' : Heap.Ctor}
    (ha : σ.heap a = some ⟨rc, .ctor c⟩) (hc : c'.objs = c.objs)
    : FieldsKept Γ ρh σ (σ.set a ⟨rc, .ctor c'⟩) := fun _ _ b rc₀ c₀ _ _ _ _ h => by
  by_cases hba : b = a
  · subst hba; rw [ha] at h; cases h; exact ⟨rc, c', by simp, hc⟩
  · exact ⟨rc₀, c₀, by simp [hba, h], rfl⟩

/--
The common part of `uset` and `sset`: the exclusive `x` holding a constructor gets new
`usize` slots and scalars.
-/
theorem inplace_step
    {Γ : RcCtx} {x : FVarId} {ix : VarInfo} (hx : Γ x = some ix) (hm : ix.mode = .obj 1 true none)
    {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr}
    {K : Heap.State → Prop} (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    {pc : Impure.Ctor} {us' : List (Option USizeVal)} {sc' : ScalarArea}
    (hpx : ρp x = some (.ctor pc)) (hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0))
    (hne' : ¬(pc.objs = [] ∧ us' = [] ∧ sc'.size = 0)) (hlen : us'.length = pc.usizes.length)
    (hssz : sc'.size = pc.scalars.size)
    {a : Addr} {c c' : Heap.Ctor} (hxa : ρh x = some (.ptr a)) (ha : σ.heap a = some ⟨1, .ctor c⟩)
    (hc' : c'.tag = c.tag ∧ c'.objs = c.objs)
    (hus : USizesRefine pc.usizes c.usizes → USizesRefine us' c'.usizes)
    (hsc : ScalarsRefine pc.scalars c.scalars → ScalarsRefine sc' c'.scalars)
    (hwf : pc.scalars.WF → sc'.WF)
    (cont : ∀ σ',
      SimInv S consts G Init σ₀ R E σ' Γ
          (ρp.set x (.ctor { pc with usizes := us', scalars := sc' })) ρh
        → FieldsKept Γ ρh σ σ'
        → K σ')
    : K (σ.set a ⟨1, .ctor c'⟩) := by
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by rw [hm]; simp)).1 (hinv.frame.vars x ix hx)
  have hpv := hf.hp
  rw [hpx] at hpv
  cases hpv
  have hhv := hf.hh
  rw [hxa] at hhv
  cases hhv
  have hig : ¬ IsIgnoredTy ix.ty := fun h => by have := hf.ign h; rw [hm] at this; cases this
  have hobj : ObjRep σ (.ctor pc) (.ptr a) := by
    rcases hf.rep with ⟨sv, h, -⟩ | h
    · cases h
    · exact h
  obtain ⟨a', rc', c₀, ha', ha₀, htag, hobjs, husr, hscr⟩ := hobj.ctor_ptr hne
  cases ha'
  rw [ha] at ha₀
  cases ha₀
  obtain ⟨xs, hc, -⟩ := hinv.frame.covers
  obtain ⟨-, hchu⟩ := hinv.frame.excl_unreached hc hx hm hxa ha
  have hrep : ValRep (σ.set a ⟨1, .ctor c'⟩) (.ctor { pc with usizes := us', scalars := sc' })
      (.ptr a) := by
    refine .inr ?_
    simp only [ObjRep.ctor_def, hne', ↓ reduceIte]
    refine ⟨c', ⟨a, 1, rfl, by simp⟩, hc'.1.trans htag, ?_, hus husr, hsc hscr⟩
    rw [hc'.2]
    exact ObjsRep.frame pc.objs c.objs hobjs fun v hv => Heap.State.Keeps.of_unreached (hchu v hv)
  obtain ⟨hF', hpres⟩ :=
    hinv.frame.update_excl (d' := .ctor c') hx hm hxa ha (by simp [Heap.ObjData.children, hc'.2])
      trivial hrep (hf.ty.ctor_congr hne hne')
      (fun c₁ hc₁ => by
        have := hf.shape c₁ hc₁
        simp only [Impure.Val.HasShape] at this ⊢
        exact ⟨this.1, hlen.trans this.2.1, hssz.trans this.2.2.1, hwf this.2.2.2⟩)
  have hok₀ := hinv.frame.heap_of_covers hc
  have hfa : Footprint σ₀ R a := by
    rcases (hf.fp) a rfl with h | h
    · exact h
    · exact absurd (h.rc ha) (by simp)
  refine cont _
    ⟨
      hF',
      hinv.foot.of_set hfa fun b hb => ?_,
      hinv.glob.preserve hok₀.of_append hpres,
      hinv.pres.trans hpres
    ⟩
    (FieldsKept.set_objs ha hc'.2)
  have hb' : Heap.Val.ptr b ∈ (Heap.ObjData.ctor c).children := by
    simpa [Heap.ObjData.children, hc'.2] using hb
  have hcs :=
    (hok₀.children a _ _ ha
      (by
        rcases hinv.frame.prot hc hx (by rw [hm]; simp) hxa with hp | hl
        · exact absurd (hp.rc ha) (by simp)
        · exact .inl hl)
      hb').2 b rfl
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hcs
  exact hinv.foot.reaches hok₀ (.inl hfa) (.child ha hb' (.refl ho))

/-- `uset x i y`: the step, with any continuation that takes the invariant at the new heap. -/
theorem uset_step
    {Γ : RcCtx} {x : FVarId} {i : Nat} {y : FVarId} {ix iy : VarInfo}
    (hx : Γ x = some ix) (hm : ix.mode = .obj 1 true none) (hy : Γ y = some iy) (hly : iy.IsLive)
    (hty : ScalarTy.ofExpr? iy.ty = some .usize)
    {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr}
    {Kp : Impure.Val → Prop} {K : Heap.State → Prop} (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hwp : match ρp x, ρp y with
      | some xv, some yv =>
        match xv.setUSize? i yv with
        | some xv' => Kp xv'
        | none => False
      | _, _ => False)
    (cont : ∀ xv' σ',
      (∃ xv, ρp x = some xv ∧ (∀ b, xv ≠ .bool b) ∧ ∀ k, xv'.getObj? k = xv.getObj? k) → Kp xv'
        → SimInv S consts G Init σ₀ R E σ' Γ (ρp.set x xv') ρh → FieldsKept Γ ρh σ σ'
        → K σ')
    : match ρh x, ρh y with
      | some xv, some yv =>
        match σ.modifyCtor? xv (·.setUSize? i yv) with
        | some σ' => K σ'
        | none => False
      | _, _ => False := by
  obtain ⟨pvx, hvx, hfx⟩ := (VarOk_ne (by rw [hm]; simp)).1 (hinv.frame.vars x ix hx)
  obtain ⟨pvy, hvy, hfy⟩ := hinv.frame.facts hy hly
  have higy : ¬ IsIgnoredTy iy.ty := fun hi => by exact not_isObjTy_of_scalar hty hi.isObjTy
  obtain ⟨u, rfl⟩ := Impure.Val.HasTy.scalar hty hfy.ty
  have hvy' : hvy = .scalar ⟨.usize, u⟩ := by
    cases hvy with
    | scalar sv => have := (hfy.rep).eq_of_scalar; cases this; rfl
    | _ => exact absurd (hfy.hty.kindOk.1 rfl) (not_isObjTy_of_scalar hty)
  subst hvy'
  simp only [hfx.hp, hfy.hp] at hwp
  simp only [hfx.hh, hfy.hh]
  cases hset : pvx.setUSize? i (.scalar ⟨.usize, u⟩) with
  | none => rw [hset] at hwp; exact hwp.elim
  | some xv' =>
    rw [hset] at hwp
    obtain ⟨pc, rfl, hc1, hc2, rfl⟩ := Impure.Val.setUSize?_eq_some hset
    have hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by
      rintro ⟨-, h, -⟩; simp [h] at hc2
    have hobj : ObjRep σ (.ctor pc) hvx := by
      rcases hfx.rep with ⟨sv, h, -⟩ | h
      · cases h
      · exact h
    obtain ⟨a, rc, c, rfl, ha, -, hobjs, husr, -⟩ := hobj.ctor_ptr hne
    have hrc : rc = 1 := by
      have := hfx.mode
      rw [hm] at this
      obtain ⟨-, -, hd⟩ := this.2.1 rfl
      obtain ⟨d, hd⟩ := hd a rfl
      rw [ha] at hd
      cases hd
      rfl
    subst hrc
    have hl := hobjs.length
    have hmod
        : σ.modifyCtor? (.ptr a) (·.setUSize? i (.scalar ⟨.usize, u⟩))
          = some (σ.set a
            ⟨1, .ctor { c with usizes := c.usizes.set (i - c.objs.length) (some u) }⟩) := by
      simp [Heap.State.modifyCtor?, ha, Heap.Ctor.setUSize?, ← hl, ← husr.1, hc1, hc2]
    rw [hmod]
    exact inplace_step hx hm hinv hfx.hp hne (by rintro ⟨-, h, -⟩; simp at h; simp [h] at hc2)
      (by simp) rfl hfx.hh ha ⟨rfl, rfl⟩
      (fun h => by rw [← hl]; exact h.set _ u)
      id id
      (fun σ' h hk =>
        cont (.ctor { pc with usizes := pc.usizes.set (i - pc.objs.length) (some u) }) σ'
          ⟨_, hfx.hp, (fun _ h => by cases h), fun _ => rfl⟩ hwp h hk)

/-- `sset x n off y`: the step, with any continuation that takes the invariant at the new heap. -/
theorem sset_step
    {Γ : RcCtx} {x : FVarId} {n off : Nat} {y : FVarId} {ty : Expr} {ix iy : VarInfo}
    (hx : Γ x = some ix) (hm : ix.mode = .obj 1 true none) (hy : Γ y = some iy) (hly : iy.IsLive)
    (hyt : iy.ty = ty) (hty : ¬ IsObjTy ty)
    {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr}
    {Kp : Impure.Val → Prop} {K : Heap.State → Prop} (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hwp : match ρp x, ρp y, ScalarTy.ofExpr? ty with
      | some xv, some yv, some t =>
        match xv.setScalar? n off t yv with
        | some xv' => Kp xv'
        | none => False
      | _, _, _ => False)
    (cont : ∀ xv' σ',
      (∃ xv, ρp x = some xv ∧ (∀ b, xv ≠ .bool b) ∧ ∀ k, xv'.getObj? k = xv.getObj? k) → Kp xv'
        → SimInv S consts G Init σ₀ R E σ' Γ (ρp.set x xv') ρh → FieldsKept Γ ρh σ σ'
        → K σ')
    : match ρh x, ρh y, ScalarTy.ofExpr? ty with
      | some xv, some yv, some t =>
        match σ.modifyCtor? xv (·.setScalar? n off t yv) with
        | some σ' => K σ'
        | none => False
      | _, _, _ => False := by
  obtain ⟨pvx, hvx, hfx⟩ := (VarOk_ne (by rw [hm]; simp)).1 (hinv.frame.vars x ix hx)
  obtain ⟨pvy, hvy, hfy⟩ := hinv.frame.facts hy hly
  subst hyt
  obtain ⟨t, ht⟩ := hfy.ty.scalar_of_not_isObjTy hty
  have higy : ¬ IsIgnoredTy iy.ty := fun hi => hty hi.isObjTy
  obtain ⟨b, rfl⟩ := Impure.Val.HasTy.scalar ht hfy.ty
  have hvy' : hvy = .scalar ⟨t, b⟩ := by
    cases hvy with
    | scalar sv => have := (hfy.rep).eq_of_scalar; cases this; rfl
    | _ => exact absurd (hfy.hty.kindOk.1 rfl) hty
  subst hvy'
  simp only [hfx.hp, hfy.hp, ht] at hwp
  simp only [hfx.hh, hfy.hh, ht]
  cases hset : pvx.setScalar? n off t (.scalar ⟨t, b⟩) with
  | none => rw [hset] at hwp; exact hwp.elim
  | some xv' =>
    rw [hset] at hwp
    obtain ⟨pc, rfl, hc1, hc2, -, rfl⟩ := Impure.Val.setScalar?_eq_some hset
    have hbpos := ScalarTy.bytes_pos t
    have hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by rintro ⟨-, -, h⟩; omega
    have hobj : ObjRep σ (.ctor pc) hvx := by
      rcases hfx.rep with ⟨sv, h, -⟩ | h
      · cases h
      · exact h
    obtain ⟨a, rc, c, rfl, ha, -, hobjs, husr, hscr⟩ := hobj.ctor_ptr hne
    have hrc : rc = 1 := by
      have := hfx.mode
      rw [hm] at this
      obtain ⟨-, -, hd⟩ := this.2.1 rfl
      obtain ⟨d, hd⟩ := hd a rfl
      rw [ha] at hd
      cases hd
      rfl
    subst hrc
    have hl := hobjs.length
    have hmod
        : σ.modifyCtor? (.ptr a) (·.setScalar? n off t (.scalar ⟨t, b⟩))
          = some (σ.set a ⟨1, .ctor { c with scalars := c.scalars.write off ⟨t, b⟩ }⟩) := by
      simp [Heap.State.modifyCtor?, ha, Heap.Ctor.setScalar?, ← hl, ← husr.1, ← hscr.1, hc1, hc2]
    rw [hmod]
    exact inplace_step (sc' := pc.scalars.write off ⟨t, b⟩) hx hm hinv hfx.hp hne hne rfl rfl hfx.hh
      ha ⟨rfl, rfl⟩ id
      (fun h => h.write _ _)
      (fun h => h.write hc2)
      (fun σ' h hk =>
        cont (.ctor { pc with scalars := pc.scalars.write off ⟨t, b⟩ }) σ'
          ⟨_, hfx.hp, (fun _ h => by cases h), fun _ => rfl⟩ hwp h hk)

end

end Lean.Compiler.LCNF.Sem
