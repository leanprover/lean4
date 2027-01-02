module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Let
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Simulation of the `let` instructions that do not call functions. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ'' : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv} {x : FVarId} {ty : Expr} {t : Impure.Trace} {Kp : Impure.Post}
  {K : Impure.Trace → Heap.Val → Heap.State → Prop}

variable
  {Γ : RcCtx} {ρh : Heap.ValEnv} {σ : Heap.State} {a : Addr} {Fp : Addr → Prop} {d : Heap.ObjData}
  {pv : Impure.Val} {y : FVarId} {j : VarInfo} {Δp : Impure.Env} {Δ : Heap.Env}

/--
The step from `σ` to `σ'` keeps the object fields of the constructor objects that the variables of
`Γ` holding references or backed by others point to.
-/
def FieldsKept (Γ : RcCtx) (ρh : Heap.ValEnv) (σ σ' : Heap.State) : Prop :=
  ∀ z i a rc c,
    Γ z = some i → i.mode ≠ .nonref → i.mode ≠ .token → ρh z = some (.ptr a)
      → σ.heap a = some ⟨rc, .ctor c⟩
      → ∃ rc' c', σ'.heap a = some ⟨rc', .ctor c'⟩ ∧ c'.objs = c.objs

theorem FieldsKept.refl (Γ : RcCtx) (ρh : Heap.ValEnv) (σ : Heap.State) : FieldsKept Γ ρh σ σ :=
  fun _ _ _ rc c _ _ _ _ h => ⟨rc, c, h, rfl⟩

theorem FieldsKept.alloc {o : Heap.Obj} (ha : σ.heap a = none)
    : FieldsKept Γ ρh σ (σ.set a o) := fun _ _ b rc c _ _ _ _ h => by
  have hba : b ≠ a := by rintro rfl; rw [ha] at h; cases h
  exact ⟨rc, c, by simp [hba, h], rfl⟩

theorem FieldsKept.of_preserve
    {σ' : Heap.State} {ρp : Impure.ValEnv} {E : List Addr} (hF : FrameOk S σ Fp Γ ρp ρh E)
    {xs : List FVarId} (hc : Covers Γ xs) (hp : Preserve σ σ' (E ++ frameHandles Γ ρh xs))
    : FieldsKept Γ ρh σ σ' := fun _ _ a rc c hz hn _ hza ha => by
  obtain ⟨⟨rc', d'⟩, h', hd⟩ := hp.2.2 a _ ha (hF.prot hc hz hn hza)
  simp only at hd
  subst hd
  exact ⟨rc', c, h', rfl⟩

theorem FieldsKept.set_data {rc rc' : Nat} (ha : σ.heap a = some ⟨rc, d⟩)
    : FieldsKept Γ ρh σ (σ.set a ⟨rc', d⟩) := fun _ _ b rc₀ c _ _ _ _ h => by
  by_cases hba : b = a
  · subst hba; rw [ha] at h; cases h; exact ⟨rc', c, by simp, rfl⟩
  · exact ⟨rc₀, c, by simp [hba, h], rfl⟩

/--
The continuation of a `let` that binds `x` in the context `Γ''`, which also learns that the step
keeps the object fields of the objects of the other variables.
-/
def LetCont
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ : Heap.State) (R : List Heap.Val) (E : List Addr) (Γ'' : RcCtx) (ρp : Impure.ValEnv)
    (ρh : Heap.ValEnv) (x : FVarId) (ty : Expr) (Kp : Impure.Post)
    (K : Impure.Trace → Heap.Val → Heap.State → Prop) (σ : Heap.State)
    : Prop :=
  ∀ t pr r σ',
    Kp t pr → r.HasTy ty → FieldsKept (Γ''.set x none) ρh σ σ'
      → SimInv S consts G Init σ₀ R E σ' Γ'' (ρp.set x pr) (ρh.set x r)
      → K t r σ'

theorem HeapOk.of_simInv (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) : ∃ H, HeapOk S σ H := by
  obtain ⟨xs, hc, -⟩ := hinv.frame.covers
  exact ⟨_, hinv.frame.heap_of_covers hc⟩

theorem SimInv.exists_free (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    : ∃ a, σ.heap a = none := by
  obtain ⟨H, hok⟩ := HeapOk.of_simInv hinv
  exact hok.exists_free

/-- A `let` of a value that is not a pointer. -/
theorem let_value
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none)
    {mode : Mode} {c : Option CtorInfo} (hd : (Γ.bind x ty mode c).DropsTo Γ'')
    (hwf : Γ''.WF)
    {hv : Heap.Val} (hrep : ValRep σ pv hv)
    (hty : pv.HasTy ty) (hhty : hv.HasTy ty) (hshape : ∀ c', c = some c' → pv.HasShape c')
    (hnp : ∀ a, hv ≠ .ptr a) (hmt : mode ≠ .token)
    (hobj : ∀ n e b, mode = .obj n e b → (b = none → 0 < n) ∧ (e = true → n = 1 ∧ b = none))
    (hb : ∀ n e ps, mode ≠ .obj n e (some ps))
    : SimInv S consts G Init σ₀ R E σ Γ'' (ρp.set x pv) (ρh.set x hv) :=
  let_pure hinv hxΓ (Weak.refl _)
    (fun _ => rfl)
    hd hwf
    (VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty hshape
      (fun a ha => absurd ha (hnp a))
      (fun _ => ModeOk.of_not_ptr hnp hmt hobj))
    (by rw [infoHandles_of_not_ptr hnp]; simp)
    (fun n e ps hm => by
      simp only at hm
      split at hm
      · exact absurd hm (hb n e ps)
      · cases hm)
    (NewAlias.of_not_ptr hnp)

/-- A `let` that allocates a fresh exclusive object. -/
theorem let_fresh
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none)
    {Γ₁ : RcCtx} (hW : Weak Γ Γ₁)
    {c : Option CtorInfo} (hd : (Γ₁.bind x ty (.obj 1 true none) c).DropsTo Γ'')
    (hwf : Γ''.WF) (ha : σ.heap a = none)
    (hok : ∀ xs,
      Covers Γ xs → x ∉ xs
        → HeapOk S σ (E ++ frameHandles Γ₁ ρh xs ++ d.children.flatMap Heap.Val.addrs))
    (hobj : ∀ v ∈ d.children, v.isObj) (hcl : d.CloOk S)
    (hch : ∀ b, Heap.Val.ptr b ∈ d.children → Footprint σ₀ R b ∨ σ.Persistent b)
    (hrep : ValRep (σ.set a ⟨1, d⟩) pv (.ptr a)) (hty : pv.HasTy ty) (hhty : (Heap.Val.ptr a).HasTy ty)
    (hshape : ∀ c', c = some c' → pv.HasShape c')
    : SimInv S consts G Init σ₀ R E (σ.set a ⟨1, d⟩) Γ'' (ρp.set x pv) (ρh.set x (.ptr a)) := by
  refine let_alloc hinv hxΓ hW ha hok hobj hcl hch hd hwf ?_ ?_ ?_
  · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) hrep hty hhty
      hshape
      (fun a' ha' => by cases ha'; exact .inl (hinv.foot.fresh ha))
      (fun _ => ?_)
    refine ⟨fun _ => by omega, fun _ => ⟨rfl, rfl, fun a' ha' => ?_⟩, fun _ _ hb => by cases hb⟩
    cases ha'
    exact ⟨d, by simp⟩
  · by_cases hpr : ty.isPossibleRef = true <;> simp [infoHandles, hpr]
  · grind

theorem KindOk.of_obj {ty : Expr} {v : Heap.Val} (hv : v.isObj = true) (hty : IsObjTy ty)
    : KindOk ty v :=
  ⟨fun _ => hty, fun _ => hv⟩

theorem KindOk.of_scalar {ty : Expr} {sv : ScalarVal} (hty : ¬ IsObjTy ty)
    : KindOk ty (.scalar sv) :=
  ⟨(fun h => by cases h), fun h => absurd h hty⟩

/-- `let x := l`. -/
theorem sim_lit
    {l : LitValue}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none)
    (hl : ScalarTy.ofExpr? ty = l.scalarTy?) (hd : (Γ.bind x ty (.obj 1 true none)).DropsTo Γ'')
    (hwf : Γ''.WF) (hwp : Kp t (Impure.Val.ofLit l)) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : σ.lit l (K t) := by
  have hty := hKp _ _ hwp
  have hv
      : ∀ sv : ScalarVal,
        l.scalarTy? = some sv.1 → Impure.Val.ofLit l = .scalar sv
          → K t (.scalar sv) σ := fun sv h hp =>
    have hhty := Heap.Val.hasTy_scalar (b := sv.2) (hl.trans h)
    hK _ _ _ _ hwp hhty (FieldsKept.refl _ _ _)
      (let_value hinv hxΓ hd hwf (.inl ⟨sv, hp, rfl⟩) hty hhty
        (fun _ h => by cases h)
        (fun _ h => by cases h)
        (by simp)
        (fun _ _ _ h => by cases h; simp)
        (by simp))
  have halloc
      : ∀ d,
        d.children = [] → d.CloOk S → (∀ a, ValRep (σ.set a ⟨1, d⟩) (Impure.Val.ofLit l) (.ptr a))
          → l.scalarTy? = none
          → σ.alloc d (K t) := fun d hdc hcl hrep hn => ⟨
    hinv.exists_free,
    fun a ha =>
      have hhty := Heap.Val.hasTy_of_valRep hty
        (KindOk.of_obj (v := .ptr a) rfl (hty.isObjTy_of_scalar_none (hl.trans hn))) (hrep a)
      hK _ _ _ _ hwp hhty (FieldsKept.alloc ha)
        (let_fresh hinv hxΓ (Weak.refl _) hd hwf ha
          (fun xs hc _ => by rw [hdc]; simpa using hinv.frame.heap_of_covers hc)
          (by simp [hdc]) hcl (by simp [hdc]) (hrep a) hty hhty
          (fun _ h => by cases h))
  ⟩
  cases l with
  | nat n =>
    show if n ≤ maxSmallNat then K t (.box n) σ else σ.alloc (.bignum n) (K t)
    by_cases hn : n ≤ maxSmallNat
    · rw [ite_eq_left hn]
      have hrep : ValRep σ (Impure.Val.ofLit (.nat n)) (.box n) :=
        .inr (by simp [ObjRep, Impure.Val.ofLit, hn])
      have hhty := Heap.Val.hasTy_of_valRep hty
        (KindOk.of_obj (v := .box n) rfl (hty.isObjTy_of_scalar_none hl)) hrep
      exact hK _ _ _ _ hwp hhty (FieldsKept.refl _ _ _)
        (let_value hinv hxΓ hd hwf hrep hty hhty
          (fun _ h => by cases h)
          (fun _ h => by cases h)
          (by simp)
          (fun _ _ _ h => by cases h; simp)
          (by simp))
    · rw [ite_eq_right hn]
      exact halloc (.bignum n) rfl trivial
        (fun a =>
          .inr (by simp only [Impure.Val.ofLit, ObjRep, hn, ↓ reduceIte]; exact ⟨a, 1, rfl, by simp⟩))
        rfl
  | str s =>
    exact halloc (.str s) rfl trivial (fun a => .inr ⟨a, 1, rfl, by simp⟩) rfl
  | byteArray v =>
    exact halloc (.sarr v.data.toList) rfl trivial (fun a => .inr ⟨a, 1, rfl, by simp⟩) rfl
  | uint8 v => exact hv _ rfl rfl
  | uint16 v => exact hv _ rfl rfl
  | uint32 v => exact hv _ rfl rfl
  | uint64 v => exact hv _ rfl rfl
  | usize v => exact hv _ rfl rfl
  | float v => exact hv _ rfl rfl
  | float32 v => exact hv _ rfl rfl

/-- `let x := ◾`. -/
theorem sim_erased
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hobj : IsObjTy ty)
    (hd : (Γ.bind x ty (.obj 1 true none)).DropsTo Γ'') (hwf : Γ''.WF) (hwp : Kp t .erased)
    (hKp : ∀ t r, Kp t r → r.HasTy ty) (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : K t .erased σ :=
  have hhty := Heap.Val.hasTy_of_valRep (σ := σ) (hKp _ _ hwp) (KindOk.of_obj rfl hobj) (.inr rfl)
  hK _ _ _ _ hwp hhty (FieldsKept.refl _ _ _)
    (let_value hinv hxΓ hd hwf (.inr rfl) (hKp _ _ hwp) hhty
      (fun _ h => by cases h)
      (fun _ h => by cases h)
      (by simp)
      (fun _ _ _ h => by cases h; simp)
      (by simp))

theorem FrameOk.facts (hF : FrameOk S σ Fp Γ ρp ρh E) (hy : Γ y = some j) (hl : j.IsLive)
    : ∃ pv hv, VarFacts σ Fp ρp ρh E y j pv hv :=
  (VarOk_ne fun h => by unfold VarInfo.IsLive at hl; rw [h] at hl; exact hl).1 (hF.vars y j hy)

theorem VarInfo.IsRef.isLive (h : j.IsRef) : j.IsLive := by grind [VarInfo.IsRef, VarInfo.IsLive]

/-- Projecting from, resetting, or checking the sharing of a variable without a pointer fails. -/
theorem FrameOk.nonPtr_wp
    (hfr : FrameOk S σ Fp Γ ρp ρh E)
    {Δ : Impure.Env} {ty : Expr} {v : LetValue .impure} {t : Impure.Trace} {K : Impure.Post} {y : FVarId}
    (hv : ((∃ i h, v = .oproj i y h) ∨ (∃ i h, v = .uproj i y h) ∨ ∃ n off h, v = .sproj n off y h)
      ∨ (∃ n h, v = .reset n y h) ∨ ∃ h, v = .isShared y h)
    (hy : Γ y = some j)
    (hn : j.NonPtr) (hw : Impure.LetValue.wp S Δ ρp ty v t K)
    : False := by
  obtain ⟨pv, hv', hf⟩ := hfr.facts hy (by simp [VarInfo.IsLive, hn.1])
  exact Impure.LetValue.wp_nonPtr hv hw fun pv' hpv' => by
    rw [hf.hp] at hpv'; cases hpv'; exact hf.nonPtr hn

theorem VarFacts.not_ignored_of_ref
    {hv : Heap.Val} (hf : VarFacts σ Fp ρp ρh E y j pv hv) (hr : j.IsRef)
    : ¬ IsIgnoredTy j.ty := by
  intro hig
  have := hf.ign hig
  unfold VarInfo.IsRef at hr
  rw [this] at hr
  exact hr

/-- `let x := uproj i y`. -/
theorem sim_uproj
    {i : Nat} {h}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none)
    (hty : ScalarTy.ofExpr? ty = some .usize) (hy : Γ y = some j) (hj : j.IsRef ∨ j.NonPtr)
    (hd : (Γ.bind x ty .nonref).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.uproj i y h) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.uproj i y h) t σ K := by
  replace hj :=
    hj.resolve_right fun hn => hinv.frame.nonPtr_wp (.inl (.inr (.inl ⟨i, h, rfl⟩))) hy hn hwp
  obtain ⟨pv, hv, hf⟩ := hinv.frame.facts hy hj.isLive
  have hrep := hf.rep
  simp only [Impure.LetValue.wp, hf.hp, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
      exists_eq_left']
    at hwp
  obtain ⟨r, hg, hwp⟩ := hwp
  obtain ⟨pc, u, rfl, hle, hu, rfl⟩ := Impure.Val.getUSize?_eq_some hg
  have hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by
    rintro ⟨-, h, -⟩; simp [h] at hu
  obtain ⟨a, rc, c, rfl, ha, -, hobjs, hus, -⟩ :=
    (hrep.objRep (by
      rcases hrep with ⟨sv, h, -⟩ | h
      · cases h
      · obtain ⟨a, -, -, rfl, -⟩ := ObjRep.ctor_ptr h hne; rfl)).ctor_ptr hne
  have hlen := hobjs.length
  have hcu : c.getUSize? i = some u := by
    simp only [Heap.Ctor.getUSize?, ← hlen, hle, ↓ reduceIte, hus.2 _ u hu]
  simp only [Heap.LetValue.wp, hf.hh, Heap.State.ctorOf?_ptr ha, hcu, Option.Holds_bind,
    Option.some.injEq, exists_eq_left']
  exact hK _ _ _ _ hwp (Heap.Val.hasTy_scalar hty) (FieldsKept.refl _ _ _)
    (let_value hinv hxΓ hd hwf (.inl ⟨_, rfl, rfl⟩) (hKp _ _ hwp) (Heap.Val.hasTy_scalar hty)
      (fun _ h => by cases h)
      (fun _ h => by cases h)
      (by simp)
      (fun _ _ _ h => by cases h)
      (by simp))

/-- `let x := sproj n off y`. -/
theorem sim_sproj
    {n off : Nat} {h}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (_hty : ¬ IsObjTy ty)
    (hy : Γ y = some j) (hj : j.IsRef ∨ j.NonPtr) (hd : (Γ.bind x ty .nonref).DropsTo Γ'')
    (hwf : Γ''.WF) (hwp : Impure.LetValue.wp S Δp ρp ty (.sproj n off y h) t Kp)
    (hKp : ∀ t r, Kp t r → r.HasTy ty) (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.sproj n off y h) t σ K := by
  replace hj :=
    hj.resolve_right fun hn => hinv.frame.nonPtr_wp (.inl (.inr (.inr ⟨n, off, h, rfl⟩))) hy hn hwp
  obtain ⟨pv, hv, hf⟩ := hinv.frame.facts hy hj.isLive
  have hrep := hf.rep
  simp only [Impure.LetValue.wp, hf.hp, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
      exists_eq_left']
    at hwp
  obtain ⟨st, ht, r, hg, hwp⟩ := hwp
  obtain ⟨pc, b, rfl, hn, hb, rfl⟩ := Impure.Val.getScalar?_eq_some hg
  have hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by
    intro hnull
    rcases hrep with ⟨sv, h, -⟩ | h
    · cases h
    · simp only [ObjRep.ctor_def, hnull, and_self, ↓ reduceIte] at h
      rw [h.2] at hb
      simp [ScalarArea.read?, ScalarArea.empty] at hb
  have hobj : ObjRep σ (.ctor pc) hv := by
    rcases hrep with ⟨sv, h, -⟩ | h
    · cases h
    · exact h
  obtain ⟨a, rc, c, rfl, ha, -, hobjs, hus, hsc⟩ := hobj.ctor_ptr hne
  have hcs : c.getScalar? n off st = some (.scalar ⟨st, b⟩) := by
    simp only [Heap.Ctor.getScalar?, ← hobjs.length, ← hus.1, ← hn, ↓ reduceIte, hsc.2 off st b hb,
      Option.map_some]
  simp only [Heap.LetValue.wp, hf.hh, ht, Heap.State.ctorOf?_ptr ha, hcs, Option.Holds_bind,
    Option.some.injEq, exists_eq_left']
  exact hK _ _ _ _ hwp (Heap.Val.hasTy_scalar ht) (FieldsKept.refl _ _ _)
    (let_value hinv hxΓ hd hwf (.inl ⟨_, rfl, rfl⟩) (hKp _ _ hwp) (Heap.Val.hasTy_scalar ht)
      (fun _ h => by cases h)
      (fun _ h => by cases h)
      (by simp)
      (fun _ _ _ h => by cases h)
      (by simp))

/-- `let x := unbox y`. -/
theorem sim_unbox
    {h}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hty : ¬ IsObjTy ty)
    (hy : Γ y = some j) (hl : j.IsLive) (hj : j.IsObj) (hd : (Γ.bind x ty .nonref).DropsTo Γ'')
    (hwf : Γ''.WF) (hwp : Impure.LetValue.wp S Δp ρp ty (.unbox y h) t Kp)
    (hKp : ∀ t r, Kp t r → r.HasTy ty) (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.unbox y h) t σ K := by
  obtain ⟨pv, hv, hf⟩ := hinv.frame.facts hy hl
  have hrep := hf.rep
  simp only [Impure.LetValue.wp, hf.hp, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
      exists_eq_left']
    at hwp
  have hpt := hKp _ _ hwp
  obtain ⟨st, ht⟩ := hpt.scalar_of_not_isObjTy hty
  obtain ⟨b, rfl⟩ := Impure.Val.HasTy.scalar ht hpt
  have hobj := hrep.objRep (hf.hty.kindOk.2 hj.isObjTy)
  simp only [Heap.LetValue.wp, hf.hh, ht, Heap.State.unboxScalar?_of_boxRep hobj, Option.Holds_bind,
    Option.some.injEq, exists_eq_left']
  exact hK _ _ _ _ hwp (Heap.Val.hasTy_scalar ht) (FieldsKept.refl _ _ _)
    (let_value hinv hxΓ hd hwf (.inl ⟨_, rfl, rfl⟩) hpt (Heap.Val.hasTy_scalar ht)
      (fun _ h => by cases h)
      (fun _ h => by cases h)
      (by simp)
      (fun _ _ _ h => by cases h)
      (by simp))

/-- The object of an exclusive variable or a token has count one and is held by it. -/
theorem FrameOk.excl_obj
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {z : FVarId} {jz : VarInfo} {b : Addr}
    (hz : Γ z = some jz) (hex : jz.IsExcl ∨ jz.mode = .token) (hb : ρh z = some (.ptr b))
    : (∃ d, σ.heap b = some ⟨1, d⟩) ∧ b ∈ varHandles Γ ρh z := by
  rcases hex with ⟨n, bk, hm⟩ | hm
  · obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by rw [hm]; simp)).1 (hF.vars z jz hz)
    have := hf.mode
    rw [hm] at this
    obtain ⟨hn, -, hrc⟩ := this.2.1 rfl
    rw [hf.hh] at hb
    cases hb
    refine ⟨hrc b rfl, ?_⟩
    rw [varHandles_of_eq hz hf.hh]
    simp [infoHandles, hm, hn]
  · obtain ⟨c, hv, -, hh, -, hu⟩ := (VarOk_token hm).1 (hF.vars z jz hz)
    rw [hb] at hh
    cases hh
    refine ⟨(hu b rfl).1, ?_⟩
    rw [varHandles_of_eq hz hb]
    simp [infoHandles, hm]

/-- No object with count one held by the frame is a child of a protected object. -/
theorem HeapOk.not_child_of_prot
    {L : List Addr} (hok : HeapOk S σ L)
    {b : Addr} {o : Heap.Obj}
    (hp : σ.Prot L a) (ha : σ.heap a = some o) (hb : b ∈ L) (hb1 : σ.heap b = some ⟨1, d⟩)
    (hc : Heap.Val.ptr b ∈ o.data.children)
    : False := by
  by_cases h0 : o.rc = 0
  · obtain ⟨d', hd'⟩ := hok.persistent a o b ha h0 hc
    rw [hb1] at hd'
    cases hd'
  · rcases hp with hp | hl
    · exact hp.ne_rc_pos ha h0
    · exact (hok.unique hb hb1).2 a o _ ha (by omega) hl hc rfl

theorem boxedRep_set (σ : Heap.State) (a : Addr) (sv : ScalarVal)
    : BoxedRep (σ.set a ⟨1, .ctor ⟨0, [], [], (ScalarArea.empty sv.1.bytes).write 0 sv⟩⟩) sv
      (.ptr a) := ⟨
  ⟨0, [], [], (ScalarArea.empty sv.1.bytes).write 0 sv⟩,
  ⟨a, 1, rfl, by simp⟩,
  rfl,
  rfl,
  rfl,
  rfl,
  by rcases sv with ⟨t, v⟩; simp [ScalarArea.read?, ScalarArea.write]
⟩

/-- `let x := box y`. -/
theorem sim_box
    {ty' : Expr} {h}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hty : IsObjTy ty)
    (hty' : ¬ IsObjTy ty') (hy : Γ y = some j) (hl : j.IsLive) (hj : j.ty = ty')
    (hd : (Γ.bind x ty (.obj 1 true none)).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.box ty' y h) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.box ty' y h) t σ K := by
  obtain ⟨pv, hv, hf⟩ := hinv.frame.facts hy hl
  have hig : ¬ IsIgnoredTy j.ty := fun hi => hty' (hj ▸ hi.isObjTy)
  have hrep := hf.rep
  simp only [Impure.LetValue.wp, hf.hp, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
      exists_eq_left']
    at hwp
  simp only [Heap.LetValue.wp, hf.hh]
  obtain ⟨st, ht⟩ := (hj ▸ hf.ty).scalar_of_not_isObjTy hty'
  obtain ⟨b, rfl⟩ := Impure.Val.HasTy.scalar (hj ▸ ht) hf.ty
  have hhv : hv = .scalar ⟨st, b⟩ := by
    cases hv with
    | scalar sv => have := hrep.eq_of_scalar; cases this; rfl
    | _ => have := hf.hty.kindOk.1 rfl; rw [hj] at this; exact absurd this hty'
  subst hhv
  simp only [ht, Option.Holds_bind, Option.Holds_some, Option.some.injEq, exists_eq_left', true_and]
  have hpt := hKp _ _ hwp
  have hval : ∀ n : Nat, BoxRep σ ⟨st, b⟩ (.box n) → K t (.box n) σ := fun n hb =>
    have hhty := Heap.Val.hasTy_of_valRep hpt (KindOk.of_obj rfl hty) (.inr hb)
    hK _ _ _ _ hwp hhty (FieldsKept.refl _ _ _)
      (let_value hinv hxΓ hd hwf (.inr hb) hpt hhty
        (fun _ h => by cases h)
        (fun _ h => by cases h)
        (by simp)
        (fun _ _ _ h => by cases h; simp)
        (by simp))
  have halloc
      : ∀ c : Heap.Ctor,
        c.objs = [] → (∀ a, BoxRep (σ.set a ⟨1, .ctor c⟩) ⟨st, b⟩ (.ptr a))
          → σ.alloc (.ctor c) (K t) := fun c hc hb => ⟨
    hinv.exists_free,
    fun a ha =>
      have hhty := Heap.Val.hasTy_of_valRep hpt (KindOk.of_obj rfl hty) (.inr (hb a))
      hK _ _ _ _ hwp hhty (FieldsKept.alloc ha)
        (let_fresh hinv hxΓ (Weak.refl _) hd hwf ha
          (fun xs hc' _ => by simpa [Heap.ObjData.children, hc] using hinv.frame.heap_of_covers hc')
          (by simp [Heap.ObjData.children, hc]) trivial (by simp [Heap.ObjData.children, hc])
          (.inr (hb a)) hpt hhty
          (fun _ h => by cases h))
  ⟩
  cases st with
  | uint8 => exact hval _ rfl
  | uint16 => exact hval _ rfl
  | uint32 =>
    simp only [Heap.State.boxScalar]
    by_cases h64 : System.Platform.numBits = 64
    · simp only [h64, ↓ reduceIte]; exact hval _ (by simp [BoxRep, h64])
    · simp only [h64, ↓ reduceIte]
      exact halloc _ rfl fun a => by
        simp only [BoxRep, h64, ↓ reduceIte]
        rw [show (4 : Nat) = ScalarTy.uint32.bytes from by decide]
        exact boxedRep_set σ a ⟨.uint32, b⟩
  | usize => exact halloc _ rfl fun a => ⟨a, 1, rfl, by simp⟩
  | uint64 => exact halloc _ rfl fun a => boxedRep_set σ a ⟨.uint64, b⟩
  | float => exact halloc _ rfl fun a => boxedRep_set σ a ⟨.float, b⟩
  | float32 => exact halloc _ rfl fun a => boxedRep_set σ a ⟨.float32, b⟩

/-- `let x := oproj i y`. -/
theorem sim_oproj
    {i : Nat} {h}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hty : IsObjTy ty)
    (hy : Γ y = some j) (hj : j.IsRef) (hd : (Γ.bind x ty (.obj 0 false (some [y]))).DropsTo Γ'')
    (hwf : Γ''.WF) (hwp : Impure.LetValue.wp S Δp ρp ty (.oproj i y h) t Kp)
    (hKp : ∀ t r, Kp t r → r.HasTy ty) (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.oproj i y h) t σ K := by
  obtain ⟨pv, hv, hf⟩ := hinv.frame.facts hy hj.isLive
  have hig := hf.not_ignored_of_ref hj
  have hrep := hf.rep
  simp only [Impure.LetValue.wp, hf.hp, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
      exists_eq_left']
    at hwp
  obtain ⟨rp, hg, hwp⟩ := hwp
  obtain ⟨pc, rfl, hi⟩ := Impure.Val.getObj?_eq_some hg
  have hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by
    rintro ⟨h, -⟩; simp [h] at hi
  have hobj : ObjRep σ (.ctor pc) hv := by
    rcases hrep with ⟨sv, h, -⟩ | h
    · cases h
    · exact h
  obtain ⟨a, rc, c, rfl, ha, -, hobjs, -, -⟩ := hobj.ctor_ptr hne
  obtain ⟨rh, hrh, hrepr⟩ := hobjs.get hi
  simp only [Heap.LetValue.wp, hf.hh, Heap.State.ctorOf?_ptr ha, hrh, Option.Holds_bind,
    Option.some.injEq, exists_eq_left']
  obtain ⟨xs, hc, -⟩ := hinv.frame.covers
  have hok := hinv.frame.heap_of_covers hc
  have hmode : j.mode ≠ .nonref := fun hm => by unfold VarInfo.IsRef at hj; rw [hm] at hj; exact hj
  have hprot := hinv.frame.prot hc hy hmode hf.hh
  have hmem : rh ∈ (Heap.ObjData.ctor c).children := List.mem_of_getElem? hrh
  have hch :=
    hok.children a _ rh ha
      (by
        rcases hprot with hp | hl
        · exact .inr (hp.rc ha)
        · exact .inl hl)
      hmem
  have hreach : ∀ b, rh = .ptr b → σ.Reaches (.ptr a) b := fun b hb => by
    subst hb
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hch.2 b rfl)
    exact .child ha hmem (.refl ho)
  have hfpa : Footprint σ₀ R a ∨ σ.Persistent a := (hf.fp) a rfl
  have hpt := hKp _ _ hwp
  have hhty := Heap.Val.hasTy_of_valRep hpt (KindOk.of_obj hch.1 hty) (.inr hrepr)
  refine hK _ _ _ _ hwp hhty (FieldsKept.refl _ _ _)
    (let_pure hinv hxΓ (Weak.refl _) (fun _ => rfl) hd hwf ?_ ?_ ?_ ?_)
  · refine VarOk.ofBind (Impure.ValEnv.set_same _ _ _) (Heap.ValEnv.set_same _ _ _) (.inr hrepr) hpt
      hhty
      (fun _ h => by cases h)
      (fun b hb => hinv.foot.reaches hok hfpa (hreach b hb))
      fun _ => ?_
    refine ⟨(fun h => by cases h), (fun h => by cases h), fun ps b hps hb => ?_⟩
    cases hps
    have hyx : y ≠ x := by rintro rfl; rw [hxΓ] at hy; cases hy
    exact .inr ⟨y, by simp, a, by rw [Heap.ValEnv.set_ne _ _ hyx, hf.hh], hreach b hb⟩
  · intro a ha
    exfalso
    by_cases hpr : ty.isPossibleRef = true <;> cases rh <;> simp [infoHandles, hpr] at ha
  · grind
  · refine ⟨fun hex => ?_, fun _ b hb z jz hz hex hzb => ?_⟩
    · grind [VarInfo.IsExcl]
    · subst hb
      obtain ⟨⟨d, hd1⟩, hzh⟩ := hinv.frame.excl_obj hz hex hzb
      exact hok.not_child_of_prot hprot ha
        (List.mem_append_right _ (mem_frameHandles (hc.2 z (by simp [hz])) hzh)) hd1 hmem

end

end Lean.Compiler.LCNF.Sem
