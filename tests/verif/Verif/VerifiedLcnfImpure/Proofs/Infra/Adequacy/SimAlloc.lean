module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Args
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Simulation of the allocating `let` instructions with arguments: constructors and partial
applications.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ₁ Γ'' : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv} {x : FVarId} {ty : Expr} {t : Impure.Trace} {Kp : Impure.Post}
  {K : Impure.Trace → Heap.Val → Heap.State → Prop}

/-- Consuming object arguments in the frame. -/
theorem consumeArgs_frame
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    {as : List (Arg .impure)} (hcons : Γ.consumeArgs as = some Γ₁) (hobj : ∀ a ∈ as, Γ.ArgObj a)
    {vs : List Heap.Val} (hvs : as.mapM ρh.evalArg = some vs)
    : Weak Γ Γ₁
      ∧ ∀ xs,
        Covers Γ xs → HeapOk S σ (E ++ frameHandles Γ₁ ρh xs ++ vs.flatMap Heap.Val.addrs) := by
  obtain ⟨xs₀, hc₀, -⟩ := hinv.frame.covers
  refine ⟨
    (consumeArgs_heap hcons hinv.frame.valsOk (ArgsObjIn.of_argObj hobj) hvs hc₀ (M := [])
      (by simpa using hinv.frame.heap_of_covers hc₀)).2,
    fun xs hc => ?_
  ⟩
  have :=
    (consumeArgs_heap hcons hinv.frame.valsOk (ArgsObjIn.of_argObj hobj) hvs hc (M := [])
      (by simpa using hinv.frame.heap_of_covers hc)).1
  simpa using this

/-- `let x := ctor info as`. -/
theorem sim_ctor
    {Δp : Impure.Env} {Δ : Heap.Env} {info : CtorInfo} {as : Array (Arg .impure)} {h}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hty : IsObjTy ty)
    (hobj : ∀ a ∈ as.toList, Γ.ArgObj a) (hcidx : info.isRef → info.cidx ≤ maxCtorTag)
    (hsize : info.size ≤ maxCtorNumObjs)
    (hcons : Γ.consumeArgs as.toList = some Γ₁)
    (hd : (Γ₁.bind x ty (.obj 1 true none) (some info)).DropsTo Γ'') (hwf : Γ''.WF)
    (hwp : Impure.LetValue.wp S Δp ρp ty (.ctor info as h) t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.ctor info as h) t σ K := by
  simp only [Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hwp
  obtain ⟨pvs, hpv, r, hr, hwp⟩ := hwp
  unfold Impure.Val.mkCtor at hr
  split at hr
  case isFalse => cases hr
  rename_i hcond
  have hlen := hcond.1
  simp only [Option.some.injEq] at hr
  subst hr
  obtain ⟨vs, hvs, hrel⟩ := evalArgs_facts hinv.frame (consumeArgs_live hcons) hpv
  obtain ⟨hreps, hvobj, hvfp⟩ := hrel.objs hobj
  have hvlen : vs.length = pvs.length := by have := hrel.length; omega
  have hpt := hKp _ _ hwp
  have hsh : Impure.Val.HasShape info
      (.ctor ⟨info.cidx, pvs, List.replicate info.usize none, .empty info.ssize⟩) := by
    simp [Impure.Val.HasShape, hlen, ScalarArea.WF.empty]
  have hev : ρh.evalArgs as = some vs := hvs
  simp only [Heap.LetValue.wp, hev, Option.Holds_bind, Option.some.injEq, exists_eq_left']
  split
  · rename_i hnull
    have hpvs : pvs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpvs
    have hvs' : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hvlen)
    subst hvs'
    have has : as.toList = [] := by
      have := hrel.length; exact List.eq_nil_of_length_eq_zero (by simp_all)
    rw [has] at hcons
    simp only [RcCtx.consumeArgs, Option.some.injEq] at hcons
    subst hcons
    have hrep : ValRep σ (.ctor ⟨info.cidx, [], List.replicate info.usize none, .empty info.ssize⟩)
        (.box info.cidx) := .inr (by simp [ObjRep, hnull])
    have hhty := Heap.Val.hasTy_of_valRep hpt (KindOk.of_obj rfl hty) hrep
    refine ⟨
      rfl,
      hK _ _ _ _ hwp hhty (FieldsKept.refl _ _ _)
        (let_value hinv hxΓ hd hwf hrep hpt hhty
          (fun c hc => by cases hc; exact hsh)
          (fun _ h => by cases h)
          (by simp)
          (fun _ _ _ h => by cases h; simp)
          (by simp))
    ⟩
  · rename_i hnull
    obtain ⟨hW, hok⟩ := consumeArgs_frame hinv hcons hobj hvs
    have hne : ¬(pvs = [] ∧ List.replicate info.usize (none : Option USizeVal) = []
        ∧ (ScalarArea.empty info.ssize).size = 0) := by
      rintro ⟨h1, h2, h3⟩
      exact hnull ⟨by rw [← hlen, h1]; rfl, by simpa using h2, h3⟩
    refine ⟨
      by omega,
      List.all_eq_true.2 hvobj,
      by omega,
      hcidx (by simp only [CtorInfo.isRef]; grind),
      hinv.exists_free,
      fun a ha =>
        have hrep : ValRep (σ.set a ⟨1, .ctor (.ofInfo info vs)⟩)
            (.ctor ⟨info.cidx, pvs, List.replicate info.usize none, .empty info.ssize⟩) (.ptr a) := by
          refine .inr ?_
          simp only [ObjRep, hne, ↓ reduceIte]
          refine ⟨
            Heap.Ctor.ofInfo info vs,
            ⟨a, 1, rfl, by simp⟩,
            rfl,
            ObjsRep.frame_fresh ha hreps,
            ⟨rfl, fun i u h => by simp [List.getElem?_replicate] at h⟩,
            rfl,
            fun _ _ _ h => ?_
          ⟩
          simp [ScalarArea.read?, ScalarArea.empty] at h
        have hhty := Heap.Val.hasTy_of_valRep hpt (KindOk.of_obj rfl hty) hrep
        hK _ _ _ _ hwp hhty (FieldsKept.alloc ha)
          (let_fresh (d := .ctor (.ofInfo info vs)) hinv hxΓ hW hd hwf ha
            (fun xs hc _ => hok xs hc)
            (fun v hv => hvobj v hv)
            trivial
            (fun b hb => hvfp _ hb b rfl)
            hrep hpt hhty
            (fun c hc => by cases hc; exact hsh))
    ⟩

/-- `let x := pap f as`. -/
theorem sim_pap
    {Δp : Impure.Env} {Δ : Heap.Env} {f : Name} {as : Array (Arg .impure)} {h}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none) (hty : IsObjTy ty)
    (hconv : S.BoxedConv f) (hobj : ∀ a ∈ as.toList, Γ.ArgObj a)
    (hcons : Γ.consumeArgs as.toList = some Γ₁) (hd : (Γ₁.bind x ty (.obj 1 true none)).DropsTo Γ'')
    (hwf : Γ''.WF) (hwp : Impure.LetValue.wp S Δp ρp ty (.pap f as h) t Kp)
    (hKp : ∀ t r, Kp t r → r.HasTy ty) (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S Δ ρh ty (.pap f as h) t σ K := by
  simp only [Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hwp
  obtain ⟨n, har, pvs, hpv, hlt, hwp⟩ := hwp
  obtain ⟨vs, hvs, hrel⟩ := evalArgs_facts hinv.frame (consumeArgs_live hcons) hpv
  obtain ⟨hreps, hvobj, hvfp⟩ := hrel.objs hobj
  have hvlen : vs.length = pvs.length := by have := hrel.length; omega
  have hev : ρh.evalArgs as = some vs := hvs
  simp only [Heap.LetValue.wp, har, hev, Option.Holds_bind, Option.some.injEq, exists_eq_left']
  obtain ⟨hW, hok⟩ := consumeArgs_frame hinv hcons hobj hvs
  have hcl : (Heap.ObjData.clo f n vs).CloOk S := by
    obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 har
    exact ⟨(hconv.2 ps hps (by omega)).1, hconv.1⟩
  refine ⟨
    by omega,
    List.all_eq_true.2 hvobj,
    hinv.exists_free,
    fun a ha =>
      have hrep : ValRep (σ.set a ⟨1, .clo f n vs⟩) (.clo f n pvs) (.ptr a) :=
        .inr ⟨vs, ⟨a, 1, rfl, by simp⟩, ObjsRep.frame_fresh ha hreps⟩
      have hhty := Heap.Val.hasTy_of_valRep (hKp _ _ hwp) (KindOk.of_obj rfl hty) hrep
      hK _ _ _ _ hwp hhty (FieldsKept.alloc ha)
        (let_fresh (d := .clo f n vs) hinv hxΓ hW hd hwf ha
          (fun xs hc _ => hok xs hc)
          (fun v hv => hvobj v hv)
          hcl
          (fun b hb => hvfp _ hb b rfl)
          hrep (hKp _ _ hwp) hhty
          (fun _ h => by cases h))
  ⟩

end

end Lean.Compiler.LCNF.Sem
