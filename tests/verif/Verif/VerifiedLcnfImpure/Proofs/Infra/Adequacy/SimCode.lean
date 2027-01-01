module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimCall
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The steps of `return`, `inc`, and `dec` in the simulation. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Heap (DecRef DecAll DecRefN)

theorem varHandles_set_same' (Γ : RcCtx) (ρh : Heap.ValEnv) (x : FVarId) (i : VarInfo)
    : varHandles (Γ.set x (some i)) ρh x
      = match ρh x with
        | some v => infoHandles i v
        | none => [] := by
  rcases i with ⟨m, ty, c⟩
  simp only [varHandles, RcCtx.set_same]
  cases ρh x with
  | none => cases m <;> rfl
  | some v => cases m <;> cases v <;> rfl

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}
  {retTy : Expr}

variable
  {Γ : RcCtx} {x : FVarId} {i : VarInfo} {σ : Heap.State} {Fp : Addr → Prop} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv} {E : List Addr} {n : Nat}

theorem frameHandles_of_noOwned (h : Γ.NoOwned) (ρh : Heap.ValEnv)
    : ∀ xs : List FVarId, frameHandles Γ ρh xs = []
  | [] => rfl
  | y :: ys => by
    rw [frameHandles_cons, frameHandles_of_noOwned h ρh ys, List.append_nil]
    cases hy : Γ y with
    | none => simp [varHandles, hy]
    | some i =>
      have := h y i hy
      rcases i with ⟨m, ty, c⟩
      simp only [varHandles, hy]
      cases m <;> simp only at this <;> rcases ρh y with _ | (_ | _ | _) <;> simp_all

/-- `return x`: the step, turning `Impure.Code.Wp` into `Heap.Code.Wp` given `RetOk`. -/
theorem ret_step
    {rl? : Option ResultLayout}
    {Γ₁ : RcCtx} {Jp : Impure.JEnv} {Jh : Heap.JEnv} {σ₀ : Heap.State} {R : List Heap.Val}
    {t : Impure.Trace} {Qp : Impure.Post} {Qh : Heap.Post}
    (hx : Γ x = some i) (hk : IsObjTy i.ty ↔ IsObjTy retTy) (hcons : Γ.consume x = some Γ₁)
    (hno : Γ₁.NoOwned)
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hret : RetOk S consts G Init retTy rl? Qp Qh E σ₀ R)
    (hwp : Impure.Code.Wp S Δp Jp ρp t Qp (.return x))
    : Heap.Code.Wp S (Heap.ofImpure S consts G Init Δp) rl? Jh ρh t Qh (.return x) σ := by
  obtain ⟨i', hi', ht, -, hnp, hobj⟩ := consumeN_spec hcons
  rw [hx] at hi'
  cases hi'
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hinv.frame.vars x i hx)
  simp only [impureWp_unfold, hf.hp] at hwp
  simp only [heapWp_unfold, hf.hh]
  obtain ⟨xs, hc, -⟩ := hinv.frame.covers
  have hok := hinv.frame.heap_of_covers hc
  have hperm := consumeN_handles hcons ρh hc.1 (hc.2 x (by simp [hx]))
  rw [frameHandles_of_noOwned hno, List.nil_append] at hperm
  have hok' : HeapOk S σ (E ++ consumedH Γ ρh x 1) := hok.perm (List.Perm.append_left _ hperm)
  cases rl? with
  | none =>
    simp only [Heap.Return]
    refine hret.2 _ pv (.single hv) σ hwp hf.rep ⟨hv, rfl, hf.hty.kindOk.trans hk⟩ ?_ ?_
      hinv.pres hinv.foot hinv.glob
    · by_cases hpr : retTy.isPossibleRef = true
      · cases hv with
        | ptr a =>
          simp only [resHandles, hpr, ↓ reduceIte, Heap.Val.addrs]
          have hmode := hf.mode
          rcases i with ⟨m, ty, c⟩
          cases m with
          | obj n e b => simpa [consumedH, hx, hf.hh] using hok'
          | persistent =>
            simp only [consumedH, hx, hf.hh, List.append_nil] at hok'
            exact hok'.add_persistent' (hmode a rfl)
          | nonref => exact absurd rfl (hmode a)
          | token => exact absurd rfl ht
        | _ => simpa [resHandles, hpr, Heap.Val.addrs] using hok'.of_append
      · simpa [resHandles, hpr] using hok'.of_append
    · intro a ha _
      cases hv with
      | ptr b =>
        simp only [Heap.RetVal.addrs, Heap.Val.addrs, List.mem_singleton] at ha
        subst ha
        exact hf.fp a rfl
      | _ => simp [Heap.RetVal.addrs, Heap.Val.addrs] at ha
  | some rl =>
    have hpr_rl := hret.1 t pv hwp rl rfl
    obtain ⟨pc, rfl, hpc_tag, hpc_ne, hpc_len, hpc_us, hpc_sc⟩ :=
      Impure.Val.hasResultLayout_iff.1 hpr_rl
    have hpc_not_null : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := fun h => hpc_ne h.1
    have hobj_rep : ObjRep σ (.ctor pc) hv := by
      rcases hf.rep with ⟨sv, h, -⟩ | h
      · cases h
      · exact h
    obtain ⟨a, rc, c, rfl, ha, hc_tag, hobjs_rep, hus_ref, hsc_ref⟩ :=
      hobj_rep.ctor_ptr hpc_not_null
    have hc_len : c.objs.length = rl.numObjs := by rw [← hobjs_rep.length, hpc_len]
    have hc_ne : c.objs ≠ [] := fun h => hpc_ne (List.eq_nil_of_length_eq_zero (by rw [hobjs_rep.length, h]; rfl))
    have hc_tag_le : c.tag ≤ maxCtorTag := hc_tag ▸ hpc_tag
    have hc_us : c.usizes = [] := List.eq_nil_of_length_eq_zero (by rw [← hus_ref.1, hpc_us]; rfl)
    have hc_sc_size : c.scalars.size = 0 := by rw [← hsc_ref.1, hpc_sc]; rfl
    have hok_a : HeapOk S σ (E ++ [a]) := by
      have hmode := hf.mode
      rcases i with ⟨m, ty, c'⟩
      cases m with
      | obj n e b => simpa [consumedH, hx, hf.hh] using hok'
      | persistent =>
        simp only [consumedH, hx, hf.hh, List.append_nil] at hok'
        exact hok'.add_persistent' (hmode a rfl)
      | nonref => exact absurd rfl (hmode a)
      | token => exact absurd rfl ht
    have hla : σ.LiveFrom (E ++ [a]) a := .of_mem (by simp) ha
    have hch : ∀ w ∈ c.objs, w.isObj = true ∧ ∀ b, w = .ptr b → σ.Reaches (.ptr a) b := by
      intro w hw
      obtain ⟨hwo, hws⟩ := hok_a.children a _ w ha (.inl hla) hw
      refine ⟨hwo, fun b hb => ?_⟩
      obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.1 (hws b hb)
      exact .child ha (hb ▸ hw) (.refl hob)
    have hprot_objs : ∀ w ∈ c.objs, w.isObj ∧ ∀ b, w = .ptr b → σ.Prot (E ++ [a]) b :=
      fun w hw => ⟨(hch w hw).1, fun b hb => .inr ⟨a, by simp, (hch w hw).2 b hb⟩⟩
    obtain ⟨σ₁, hinc, hok₁, hpres₁, -⟩ := hok_a.incAll hprot_objs
    have hfp_objs : ∀ w ∈ c.objs, ∀ b, w = .ptr b → Footprint σ₀ R b ∨ σ.Persistent b :=
      fun w hw b hb => hinv.foot.reaches hok_a (hf.fp a rfl) ((hch w hw).2 b hb)
    have hfoot₁ : FootOk σ₀ σ₁ R := hinv.foot.incAll hfp_objs hinc
    have hok₁' : HeapOk S σ₁ ((E ++ c.objs.flatMap Heap.Val.addrs) ++ [a]) :=
      hok₁.perm (by
        simp only [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm)
    obtain ⟨σ', hdec⟩ := DecRef.exists hok₁'
    obtain ⟨hok₂, hpres₂, -⟩ := DecRef.spec hok₁' hdec
    have hfp_a₁ : Footprint σ₀ R a ∨ σ₁.Persistent a :=
      (hf.fp a rfl).imp_right fun ⟨d, hd⟩ => ⟨d, hpres₁.2.1 a d hd⟩
    have hfoot₂ : FootOk σ₀ σ' R := hfoot₁.decRef hok₁' hfp_a₁ hdec
    have hpres_tot : Preserve σ σ' E :=
      (hpres₁.mono fun _ h => List.mem_append_left _ h).trans
        (hpres₂.mono fun _ h => List.mem_append_left _ h)
    have hobjs_rep₁ : ObjsRep σ₁ pc.objs c.objs :=
      ObjsRep.frame pc.objs c.objs hobjs_rep fun _ _ b ob _ hb =>
        (Heap.State.incAll?_changes hinc).2 b ob hb
    have hobjs_rep₂ : ObjsRep σ' pc.objs c.objs := by
      refine ObjsRep.frame pc.objs c.objs hobjs_rep₁ fun w hw => ?_
      cases w with
      | ptr b =>
        have hbmem : b ∈ E ++ c.objs.flatMap Heap.Val.addrs :=
          List.mem_append_right _ (Heap.Val.mem_flatMap_addrs.2 hw)
        exact Preserve.keeps hok₁'.of_append hpres₂
          (.of_mem hbmem (hok₁'.of_append.handles b hbmem))
      | _ => exact Heap.State.Keeps.of_not_ptr (by simp)
    let rv : Heap.RetVal := .multi (c.objs ++ [.scalar ⟨.uint8, BitVec.ofNat _ c.tag⟩])
    have htag_lt : c.tag < 2 ^ ScalarTy.uint8.width := by
      simp only [ScalarTy.width]; unfold maxCtorTag at hc_tag_le; omega
    have htag_toNat : (BitVec.ofNat ScalarTy.uint8.width c.tag).toNat = c.tag := by
      simp [Nat.mod_eq_of_lt htag_lt]
    have hunpack : rv.UnpackMulti = some (c.objs, c.tag) :=
      Heap.RetVal.UnpackMulti_eq_some.2
        ⟨BitVec.ofNat _ c.tag, rfl, hc_ne, htag_toNat, hc_tag_le,
          List.all_eq_true.2 fun w hw => (hch w hw).1⟩
    have haddrs : rv.addrs = c.objs.flatMap Heap.Val.addrs := by
      simp [rv, Heap.RetVal.addrs, Heap.Val.addrs]
    simp only [Heap.Return, Heap.State.ctorOf?_ptr ha, hc_len, ne_eq, hc_ne, not_false_eq_true,
      hc_tag_le, hc_us, hc_sc_size, and_self, ↓reduceIte, hinc, Option.Holds_bind,
      Option.Holds_some, Option.some.injEq, exists_eq_left']
    refine ⟨σ', hdec, hret.2 t (.ctor pc) rv σ' hwp
      ⟨c.objs, c.tag, pc, hunpack, rfl, hc_tag.symm, hpc_us, hpc_sc, hobjs_rep₂⟩
      ⟨c.objs, c.tag, hunpack, hc_len⟩
      (by simpa [rv, haddrs] using hok₂)
      (fun b hb _ => ?_)
      (hinv.pres.trans hpres_tot) hfoot₂ (hinv.glob.preserve hok_a.of_append hpres_tot)⟩
    rw [haddrs] at hb
    have hmem := Heap.Val.mem_flatMap_addrs.1 hb
    exact (hfp_objs (.ptr b) hmem b rfl).imp_right fun ⟨d, hd⟩ => ⟨d, hpres_tot.2.1 b d hd⟩

/-- `returnValues as`: the step, turning `Impure.Code.Wp` into `Heap.Code.Wp` given `RetOk`. -/
theorem returnValues_step
    {rl? : Option ResultLayout} {rl : ResultLayout}
    {as : Array (Arg .impure)} {h} {objs : List (Arg .impure)} {tvar : FVarId} {it : VarInfo}
    {Γ₁ : RcCtx} {Jp : Impure.JEnv} {Jh : Heap.JEnv} {σ₀ : Heap.State} {R : List Heap.Val}
    {tr : Impure.Trace} {Qp : Impure.Post} {Qh : Heap.Post}
    (hrl : rl? = some rl) (hpos : 0 < rl.numObjs)
    (has : as.toList = objs ++ [.fvar tvar]) (hlen : objs.length = rl.numObjs)
    (hobjs : ∀ a ∈ objs, Γ.ArgObj a) (ht : Γ tvar = some it) (hlt : it.IsLive)
    (hty : ScalarTy.ofExpr? it.ty = some .uint8)
    (hcons : Γ.consumeArgs objs = some Γ₁) (hno : Γ₁.NoOwned)
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (hret : RetOk S consts G Init retTy rl? Qp Qh E σ₀ R)
    (hwp : Impure.Code.Wp S Δp Jp ρp tr Qp (.returnValues as h))
    : Heap.Code.Wp S (Heap.ofImpure S consts G Init Δp) rl? Jh ρh tr Qh (.returnValues as h) σ := by
  subst hrl
  let .returnValues (vs := pvs) (v := pr) hpeval hmk hQp := hwp
  obtain ⟨pobjs, cidx, rfl, hpobjs_ne, hcidx_le, rfl⟩ := Impure.Val.mkUnboxedRetCtor_eq_some.1 hmk
  have hpeval' : (objs ++ [Arg.fvar tvar]).mapM ρp.evalArg = some (pobjs ++ [.scalar ⟨.uint8, cidx⟩]) := by
    rw [← has]; exact hpeval
  simp only [List.mapM_append, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hpeval'
  obtain ⟨pobjs', hpobjs_eval, rest, hrest_eval, happ⟩ := hpeval'
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at hrest_eval
  obtain ⟨ptv, hptv, _, rfl, rfl⟩ := hrest_eval
  have hp_eq : pobjs' = pobjs ∧ ptv = .scalar ⟨.uint8, cidx⟩ := by
    have h1 := List.append_inj_left' happ (by simp)
    have h2 := List.append_inj_right' happ (by simp)
    simp only [List.cons.injEq, and_true] at h2
    exact ⟨h1, h2⟩
  obtain ⟨rfl, rfl⟩ := hp_eq
  obtain ⟨hobjs_vs, hhobjs_eval, hrel⟩ :=
    evalArgs_facts hinv.frame (consumeArgs_live hcons) hpobjs_eval
  obtain ⟨hreps, hvobj, hvfp⟩ := hrel.objs hobjs
  have hobjs_len : hobjs_vs.length = rl.numObjs := by
    have := hrel.length; omega
  obtain ⟨ptv', htv, hft⟩ := hinv.frame.facts ht hlt
  have hptv_eq : ptv' = .scalar ⟨.uint8, cidx⟩ := by
    have := hft.hp; simp only [Impure.ValEnv.evalArg] at hptv; rw [hptv] at this; cases this; rfl
  subst hptv_eq
  have htv_eq : htv = .scalar ⟨.uint8, cidx⟩ := by
    cases htv with
    | scalar sv => have := hft.rep.eq_of_scalar; cases this; rfl
    | _ => exact absurd (hft.hty.kindOk.1 rfl) (not_isObjTy_of_scalar hty)
  subst htv_eq
  have hheval : ρh.evalArgs as = some (hobjs_vs ++ [.scalar ⟨.uint8, cidx⟩]) := by
    show as.toList.mapM ρh.evalArg = some (hobjs_vs ++ [.scalar ⟨.uint8, cidx⟩])
    rw [has, List.mapM_append, hhobjs_eval]
    simp [Option.bind_eq_bind, Heap.ValEnv.evalArg, hft.hh]
  have hobjs_ne : hobjs_vs ≠ [] := fun h => by rw [h] at hobjs_len; simp at hobjs_len; omega
  have hobjs_all : hobjs_vs.all Heap.Val.isObj = true := List.all_eq_true.2 hvobj
  let rv : Heap.RetVal := .multi (hobjs_vs ++ [.scalar ⟨.uint8, cidx⟩])
  have hpack : Heap.RetVal.PackMulti (hobjs_vs ++ [.scalar ⟨.uint8, cidx⟩]) = some rv :=
    Heap.RetVal.PackMulti_eq_some.2 ⟨hobjs_vs, cidx, rfl, hobjs_ne, hcidx_le, hobjs_all, rfl⟩
  have hunpack : rv.UnpackMulti = some (hobjs_vs, cidx.toNat) :=
    Heap.RetVal.UnpackMulti_eq_some.2 ⟨cidx, rfl, hobjs_ne, rfl, hcidx_le, hobjs_all⟩
  obtain ⟨xs, hc, -⟩ := hinv.frame.covers
  have hokc := (consumeArgs_frame hinv hcons hobjs hhobjs_eval).2 xs hc
  rw [frameHandles_of_noOwned hno, List.append_nil] at hokc
  have haddrs : rv.addrs = hobjs_vs.flatMap Heap.Val.addrs := by
    simp [rv, Heap.RetVal.addrs, Heap.Val.addrs]
  refine .returnValues rfl hheval (by simp [hobjs_len]) hpack ?_
  refine hret.2 tr _ rv σ hQp
    ⟨hobjs_vs, cidx.toNat, ⟨cidx.toNat, pobjs', [], .empty 0⟩, hunpack, rfl, rfl, rfl, rfl, hreps⟩
    ⟨hobjs_vs, cidx.toNat, hunpack, hobjs_len⟩
    (by simpa [rv, haddrs] using hokc)
    (fun a ha _ => ?_)
    hinv.pres hinv.foot hinv.glob
  rw [haddrs] at ha
  exact hvfp (.ptr a) (Heap.Val.mem_flatMap_addrs.1 ha) a rfl

theorem VarFacts.ptr_of_isPtr
    {pv : Impure.Val} {hv : Heap.Val} (hf : VarFacts σ Fp ρp ρh E x i pv hv) (hp : i.IsPtr)
    : ∃ a, hv = .ptr a := by
  have hrep := hf.rep
  rcases hp with hp | ⟨c, hc, hr⟩
  · have := hf.hty; rw [hp] at this; exact this
  · have hsh := hf.shape c hc
    simp only [CtorInfo.isRef, Bool.or_eq_true, decide_eq_true_eq] at hr
    cases pv with
    | ctor pc =>
      obtain ⟨h1, h2, h3⟩ := hsh
      have hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by
        rintro ⟨ho, hu, hs⟩; simp [ho, hu] at h1 h2; omega
      have hobj : ObjRep σ (.ctor pc) hv := by
        rcases hrep with ⟨sv, h, -⟩ | h
        · cases h
        · exact h
      obtain ⟨a, -, -, rfl, -⟩ := hobj.ctor_ptr hne
      exact ⟨a, rfl⟩
    | scalar => obtain ⟨h1, h2, h3⟩ := hsh; omega
    | _ => exact hsh.elim

/-- The object annotation of a `dec` is correct. -/
theorem VarFacts.objsAnnot
    {pv : Impure.Val} {hv : Heap.Val} {objs? : Option Nat} (hf : VarFacts σ Fp ρp ρh E x i pv hv)
    (ho : ∀ s, objs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)
    : ∀ a rc d, hv = .ptr a → σ.heap a = some ⟨rc, d⟩ → ObjsAnnot objs? d := by
  intro a rc d ha hd
  cases objs? with
  | none => trivial
  | some s =>
    obtain ⟨c, hc, hr, hs⟩ := ho s rfl
    have hsh := hf.shape c hc
    have hrep := hf.rep
    simp only [CtorInfo.isRef, Bool.or_eq_true, decide_eq_true_eq] at hr
    cases pv with
    | ctor pc =>
      obtain ⟨h1, h2, h3⟩ := hsh
      have hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0) := by
        rintro ⟨ho, hu, hs⟩; simp [ho, hu] at h1 h2; omega
      have hobj : ObjRep σ (.ctor pc) hv := by
        rcases hrep with ⟨sv, h, -⟩ | h
        · cases h
        · exact h
      obtain ⟨a', rc', c', rfl, ha', -, hobjs, -⟩ := hobj.ctor_ptr hne
      cases ha
      rw [ha'] at hd
      cases hd
      simp only [ObjsAnnot]
      rw [← hobjs.length, h1, hs]
    | scalar => obtain ⟨h1, h2, h3⟩ := hsh; omega
    | _ => exact hsh.elim

section

variable
  {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ₂ : RcCtx} {ρp : Impure.ValEnv}
  {ρh : Heap.ValEnv}

/-- Dropping `n` references to `a` that the frame of `Γ` holds beyond those of `Γ₂`. -/
theorem decRefN_frame
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hW : Weak Γ Γ₂) (hwf : Γ₂.WF)
    {a : Addr} {n : Nat}
    (hok : ∀ xs, Covers Γ xs → HeapOk S σ (E ++ frameHandles Γ₂ ρh xs ++ List.replicate n a))
    (hfa : Footprint σ₀ R a ∨ σ.Persistent a)
    : DecRefN a n σ fun σ' =>
      SimInv S consts G Init σ₀ R E σ' Γ₂ ρp ρh ∧ FieldsKept Γ₂ ρh σ σ' := by
  have hF₂ := hinv.frame.weak hW hwf
  obtain ⟨xs, hc, -⟩ := hinv.frame.covers
  have hc₂ := hW.covers hc
  have hok₀ := hinv.frame.heap_of_covers hc
  refine DecRefN.of_spec (hok xs hc) fun σ' hok' hpres hrc hch => ?_
  have hpres₀ : Preserve σ σ' E := hpres.mono fun _ h => List.mem_append_left _ h
  exact ⟨
    ⟨
      hF₂.step' hc₂ hok' hpres hrc,
      hinv.foot.changes (fun b hb => hinv.foot.reaches hok₀ hfa hb) hch,
      hinv.glob.preserve hok₀.of_append hpres₀,
      hinv.pres.trans hpres₀
    ⟩,
    FieldsKept.of_preserve hF₂ hc₂ hpres
  ⟩

end

/-- `dec x n`: the step, with any continuation that takes the invariant at the new heap. -/
theorem dec_step
    {Γ₁ Γ₂ : RcCtx} {check persistent : Bool} {objs? : Option Nat}
    (hx : Γ x = some i)
    (hm : match i.mode with
      | .token => n = 1 ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ.set x none
      | .nonref => i.IsObj ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ
      | _ => Γ.consumeN x n = some Γ₁)
    (hd : Γ₁.DropsTo Γ₂) (hwf : Γ₂.WF)
    (hpers : persistent = true → i.mode = .persistent ∨ i.mode = .nonref)
    (hchk : check = false → i.IsPtr ∨ ∃ a, ρh x = some (.ptr a)) (hobj : i.mode ≠ .token → i.IsObj)
    (ho : ∀ s, objs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)
    {σ₀ : Heap.State} {R : List Heap.Val} {K : Heap.State → Prop}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (cont : ∀ σ', SimInv S consts G Init σ₀ R E σ' Γ₂ ρp ρh → FieldsKept Γ₂ ρh σ σ' → K σ')
    : match ρh x with
      | some xv => σ.dec xv n check persistent objs? K
      | none => False := by
  obtain ⟨xs, hc, -⟩ := hinv.frame.covers
  have hok₀ := hinv.frame.heap_of_covers hc
  by_cases ht : i.mode = .token
  · rw [ht] at hm
    obtain ⟨rfl, rfl, rfl, hΓ⟩ := hm
    rw [hΓ] at hd
    obtain ⟨tc, hv, -, hh, hrep, hu⟩ := (VarOk_token ht).1 (hinv.frame.vars x i hx)
    have hW : Weak Γ Γ₂ :=
      Weak.trans
        (show Weak Γ (Γ.set x none) from fun z j hz => by
          by_cases hzx : z = x
          · subst hzx; simp at hz
          · rw [RcCtx.set_ne _ _ hzx] at hz; exact ⟨j, hz, InfoLe.refl _⟩)
        hd.weak
    rw [hh]
    rcases hrep with rfl | ⟨c, ⟨a, rc, rfl, ha⟩, -⟩
    · exact ⟨
        rfl,
        rfl,
        cont σ ⟨hinv.frame.weak hW hwf, hinv.foot, hinv.glob, hinv.pres⟩ (FieldsKept.refl _ _ _)
      ⟩
    · obtain ⟨⟨d, hd⟩, hfa⟩ := hu a rfl
      rw [ha] at hd
      cases hd
      simp only [Heap.State.dec, ha]
      refine ⟨
        ?_,
        trivial,
        DecRefN_mono (fun σ' h => cont σ' h.1 h.2) _ _ (decRefN_frame hinv hW hwf ?_ (.inl hfa))
      ⟩
      · grind
      · intro xs' hc'
        have hu :=
          frameHandles_update (Γ := Γ) (Γ' := Γ.set x none) (ρh := ρh) (ρh' := ρh) (x := x)
            (fun z hz => by simp only [varHandles, RcCtx.set_ne _ _ hz])
            hc'.1 (hc'.2 x (by simp [hx]))
        rw [show varHandles (Γ.set x none) ρh x = [] by simp [varHandles], varHandles_of_eq hx hh,
            List.append_nil,
            hd.frameHandles_eq ρh xs' fun y _ i' hi hn hpr => by
              by_cases hyx : y = x
              · subst hyx; simp at hi
              · rw [RcCtx.set_ne _ _ hyx] at hi; exact hinv.frame.nonref_noptr hi hn]
          at hu
        simpa [infoHandles, ht] using
          (hinv.frame.heap_of_covers hc').perm (List.Perm.append_left _ hu)
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hinv.frame.vars x i hx)
  have hio := hobj ht
  have hvo : hv.isObj = true := hf.hty.kindOk.2 hio.isObjTy
  rw [hf.hh]
  have hbox : ∀ m, hv = .box m → check = true ∧ objs? = none := fun m hm' => by
    subst hm'
    refine ⟨?_, ?_⟩
    · cases check
      · rcases hchk rfl with hptr | ⟨a, ha⟩
        · obtain ⟨a, ha⟩ := hf.ptr_of_isPtr hptr; cases ha
        · rw [hf.hh] at ha; cases ha
      · rfl
    · cases objs? with
      | none => rfl
      | some s =>
        obtain ⟨c, hc', hr', -⟩ := ho s rfl
        obtain ⟨a, ha⟩ := hf.ptr_of_isPtr (.inr ⟨c, hc', hr'⟩)
        cases ha
  by_cases hn' : i.mode = .nonref
  · rw [hn'] at hm
    obtain ⟨-, -, -, hΓ⟩ := hm
    rw [hΓ] at hd
    have hW : Weak Γ Γ₂ := hd.weak
    have := hf.mode
    rw [hn'] at this
    cases hv with
    | box m =>
      obtain ⟨h1, h2⟩ := hbox m rfl
      exact ⟨
        h1,
        h2,
        cont σ ⟨hinv.frame.weak hW hwf, hinv.foot, hinv.glob, hinv.pres⟩ (FieldsKept.refl _ _ _)
      ⟩
    | ptr a => exact absurd rfl ((this) a)
    | scalar => simp [Heap.Val.isObj] at hvo
  -- obj and persistent: consume
  have hcons : Γ.consumeN x n = some Γ₁ := by grind
  have hW : Weak Γ Γ₂ := (consumeN_weak hcons).trans hd.weak
  have hdone : SimInv S consts G Init σ₀ R E σ Γ₂ ρp ρh :=
    ⟨hinv.frame.weak hW hwf, hinv.foot, hinv.glob, hinv.pres⟩
  cases hv with
  | box m =>
    obtain ⟨h1, h2⟩ := hbox m rfl
    exact ⟨h1, h2, cont σ hdone (FieldsKept.refl _ _ _)⟩
  | scalar =>
    simp [Heap.Val.isObj] at hvo
  | ptr a =>
    simp only [Heap.State.dec]
    have hal := hinv.frame.allocated hx hf.hh
    obtain ⟨o, ho'⟩ := Option.isSome_iff_exists.1 hal
    rcases o with ⟨rc, d⟩
    rw [ho']
    have hann := hf.objsAnnot ho a rc d rfl ho'
    cases rc with
    | zero => exact ⟨hann, cont σ hdone (FieldsKept.refl _ _ _)⟩
    | succ rc =>
      simp only
      have hpf : persistent = false := by
        cases persistent
        · rfl
        · rcases hpers rfl with h' | h'
          · have := hf.mode
            rw [h'] at this
            obtain ⟨d', hd'⟩ := this a rfl
            rw [ho'] at hd'
            cases hd'
          · exact absurd h' hn'
      refine ⟨
        hpf,
        hann,
        DecRefN_mono
          (fun σ' h => cont σ' h.1 h.2)
          _ _ (decRefN_frame hinv hW hwf ?_ ((hf.fp) a rfl))
      ⟩
      intro xs' hc'
      have hperm := consumeN_handles hcons ρh hc'.1 (hc'.2 x (by simp [hx]))
      rw [hd.frameHandles_eq ρh xs' fun y _ i' hi hn hpr =>
          hinv.frame.nonref_noptr' (consumeN_weak hcons) hi hn]
        at hperm
      have hcH : consumedH Γ ρh x n = List.replicate n a := by
        unfold consumedH
        rw [hx, hf.hh]
        rcases i with ⟨m, ty, c⟩
        cases m with
        | obj => rfl
        | persistent =>
          exfalso
          have := hf.mode
          obtain ⟨d', hd'⟩ := this a rfl
          rw [ho'] at hd'
          cases hd'
        | _ => first | exact absurd rfl ht | exact absurd rfl hn'
      rw [hcH] at hperm
      exact (hinv.frame.heap_of_covers hc').perm
        (by rw [List.append_assoc]; exact List.Perm.append_left _ hperm)

/-- The handles a value stands for when `n` more references of it are held. -/
def moreHandles (v : Option Heap.Val) (n : Nat) : List Addr :=
  match v with
  | some (.ptr a) => List.replicate n a
  | _ => []

/-- Taking `n` more references of the variable `x`, which holds references. -/
theorem FrameOk.inc_mode
    {σ' : Heap.State}
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {n' : Nat} {e : Bool} {b : Option (List FVarId)}
    (hx : Γ x = some i) (hm : i.mode = .obj n' e b)
    (hok' : ∀ xs, Covers Γ xs → HeapOk S σ' (E ++ frameHandles Γ ρh xs ++ moreHandles (ρh x) n))
    (hkeep : ∀ v, σ.Keeps σ' v) (hpers : ∀ a, σ.Persistent a → σ'.Persistent a)
    (hrc : ∀ a d, σ.heap a = some ⟨1, d⟩ → ρh x ≠ some (.ptr a) → σ'.heap a = some ⟨1, d⟩)
    (hprot : ∀ a, σ.Prot E a → σ'.Prot E a)
    : FrameOk S σ' Fp (Γ.set x (some { i with mode := .obj (n' + n) false b })) ρp ρh E := by
  obtain ⟨xs, hc, -⟩ := hF.covers
  have hxs : x ∈ xs := hc.2 x (by simp [hx])
  have hc' : Covers (Γ.set x (some { i with mode := .obj (n' + n) false b })) xs := ⟨
    hc.1,
    fun y hy => by
      by_cases hyx : y = x
      · subst hyx; exact hxs
      · rw [RcCtx.set_ne _ _ hyx] at hy; exact hc.2 y hy
  ⟩
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne (by rw [hm]; simp)).1 (hF.vars x i hx)
  have hig : ¬ IsIgnoredTy i.ty := fun h => by have := hf.ign h; rw [hm] at this; cases this
  refine FrameOk.of_covers hc' ?_ (fun y j hy => ?_) ?_ ?_ ?_
  · have hu :=
      frameHandles_update (Γ := Γ) (Γ' := Γ.set x (some { i with mode := .obj (n' + n) false b }))
        (ρh := ρh) (ρh' := ρh) (x := x)
        (fun z hz => by simp only [varHandles, RcCtx.set_ne _ _ hz])
        hc.1 hxs
    rw [varHandles_set_same', varHandles_of_eq hx hf.hh] at hu
    refine (hok' xs hc).perm ?_
    rw [List.perm_iff_count] at hu ⊢
    intro c
    have := hu c
    simp only [hf.hh, moreHandles] at this ⊢
    cases hv with
    | ptr a =>
      simp only [List.count_append, infoHandles, hm, List.count_replicate] at this ⊢
      by_cases hac : a = c
      · subst hac; simp at this ⊢; omega
      · grind
    | _ => simp only [List.count_append, infoHandles, hm] at this ⊢; simp at this ⊢; omega
  · by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      refine VarOk.of_facts
        ⟨hf.hp, hf.hh, ?_, hf.ty, hf.hty, fun h => absurd h hig, hf.shape, ?_, ?_⟩
      · exact hf.rep.frame (hkeep hv)
      · exact fun a ha => (hf.fp a ha).imp_right (hpers a)
      · have := hf.mode
        rw [hm] at this
        obtain ⟨g1, -, g3⟩ := this
        refine ⟨fun hb => by have := g1 hb; omega, (fun h => by cases h), fun ps a hb ha => ?_⟩
        rcases g3 ps a hb ha with h | ⟨p, hp, pb, hpb, hr⟩
        · exact .inl (hprot a h)
        · exact .inr ⟨p, hp, pb, hpb, hr.frame (hkeep _)⟩
    · rw [RcCtx.set_ne _ _ hyx] at hy
      refine (hF.vars y j hy).heap
        (fun _ _ v _ => hkeep v)
        hpers
        (fun hex a d hya had => ?_)
        hprot
        (fun _ _ _ _ _ _ pb a _ _ hr => hr.frame (hkeep _))
      refine hrc a d had fun hxa => ?_
      exact hF.noAlias y j a hy hex hya x i (Ne.symm hyx) hx hig hxa
  · intro y j n₀ e₀ ps a hy hm₀ hya p hp
    by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      simp only at hm₀
      cases hm₀
      obtain ⟨k, hk, hkl, hki⟩ := hF.wf y i n' e ps a hx hm hya p hp
      by_cases hpx : p = y
      · simp_all [VarInfo.IsLive]
      · exact ⟨k, by rw [RcCtx.set_ne _ _ hpx]; exact hk, hkl, hki⟩
    · rw [RcCtx.set_ne _ _ hyx] at hy
      obtain ⟨k, hk, hkl, hki⟩ := hF.wf y j n₀ e₀ ps a hy hm₀ hya p hp
      by_cases hpx : p = x
      · simp_all [VarInfo.IsLive]
      · exact ⟨k, by rw [RcCtx.set_ne _ _ hpx]; exact hk, hkl, hki⟩
  · obtain ⟨rk, hrk⟩ := hF.ranked
    refine ⟨rk, fun y j n₀ e₀ ps a hy hm₀ hya p hp => ?_⟩
    by_cases hyx : y = x
    · grind [RcCtx.set_same, Option.some.injEq]
    · rw [RcCtx.set_ne _ _ hyx] at hy; exact hrk y j n₀ e₀ ps a hy hm₀ hya p hp
  · intro y j a hy hex hya z k hzy hz hki
    by_cases hyx : y = x
    · subst hyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      rcases hex with ⟨n₀, b₀, h⟩ | h <;> simp at h
    · rw [RcCtx.set_ne _ _ hyx] at hy
      by_cases hzx : z = x
      · subst hzx
        simp only [RcCtx.set_same, Option.some.injEq] at hz
        subst hz
        exact hF.noAlias y j a hy hex hya z i hzy hx hki
      · rw [RcCtx.set_ne _ _ hzx] at hz
        exact hF.noAlias y j a hy hex hya z k hzy hz hki

theorem Heap.State.Keeps.refl (σ : Heap.State) (v : Heap.Val) : σ.Keeps σ v := fun _ o _ h =>
  ⟨o, h, rfl⟩

theorem Heap.State.Keeps.set_same_data
    {a : Addr} {o o' : Heap.Obj} (ha : σ.heap a = some o) (hd : o'.data = o.data) (v : Heap.Val)
    : σ.Keeps (σ.set a o') v := fun b ob _ hb => by
  by_cases hba : b = a
  · subst hba; rw [ha] at hb; cases hb; exact ⟨o', by simp, hd⟩
  · exact ⟨ob, by simp [hba, hb], rfl⟩

/-- `inc x n`: the step, with any continuation that takes the invariant at the new heap. -/
theorem inc_step
    {check persistent : Bool} {m : Mode}
    (hx : Γ x = some i)
    (hm : match i.mode with
      | .obj n' _ b => m = .obj (n' + n) false b
      | .persistent => m = .persistent
      | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
      | .token => False)
    (hpers : persistent = true → i.mode = .persistent ∨ i.mode = .nonref)
    (hchk : check = false → i.IsPtr) (hobj : i.IsObj)
    {σ₀ : Heap.State} {R : List Heap.Val} {K : Heap.State → Prop}
    (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh)
    (cont : ∀ σ',
      SimInv S consts G Init σ₀ R E σ' (Γ.set x (some { i with mode := m })) ρp ρh
        → FieldsKept (Γ.set x (some { i with mode := m })) ρh σ σ'
        → K σ')
    : match ρh x >>= (σ.inc? · n check persistent) with
      | some σ' => K σ'
      | none => False := by
  have ht : i.mode ≠ .token := fun h => by rw [h] at hm; exact hm
  obtain ⟨pv, hv, hf⟩ := (VarOk_ne ht).1 (hinv.frame.vars x i hx)
  have hvo : hv.isObj = true := hf.hty.kindOk.2 hobj.isObjTy
  simp only [hf.hh, Option.bind_eq_bind, Option.bind_some]
  have hsame
      : (i.mode = .nonref ∨ i.mode = .persistent)
        → Γ.set x (some { i with mode := m }) = Γ := fun h => by
    have : m = i.mode := by grind
    subst this
    funext y
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simp [RcCtx.set_ne _ _ hyx]
  have hbox : ∀ m', hv = .box m' → check = true := fun m' hm' => by
    cases check
    · obtain ⟨a, ha⟩ := hf.ptr_of_isPtr (hchk rfl); rw [hm'] at ha; cases ha
    · rfl
  obtain ⟨xs, hc, -⟩ := hinv.frame.covers
  have hok₀ := hinv.frame.heap_of_covers hc
  by_cases hmo : i.mode = .nonref ∨ i.mode = .persistent
  · have cont' : ∀ σ', SimInv S consts G Init σ₀ R E σ' Γ ρp ρh → σ' = σ → K σ' := fun σ' h' he =>
      cont σ' (by rw [hsame hmo]; exact h') (he ▸ FieldsKept.refl _ _ _)
    cases hv with
    | box m' => simp only [Heap.State.inc?, hbox m' rfl, ↓ reduceIte]; exact cont' σ hinv rfl
    | scalar => simp [Heap.Val.isObj] at hvo
    | ptr a =>
      rcases hmo with hmo | hmo
      · have := hf.mode
        rw [hmo] at this
        exact absurd rfl ((this) a)
      · have := hf.mode
        rw [hmo] at this
        obtain ⟨d, hd⟩ := this a rfl
        simp only [Heap.State.inc?, hd]
        exact cont' σ hinv rfl
  obtain ⟨n', e, b, hmi⟩ : ∃ n' e b, i.mode = .obj n' e b := by grind
  rw [hmi] at hm
  subst hm
  have hpf : persistent = false := by grind
  cases hv with
  | box m' =>
    simp only [Heap.State.inc?, hbox m' rfl, ↓ reduceIte]
    exact cont σ
      ⟨
        hinv.frame.inc_mode hx hmi
          (fun xs' hc' => by simpa [moreHandles, hf.hh] using hinv.frame.heap_of_covers hc')
          (Heap.State.Keeps.refl σ)
          (fun _ h => h)
          (fun _ _ h _ => h)
          (fun _ h => h),
        hinv.foot,
        hinv.glob,
        hinv.pres
      ⟩
      (FieldsKept.refl _ _ _)
  | scalar =>
    simp [Heap.Val.isObj] at hvo
  | ptr a =>
    have hal := hinv.frame.allocated hx hf.hh
    obtain ⟨⟨rc, d⟩, ho⟩ := Option.isSome_iff_exists.1 hal
    cases rc with
    | zero =>
      simp only [Heap.State.inc?, ho]
      exact cont σ
        ⟨
          hinv.frame.inc_mode hx hmi
            (fun xs' hc' => by
              simpa [moreHandles, hf.hh] using
                (hinv.frame.heap_of_covers hc').add_persistents (M := List.replicate n a)
                  (fun b hb => by rw [(List.mem_replicate.1 hb).2]; exact ⟨d, ho⟩))
            (Heap.State.Keeps.refl σ)
            (fun _ h => h)
            (fun _ _ h _ => h)
            (fun _ h => h),
          hinv.foot,
          hinv.glob,
          hinv.pres
        ⟩
        (FieldsKept.refl _ _ _)
    | succ rc =>
      simp only [Heap.State.inc?, ho, hpf, Bool.false_eq_true, ↓ reduceIte]
      have hprot := hinv.frame.prot hc hx (by rw [hmi]; simp) hf.hh
      have hlive : σ.LiveFrom (E ++ frameHandles Γ ρh xs) a := by
        rcases hprot with hp | hl
        · exact absurd (hp.rc ho) (by simp)
        · exact hl
      have hpres : Preserve σ (σ.set a ⟨rc + 1 + n, d⟩) E := Preserve.inc ho
      have hok₁ : HeapOk S σ E := hok₀.of_append
      refine cont _
        ⟨
          hinv.frame.inc_mode hx hmi
            (fun xs' hc' => ?_)
            (Heap.State.Keeps.set_same_data ho rfl)
            (fun b hb => ?_)
            (fun b d' hb hba => ?_)
            (fun b hb => hb.preserve hpres),
          ?_,
          hinv.glob.preserve hok₁ hpres,
          hinv.pres.trans hpres
        ⟩
        (FieldsKept.set_data ho)
      · have hprot' := hinv.frame.prot hc' hx (by rw [hmi]; simp) hf.hh
        have hlive' : σ.LiveFrom (E ++ frameHandles Γ ρh xs') a := by
          rcases hprot' with hp | hl
          · exact absurd (hp.rc ho) (by simp)
          · exact hl
        simpa [moreHandles, hf.hh] using (hinv.frame.heap_of_covers hc').inc ho hlive'
      · obtain ⟨d', hd'⟩ := hb
        have hba : b ≠ a := by rintro rfl; rw [ho] at hd'; cases hd'
        exact ⟨d', by simp [hba, hd']⟩
      · have hba' : b ≠ a := fun h => hba (by rw [h, hf.hh])
        simp [hba', hb]
      · exact hinv.foot.of_set
          ((hf.fp) a rfl
            |>.resolve_right fun hp => by obtain ⟨d', hd'⟩ := hp; rw [ho] at hd'; cases hd')
          (fun b hb =>
            hinv.foot.reaches hok₀ ((hf.fp) a rfl)
              (.child ho hb
                (.refl (Option.isSome_iff_exists.1 ((hok₀.children a _ _ ho (.inl hlive) hb).2 b
                  rfl)).choose_spec)))

end

end Lean.Compiler.LCNF.Sem
