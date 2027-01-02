module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Ctx
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Facts about representations and types of values. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

theorem ObjRep.ctor_def {σ : Heap.State} {pc : Impure.Ctor} {v : Heap.Val}
    : ObjRep σ (.ctor pc) v
      = if pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0 then
          v = .box pc.tag ∧ pc.scalars = .empty 0
        else
          ∃ c,
            σ.PointsTo v (.ctor c) ∧ c.tag = pc.tag ∧ ObjsRep σ pc.objs c.objs
              ∧ USizesRefine pc.usizes c.usizes ∧ ScalarsRefine pc.scalars c.scalars := by
  cases pc; rfl

theorem ObjRep.not_ptr_of_boxKind
    {σ : Heap.State} {pv : Impure.Val} {a : Addr} (h : ObjRep σ pv (.ptr a)) (hb : pv.IsBoxKind)
    : False := by
  cases pv with
  | erased => simp [ObjRep, Heap.Val.erased] at h
  | scalar sv =>
    rcases sv with ⟨t, b⟩
    cases t <;> simp only [Impure.Val.IsBoxKind] at hb <;> simp only [ObjRep, BoxRep] at h
    all_goals first | cases h | simp [hb] at h
  | nat n =>
    simp only [Impure.Val.IsBoxKind] at hb; simp [ObjRep, hb] at h
  | int z =>
    simp only [Impure.Val.IsBoxKind] at hb
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hb
    simp [ObjRep, hm] at h
  | ctor c => simp only [Impure.Val.IsBoxKind] at hb; simp [ObjRep.ctor_def, hb] at h
  | _ => simp [Impure.Val.IsBoxKind] at hb

theorem ValRep.not_ptr_of_boxKind
    {σ : Heap.State} {pv : Impure.Val} {a : Addr} (h : ValRep σ pv (.ptr a)) (hb : pv.IsBoxKind)
    : False := by
  rcases h with ⟨sv, -, h⟩ | h
  · cases h
  · exact h.not_ptr_of_boxKind hb

/-- For a well-typed heap value, `resHandles ty hv` coincides with `hv.addrs`. -/
theorem resHandles_eq_addrs {ty : Expr} {hv : Heap.Val} (h : hv.HasTy ty)
    : resHandles ty hv = hv.addrs := by
  unfold resHandles
  split
  · rfl
  · rename_i hpr
    cases hv with
    | ptr a => exact absurd rfl (h.not_ptr_of_not_possibleRef (by simpa using hpr) a)
    | _ => rfl

theorem HeapOk.exists_free {σ : Heap.State} {H : List Addr} (hok : HeapOk S σ H)
    : ∃ a, σ.heap a = none := by
  obtain ⟨D, hD, -⟩ := hok.counts
  refine ⟨D.sum + 1, ?_⟩
  cases h : σ.heap (D.sum + 1) with
  | none => rfl
  | some o =>
    have hm : D.sum + 1 ∈ D := (hD.2 _).2 (by rw [h]; rfl)
    have := nat_le_sum_of_mem hm
    omega

theorem ObjsRep.length {σ : Heap.State}
    : ∀ {ps : List Impure.Val} {vs : List Heap.Val}, ObjsRep σ ps vs → ps.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [ObjsRep] at h; simp [ObjsRep.length h.2]
  | [], _ :: _, h
  | _ :: _, [], h => by
    simp [ObjsRep] at h

theorem ValRep.objRep
    {σ : Heap.State} {pv : Impure.Val} {v : Heap.Val} (h : ValRep σ pv v) (hv : v.isObj = true)
    : ObjRep σ pv v := by
  rcases h with ⟨sv, -, rfl⟩ | h
  · simp [Heap.Val.isObj] at hv
  · exact h

theorem ObjRep.not_scalar
    {σ : Heap.State} {pv : Impure.Val} {sv : ScalarVal} (h : ObjRep σ pv (.scalar sv))
    : False := by
  cases pv with
  | erased => simp [ObjRep, Heap.Val.erased] at h
  | scalar sv' =>
    rcases sv' with ⟨t, b⟩
    cases t <;> simp [ObjRep, BoxRep, BoxedRep, Heap.State.PointsTo] at h
    all_goals split at h <;> simp_all
  | nat n => simp only [ObjRep] at h; split at h <;> simp_all [Heap.State.PointsTo]
  | int z => simp only [ObjRep] at h; split at h <;> simp_all [Heap.State.PointsTo]
  | ctor c => simp only [ObjRep.ctor_def] at h; split at h <;> simp_all [Heap.State.PointsTo]
  | _ => simp_all [ObjRep, Heap.State.PointsTo, Heap.Val.erased]

theorem ValRep.eq_of_scalar
    {σ : Heap.State} {pv : Impure.Val} {sv : ScalarVal} (h : ValRep σ pv (.scalar sv))
    : pv = .scalar sv := by
  rcases h with ⟨sv', rfl, h⟩ | h
  · cases h; rfl
  · exact h.not_scalar.elim

theorem ObjRep.ctor_ptr
    {σ : Heap.State} {pc : Impure.Ctor} {v : Heap.Val}
    (h : ObjRep σ (.ctor pc) v) (hn : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0))
    : ∃ a rc c,
      v = .ptr a ∧ σ.heap a = some ⟨rc, .ctor c⟩ ∧ c.tag = pc.tag ∧ ObjsRep σ pc.objs c.objs
        ∧ USizesRefine pc.usizes c.usizes ∧ ScalarsRefine pc.scalars c.scalars := by
  simp only [ObjRep.ctor_def, hn, ↓ reduceIte] at h
  obtain ⟨c, ⟨a, rc, rfl, ha⟩, h1, h2, h3, h4⟩ := h
  exact ⟨a, rc, c, rfl, ha, h1, h2, h3, h4⟩

theorem ObjsRep.get {σ : Heap.State}
    : ∀ {ps : List Impure.Val} {vs : List Heap.Val} {i : Nat} {p : Impure.Val},
      ObjsRep σ ps vs → ps[i]? = some p → ∃ v, vs[i]? = some v ∧ ObjRep σ p v
  | [], [], _, _, _, h => by simp at h
  | q :: ps, v :: vs, 0, p, h, hi => by grind [ObjsRep, Option.some.injEq]
  | q :: ps, v :: vs, i + 1, p, h, hi => by
    simp only [ObjsRep] at h
    simp only [List.getElem?_cons_succ] at hi ⊢
    exact ObjsRep.get h.2 hi
  | [], _ :: _, _, _, h, _
  | _ :: _, [], _, _, h, _ => by
    simp [ObjsRep] at h

theorem Heap.State.ctorOf?_ptr
    {σ : Heap.State} {a : Addr} {rc : Nat} {c : Heap.Ctor} (h : σ.heap a = some ⟨rc, .ctor c⟩)
    : σ.ctorOf? (.ptr a) = some c := by
  simp [Heap.State.ctorOf?, h]

theorem Impure.Val.getUSize?_eq_some {pv r : Impure.Val} {i : Nat} (h : pv.getUSize? i = some r)
    : ∃ c u,
      pv = .ctor c ∧ c.objs.length ≤ i ∧ c.usizes[i - c.objs.length]? = some (some u)
        ∧ r = .scalar ⟨.usize, u⟩ := by
  unfold Impure.Val.getUSize? at h
  split at h
  · grind
  · cases h

theorem Impure.Val.getScalar?_eq_some
    {pv r : Impure.Val} {n off : Nat} {t : ScalarTy} (h : pv.getScalar? n off t = some r)
    : ∃ c b,
      pv = .ctor c ∧ n = c.objs.length + c.usizes.length ∧ c.scalars.read? off t = some b
        ∧ r = .scalar ⟨t, b⟩ := by
  unfold Impure.Val.getScalar? at h
  split at h
  · rename_i c
    split at h
    · rename_i hn
      cases hb : c.scalars.read? off t with
      | none => simp [hb] at h
      | some b =>
        simp only [hb, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨_, b, rfl, hn, hb, rfl⟩
    · cases h
  · cases h

theorem Impure.Val.getObj?_eq_some {pv r : Impure.Val} {i : Nat} (h : pv.getObj? i = some r)
    : ∃ c, pv = .ctor c ∧ c.objs[i]? = some r := by
  unfold Impure.Val.getObj? at h
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

theorem ScalarTy.ofNat_toNat (t : ScalarTy) (b : BitVec t.width)
    : ScalarVal.ofNat t b.toNat = ⟨t, b⟩ := by
  simp [ScalarVal.ofNat]

theorem Heap.State.unboxScalar?_of_boxRep
    {σ : Heap.State} {t : ScalarTy} {b : BitVec t.width} {v : Heap.Val} (h : BoxRep σ ⟨t, b⟩ v)
    : σ.unboxScalar? v t = some (.scalar ⟨t, b⟩) := by
  cases t with
  | uint8 => simp only [BoxRep] at h; subst h; simp [Heap.State.unboxScalar?, ScalarTy.ofNat_toNat]
  | uint16 => simp only [BoxRep] at h; subst h; simp [Heap.State.unboxScalar?, ScalarTy.ofNat_toNat]
  | uint32 =>
    simp only [BoxRep] at h
    by_cases h64 : System.Platform.numBits = 64
    · simp only [h64, ↓ reduceIte] at h
      subst h
      simp [Heap.State.unboxScalar?, h64, ScalarTy.ofNat_toNat]
    · simp only [h64, ↓ reduceIte] at h
      obtain ⟨c, ⟨a, rc, rfl, ha⟩, -, h1, h2, -, h3⟩ := h
      simp [Heap.State.unboxScalar?, h64, Heap.State.ctorOf?, ha, Heap.Ctor.getScalar?, h1, h2, h3]
  | usize =>
    simp only [BoxRep] at h
    obtain ⟨a, rc, rfl, ha⟩ := h
    simp [Heap.State.unboxScalar?, Heap.State.ctorOf?, ha, Heap.Ctor.getUSize?]
    rfl
  | uint64 | float | float32 =>
    simp only [BoxRep] at h
    obtain ⟨c, ⟨a, rc, rfl, ha⟩, -, h1, h2, -, h3⟩ := h
    simp [Heap.State.unboxScalar?, Heap.State.ctorOf?, ha, Heap.Ctor.getScalar?, h1, h2, h3]

theorem Impure.Val.HasTy.scalar
    {ty : Expr} {t : ScalarTy} {pv : Impure.Val} (ht : ScalarTy.ofExpr? ty = some t) (h : pv.HasTy ty)
    : ∃ b, pv = .scalar ⟨t, b⟩ := by
  unfold Impure.Val.HasTy at h
  split at h
  all_goals first | (cases ht; done) | skip
  rw [ht] at h
  exact h

/-- Only the types of objects and scalars have values. -/
theorem Impure.Val.HasTy.isObjTy_or_scalar {ty : Expr} {pv : Impure.Val} (h : pv.HasTy ty)
    : IsObjTy ty ∨ ∃ t, ScalarTy.ofExpr? ty = some t := by
  cases hs : ScalarTy.ofExpr? ty with
  | some t => exact .inr ⟨t, rfl⟩
  | none =>
    unfold Impure.Val.HasTy at h
    split at h <;> simp_all [IsObjTy, object, tobject, tagged, ImpureType.erased, void]

theorem Impure.Val.HasTy.scalar_of_not_isObjTy
    {ty : Expr} {pv : Impure.Val} (h : pv.HasTy ty) (ho : ¬ IsObjTy ty)
    : ∃ t, ScalarTy.ofExpr? ty = some t :=
  h.isObjTy_or_scalar.resolve_left ho

theorem Impure.Val.HasTy.isObjTy_of_scalar_none
    {ty : Expr} {pv : Impure.Val} (h : pv.HasTy ty) (hs : ScalarTy.ofExpr? ty = none)
    : IsObjTy ty :=
  h.isObjTy_or_scalar.resolve_right fun ⟨_, ht⟩ => by rw [hs] at ht; cases ht

theorem ObjRep.not_box_of_ptrKind
    {σ : Heap.State} {pv : Impure.Val} {n : Nat} (h : ObjRep σ pv (.box n)) (hp : pv.IsPtrKind)
    : False := by
  cases pv with
  | erased => simp [Impure.Val.IsPtrKind] at hp
  | scalar sv =>
    rcases sv with ⟨t, b⟩
    cases t <;> simp only [Impure.Val.IsPtrKind] at hp
      <;> simp [ObjRep, BoxRep, BoxedRep, Heap.State.PointsTo] at h
    all_goals first | exact hp h.1 | simp_all | (split at h <;> simp_all)
  | nat m =>
    simp only [Impure.Val.IsPtrKind] at hp
    simp only [ObjRep] at h
    split at h
    · omega
    · simp [Heap.State.PointsTo] at h
  | int z =>
    simp only [Impure.Val.IsPtrKind] at hp
    simp only [ObjRep, hp] at h
    simp [Heap.State.PointsTo] at h
  | ctor c =>
    simp only [Impure.Val.IsPtrKind] at hp
    simp only [ObjRep.ctor_def, hp, ↓ reduceIte] at h
    obtain ⟨c, ⟨a, rc, h, -⟩, -⟩ := h
    cases h
  | str => simp [ObjRep, Heap.State.PointsTo] at h
  | barr => simp [ObjRep, Heap.State.PointsTo] at h
  | arr => simp [ObjRep, Heap.State.PointsTo] at h
  | clo => simp [ObjRep, Heap.State.PointsTo] at h
  | token => simp [Impure.Val.IsPtrKind] at hp

theorem Impure.Val.setUSize?_eq_some
    {pv xv' : Impure.Val} {i : Nat} {u : USizeVal}
    (h : pv.setUSize? i (.scalar ⟨.usize, u⟩) = some xv')
    : ∃ c,
      pv = .ctor c ∧ c.objs.length ≤ i ∧ i - c.objs.length < c.usizes.length
        ∧ xv' = .ctor { c with usizes := c.usizes.set (i - c.objs.length) (some u) } := by
  cases pv with
  | ctor c =>
    simp only [Impure.Val.setUSize?] at h
    split at h
    · rename_i hc; cases h; exact ⟨_, rfl, hc.1, hc.2, rfl⟩
    · cases h
  | _ => simp [Impure.Val.setUSize?] at h

theorem Impure.Val.setScalar?_eq_some
    {pv xv' : Impure.Val} {n off : Nat} {t : ScalarTy} {sv : ScalarVal}
    (h : pv.setScalar? n off t (.scalar sv) = some xv')
    : ∃ c,
      pv = .ctor c ∧ n = c.objs.length + c.usizes.length ∧ off + t.bytes ≤ c.scalars.size ∧ sv.1 = t
        ∧ xv' = .ctor { c with scalars := c.scalars.write off sv } := by
  cases pv with
  | ctor c =>
    simp only [Impure.Val.setScalar?] at h
    split at h
    · rename_i hc; cases h; exact ⟨_, rfl, hc.1, hc.2.1, hc.2.2, rfl⟩
    · cases h
  | _ => simp [Impure.Val.setScalar?] at h

/-- The value of a variable that is typed as never holding a pointer. -/
theorem VarFacts.nonPtr
    {σ : Heap.State} {Fp : Addr → Prop} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {E : List Addr}
    {x : FVarId} {i : VarInfo} {pv : Impure.Val} {hv : Heap.Val}
    (hf : VarFacts σ Fp ρp ρh E x i pv hv) (hi : i.NonPtr)
    : ¬pv.IsPtrKind ∧ ∀ c, pv = .ctor c → c.scalars = .empty 0 := by
  obtain ⟨hm, hty, -⟩ := hi
  have hnp := hf.mode
  rw [hm] at hnp
  have hk : hv.isObj = true := hf.hty.kindOk.2 hty
  rcases hf.rep with ⟨sv, rfl, rfl⟩ | hrep
  · simp [Heap.Val.isObj] at hk
  cases hv with
  | scalar => simp [Heap.Val.isObj] at hk
  | ptr a => exact absurd rfl (hnp a)
  | box n =>
    refine ⟨hrep.not_box_of_ptrKind, ?_⟩
    rintro c rfl
    rw [ObjRep.ctor_def] at hrep
    split at hrep
    · exact hrep.2
    · obtain ⟨c, ⟨a, rc, h, -⟩, -⟩ := hrep; cases h

/-- Projecting from, resetting, or checking the sharing of `y` needs a pointer or a scalar field. -/
theorem Impure.LetValue.wp_nonPtr
    {S : Sigs} {Δ : Impure.Env} {ρ : Impure.ValEnv} {ty : Expr} {v : LetValue .impure} {t : Impure.Trace}
    {K : Impure.Post} {y : FVarId}
    (hv : ((∃ i h, v = .oproj i y h) ∨ (∃ i h, v = .uproj i y h) ∨ ∃ n off h, v = .sproj n off y h)
      ∨ (∃ n h, v = .reset n y h) ∨ ∃ h, v = .isShared y h)
    (hw : Impure.LetValue.wp S Δ ρ ty v t K)
    (hρ : ∀ pv, ρ y = some pv → ¬pv.IsPtrKind ∧ ∀ c, pv = .ctor c → c.scalars = .empty 0)
    : False := by
  have hne
      : ∀ c : Impure.Ctor,
        ¬(Impure.Val.ctor c).IsPtrKind
          → c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0 := fun c h => by
    simpa [Impure.Val.IsPtrKind] using h
  rcases hv with ((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨n, off, _, rfl⟩) | ⟨n, _, rfl⟩ | ⟨_, rfl⟩)
  · simp only [Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hw
    obtain ⟨pv, hy, r, hr, -⟩ := hw
    obtain ⟨hp, -⟩ := hρ pv hy
    cases pv <;> simp only [Impure.Val.getObj?, reduceCtorEq] at hr
    rename_i c
    simp [(hne c hp).1] at hr
  · simp only [Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hw
    obtain ⟨pv, hy, r, hr, -⟩ := hw
    obtain ⟨hp, -⟩ := hρ pv hy
    cases pv <;> simp only [Impure.Val.getUSize?, reduceCtorEq] at hr
    rename_i c
    simp [(hne c hp).2.1] at hr
  · simp only [Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hw
    obtain ⟨st, -, pv, hy, r, hr, -⟩ := hw
    obtain ⟨hp, hsc⟩ := hρ pv hy
    cases pv <;> simp only [Impure.Val.getScalar?, reduceCtorEq] at hr
    rename_i c
    split at hr
    · simp [hsc c rfl, ScalarArea.read?, ScalarArea.empty] at hr
    · cases hr
  · simp only [Impure.LetValue.wp, Option.Holds_bind] at hw
    obtain ⟨pv, hy, h⟩ := hw
    obtain ⟨hp, -⟩ := hρ pv hy
    cases pv
    case ctor c => simp only [Option.Holds_pure] at h; exact h.1.1 (hne _ hp)
    all_goals simp [Option.Holds] at h
  · simp only [Impure.LetValue.wp, Option.Holds_bind] at hw
    obtain ⟨pv, hy, h⟩ := hw
    obtain ⟨hp, -⟩ := hρ pv hy
    cases pv
    case ctor c => simp only [Option.Holds_pure] at h; exact h.1 (hne _ hp)
    all_goals simp [Option.Holds] at h

/-- A `let` that fails at runtime on a value that is never a pointer has no precondition. -/
theorem Impure.LetValue.wp_deadEnd
    {S : Sigs} {Δ : Impure.Env} {ρ : Impure.ValEnv} {ty : Expr} {v : LetValue .impure} {t : Impure.Trace}
    {K : Impure.Post} {Γ : RcCtx} (hd : LetValue.DeadEnd S Γ v) (h : Impure.LetValue.wp S Δ ρ ty v t K)
    (hρ : ∀ y pv,
      Γ.NonPtr y → ρ y = some pv → ¬pv.IsPtrKind ∧ ∀ c, pv = .ctor c → c.scalars = .empty 0)
    : False := by
  cases v with
  | oproj i y => exact Impure.LetValue.wp_nonPtr (.inl (.inl ⟨i, _, rfl⟩)) h (hρ y · hd)
  | reset n y => exact Impure.LetValue.wp_nonPtr (.inr (.inl ⟨n, _, rfl⟩)) h (hρ y · hd)
  | isShared y => exact Impure.LetValue.wp_nonPtr (.inr (.inr ⟨_, rfl⟩)) h (hρ y · hd)
  | fap f as =>
    obtain ⟨ps, i, p, a, hps, hp, hpt, hai, hy⟩ := hd
    simp only [Impure.LetValue.wp, Option.Holds_bind, Option.Holds_pure] at h
    obtain ⟨vs, hvs, ⟨htys, -⟩⟩ := h
    have hvi := Impure.ValEnv.evalArgs_getElem? hvs hai
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 hp
    have hlen := (htys ps hps).length_eq
    have hi : i < vs.length := by rw [hlen]; simpa using hlt
    rw [List.getElem?_eq_getElem hi] at hvi
    have hty := (htys ps hps).getElem i (by simpa using hlt) hi
    simp only [Array.getElem_toList, hpt] at hty
    cases a with
    | fvar y => exact (hρ y _ hy hvi.symm).1 hty
    | erased =>
      simp only [Impure.ValEnv.evalArg, Option.some.injEq] at hvi
      rw [hvi] at hty
      simp [Impure.Val.HasTy, Impure.Val.IsPtrKind, ImpureType.object] at hty
    | type _ h => cases h
  | _ => simp [LetValue.DeadEnd] at hd

/-- A Heap-level value representing an Impure-level value of type `ty` has type `ty` at the Heap level. -/
theorem Heap.Val.hasTy_of_valRep
    {σ : Heap.State} {ty : Expr} {pv : Impure.Val} {v : Heap.Val}
    (hty : pv.HasTy ty) (hk : KindOk ty v) (hrep : ValRep σ pv v)
    : v.HasTy ty := by
  unfold Impure.Val.HasTy at hty
  split at hty
  · have hobj : v.isObj = true := hk.2 (by simp [IsObjTy, object])
    cases v with
    | ptr a => exact ⟨a, rfl⟩
    | box n => exact absurd (hrep.objRep hobj) fun h => h.not_box_of_ptrKind hty
    | scalar => simp [Heap.Val.isObj] at hobj
  · have hobj : v.isObj = true := hk.2 (by simp [IsObjTy, tagged])
    cases v with
    | box n => exact ⟨n, rfl⟩
    | ptr a => exact absurd (hrep.objRep hobj) fun h => h.not_ptr_of_boxKind hty
    | scalar => simp [Heap.Val.isObj] at hobj
  · exact hk.2 (by simp [IsObjTy, tobject])
  · subst hty
    exact hrep.objRep (hk.2 (by simp [IsObjTy, ImpureType.erased]))
  · subst hty
    exact hrep.objRep (hk.2 (by simp [IsObjTy, void]))
  · split at hty
    · rename_i t ht
      obtain ⟨b, rfl⟩ := hty
      cases v with
      | scalar sv =>
        have he := hrep.eq_of_scalar
        cases he
        exact Heap.Val.hasTy_scalar ht
      | box _ | ptr _ => exact absurd (hk.1 rfl) (not_isObjTy_of_scalar ht)
    · exact hty.elim

/-- Heap-level arguments satisfying `ArgsOk` for typed Impure-level arguments are Heap-level typed. -/
theorem Heap.Val.hasTys_of_argsOk {σ : Heap.State} {E : List Addr}
    : ∀ {ps : List (Param .impure)} {pvs : List Impure.Val} {vs : List Heap.Val},
      Impure.Val.HasTys ps pvs → ArgsOk σ E ps pvs vs → Heap.Val.HasTys ps vs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨_, htys⟩, ⟨_, hhty, _, hargs⟩ =>
    ⟨hhty, Heap.Val.hasTys_of_argsOk htys hargs⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => by simp [ArgsOk] at h

/-- An Impure-level reset token only has type `tobject`, which any heap object has. -/
theorem Heap.Val.hasTy_of_token {c : Impure.Ctor} {ty : Expr} {v : Heap.Val}
    (hty : (Impure.Val.token c).HasTy ty) (hv : v.isObj = true)
    : v.HasTy ty := by
  unfold Impure.Val.HasTy at hty
  split at hty
  · exact hty.elim
  · exact hty.elim
  · exact hv
  · cases hty
  · cases hty
  · split at hty
    · obtain ⟨_, h⟩ := hty; cases h
    · exact hty.elim

/-- A pointer has any type that a non-scalar constructor value has at the Impure level. -/
theorem Heap.Val.hasTy_ptr_of_ctor {pc : Impure.Ctor} {ty : Expr} {a : Addr}
    (hty : (Impure.Val.ctor pc).HasTy ty)
    (hne : ¬(pc.objs = [] ∧ pc.usizes = [] ∧ pc.scalars.size = 0))
    : (Heap.Val.ptr a).HasTy ty := by
  unfold Impure.Val.HasTy at hty
  split at hty
  · exact ⟨a, rfl⟩
  · exact (hne hty).elim
  · rfl
  · cases hty
  · cases hty
  · split at hty
    · obtain ⟨_, h⟩ := hty; cases h
    · exact hty.elim

end Lean.Compiler.LCNF.Sem
