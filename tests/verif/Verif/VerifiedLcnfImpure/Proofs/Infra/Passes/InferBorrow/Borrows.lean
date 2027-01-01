module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.FixPass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The output of `inferBorrow` is typed at the stage `borrows` (`Decl.ImpureTypedInv.applyF`): at the
fixpoint of the analysis, a variable that is not owned is not a pointer or is kept alive from
outside of the function (`BOk`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem ImpureType

/-! ## Types -/

theorem isScalar_of_possibleRef {ty : Expr} (h : ty.isPossibleRef = true)
    : ty.isScalar = false := by
  unfold Lean.Expr.isPossibleRef at h
  split at h <;> simp_all [Lean.Expr.isScalar]

theorem possibleRef_of_scalarTy {ty : Expr} {t : ScalarTy} (h : ScalarTy.ofExpr? ty = some t)
    : ty.isPossibleRef = false := by
  cases hp : ty.isPossibleRef
  · rfl
  · exact absurd (isObjTy_of_possibleRef hp) (not_isObjTy_of_scalar h)

theorem tagged_possibleRef : tagged.isPossibleRef = false := by rfl

/-! ## Contexts up to ownership -/

/-- `K'` is `K` up to the ownership of the variables. -/
def KSame (K K' : KCtx) : Prop :=
  ∀ x, Option.Rel (fun i i' => i'.kind = i.kind ∧ i'.ty = i.ty ∧ i'.ctor? = i.ctor?) (K x) (K' x)

theorem KSame.get {K K' : KCtx} (h : KSame K K') {x : FVarId} {i : KInfo} (hx : K x = some i)
    : ∃ i', K' x = some i' ∧ i'.kind = i.kind ∧ i'.ty = i.ty ∧ i'.ctor? = i.ctor? := by
  have := h x
  rw [hx] at this
  cases h' : K' x with
  | none => rw [h'] at this; cases this
  | some i' =>
    rw [h'] at this
    cases this with
    | some hr => exact ⟨i', rfl, hr⟩

theorem KSame.get' {K K' : KCtx} (h : KSame K K') {x : FVarId} {i' : KInfo} (hx : K' x = some i')
    : ∃ i, K x = some i ∧ i'.kind = i.kind ∧ i'.ty = i.ty ∧ i'.ctor? = i.ctor? := by
  have := h x
  rw [hx] at this
  cases h' : K x with
  | none => rw [h'] at this; cases this
  | some i =>
    rw [h'] at this
    cases this with
    | some hr => exact ⟨i, rfl, hr⟩

theorem KSame.none {K K' : KCtx} (h : KSame K K') {x : FVarId} (hx : K x = none) : K' x = none := by
  cases h' : K' x with
  | none => rfl
  | some i' => obtain ⟨i, hi, -⟩ := h.get' h'; rw [hx] at hi; cases hi

theorem KSame.le {K K' : KCtx} (h : KSame K K') : KCtx.Le (fun _ => False) K K' := fun x => ⟨
  h.none,
  fun i' hi' => by
    obtain ⟨i, hi, hk, ht, -⟩ := h.get' hi'
    exact ⟨i, hi, ht, .inl hk⟩,
  fun i hi hn => by obtain ⟨i', hi', -⟩ := h.get hi; rw [hn] at hi'; cases hi'
⟩

theorem KSame.bind
    {K K' : KCtx} (h : KSame K K')
    (x : FVarId) (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u u' : Prop)
    : KSame (K.bind x ty kind ctor? u) (K'.bind x ty kind ctor? u') := by
  intro y
  by_cases hy : y = x
  · simp_all [KCtx.bind, KCtx.set_apply]
  · simp only [KCtx.bind, KCtx.set_apply, hy, ↓ reduceIte]
    exact h y

theorem KSame.bindParams
    : ∀ {K K' : KCtx} {ps ms : List (Param .impure)},
      KSame K K' → AlphaEqv.ListRel Param.BorrowEq ps ms
        → KSame (K.bindParams ps) (K'.bindParams ms)
  | _, _, [], [], h, _ => h
  | _, _, p :: ps, m :: ms, h, hr => by
    simp only [KCtx.bindParams]
    rw [hr.1.fvarId, hr.1.type]
    exact KSame.bindParams (h.bind _ _ _ _ _ _) hr.2
  | _, _, [], _ :: _, _, hr
  | _, _, _ :: _, [], _, hr =>
    hr.elim

theorem KSame.refine {K K' : KCtx} (h : KSame K K') (d : FVarId) (info : CtorInfo)
    : KSame (K.refine d info) (K'.refine d info) := by
  rw [KCtx.refine_eq, KCtx.refine_eq]
  cases hd : K d with
  | none => rw [h.none hd]; exact h
  | some i =>
    obtain ⟨i', hi', hk, ht, hc⟩ := h.get hd
    simp only [hi', hk]
    split
    · exact h
    · intro y
      by_cases hy : y = d
      · simp only [KCtx.set_apply, hy, ↓ reduceIte, KInfo.refine]
        exact .some ⟨by rw [hk], ht, by rw [hc]⟩
      · simp only [KCtx.set_apply, hy, ↓ reduceIte]
        exact h y

/-! ## Unowned variables at the fixpoint -/

/-- The info that `KCtx.bind` assigns. -/
def bindInfo (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u : Prop) : KInfo := {
  kind := if ty.isPossibleRef then kind else .nonref
  ty
  ctor?
  unowned := u
}

theorem KCtx.bind_eq
    (K : KCtx) (x : FVarId) (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u : Prop)
    : K.bind x ty kind ctor? u = K.set x (some (bindInfo ty kind ctor? u)) :=
  rfl

/--
The variable `x` with info `i` at the fixpoint `O` in the state `s`: `isScalarFVar` agrees with its
type, an unowned `reset` target is not owned, and a variable that is neither owned nor a scalar is
not a pointer or is kept alive from outside of the function.
-/
structure BOk (O : FVarIdHashSet) (s : CompilerM.State) (R : FVarId → Prop) (x : FVarId) (i : KInfo)
    : Prop where
  possRef : i.kind ≠ .nonref → i.ty.isPossibleRef = true
  scalar : O.contains x = false → scalarFVar .impure s x = false → i.ty.isScalar = false
  reset : i.unowned → i.kind = .obj → R x → O.contains x = false
  unowned : O.contains x = false → i.kind = .nonref ∨ i.unowned

def KOk (O : FVarIdHashSet) (s : CompilerM.State) (R : FVarId → Prop) (K : KCtx) : Prop :=
  ∀ x i, K x = some i → BOk O s R x i

variable {O A : FVarIdHashSet} {s : CompilerM.State} {R : FVarId → Prop}

theorem KOk.set {K : KCtx} (h : KOk O s R K) {x : FVarId} {i : KInfo} (hi : BOk O s R x i)
    : KOk O s R (K.set x (some i)) := by
  intro y j hj
  by_cases hy : y = x
  · grind [KCtx.set_apply, Option.some.injEq]
  · simp only [KCtx.set_apply, hy, ↓ reduceIte] at hj
    exact h y j hj

theorem KOk.refine {K : KCtx} (h : KOk O s R K) (d : FVarId) (info : CtorInfo)
    : KOk O s R (K.refine d info) := by
  rw [KCtx.refine_eq]
  cases hd : K d with
  | none => exact h
  | some i =>
    simp only
    split
    · exact h
    · rename_i hk
      have hi := h d i hd
      refine h.set ⟨fun hn => ?_, hi.scalar, fun hu ho hr => ?_, fun ho => ?_⟩
      · simp only [KInfo.refine] at hn ⊢
        split at hn
        · exact hi.possRef hk
        · exact absurd rfl hn
      · simp only [KInfo.refine] at ho
        split at ho
        · exact hi.reset hu ho hr
        · cases ho
      · exact .inr ((hi.unowned ho).resolve_left hk)

theorem param_bOk
    {m p : Param .impure} (hl : (s.lctx.params .impure)[m.fvarId]? = some p) (ht : p.type = m.type)
    (hn : (s.lctx.letDecls .impure)[m.fvarId]? = none)
    (hpb : m.borrow = true → O.contains m.fvarId = false)
    (hb : m.type.isPossibleRef = true → m.borrow = false → O.contains m.fvarId = true)
    : BOk O s R m.fvarId (bindInfo m.type .obj none m.borrow) := by
  have hsc : scalarFVar .impure s m.fvarId = m.type.isScalar := by
    simp only [scalarFVar, scalarFVarType, hn, hl, ht]
  refine ⟨fun hk => ?_, fun _ hs => by simp only [bindInfo]; rwa [← hsc], fun hu _ _ => hpb hu,
    fun ho => ?_⟩ <;> grind [bindInfo]

theorem KOk.bindParams {K : KCtx}
    : ∀ {ms : List (Param .impure)},
      KOk O s R K → (∀ m ∈ ms, BOk O s R m.fvarId (bindInfo m.type .obj none m.borrow))
        → KOk O s R (K.bindParams ms)
  | [], h, _ => h
  | m :: ms, h, hm => by
    simp only [KCtx.bindParams]
    exact KOk.bindParams (h.set (hm m List.mem_cons_self)) fun m' hm' =>
      hm m' (List.mem_cons_of_mem _ hm')

theorem mem_refParents {K : KCtx} {ys : List FVarId} {y : FVarId}
    : y ∈ K.refParents ys ↔ y ∈ ys ∧ ∃ i, K y = some i ∧ i.kind ≠ .nonref := by
  simp only [KCtx.refParents, List.mem_filter]
  cases K y <;> simp

theorem unownedImpure_of
    {K : KCtx} (hK : KOk O s R K)
    {x : FVarId} {v : LetValue .impure} {ys : List FVarId} (hd : LetValue.derivedArgs? v = some ys)
    (hR : ¬ R x)
    (hys : ∀ y ∈ ys, O.contains y = false ∧ ∀ i, K y = some i → i.ty.isScalar = false)
    : LetValue.UnownedImpure R K x v := by
  refine ⟨.inr ⟨hR, ys, hd, fun y hy => ?_⟩, fun ys' hd' y hy i hi => ?_⟩
  · obtain ⟨hy, i, hi, hk⟩ := mem_refParents.1 hy
    exact ⟨i, hi, ((hK y i hi).unowned (hys y hy).1).resolve_left hk⟩
  · rw [hd] at hd'
    cases hd'
    exact (hys y hy).2 i hi

/-- The arguments that the result of a builtin is derived from, as `explicitRc` records them. -/
theorem fapDerivedArgs?_some
    {b : Builtin} {bv : BorrowedVariant} (hb : b ∈ builtins) (hbv : b.borrowed? = some bv)
    {as : Array (Arg .impure)}
    : ∃ ys,
      fapDerivedArgs? b.name as = some ys ∧ ∀ y, y ∈ ys ↔ ∃ i ∈ bv.derived, as[i]! = .fvar y := by
  refine ⟨_, fapDerivedArgs?_builtin hb hbv as, fun y => ?_⟩
  simpa [fapDerivedArgs?_builtin hb hbv, getElem!_fvar] using
    mem_fapDerivedArgs_builtin hb hbv (as := as) (y := y)

/-! ## The applied annotations -/

theorem updParamsF_list
    : ∀ {ps ms : List (Param .impure)},
      AlphaEqv.ListRel Param.BorrowEq ps ms
        → (ps.zip ms).map (fun pb => { pb.1 with borrow := pb.2.borrow }) = ms
  | [], [], _ => rfl
  | p :: ps, m :: ms, h => by
    simp only [List.zip_cons_cons, List.map_cons, updParamsF_list h.2]
    rw [h.1]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem updParamsF_of_borrowEq {ps ms : Array (Param .impure)} (h : Params.BorrowEq ps ms)
    : updParamsF ps ms = ms := by
  apply Array.toList_inj.1
  simp only [updParamsF, Array.toList_map, Array.toList_zip]
  exact updParamsF_list h

variable {M : Std.HashMap ParamMap.Key (Array (Param .impure))} {dn : Name}

/-- The join points of `c` have parameter arrays in `M` that agree with theirs up to borrowing. -/
def JpsInM (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name) (c : Code .impure)
    : Prop :=
  ∀ j ps, (j, ps) ∈ Code.jps c → ∃ ms, M[ParamMap.Key.jp dn j]? = some ms ∧ Params.BorrowEq ps ms

theorem JpsInM.jp
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    (h : JpsInM M dn (.jp ⟨j, n, ps, t, b⟩ k))
    : (∃ ms, M[ParamMap.Key.jp dn j]? = some ms ∧ Params.BorrowEq ps ms) ∧ JpsInM M dn b
      ∧ JpsInM M dn k := ⟨
  h j ps (by simp [Code.jps]),
  fun j' ps' hj => h j' ps' (by simp [Code.jps, hj]),
  fun j' ps' hj => h j' ps' (by simp [Code.jps, hj])
⟩

theorem JpsInM.applyF_jp
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    (h : JpsInM M dn (.jp ⟨j, n, ps, t, b⟩ k))
    : ∃ ms,
      M[ParamMap.Key.jp dn j]? = some ms ∧ Params.BorrowEq ps ms
        ∧ Code.applyF M dn (.jp ⟨j, n, ps, t, b⟩ k)
          = .jp ⟨j, n, ms, t, Code.applyF M dn b⟩ (Code.applyF M dn k) := by
  obtain ⟨ms, hms, hb⟩ := h.jp.1
  refine ⟨ms, hms, hb, ?_⟩
  simp only [Code.applyF, Std.HashMap.getElem!_eq_get!_getElem?, hms, Option.get!_some,
    updParamsF_of_borrowEq hb]

theorem JpsInM.alts
    {tn : Name} {rt : Expr} {d : FVarId} {alts : List (Alt .impure)}
    (h : JpsInM M dn (.cases ⟨tn, rt, d, ⟨alts⟩⟩))
    : ∀ a ∈ alts, JpsInM M dn a.getCode := fun a ha j ps hj =>
  h j ps (by simp only [Code.jps]; exact (Alts.jps_iff alts _).2 ⟨a, ha, hj⟩)

theorem JpsInM.next
    {c k : Code .impure} (hk : ∀ x, x ∈ Code.jps k → x ∈ Code.jps c) (h : JpsInM M dn c)
    : JpsInM M dn k := fun j ps hj =>
  h j ps (hk _ hj)

mutual

theorem Code.liveIn_applyF
    : ∀ (c : Code .impure) {JL JL' : FVarId → FVarId → Prop},
      JpsInM M dn c → (∀ j y, JL' j y ↔ JL j y)
        → ∀ y, Code.LiveIn JL' (Code.applyF M dn c) y ↔ Code.LiveIn JL c y
  | .jp ⟨j, n, ps, t, b⟩ k, JL, JL', hM, hJ, y => by
    obtain ⟨ms, -, hb, he⟩ := hM.applyF_jp
    rw [he]
    simp only [Code.LiveIn]
    refine Code.liveIn_applyF k hM.jp.2.2 (fun j' z => ?_) y
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte, hb.fvarIds, Code.liveIn_applyF b hM.jp.2.1 hJ]
    · simp only [hj, ↓ reduceIte, hJ]
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, JL, JL', hM, hJ, y => by
    simp only [Code.applyF, Code.LiveIn]
    rw [Alts.liveIn_applyF alts hM.alts hJ]
  | .let _ k, JL, JL', hM, hJ, y
  | .letValues _ _ _ k _, JL, JL', hM, hJ, y
  | .sset _ _ _ _ _ k _, JL, JL', hM, hJ, y
  | .uset _ _ _ k _, JL, JL', hM, hJ, y => by
    simp only [Code.applyF, Code.LiveIn]
    rw [Code.liveIn_applyF k (hM.next fun _ h => by simpa [Code.jps] using h) hJ]
  | .jmp j as, JL, JL', _, hJ, y => by
    simp only [Code.applyF, Code.LiveIn, hJ]
  | .return _, _, _, _, _, _
  | .returnValues .., _, _, _, _, _
  | .unreach _, _, _, _, _, _
  | .oset .., _, _, _, _, _
  | .setTag .., _, _, _, _, _
  | .inc .., _, _, _, _, _
  | .dec .., _, _, _, _, _
  | .del .., _, _, _, _, _
  | .fun .., _, _, _, _, _ => by
    simp only [Code.applyF, Code.LiveIn]

theorem Alts.liveIn_applyF
    : ∀ (alts : List (Alt .impure)) {JL JL' : FVarId → FVarId → Prop},
      (∀ a ∈ alts, JpsInM M dn a.getCode) → (∀ j y, JL' j y ↔ JL j y)
        → ∀ y, Alts.LiveIn JL' (Alts.applyF M dn alts) y ↔ Alts.LiveIn JL alts y
  | [], _, _, _, _, _ => Iff.rfl
  | .ctorAlt _ k _ :: alts, JL, JL', hM, hJ, y
  | .default k :: alts, JL, JL', hM, hJ, y => by
    simp only [Alts.applyF, Alts.LiveIn]
    rw [Code.liveIn_applyF k (hM _ List.mem_cons_self) hJ,
      Alts.liveIn_applyF alts (fun a ha => hM a (List.mem_cons_of_mem _ ha)) hJ]
  | .alt _ _ _ h :: _, _, _, _, _, _ => nomatch h

end

mutual

theorem Code.resetTarget_applyF
    : ∀ (c : Code .impure) (x : FVarId),
      Code.ResetTarget (Code.applyF M dn c) x ↔ Code.ResetTarget c x
  | .jp ⟨j, n, ps, t, b⟩ k, x => by
    simp only [Code.applyF, Code.ResetTarget, Code.resetTarget_applyF b, Code.resetTarget_applyF k]
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, x => by
    simp only [Code.applyF, Code.ResetTarget, Alts.resetTarget_applyF alts]
  | .let _ k, x
  | .letValues _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .uset _ _ _ k _, x => by
    simp only [Code.applyF, Code.ResetTarget, Code.resetTarget_applyF k]
  | .jmp .., _
  | .return _, _
  | .returnValues .., _
  | .unreach _, _
  | .oset .., _
  | .setTag .., _
  | .inc .., _
  | .dec .., _
  | .del .., _
  | .fun .., _ => by
    simp only [Code.applyF, Code.ResetTarget]

theorem Alts.resetTarget_applyF
    : ∀ (alts : List (Alt .impure)) (x : FVarId),
      Alts.ResetTarget (Alts.applyF M dn alts) x ↔ Alts.ResetTarget alts x
  | [], _ => Iff.rfl
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x => by
    simp only [Alts.applyF, Alts.ResetTarget, Code.resetTarget_applyF k,
      Alts.resetTarget_applyF alts]
  | .alt _ _ k _ :: alts, x => by
    simp only [Alts.applyF, Alts.ResetTarget, Alts.resetTarget_applyF alts]

end

mutual

theorem Code.hasLet_applyF (p : LetValue .impure → Prop)
    : ∀ c : Code .impure, Code.HasLet p (Code.applyF M dn c) ↔ Code.HasLet p c
  | .jp ⟨j, n, ps, t, b⟩ k => by
    simp only [Code.applyF, Code.HasLet, Code.hasLet_applyF p b, Code.hasLet_applyF p k]
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ => by
    simp only [Code.applyF, Code.HasLet, Alts.hasLet_applyF p alts]
  | .let _ k | .letValues _ _ _ k _ | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ => by
    simp only [Code.applyF, Code.HasLet, Code.hasLet_applyF p k]
  | .jmp ..
  | .return _
  | .returnValues ..
  | .unreach _
  | .oset ..
  | .setTag ..
  | .inc ..
  | .dec ..
  | .del ..
  | .fun .. => by
    simp only [Code.applyF, Code.HasLet]

theorem Alts.hasLet_applyF (p : LetValue .impure → Prop)
    : ∀ alts : List (Alt .impure), Alts.HasLet p (Alts.applyF M dn alts) ↔ Alts.HasLet p alts
  | [] => Iff.rfl
  | .ctorAlt _ k _ :: alts | .default k :: alts => by
    simp only [Alts.applyF, Alts.HasLet, Code.hasLet_applyF p k, Alts.hasLet_applyF p alts]
  | .alt _ _ k _ :: alts => by simp only [Alts.applyF, Alts.HasLet, Alts.hasLet_applyF p alts]

end

/-! ## Arguments of join points -/

theorem KCtx.ArgsFit.mem_zip {K : KCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      K.ArgsFit ps as → ∀ p a, (p, a) ∈ ps.zip as → K.ArgFits a p.type
  | [], _, _, _, _, h
  | _ :: _, [], _, _, _, h => by
    simp at h
  | p :: ps, a :: as, h, p', a', hm => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact h.1
    · exact KCtx.ArgsFit.mem_zip h.2 p' a' hm

theorem borrowArgsUnowned_of {K : KCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      (∀ p a,
          (p, a) ∈ ps.zip as → p.borrow = true
            → ∀ x, a = .fvar x → ∃ i, K x = some i ∧ (i.kind = .nonref ∨ i.unowned))
        → BorrowArgsUnowned K ps as
  | [], _, _
  | _ :: _, [], _ => by
    simp [BorrowArgsUnowned]
  | p :: ps, a :: as, h =>
    ⟨h p a (by simp), borrowArgsUnowned_of fun p' a' hm => h p' a' (by simp [hm])⟩

theorem borrowArgsNoBox_of {K : KCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      (∀ p a,
          (p, a) ∈ ps.zip as → p.borrow = true
            → ∀ x, a = .fvar x → ∃ i, K x = some i ∧ i.ty.isScalar = p.type.isScalar)
        → BorrowArgsNoBox K ps as
  | [], _, _
  | _ :: _, [], _ => by
    simp [BorrowArgsNoBox]
  | p :: ps, a :: as, h =>
    ⟨h p a (by simp), borrowArgsNoBox_of fun p' a' hm => h p' a' (by simp [hm])⟩

/-- An argument of a jump to a borrowed parameter at the fixpoint is neither owned nor a scalar. -/
theorem argsOwn_borrowed
    {ms : Array (Param .impure)} {as : Array (Arg .impure)}
    (hown : ArgsOwn O .impure s as ms) (hpb : ∀ m ∈ ms, m.borrow = true → O.contains m.fvarId = false)
    (hpr : ∀ m ∈ ms, m.borrow = true → m.type.isPossibleRef = true)
    {p : Param .impure} {a : Arg .impure}
    (hm : (p, a) ∈ ms.toList.zip as.toList) (hb : p.borrow = true)
    {x : FVarId} (hx : a = .fvar x)
    : p ∈ ms ∧ O.contains x = false ∧ scalarFVar .impure s x = false := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
  rw [List.getElem_zip, Prod.mk.injEq] at he
  have hi₁ : i < ms.size := by simp at hi; omega
  have hi₂ : i < as.size := by simp at hi; omega
  have hp : ms[i]! = p := by rw [getElem!_pos ms i hi₁, ← he.1]; simp
  have hmem : p ∈ ms := by rw [← hp, getElem!_pos ms i hi₁]; exact Array.getElem_mem hi₁
  have ha : as[i]? = some (.fvar x) := by rw [Array.getElem?_eq_getElem hi₂, ← hx, ← he.2]; simp
  have := hown i hi₂ x ha (by rw [hp]; exact hpr p hmem hb)
  rw [hp, hpb p hmem hb] at this
  refine ⟨hmem, ?_, ?_⟩
  · cases h : O.contains x
    · rfl
    · exact absurd (this (.inl h)) (by simp)
  · cases h : scalarFVar .impure s x
    · rfl
    · exact absurd (this (.inr h)) (by simp)

/-! ## Bindings at the fixpoint -/

theorem Params.BorrowEq.types' {ps ms : Array (Param .impure)} (h : Params.BorrowEq ps ms)
    : ms.toList.map (·.type) = ps.toList.map (·.type) :=
  AlphaEqv.ListRel.map_eq (fun _ _ h => h.type) h

/--
The global facts of the fixpoint: `BInv`, `reset` targets are owned, and annotated variables are
parameters.
-/
structure BGlob
    (O A : FVarIdHashSet) (M : Std.HashMap ParamMap.Key (Array (Param .impure)))
    (s : CompilerM.State) (R : FVarId → Prop)
    : Prop where
  map
    : ∀ (k : ParamMap.Key) (ms : Array (Param .impure)),
      M[k]? = some ms
        → ∀ m ∈ ms,
          (m.borrow = true → m.type.isPossibleRef = true)
            ∧ (m.type.isPossibleRef = true → m.borrow = false → O.contains m.fvarId = true)
  resets : ∀ x, R x → O.contains x = true
  ann : ∀ x, A.contains x = true → (s.lctx.letDecls .impure)[x]? = none

theorem params_bOk
    (hG : BGlob O A M s R)
    {k : ParamMap.Key} {ps ms : Array (Param .impure)}
    (hms : M[k]? = some ms) (hb : Params.BorrowEq ps ms) (hpb : ParamsBorrowed O M k)
    (hl : ∀ p ∈ ps.toList,
      (s.lctx.params .impure)[p.fvarId]? = some p ∧ (s.lctx.letDecls .impure)[p.fvarId]? = none)
    : ∀ m ∈ ms.toList, BOk O s R m.fvarId (bindInfo m.type .obj none m.borrow) := by
  intro m hm
  obtain ⟨p, hp, he⟩ := AlphaEqv.ListRel.exists_of_mem_right hb hm
  have hm' : m ∈ ms := Array.mem_toList_iff.1 hm
  refine param_bOk (p := p) ?_ he.type.symm ?_ (hpb ms hms m hm') (hG.map k ms hms m hm').2
  · rw [he.fvarId]; exact (hl p hp).1
  · rw [he.fvarId]; exact (hl p hp).2

theorem let_bOk
    {S' : Sigs} {K : KCtx} (hK : KOk O s R K)
    (hB : s.sigs.BuiltinsAgree) (hS : s.sigs.SameTypes S')
    {decl : LetDecl .impure} (hd : (s.lctx.letDecls .impure)[decl.fvarId]? = some decl)
    (hty : LetValue.ImpureTypedInv ⟨true, false⟩ S' K decl.type decl.value)
    (hown : LetOwn O A .impure s decl.fvarId decl.value)
    (hRO : R decl.fvarId → O.contains decl.fvarId = true) (hA : A.contains decl.fvarId = false)
    : BOk O s R decl.fvarId
      (bindInfo (LetValue.effTy s.sigs decl.type decl.value) (LetValue.rcKind decl.value)
        (LetValue.ctor? decl.value) (LetValue.UnownedImpure R K decl.fvarId decl.value)) := by
  refine ⟨fun hk => ?_, fun ho hs => ?_, fun hu hk hr => ?_, fun ho => ?_⟩
  · simp only [bindInfo] at hk ⊢
    split at hk
    · assumption
    · exact absurd rfl hk
  · rcases decl with ⟨x, n, ty, v⟩
    simp only [bindInfo] at *
    cases v with
    | lit l =>
      simp only [scalarFVar, scalarFVarType, hd] at hs
      cases l with
      | nat n =>
        simp only [LetValue.effTy]
        split
        · exact hs
        · rfl
      | str | byteArray => rfl
      | uint8 | uint16 | uint32 | uint64 | usize | float | float32 => exact hs
    | erased => rfl
    | ctor info as =>
      simp only [LetValue.effTy, CtorInfo.type]
      split <;> rfl
    | oproj | sproj | fvar | reset | reuse =>
      simp only [scalarFVar, scalarFVarType, hd] at hs
      exact hs
    | uproj =>
      simp only [scalarFVar, scalarFVarType, hd] at hs
      rw [hty.1] at hs
      cases hs
    | pap => rfl
    | fap f as =>
      simp only [scalarFVar, hd] at hs
      simp only [LetValue.effTy]
      obtain ⟨-, ⟨rt, hrt, -⟩, -⟩ := hty
      rw [← hS.ret f] at hrt
      simp only [hrt, Option.getD_some]
      cases hsig : s.impureSigs[f]? with
      | none => simp [Sigs.ret, CompilerM.StateModel.sigs, hsig] at hrt
      | some sig =>
        simp only [Sigs.ret, CompilerM.StateModel.sigs, hsig, Option.map_some, Option.some.injEq] at hrt
        subst hrt
        simpa [hsig] using hs
    | box | unbox | isShared | proj | const => simp only [LetValue.ImpureTypedInv] at hty
  · exfalso
    rcases hu.1 with ⟨f, h, hv⟩ | ⟨hnr, -⟩
    · simp only [bindInfo, hv, LetValue.rcKind] at hk
      split at hk <;> cases hk
    · exact hnr hr
  · suffices (LetValue.effTy s.sigs decl.type decl.value).isPossibleRef = false
        ∨ LetValue.UnownedImpure R K decl.fvarId decl.value by
      rcases this with h | h
      · exact .inl (by simp [bindInfo, h])
      · exact .inr h
    have hRx : ¬ R decl.fvarId := fun h => by rw [hRO h] at ho; cases ho
    rcases decl with ⟨x, n, ty, v⟩
    simp only at *
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        refine .inl ?_
        cases hn : Nat.isPossibleRef n
        · simp [LetValue.effTy, hn, tagged_possibleRef]
        · simp only [LetOwn, LitValue.isPossibleRef, hn, forall_const] at hown
          rw [hown] at ho
          cases ho
      | str | byteArray =>
        simp only [LetOwn, LitValue.isPossibleRef, forall_const] at hown
        rw [hown] at ho
        cases ho
      | uint8 | uint16 | uint32 | uint64 | usize | float | float32 =>
        exact .inl (possibleRef_of_scalarTy hty)
    | erased =>
      exact .inl tagged_possibleRef
    | ctor info as =>
      refine .inl ?_
      cases hsc' : info.isScalar
      · simp only [LetOwn, hsc', forall_const] at hown
        rw [hown] at ho
        cases ho
      · have : info.isRef = false := by simpa [CtorInfo.isScalar] using hsc'
        simp [LetValue.effTy, CtorInfo.type, this, tagged_possibleRef]
    | oproj i y =>
      obtain ⟨-, ⟨j, hj, -, hjo, -⟩, -⟩ := hty
      have hoy : O.contains y = false := by
        cases h : O.contains y
        · rfl
        · rcases hown h with h' | h' <;> simp_all
      exact .inr (unownedImpure_of hK (ys := [y]) rfl hRx fun y' hy' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
        subst hy'
        exact ⟨hoy, fun j' hj' => by
          rw [hj] at hj'; cases hj'; exact isScalar_eq_false_of_isObjTy hjo⟩)
    | uproj =>
      exact .inl (by rfl)
    | sproj =>
      exact .inl (isPossibleRef_of_not_isObjTy hty.1)
    | fap f as =>
      by_cases hnil : as = #[]
      · subst hnil
        refine .inr ⟨.inl ⟨f, _, rfl⟩, fun ys hys => ?_⟩
        simp only [LetValue.derivedArgs?, fapDerivedArgs?_none (hty.2.2.1 rfl)] at hys
        cases hys
      · by_cases hdn : DerivableName f
        · obtain ⟨b, hb, rfl, hbv⟩ := hdn
          obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.1 hbv
          obtain ⟨ys, hys, hmem⟩ := fapDerivedArgs?_some hb hbv
          have hlo := hown.1 b hb bv hbv rfl
          refine .inr (unownedImpure_of hK (ys := ys) hys hRx fun y' hy'' => ?_)
          obtain ⟨i, hi, ha⟩ := (hmem y').1 hy''
          have hoy' : O.contains y' = false := by
            cases h : O.contains y'
            · rfl
            · rcases hlo i hi y' ha (.inl h) with h' | h' <;> simp_all
          refine ⟨hoy', fun j hj => ?_⟩
          by_cases hget : b.name = ``Array.get!Internal ∧ i = 1
          · have hsy' : scalarFVar .impure s y' = false := by
              cases h : scalarFVar .impure s y'
              · rfl
              · rcases hlo i hi y' ha (.inr ⟨hget.1, hget.2, h⟩) with h' | h' <;> simp_all
            exact (hK y' j hj).scalar hoy' hsy'
          · obtain ⟨-, -, -, -, ps, hps, hsz, hfit⟩ := hty
            obtain ⟨ps₀, hps₀, htypes⟩ := hS.exists_params hps
            have hp_obj : b.params[i]? = some (true, ImpureType.object) := by
              simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                <;> cases hbv
              · simp at hi; subst hi; rfl
              · simp at hi; rcases hi with rfl | rfl
                · exact absurd ⟨rfl, rfl⟩ hget
                · rfl
              · simp at hi; subst hi; rfl
            have hpb := hB.getElem? hb hps₀ i
            rw [hp_obj] at hpb
            have hlt₀ : i < ps₀.size := by
              cases h : ps₀[i]? with
              | none => simp [h] at hpb
              | some _ => exact (Array.getElem?_eq_some_iff.1 h).1
            have hsz_eq : ps.size = ps₀.size := by
              have := congrArg List.length htypes; simpa [paramTypes] using this.symm
            have hlt_p : i < ps.size := hsz_eq ▸ hlt₀
            have hlt_a : i < as.size := hsz ▸ hlt_p
            have hp0_ty : ps₀[i].type = object := by
              rw [Array.getElem?_eq_getElem hlt₀, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at hpb
              exact hpb.2
            have hp_ty : ps[i].type = object := by
              have := congrArg (·[i]?) htypes
              simp only [paramTypes, List.getElem?_map, Array.getElem?_toList,
                Array.getElem?_eq_getElem hlt_p, Array.getElem?_eq_getElem hlt₀,
                Option.map_some, Option.some.injEq] at this
              exact this.symm.trans hp0_ty
            have ha' : as[i] = .fvar y' := by
              rwa [getElem!_pos as i hlt_a] at ha
            have hmem_zip : (ps[i], as[i]) ∈ ps.toList.zip as.toList := by
              rw [List.mem_iff_getElem]
              refine ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
            have hfa := KCtx.ArgsFit.mem_zip hfit _ _ hmem_zip
            rw [ha', hp_ty] at hfa
            obtain ⟨j', hj', -, -, -, hobj⟩ := hfa
            rw [hj] at hj'; cases hj'
            exact isScalar_eq_false_of_isObjTy (hobj rfl)
        · have := hown.2 hdn (Nat.pos_of_ne_zero fun h => hnil (Array.eq_empty_of_size_eq_zero h))
          rw [this] at ho
          cases ho
    | pap | fvar =>
      simp only [LetOwn] at hown
      rw [hown] at ho
      cases ho
    | reset | reuse =>
      simp only [LetOwn] at hown
      rw [hown.1] at ho
      cases ho
    | box | unbox | isShared | proj | const => simp only [LetValue.ImpureTypedInv] at hty

theorem LetValue.ImpureTypedInv.upgrade
    {cn : Bool} {S : Sigs} {K : KCtx} {ty : Expr} {v : LetValue .impure}
    (h : LetValue.ImpureTypedInv ⟨cn, false⟩ S K ty v)
    (hr : ∀ n y hh, v = .reset n y hh → ∀ i, K y = some i → i.kind = .obj → ¬i.unowned)
    : LetValue.ImpureTypedInv ⟨cn, true⟩ S K ty v := by
  cases v with
  | reset n y =>
    obtain ⟨hty, ⟨i, hi, hk, -⟩ | hn⟩ := h
    · exact ⟨hty, .inl ⟨i, hi, hk, fun _ => hr n y _ rfl i hi hk⟩⟩
    · exact ⟨hty, .inr hn⟩
  | _ => exact h

/-! ## Join points -/

/--
`JK'` is `JK` with the parameters of the join points of the declaration `dn` annotated as in `M`,
and these parameters satisfy `ParamsBorrowed`.
-/
def JRel
    (O : FVarIdHashSet) (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (dn : Name)
    (JK JK' : JPreCtx)
    : Prop :=
  ∀ j,
    (JK j = none ↔ JK' j = none)
      ∧ ∀ jp jp',
        JK j = some jp → JK' j = some jp'
          → (∀ y, jp'.live y ↔ jp.live y) ∧ M[ParamMap.Key.jp dn j]? = some jp'.params
            ∧ Params.BorrowEq jp.params jp'.params ∧ ParamsBorrowed O M (.jp dn j)

theorem JRel.get
    {JK JK' : JPreCtx} (h : JRel O M dn JK JK') {j : FVarId} {jp : JPre} (hj : JK j = some jp)
    : ∃ jp',
      JK' j = some jp' ∧ (∀ y, jp'.live y ↔ jp.live y) ∧ M[ParamMap.Key.jp dn j]? = some jp'.params
        ∧ Params.BorrowEq jp.params jp'.params ∧ ParamsBorrowed O M (.jp dn j) := by
  cases hj' : JK' j with
  | none => rw [(h j).1.2 hj'] at hj; cases hj
  | some jp' => exact ⟨jp', rfl, (h j).2 jp jp' hj hj'⟩

theorem JRel.live {JK JK' : JPreCtx} (h : JRel O M dn JK JK') (j y : FVarId)
    : JK'.live j y ↔ JK.live j y := by
  constructor
  · rintro ⟨jp', hj', hy⟩
    cases hj : JK j with
    | none => rw [(h j).1.1 hj] at hj'; cases hj'
    | some jp => exact ⟨jp, hj, (((h j).2 jp jp' hj hj').1 y).1 hy⟩
  · rintro ⟨jp, hj, hy⟩
    obtain ⟨jp', hj', hl, -⟩ := h.get hj
    exact ⟨jp', hj', (hl y).2 hy⟩

theorem JRel.set
    {JK JK' : JPreCtx} (h : JRel O M dn JK JK')
    (j : FVarId)
    {jp jp' : JPre}
    (hl : ∀ y, jp'.live y ↔ jp.live y) (hm : M[ParamMap.Key.jp dn j]? = some jp'.params)
    (hb : Params.BorrowEq jp.params jp'.params) (hpb : ParamsBorrowed O M (.jp dn j))
    : JRel O M dn (JK.set j jp) (JK'.set j jp') := by
  intro j'
  by_cases hj : j' = j
  · subst hj
    refine ⟨by simp [JPreCtx.set], fun a b ha hb' => ?_⟩
    simp only [JPreCtx.set, ↓ reduceIte, Option.some.injEq] at ha hb'
    subst ha hb'
    exact ⟨hl, hm, hb, hpb⟩
  · simp only [JPreCtx.set, hj, ↓ reduceIte]; exact h j'

theorem JRel.empty : JRel O M dn (fun _ => none) (fun _ => none) := fun _ =>
  ⟨Iff.rfl, fun _ _ h => by cases h⟩

theorem Alts.applyF_ne_nil {alts : List (Alt .impure)} (h : alts ≠ [])
    : Alts.applyF M dn alts ≠ [] := by
  cases alts with
  | nil => exact absurd rfl h
  | cons a alts => cases a <;> simp [Alts.applyF]

/-! ## The typing of the output -/

section Typing

variable {S' : Sigs} {retTy : Expr} {rl? : Option ResultLayout}

mutual

/--
At the fixpoint `O`, `A`, `M` of the analysis, code typed before `inferBorrow` with the borrow
annotations of the join points of `M` is typed at the stage `borrows`.
-/
theorem Code.ImpureTypedInv.applyF
    (hG : BGlob O A M s R) (hB : s.sigs.BuiltinsAgree) (hS : s.sigs.SameTypes S')
    : ∀ (c : Code .impure) {JK JK' : JPreCtx} {K K' : KCtx} {E : FVarId → Prop},
      Code.ImpureTypedInv ⟨true, false⟩ s.sigs R retTy rl? JK K E c → Code.Fix O A M .impure s dn c
        → Code.InLCtx s.lctx c → (∀ x, Code.ResetTarget c x → R x) → JpsInM M dn c → KSame K K'
        → KOk O s R K' → JRel O M dn JK JK'
        → Code.ImpureTypedInv ⟨true, true⟩ S' R retTy rl? JK' K' E (Code.applyF M dn c)
  | .let decl k, JK, JK', K, K', E, h, hf, hl, hr, hM, hK, hok, hJ => by
    simp only [Code.ImpureTypedInv, Code.applyF] at h ⊢
    simp only [Code.Fix] at hf
    replace hl := Code.inLCtx_let.1 hl
    obtain ⟨hx, hty, hv, hres, hreu, hcst, hk⟩ := h
    have hM' : JpsInM M dn k := hM.next fun _ h => by simpa [Code.jps] using h
    have hv' : LetValue.ImpureTypedInv ⟨true, false⟩ S' K' decl.type decl.value :=
      hv.mono' rfl hS hK.le fun _ _ h => h
    refine ⟨
      hK.none hx,
      hty,
      LetValue.ImpureTypedInv.upgrade hv' fun n y hh he i hi hk hu => ?_,
      fun n y hh he hli => hres n y hh he ((Code.liveIn_applyF k hM' hJ.live y).1 hli),
      fun w info u as hh he hli =>
        hreu w info u as hh he ((Code.liveIn_applyF k hM' hJ.live w).1 hli),
      fun hc hrt =>
        hcst hc
          (by rw [Code.resetTarget_iff_hasLet] at hrt ⊢; exact (Code.hasLet_applyF _ k).1 hrt),
      ?_
    ⟩
    · have h1 := hf.1
      rw [he] at h1
      have := (hok y i hi).reset hu hk (hr y (.inl ⟨n, hh, he⟩))
      rw [h1.2] at this
      cases this
    · rw [LetValue.effTy_congr hS, KCtx.bind_eq K']
      have hA : A.contains decl.fvarId = false := by
        cases h : A.contains decl.fvarId
        · rfl
        · rw [hG.ann _ h] at hl; cases hl.1
      exact Code.ImpureTypedInv.applyF hG hB hS k hk hf.2 hl.2
        (fun x hx => hr x (.inr hx))
        hM' (by rw [← KCtx.bind_eq]; exact hK.bind _ _ _ _ _ _)
        (hok.set (let_bOk hok hB hS hl.1 hv' hf.1 (hG.resets _) hA)) hJ
  | .jp ⟨j, n, ps, t, b⟩ k, JK, JK', K, K', E, h, hf, hl, hr, hM, hK, hok, hJ => by
    obtain ⟨ms, hms, hb, he⟩ := hM.applyF_jp
    rw [he]
    simp only [Code.ImpureTypedInv] at h ⊢
    simp only [Code.Fix] at hf
    obtain ⟨-, hlp, hlb, hlk⟩ := Code.inLCtx_jp.1 hl
    obtain ⟨hj, hps, hnd, hbt, hk⟩ := h
    have hfv := hb.fvarIds
    refine ⟨(hJ j).1.1 hj, fun p hp => ?_, by rw [hfv]; exact hnd, ?_, ?_⟩
    · obtain ⟨q, hq, he⟩ := AlphaEqv.ListRel.exists_of_mem_right hb hp
      rw [he.fvarId, he.type]
      exact ⟨hK.none (hps q hq).1, (hps q hq).2⟩
    · exact Code.ImpureTypedInv.applyF hG hB hS b hbt hf.2.1 hlb
        (fun x hx => hr x (.inl hx))
        hM.jp.2.1 (hK.bindParams hb) (hok.bindParams (params_bOk hG hms hb hf.1 hlp)) hJ
    · refine Code.ImpureTypedInv.applyF hG hB hS k hk hf.2.2 hlk
        (fun x hx => hr x (.inr hx))
        hM.jp.2.2 hK hok (hJ.set j (fun y => ?_) hms hb hf.1)
      simp only
      rw [Code.liveIn_applyF b hM.jp.2.1 hJ.live, hfv]
  | .jmp j as, JK, JK', K, K', E, h, hf, hl, hr, hM, hK, hok, hJ => by
    simp only [Code.ImpureTypedInv, Code.applyF] at h ⊢
    simp only [Code.Fix] at hf
    obtain ⟨jp, hjp, hsz, hfit, -⟩ := h
    obtain ⟨jp', hjp', -, hms, hb, hpb⟩ := hJ.get hjp
    have hown := hf _ hms
    have hfit' : K'.ArgsFit jp'.params.toList as.toList :=
      hfit.mono hK.le (Params.BorrowEq.types' hb) fun _ _ h => h
    have hpb' : ∀ m ∈ jp'.params, m.borrow = true → O.contains m.fvarId = false := hpb _ hms
    have hpr : ∀ m ∈ jp'.params, m.borrow = true → m.type.isPossibleRef = true := fun m hm =>
      (hG.map _ _ hms m hm).1
    refine ⟨
      jp',
      hjp',
      by rw [Params.BorrowEq.size_eq hb]; exact hsz,
      hfit',
      fun _ => ⟨
        borrowArgsUnowned_of fun p a hm hbp x hx => ?_,
        borrowArgsNoBox_of fun p a hm hbp x hx => ?_
      ⟩
    ⟩
    · obtain ⟨-, ho, -⟩ := argsOwn_borrowed hown hpb' hpr hm hbp hx
      have hfa := KCtx.ArgsFit.mem_zip hfit' p a hm
      subst hx
      obtain ⟨i, hi, -⟩ := hfa
      exact ⟨i, hi, (hok x i hi).unowned ho⟩
    · obtain ⟨hpm, ho, hsc⟩ := argsOwn_borrowed hown hpb' hpr hm hbp hx
      have hfa := KCtx.ArgsFit.mem_zip hfit' p a hm
      subst hx
      obtain ⟨i, hi, -⟩ := hfa
      refine ⟨i, hi, ?_⟩
      rw [(hok x i hi).scalar ho hsc, isScalar_of_possibleRef (hpr p hpm hbp)]
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, JK, JK', K, K', E, h, hf, hl, hr, hM, hK, hok, hJ => by
    simp only [Code.ImpureTypedInv, Code.applyF] at h ⊢
    simp only [Code.Fix] at hf
    obtain ⟨hne, i, hi, hk, hig, hsc, hte, halts⟩ := h
    obtain ⟨i', hi', hk', ht', hc'⟩ := hK.get hi
    refine ⟨
      fun _ => Alts.applyF_ne_nil (hne trivial),
      i',
      hi',
      by rw [hk']; exact hk,
      by rw [ht']; exact hig,
      by rw [ht']; exact hsc,
      hte,
      ?_
    ⟩
    rw [ht']
    exact Alts.ImpureTypedInv.applyF hG hB hS alts halts hf hl.2 (fun x hx => hr x hx) hM.alts hK hok
      hJ
  | .letValues ps f as k _, JK, JK', K, K', E, h, hf, hl, hr, hM, hK, hok, hJ => by
    simp only [Code.ImpureTypedInv, Code.applyF] at h ⊢
    simp only [Code.Fix] at hf
    obtain ⟨hps, hnd, ⟨rl, hrl, hpos, htys⟩, hbd, hne, ⟨fps, hfps, hsz, hfit⟩, hk⟩ := h
    obtain ⟨fps', hfps', hpt⟩ := hS.symm.exists_params hfps
    refine ⟨
      fun p hp => ⟨hK.none (hps p hp).1, (hps p hp).2⟩,
      hnd,
      ⟨rl, hS.resultLayout f ▸ hrl, hpos, htys⟩,
      hbd,
      hne,
      ⟨fps', hfps', paramTypes_size hpt ▸ hsz, hfit.mono hK.le hpt fun _ _ h => h⟩,
      Code.ImpureTypedInv.applyF hG hB hS k hk hf.2 hl.2 hr
        (hM.next fun _ h => by simpa [Code.jps] using h)
        (hK.bindParams (Params.BorrowEq.refl ps))
        (hok.bindParams fun p hp => by
          have hown := hf.1 p (Array.mem_toList_iff.1 hp)
          have hpb := (hps p hp).2.1
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hk'
            simp only [bindInfo] at hk' ⊢
            split at hk' <;> simp_all
          · intro ho _
            rw [hown] at ho; cases ho
          · intro hu _ _
            simp only [bindInfo, hpb] at hu; cases hu
          · intro ho
            rw [hown] at ho; cases ho)
        hJ
    ⟩
  | .returnValues as _, JK, JK', K, K', E, h, _, _, _, _, hK, _, _ => by
    simp only [Code.ImpureTypedInv, Code.applyF] at h ⊢
    obtain ⟨rl, objs, t, hrl, hpos, has, hlen, hobjs, it, hit, hne, hty⟩ := h
    obtain ⟨it', hit', hk', ht', -⟩ := hK.get hit
    exact ⟨
      rl, objs, t, hrl, hpos, has, hlen,
      fun a ha => (hobjs a ha).mono hK.le fun _ _ h => h,
      it', hit', by rw [hk']; exact hne, by rw [ht']; exact hty
    ⟩
  | .return x, JK, JK', K, K', E, h, _, _, _, _, hK, _, _ => by
    simp only [Code.ImpureTypedInv, Code.applyF] at h ⊢
    obtain ⟨i, hi, hk, hig, hsc⟩ := h
    obtain ⟨i', hi', hk', ht', -⟩ := hK.get hi
    exact ⟨i', hi', by rw [hk']; exact hk, by rw [ht']; exact hig, by rw [ht']; exact hsc⟩
  | .unreach _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by
    simp only [Code.ImpureTypedInv, Code.applyF]
  | .sset x i o y ty k _, JK, JK', K, K', E, h, hf, hl, hr, hM, hK, hok, hJ => by
    simp only [Code.ImpureTypedInv, Code.applyF] at h ⊢
    simp only [Code.Fix] at hf
    obtain ⟨hex, hne, hx, hy, hsc, hty, hi, ho, hk⟩ := h
    exact ⟨
      hex,
      hne,
      kind_obj_mono hK.le hx id,
      hy.mono hK.le fun _ _ h => h,
      scalarsAgree_mono hK.le hsc id,
      hty,
      hi,
      ho,
      Code.ImpureTypedInv.applyF hG hB hS k hk hf hl.2 hr
        (hM.next fun _ h => by simpa [Code.jps] using h) hK hok hJ
    ⟩
  | .uset x i y k _, JK, JK', K, K', E, h, hf, hl, hr, hM, hK, hok, hJ => by
    simp only [Code.ImpureTypedInv, Code.applyF] at h ⊢
    simp only [Code.Fix] at hf
    obtain ⟨hex, hne, hx, hy, hsc, hi, hk⟩ := h
    exact ⟨
      hex,
      hne,
      kind_obj_mono hK.le hx id,
      hy.mono hK.le fun _ _ h => h,
      scalarsAgree_mono hK.le hsc id,
      hi,
      Code.ImpureTypedInv.applyF hG hB hS k hk hf hl.2 hr
        (hM.next fun _ h => by simpa [Code.jps] using h) hK hok hJ
    ⟩
  | .oset .., _, _, _, _, _, h, _, _, _, _, _, _, _
  | .setTag .., _, _, _, _, _, h, _, _, _, _, _, _, _
  | .inc .., _, _, _, _, _, h, _, _, _, _, _, _, _
  | .dec .., _, _, _, _, _, h, _, _, _, _, _, _, _
  | .del .., _, _, _, _, _, h, _, _, _, _, _, _, _
  | .fun .., _, _, _, _, _, h, _, _, _, _, _, _, _ => by
    simp only [Code.ImpureTypedInv] at h

theorem Alts.ImpureTypedInv.applyF
    (hG : BGlob O A M s R) (hB : s.sigs.BuiltinsAgree) (hS : s.sigs.SameTypes S')
    : ∀ (alts : List (Alt .impure)) {JK JK' : JPreCtx} {K K' : KCtx} {E : FVarId → Prop}
        {d : FVarId} {rf : Bool},
      Alts.ImpureTypedInv ⟨true, false⟩ s.sigs R retTy rl? JK K E d rf alts → Alts.Fix O A M .impure s dn alts
        → Alts.InLCtx s.lctx alts → (∀ x, Alts.ResetTarget alts x → R x)
        → (∀ a ∈ alts, JpsInM M dn a.getCode) → KSame K K' → KOk O s R K' → JRel O M dn JK JK'
        → Alts.ImpureTypedInv ⟨true, true⟩ S' R retTy rl? JK' K' E d rf (Alts.applyF M dn alts)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp only [Alts.applyF, Alts.ImpureTypedInv]
  | .ctorAlt info k _ :: alts, JK, JK', K, K', E, d, rf, h, hf, hl, hr, hM, hK, hok, hJ => by
    simp only [Alts.ImpureTypedInv, Alts.applyF] at h ⊢
    simp only [Alts.Fix] at hf
    obtain ⟨hk, hrest⟩ := h
    refine ⟨
      ?_,
      Alts.ImpureTypedInv.applyF hG hB hS alts hrest hf.2 hl.2
        (fun x hx => hr x (.inr hx))
        (fun a ha => hM a (List.mem_cons_of_mem _ ha))
        hK hok hJ
    ⟩
    cases rf
    · exact Code.ImpureTypedInv.applyF hG hB hS k hk hf.1 hl.1
        (fun x hx => hr x (.inl hx))
        (hM _ List.mem_cons_self) hK hok hJ
    · exact Code.ImpureTypedInv.applyF hG hB hS k hk hf.1 hl.1
        (fun x hx => hr x (.inl hx))
        (hM _ List.mem_cons_self) (hK.refine d info) (hok.refine d info) hJ
  | .default k :: alts, JK, JK', K, K', E, d, rf, h, hf, hl, hr, hM, hK, hok, hJ => by
    simp only [Alts.ImpureTypedInv, Alts.applyF] at h ⊢
    simp only [Alts.Fix] at hf
    exact ⟨
      Code.ImpureTypedInv.applyF hG hB hS k h.1 hf.1 hl.1
        (fun x hx => hr x (.inl hx))
        (hM _ List.mem_cons_self) hK hok hJ,
      Alts.ImpureTypedInv.applyF hG hB hS alts h.2 hf.2 hl.2
        (fun x hx => hr x (.inr hx))
        (fun a ha => hM a (List.mem_cons_of_mem _ ha))
        hK hok hJ
    ⟩
  | .alt .. :: _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by
    simp only [Alts.ImpureTypedInv] at h

end

end Typing

mutual

theorem Code.Fix.resets
    : ∀ (c : Code .impure) {x : FVarId},
      Code.NoRC c → Code.Fix O A M .impure s dn c → Code.ResetTarget c x → O.contains x = true
  | .let decl k, x, hrc, h, hr => by
    simp only [Code.Fix, Code.ResetTarget] at h hr
    rcases hr with ⟨n, hh, he⟩ | hr
    · have := h.1; rw [he] at this; exact this.2
    · exact Code.Fix.resets k hrc.2 h.2 hr
  | .jp ⟨_, _, _, _, b⟩ k, x, hrc, h, hr => by
    simp only [Code.Fix, Code.ResetTarget] at h hr
    rcases hr with hr | hr
    · exact Code.Fix.resets b hrc.2.1 h.2.1 hr
    · exact Code.Fix.resets k hrc.2.2 h.2.2 hr
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x, hrc, h, hr => by
    simp only [Code.Fix, Code.ResetTarget] at h hr
    exact Alts.Fix.resets alts hrc.2 h hr
  | .letValues _ _ _ k _, x, hrc, h, hr => by
    simp only [Code.Fix, Code.ResetTarget] at h hr
    exact Code.Fix.resets k hrc.2 h.2 hr
  | .sset _ _ _ _ _ k _, x, hrc, h, hr
  | .uset _ _ _ k _, x, hrc, h, hr => by
    simp only [Code.Fix, Code.ResetTarget] at h hr
    exact Code.Fix.resets k hrc.2 h hr
  | .jmp .., _, _, _, hr
  | .return .., _, _, _, hr
  | .returnValues .., _, _, _, hr
  | .unreach .., _, _, _, hr => by
    simp only [Code.ResetTarget] at hr
  | .oset .., _, hrc, _, _
  | .setTag .., _, hrc, _, _
  | .inc .., _, hrc, _, _
  | .dec .., _, hrc, _, _
  | .del .., _, hrc, _, _
  | .fun .., _, hrc, _, _ =>
    nomatch hrc.root

theorem Alts.Fix.resets
    : ∀ (alts : List (Alt .impure)) {x : FVarId},
      Alts.NoRC alts → Alts.Fix O A M .impure s dn alts → Alts.ResetTarget alts x → O.contains x = true
  | [], _, _, _, hr => by simp only [Alts.ResetTarget] at hr
  | .ctorAlt _ k _ :: alts, x, hrc, h, hr
  | .default k :: alts, x, hrc, h, hr
  | .alt _ _ k _ :: alts, x, hrc, h, hr => by
    simp only [Alts.Fix, Alts.ResetTarget] at h hr
    rcases hr with hr | hr
    · exact Code.Fix.resets k hrc.1 h.1 hr
    · exact Alts.Fix.resets alts hrc.2 h.2 hr

end

theorem JpsInM.of_src
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls) (hpm : PMInv decls M)
    {d : Decl .impure} (hd : d ∈ decls)
    {c : Code .impure} (hv : d.value = .code c)
    : JpsInM M d.name c := by
  intro j ps hj
  have hsrc : (ParamMap.Key.jp d.name j, ps) ∈ Src decls :=
    (mem_Src decls).2 ⟨d, hd, c, hv, .inr ⟨j, rfl, hj⟩⟩
  have hmem := hpm.2 _ _ hsrc
  rw [Std.HashMap.mem_iff_isSome_getElem?] at hmem
  obtain ⟨ms, hms⟩ := Option.isSome_iff_exists.1 hmem
  obtain ⟨qs, hq, hb⟩ := hpm.1 _ ms hms
  rw [Src_unique decls hwf hq hsrc] at hb
  exact ⟨ms, hms, hb⟩

theorem PMInv.decl
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls) (hpm : PMInv decls M)
    {d : Decl .impure} (hd : d ∈ decls)
    {c : Code .impure} (hv : d.value = .code c)
    : ∃ ms, M[ParamMap.Key.decl d.name]? = some ms ∧ Params.BorrowEq d.params ms := by
  have hsrc : (ParamMap.Key.decl d.name, d.params) ∈ Src decls :=
    (mem_Src decls).2 ⟨d, hd, c, hv, .inl ⟨rfl, rfl⟩⟩
  have hmem := hpm.2 _ _ hsrc
  rw [Std.HashMap.mem_iff_isSome_getElem?] at hmem
  obtain ⟨ms, hms⟩ := Option.isSome_iff_exists.1 hmem
  obtain ⟨qs, hq, hb⟩ := hpm.1 _ ms hms
  rw [Src_unique decls hwf hq hsrc] at hb
  exact ⟨ms, hms, hb⟩

/-- `Decl.applyF M d` replaces the parameters of `d` by their entry in `M`. -/
theorem Decl.applyF_code
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls) (hpm : PMInv decls M)
    {d : Decl .impure} (hd : d ∈ decls)
    {c : Code .impure} (hv : d.value = .code c)
    : ∃ ms,
      M[ParamMap.Key.decl d.name]? = some ms ∧ Params.BorrowEq d.params ms
        ∧ Decl.applyF M d = { d with params := ms, value := .code (Code.applyF M d.name c) } := by
  obtain ⟨ms, hms, hb⟩ := hpm.decl hwf hd hv
  refine ⟨ms, hms, hb, ?_⟩
  unfold Decl.applyF
  rw [hv]
  simp only [Std.HashMap.getElem!_eq_get!_getElem?, hms, Option.get!_some,
    updParamsF_of_borrowEq hb]

/--
At the fixpoint `O`, `A`, `M` of the analysis, a declaration of the SCC typed before `inferBorrow`
is typed at the stage `borrows` with the borrow annotations of `M`.
-/
theorem Decl.ImpureTypedInv.applyF
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls)
    {d : Decl .impure} (hd : d ∈ decls)
    {S' : Sigs}
    (hpm : PMInv decls M)
    (hmap : ∀ (k : ParamMap.Key) (ms : Array (Param .impure)),
      M[k]? = some ms
        → ∀ m ∈ ms,
          (m.borrow = true → m.type.isPossibleRef = true)
            ∧ (m.type.isPossibleRef = true → m.borrow = false → O.contains m.fvarId = true))
    (hann : ∀ x, A.contains x = true → (s.lctx.letDecls .impure)[x]? = none)
    (hB : s.sigs.BuiltinsAgree) (hS : s.sigs.SameTypes S') (hrc : Decl.NoRC d)
    (h : Decl.ImpureTypedInv ⟨true, false⟩ s.sigs d)
    (hfix : DeclFix O A M .impure s d) (hl : Decl.InLCtx s.lctx d)
    : Decl.ImpureTypedInv ⟨true, true⟩ S' (Decl.applyF M d) := by
  rcases hv : d.value with c | e
  · obtain ⟨ms, hms, hb, he⟩ := Decl.applyF_code hwf hpm hd hv
    rw [he]
    unfold Decl.ImpureTypedInv at h ⊢
    replace hl := (Decl.inLCtx_code hv).1 hl
    replace hrc := hrc.code hv
    rw [hv] at h
    obtain ⟨hkn, htc⟩ := h
    have hR : Code.ResetTarget (Code.applyF M d.name c) = Code.ResetTarget c :=
      funext fun x => propext (Code.resetTarget_applyF c x)
    have hf := hfix c hv
    have hG : BGlob O A M s (Code.ResetTarget c) :=
      ⟨hmap, fun x hx => Code.Fix.resets c hrc hf.1 hx, hann⟩
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨q, hq, he⟩ := AlphaEqv.ListRel.exists_of_mem_right hb hp
      rw [he.type]
      exact hkn q hq
    · simp only
      rw [hR, ← hS.resultLayout d.name]
      exact Code.ImpureTypedInv.applyF hG hB hS c htc hf.1 hl.2
        (fun _ h => h)
        (JpsInM.of_src hwf hpm hd hv) (KSame.bindParams (fun _ => .none) hb)
        (KOk.bindParams (fun _ _ h => by cases h) (params_bOk hG hms hb hf.2 hl.1)) JRel.empty
  · unfold Decl.applyF
    rw [hv]
    unfold Decl.ImpureTypedInv at h ⊢
    rw [hv] at h ⊢
    exact h

end Lean.Compiler.LCNF.InferBorrowSpec
