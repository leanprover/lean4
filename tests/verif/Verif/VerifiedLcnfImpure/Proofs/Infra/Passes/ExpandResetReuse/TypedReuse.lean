module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedCases
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Consume
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedCases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Consume
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Typed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Conv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Pass
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic
import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Frame
import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Ctx
import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimOproj

/-!
The case of the typing proof of the output of `expandResetReuse` for a `reuse` of a pending token:
the join point for the rest, entered from the cold path (a fresh object) or the hot path (an
update of the token in place).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

/-! ## Contexts -/

theorem dt_bind_same
    {Γ Γ' : RcCtx} (h : Γ.DropsTo Γ') (x : FVarId) (ty : Expr) (m : Mode) (c : Option CtorInfo)
    : (Γ.bind x ty m c).DropsTo (Γ'.bind x ty m c) := by
  intro y
  by_cases e : y = x
  · subst e
    have := RcCtx.DropsTo.refl (Γ.bind y ty m c) y
    simpa [RcCtx.bind, RcCtx.set] using this
  · have := h y; simp only [RcCtx.bind, RcCtx.set, e, ↓ reduceIte]; exact this

theorem wf_bind_fresh
    {Γ : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo}
    (hwf : Γ.WF) (hx : Γ x = none) (hm : ∀ n e ps, m ≠ .obj n e (some ps))
    : (Γ.bind x ty m c).WF := by
  intro y i n e ps hy hmy p hp
  simp only [RcCtx.bind, RcCtx.set] at hy
  split at hy
  · grind
  · obtain ⟨j, hj, hl, hig⟩ := hwf y i n e ps hy hmy p hp
    have hpx : p ≠ x := by rintro rfl; rw [hx] at hj; cases hj
    exact ⟨j, by simp [RcCtx.bind, RcCtx.set, hpx, hj], hl, hig⟩

theorem wf_set_none
    {Γ : RcCtx} {x : FVarId}
    (hwf : Γ.WF) (hx : ∀ y i n e ps, Γ y = some i → i.mode = .obj n e (some ps) → x ∉ ps)
    : (Γ.set x none).WF := by
  intro y i n e ps hy hmy p hp
  simp only [RcCtx.set] at hy
  split at hy
  · cases hy
  · obtain ⟨j, hj, hl, hig⟩ := hwf y i n e ps hy hmy p hp
    have hpx : p ≠ x := by rintro rfl; exact hx y i n e ps hy hmy hp
    exact ⟨j, by simp [hpx, hj], hl, hig⟩

theorem argObj_after
    {Γ Γ₁ Δ : RcCtx} {b : Arg .impure} {rest : List (Arg .impure)}
    (h₁ : Γ.consumeArg b = some Γ₁) (h₂ : Γ₁.consumeArgs rest = some Δ)
    : ∀ a ∈ rest, Γ.ArgObj a → Γ₁.ArgObj a := by
  intro a ha ho
  cases a with
  | fvar x =>
    obtain ⟨i, hi, hobj⟩ := ho
    obtain ⟨i₁, hi₁, -⟩ := consumeArgs_nt h₂ _ ha
    have := consumeArg_iff.1 h₁ x
    rw [hi, hi₁] at this
    refine ⟨i₁, hi₁, ?_⟩
    unfold VarInfo.IsObj at hobj ⊢
    generalize argCnt [b] x = k at this
    rcases i with ⟨m, ty, c⟩
    cases k with
    | zero => simp only [consPt, Option.some.injEq] at this; subst this; exact hobj
    | succ k =>
      cases m <;> simp only [consPt, Option.some.injEq, reduceCtorEq] at this
      · subst this; exact hobj
      · split at this
        · simp only [Option.some.injEq] at this
          obtain ⟨m', -, rfl⟩ := Option.map_eq_some_iff.1 this
          exact hobj
        · cases this
      · subst this; exact hobj
  | _ => trivial

/-! ## The sets after a `reuse` -/

/-- The facts that the typing of a set on `r` gives about its operands. -/
def SetTy (J : RcJCtx) (Γ : RcCtx) (r : FVarId) : CodeDecl .impure → Prop
  | .uset _ _ y =>
    (∃ i, Γ r = some i ∧ i.IsExcl) ∧ (∀ j ji, J j = some ji → ji.ctx r = none)
      ∧ ∃ iy, Γ y = some iy ∧ iy.IsLive ∧ ScalarTy.ofExpr? iy.ty = some .usize
  | .sset _ _ _ y ty =>
    (∃ i, Γ r = some i ∧ i.IsExcl) ∧ (∀ j ji, J j = some ji → ji.ctx r = none)
      ∧ ∃ iy, Γ y = some iy ∧ iy.IsLive ∧ iy.ty = ty ∧ ¬ IsObjTy ty
  | _ => False

theorem setTy_back
    {J : RcJCtx} {Γ Γ₀ : RcCtx} (hd : Γ.DropsTo Γ₀)
    {r : FVarId} {d : CodeDecl .impure} (h : SetTy J Γ₀ r d)
    : SetTy J Γ r d := by
  cases d with
  | uset x i y =>
    obtain ⟨⟨ir, hr, he⟩, hJ, iy, hy, hl, hty⟩ := h
    obtain ⟨ir', hr', -, -, he', -⟩ := dt_back hd hr
    obtain ⟨iy', hy', ht, hl', -, -⟩ := dt_back hd hy
    exact ⟨⟨ir', hr', he' he⟩, hJ, iy', hy', hl' hl, by rw [← ht]; exact hty⟩
  | sset x i off y ty =>
    obtain ⟨⟨ir, hr, he⟩, hJ, iy, hy, hl, hty, hob⟩ := h
    obtain ⟨ir', hr', -, -, he', -⟩ := dt_back hd hr
    obtain ⟨iy', hy', ht, hl', -, -⟩ := dt_back hd hy
    exact ⟨⟨ir', hr', he' he⟩, hJ, iy', hy', hl' hl, by rw [← ht]; exact hty, hob⟩
  | _ => exact h.elim

/-- The sets after a `reuse` are typed `uset`s and `ssets`, and any of them can be left out. -/
theorem sets_typed {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {r : FVarId}
    {k₀ : Code .impure}
    : ∀ (ds : List (CodeDecl .impure)) (Γ : RcCtx),
      (∀ d ∈ ds, SetOn r d) → RcTyped S rt rl? J Γ (ds.foldr attachCodeDecl k₀)
        → (∀ d ∈ ds, SetTy J Γ r d)
          ∧ ∀ (P : CodeDecl .impure → Bool),
            RcTyped S rt rl? J Γ ((ds.filter P).foldr attachCodeDecl k₀)
  | [], Γ, _, h => ⟨fun _ hd => (by cases hd), fun _ => h⟩
  | d :: ds, Γ, hs, h => by
    have hds : ∀ d ∈ ds, SetOn r d := fun d hd => hs d (List.mem_cons_of_mem _ hd)
    have back
        : ∀ {Γ₀ : RcCtx} {c : Code .impure},
          Γ.DropsTo Γ₀ → (Γ₀ = Γ ∨ Γ₀.WF) → RcTyped S rt rl? J Γ₀ c
            → RcTyped S rt rl? J Γ c := fun hd hw hc => by
      rcases hw with rfl | hw
      · exact hc
      · exact .weaken hd hw hc
    have hdon := hs d List.mem_cons_self
    cases d with
    | uset x i y h' =>
      simp only [SetOn] at hdon
      subst hdon
      obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv h
      cases hh with
      | uset hx hm hy hl hty hJ hk =>
        obtain ⟨ih1, ih2⟩ := sets_typed ds Γ₀ hds hk
        refine ⟨fun d' hd' => ?_, fun P => ?_⟩
        · rcases List.mem_cons.1 hd' with rfl | hd'
          · exact setTy_back hd ⟨⟨_, hx, ⟨1, none, hm⟩⟩, hJ, _, hy, hl, hty⟩
          · exact setTy_back hd (ih1 d' hd')
        · simp only [List.filter_cons]
          split
          · exact back hd hw (.uset hx hm hy hl hty hJ (ih2 P))
          · exact back hd hw (ih2 P)
    | sset x i off y ty h' =>
      simp only [SetOn] at hdon
      subst hdon
      obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv h
      cases hh with
      | sset hx hm hy hl hyt hty hJ hk =>
        obtain ⟨ih1, ih2⟩ := sets_typed ds Γ₀ hds hk
        refine ⟨fun d' hd' => ?_, fun P => ?_⟩
        · rcases List.mem_cons.1 hd' with rfl | hd'
          · exact setTy_back hd ⟨⟨_, hx, ⟨1, none, hm⟩⟩, hJ, _, hy, hl, hyt, hty⟩
          · exact setTy_back hd (ih1 d' hd')
        · simp only [List.filter_cons]
          split
          · exact back hd hw (.sset hx hm hy hl hyt hty hJ (ih2 P))
          · exact back hd hw (ih2 P)
    | oset x i y h' =>
      obtain ⟨Γ₀, -, -, hh⟩ := rcTyped_inv h
      cases hh
    | _ => exact (hdon).elim

theorem argObj_afterArgs
    : ∀ {Γ Γ₁ Δ : RcCtx} {as rest : List (Arg .impure)},
      Γ.consumeArgs as = some Γ₁ → Γ₁.consumeArgs rest = some Δ
        → ∀ a ∈ rest, Γ.ArgObj a → Γ₁.ArgObj a
  | _, _, _, [], _, h, _ => by cases h; exact fun _ _ h => h
  | Γ, Γ₁, Δ, b :: as, rest, h, h₂ => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ', h1, h2⟩ := h
    have h3 : Γ'.consumeArgs (as ++ rest) = some Δ := by rw [consumeArgs_append, h2]; exact h₂
    intro a ha ho
    exact argObj_afterArgs h2 h₂ a ha (argObj_after h1 h3 a (List.mem_append_right _ ha) ho)

/-! ## The jump to the join point of a `reuse` -/

/-- The kind of the join point of a `reuse`: its parameter is exclusive if it may be a pointer. -/
def reuseKind (ty : Expr) : JKind := if ty.isPossibleRef then .reuse else .normal

theorem typed_jmp_r
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {rjp a : FVarId} {ji : JInfoTok}
    {rp : Param .impure} {ia : VarInfo}
    (hJ : J rjp = some ji) (hps : ji.params = #[rp]) (hrb : rp.borrow = false)
    (hkind : ji.kind = reuseKind rp.type) (ha : Γ a = some ia) (hfit : ArgFits Γ (.fvar a) rp.type)
    (hm : ia.mode = .obj 1 true none ∨ (ia.mode = .nonref ∧ rp.type.isPossibleRef = false))
    (hd : (Γ.set a none).DropsTo ji.ctx) (hX : X.JumpsTo ji)
    : RcTypedTok S rt rl? J Γ X (.jmp rjp #[.fvar a]) := by
  by_cases hp : rp.type.isPossibleRef = true
  · rcases hm with h | ⟨_, h⟩
    · exact .jmpReuse hJ (by simp [hkind, reuseKind, hp]) (by simp [hps]) ha h hfit hd hX
    · rw [hp] at h; cases h
  · have hk : ji.kind = .normal := by simp [hkind, reuseKind, hp]
    have hpl : ji.params.toList = [rp] := by simp [hps]
    have hda : ji.ctx a = none := by
      have := hd a
      simp only [RcCtx.set, ↓ reduceIte] at this
      cases e : ji.ctx a with
      | none => rfl
      | some _ => rw [e] at this; cases this
    have hcons : ∃ Γ₁, Γ.consume a = some Γ₁ ∧ Γ₁.DropsTo ji.ctx := by
      rcases ia with ⟨m, ty, c⟩
      rcases hm with h | ⟨h, -⟩ <;> simp only at h <;> subst h
      · refine ⟨Γ.set a none, ?_, hd⟩
        simp [RcCtx.consume, RcCtx.consumeN, ha, Mode.obj?]
      · refine ⟨Γ, by simp [RcCtx.consume, RcCtx.consumeN, ha], fun y => ?_⟩
        by_cases e : y = a
        · subst e; rw [ha, hda]; trivial
        · have := hd y; simp only [RcCtx.set, e, ↓ reduceIte] at this; exact this
    obtain ⟨Γ₁, h1, h2⟩ := hcons
    refine .jmp hJ hk (by simp [hps]) (by rw [hpl]; exact ⟨hfit, trivial⟩) ?_ ?_ h2 hX
    · rw [hpl]; simp [RcCtx.consumeArgsWith, hrb, RcCtx.consumeArg, h1]
    · rw [hpl]; simp [BorrowArgsBacked, hrb]

/-! ## The hot path of a `reuse` -/

section
variable {L : LetVals} {t rjp p : FVarId} {xs : Array (Arg .impure)}

/-- The `oset`s of the hot path for the arguments before `m`. -/
def fastCode (L : LetVals) (t : FVarId) (xs : Array (Arg .impure)) (rjp p : FVarId) (m : Nat)
    : Code .impure :=
  (List.range m).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
    if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code

theorem reuseFastF_eq (info : CtorInfo) (u : Bool)
    : reuseFastF L t info u xs rjp p
      = if u then
          .setTag t info.cidx (fastCode L t xs rjp p xs.size)
        else
          fastCode L t xs rjp p xs.size :=
  rfl

theorem fastCode_succ (m : Nat)
    : fastCode L t xs rjp p (m + 1)
      = if ! isSelfOsetF L p m xs[m]! then
          .oset t m xs[m]! (fastCode L t xs rjp p m)
        else
          fastCode L t xs rjp p m := by
  unfold fastCode; rw [List.range_succ, List.foldl_append]; rfl

/-- The arguments of the `oset`s before `m`, in the order of the code. -/
def nsArgs (L : LetVals) (xs : Array (Arg .impure)) (p : FVarId) (m : Nat) : List (Arg .impure) :=
  (((List.range m).filter fun i => ! isSelfOsetF L p i xs[i]!).map (xs[·]!)).reverse

theorem nsArgs_succ (m : Nat)
    : nsArgs L xs p (m + 1)
      = if ! isSelfOsetF L p m xs[m]! then xs[m]! :: nsArgs L xs p m else nsArgs L xs p m := by
  simp only [nsArgs, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split <;> simp

/-- The self arguments. -/
def selfIdx (L : LetVals) (xs : Array (Arg .impure)) (p : FVarId) : List Nat :=
  (List.range xs.size).filter fun i => isSelfOsetF L p i xs[i]!

theorem args_perm : xs.toList.Perm ((selfIdx L xs p).map (xs[·]!) ++ nsArgs L xs p xs.size) := by
  have h0 : xs.toList = (List.range xs.size).map (xs[·]!) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [Array.length_toList, List.getElem_map, List.getElem_range] at h1 h2 ⊢
    simp [getElem!_pos xs i h1]
  rw [h0, selfIdx, nsArgs]
  refine ((List.filter_append_perm (fun i => isSelfOsetF L p i xs[i]!) _).map _).symm.trans ?_
  rw [List.map_append]
  refine List.Perm.append_left _ ?_
  exact (List.reverse_perm _).symm

theorem jumpsTo_congr
    {X X' : TokCtx} {ji : JInfoTok}
    (h : (X.setTok t none).JumpsTo ji) (ht : ∀ y, y ≠ t → X'.toks y = X.toks y)
    (hf : ∀ y q j, X.flds y = some (q, j) → q ≠ t → y ≠ t → X'.flds y = some (q, j))
    (hfl : ∀ y q j, ji.flds y = some (q, j) → q ≠ t ∧ y ≠ t)
    : (X'.setTok t none).JumpsTo ji := by
  refine ⟨fun t' ti' h' => ?_, fun y q j h' hq => ?_⟩
  · obtain ⟨ti, h1, h2⟩ := h.1 t' ti' h'
    have htt : t' ≠ t := by rintro rfl; simp [TokCtx.setTok] at h1
    simp only [TokCtx.setTok, htt, ↓ reduceIte] at h1 ⊢
    rw [ht t' htt]
    exact ⟨ti, h1, h2⟩
  · have := h.2 y q j h' hq
    simp only [TokCtx.setTok] at this ⊢
    exact hf y q j this (hfl y q j h').1 (hfl y q j h').2

theorem fast_osets
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {ji : JInfoTok}
    {rp : Param .impure}
    (hJ : J rjp = some ji) (hps : ji.params = #[rp]) (hrb : rp.borrow = false)
    (hkind : ji.kind = reuseKind rp.type) (hrpty : IsObjTy rp.type)
    (hJt : ∀ j' ji', J j' = some ji' → ji'.ctx t = none ∧ ji'.toks t = none)
    (hfl : ∀ y q j, ji.flds y = some (q, j) → q ≠ t ∧ y ≠ t)
    : ∀ m,
      m ≤ xs.size
        → ∀ (Γ Δ : RcCtx) (X : TokCtx) (G : List Nat),
          X.toks t = some ⟨tobject, none, G⟩ → (∀ g ∈ G, g < m ∧ isSelfOsetF L p g xs[g]! = false)
            → (X.setTok t none).JumpsTo ji → Γ t = none → (∀ a ∈ nsArgs L xs p m, Γ.ArgObj a)
            → Γ.consumeArgs (nsArgs L xs p m) = some Δ → Δ.WF → Δ.DropsTo ji.ctx
            → RcTypedTok S rt rl? J Γ X (fastCode L t xs rjp p m)
  | 0, _, Γ, Δ, X, G, hX, hG, hJX, hΓt, _, hc, _, hd => by
    have hG0 : G = [] := List.eq_nil_iff_forall_not_mem.2 fun g hg => by have := (hG g hg).1; omega
    subst hG0
    simp only [nsArgs, List.range_zero, List.filter_nil, List.map_nil, List.reverse_nil,
        RcCtx.consumeArgs, Option.some.injEq]
      at hc
    subst hc
    refine .convert hX rfl rfl hΓt tobject_isPossibleRef ?_
    have hpr : tobject.isPossibleRef = true := tobject_isPossibleRef
    refine typed_jmp_r (ia := ⟨.obj 1 true none, tobject, none⟩) hJ hps hrb hkind
      (by simp [RcCtx.set]) ⟨⟨.obj 1 true none, tobject, none⟩, by simp [RcCtx.set], ?_, ?_⟩
      (.inl rfl) ?_ hJX
    · exact ⟨fun _ => hrpty, fun _ => isObjTy_of_possibleRef hpr⟩
    · exact fun h => absurd h (not_ignored_of_possibleRef hpr)
    · have : (Γ.set t (some ⟨.obj 1 true none, tobject, none⟩)).set t none = Γ := by
        funext y
        by_cases e : y = t
        · subst e; simp [RcCtx.set, hΓt]
        · simp [RcCtx.set, e]
      rw [this]
      exact hd
  | m + 1, hm, Γ, Δ, X, G, hX, hG, hJX, hΓt, hao, hc, hwf, hd => by
    rw [fastCode_succ]
    rw [nsArgs_succ] at hao hc
    by_cases hs : isSelfOsetF L p m xs[m]! = true
    · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓ reduceIte] at hao hc ⊢
      refine fast_osets hJ hps hrb hkind hrpty hJt hfl m (by omega) Γ Δ X G hX
        (fun g hg => ?_)
        hJX hΓt hao hc hwf hd
      obtain ⟨h1, h2⟩ := hG g hg
      refine ⟨?_, h2⟩
      have : g ≠ m := by rintro rfl; rw [hs] at h2; cases h2
      omega
    · simp only [hs, Bool.not_false, ↓ reduceIte] at hao hc ⊢
      simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
      obtain ⟨Γ₁, h1, h2⟩ := hc
      refine .oset hX rfl (hao _ List.mem_cons_self) h1 (consumeArgs_wf_back h2 hwf) hJt ?_
      refine fast_osets hJ hps hrb hkind hrpty hJt hfl m (by omega) Γ₁ Δ _ (G.filter (· ≠ m))
        (by simp [TokCtx.setTok])
        (fun g hg => ?_)
        ?_ ((consumeArg_weak h1).dom hΓt)
        (fun a ha => argObj_after h1 h2 a ha (hao a (List.mem_cons_of_mem _ ha)))
        h2 hwf hd
      · grind
      · refine jumpsTo_congr hJX
          (fun y hy => by simp [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hy])
          (fun y q j hy hq hyt => ?_)
          hfl
        simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hyt, ↓ reduceIte, hy]
        simp [hq]

theorem covers_A
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {ji : JInfoTok}
    {c : Code .impure}
    (hfl : ∀ y q j, ji.flds y = some (q, j) → q ≠ t ∧ y ≠ t)
    : ∀ (Sx : List Nat) (Γ : RcCtx) (X : TokCtx) (G : List Nat) (rest : List (Arg .impure))
        (Δ : RcCtx),
      Sx.Nodup → (∀ s ∈ Sx, ∃ y, xs[s]! = .fvar y ∧ X.flds y = some (t, s))
        → X.toks t = some ⟨tobject, none, G⟩ → (X.setTok t none).JumpsTo ji → Γ t = none
        → (∀ a ∈ Sx.map (xs[·]!), Γ.ArgObj a) → Γ.consumeArgs (Sx.map (xs[·]!) ++ rest) = some Δ
        → Δ.WF
        → (∀ Γ' X',
          Γ.consumeArgs (Sx.map (xs[·]!)) = some Γ'
            → X'.toks t = some ⟨tobject, none, G.filter (· ∉ Sx)⟩ → (X'.setTok t none).JumpsTo ji
            → RcTypedTok S rt rl? J Γ' X' c)
        → RcTypedTok S rt rl? J Γ X c
  | [], Γ, X, G, _, _, _, _, hX, hJX, _, _, _, _, k =>
    k Γ X rfl (by rw [List.filter_eq_self.2 (by simp)]; exact hX) hJX
  | s :: Sx, Γ, X, G, rest, Δ, hnd, hfa, hX, hJX, hΓt, hao, hc, hwf, k => by
    obtain ⟨y, hy, hfy⟩ := hfa s List.mem_cons_self
    simp only [List.map_cons, List.cons_append, RcCtx.consumeArgs, Option.bind_eq_bind,
        Option.bind_eq_some_iff]
      at hc
    obtain ⟨Γ₁, h1, h2⟩ := hc
    rw [hy] at h1
    have hao0 := hao _ List.mem_cons_self
    simp only [hy] at hao0
    have hyt : y ≠ t := fun e => by obtain ⟨_, h, _⟩ := consumeArg_nt h1; rw [e, hΓt] at h; cases h
    refine .cover hX rfl hfy hao0 h1 (consumeArgs_wf_back h2 hwf) ?_
    have hnd' := List.nodup_cons.1 hnd
    refine covers_A hfl Sx Γ₁ _ (G.filter (· ≠ s)) rest Δ hnd'.2
      (fun s' hs' => ?_)
      (by simp [TokCtx.setTok]) ?_ ((consumeArg_weak h1).dom hΓt)
      (fun a ha => ?_)
      h2 hwf
      (fun Γ' X' h3 h4 h5 => k Γ' X' ?_ ?_ h5)
    · obtain ⟨y', hy', hfy'⟩ := hfa s' (List.mem_cons_of_mem _ hs')
      have hss : s' ≠ s := fun e => hnd'.1 (e ▸ hs')
      refine ⟨y', hy', ?_⟩
      have hy't : y' ≠ t := fun e => by
        have hm : Arg.fvar y' ∈ (Sx.map (xs[·]!) ++ rest) :=
          List.mem_append_left _ (by simp only [List.mem_map]; exact ⟨s', hs', hy'⟩)
        obtain ⟨_, h, _⟩ := consumeArgs_nt h2 _ hm
        rw [e, (consumeArg_weak h1).dom hΓt] at h
        cases h
      simp [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hy't, hfy', hss]
    · refine jumpsTo_congr hJX
        (fun y hy => by simp [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hy])
        (fun y' q j hy' hq hyt' => ?_)
        hfl
      simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hyt', ↓ reduceIte, hy']
      simp [hq]
    · exact argObj_after h1 h2 a (List.mem_append_left _ ha)
        (hao a (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ ha))
    · simp only [List.map_cons, RcCtx.consumeArgs, Option.bind_eq_bind, hy]
      rw [h1]
      exact h3
    · have e : (G.filter (· ≠ s)).filter (· ∉ Sx) = G.filter (· ∉ s :: Sx) := by
        rw [List.filter_filter]; apply List.filter_congr; intro g _; by_cases h : g = s <;> simp [h]
      rw [h4, e]

theorem leaks_B {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {X : TokCtx}
    {c : Code .impure}
    : ∀ (Sx : List Nat) (Γ : RcCtx) (rest : List (Arg .impure)) (Δ : RcCtx),
      Γ.consumeArgs (Sx.map (xs[·]!) ++ rest) = some Δ → Δ.WF
        → (∀ Γ', Γ.consumeArgs (Sx.map (xs[·]!)) = some Γ' → RcTypedTok S rt rl? J Γ' X c)
        → RcTypedTok S rt rl? J Γ X c
  | [], Γ, _, _, _, _, k => k Γ rfl
  | s :: Sx, Γ, rest, Δ, hc, hwf, k => by
    simp only [List.map_cons, List.cons_append, RcCtx.consumeArgs, Option.bind_eq_bind,
        Option.bind_eq_some_iff]
      at hc
    obtain ⟨Γ₁, h1, h2⟩ := hc
    cases e : xs[s]! with
    | fvar y =>
      rw [e] at h1
      refine .leak h1 (consumeArgs_wf_back h2 hwf) ?_
      exact leaks_B Sx Γ₁ rest Δ h2 hwf fun Γ' h3 =>
        k Γ' (by
          simp only [List.map_cons, RcCtx.consumeArgs, Option.bind_eq_bind, e]; rw [h1]; exact h3)
    | erased =>
      rw [e] at h1
      simp only [RcCtx.consumeArg, Option.some.injEq] at h1
      subst h1
      exact leaks_B Sx Γ rest Δ h2 hwf fun Γ' h3 =>
        k Γ' (by
          simp only [List.map_cons, RcCtx.consumeArgs, Option.bind_eq_bind, e, RcCtx.consumeArg,
            Option.bind_some]
          exact h3)
    | type _ h => cases h

end

section
variable {L : LetVals} {t rjp p : FVarId} {xs : Array (Arg .impure)}

theorem mem_selfArgs {a : Arg .impure} (h : a ∈ (selfIdx L xs p).map (xs[·]!)) : a ∈ xs.toList :=
  (args_perm (L := L) (p := p)).mem_iff.2 (List.mem_append_left _ h)

theorem mem_nsArgs {a : Arg .impure} (h : a ∈ nsArgs L xs p xs.size) : a ∈ xs.toList :=
  (args_perm (L := L) (p := p)).mem_iff.2 (List.mem_append_right _ h)

theorem fast_tail
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {ji : JInfoTok}
    {rp : Param .impure} {info : CtorInfo}
    {u : Bool} (hJ : J rjp = some ji) (hps : ji.params = #[rp]) (hrb : rp.borrow = false)
    (hkind : ji.kind = reuseKind rp.type) (hrpty : IsObjTy rp.type)
    (hJt : ∀ j' ji', J j' = some ji' → ji'.ctx t = none ∧ ji'.toks t = none)
    (hfl : ∀ y q j, ji.flds y = some (q, j) → q ≠ t ∧ y ≠ t) (hcidx : info.cidx ≤ maxCtorTag)
    {Γ Δ : RcCtx} {X : TokCtx} {G : List Nat} (hX : X.toks t = some ⟨tobject, none, G⟩)
    (hG : ∀ g ∈ G, g < xs.size ∧ isSelfOsetF L p g xs[g]! = false)
    (hJX : (X.setTok t none).JumpsTo ji) (hΓt : Γ t = none)
    (hao : ∀ a ∈ nsArgs L xs p xs.size, Γ.ArgObj a)
    (hc : Γ.consumeArgs (nsArgs L xs p xs.size) = some Δ) (hwf : Δ.WF) (hd : Δ.DropsTo ji.ctx)
    : RcTypedTok S rt rl? J Γ X (reuseFastF L t info u xs rjp p) := by
  rw [reuseFastF_eq]
  split
  · refine .setTag hX rfl hcidx hJt ?_
    refine fast_osets hJ hps hrb hkind hrpty hJt hfl xs.size (Nat.le_refl _) Γ Δ _ G
      (by simp [TokCtx.setFld, hX]) hG ?_ hΓt hao hc hwf hd
    refine jumpsTo_congr hJX (fun y _ => rfl) (fun y q j hy _ hyt => ?_) hfl
    simp [TokCtx.setFld, hyt, hy]
  · exact fast_osets hJ hps hrb hkind hrpty hJt hfl xs.size (Nat.le_refl _) Γ Δ X G hX hG hJX hΓt
      hao hc hwf hd

/--
The hot path of a `reuse`, either with all fields of the token garbage and covered by the self
arguments, or with no garbage, leaking the self arguments.
-/
theorem typed_fast
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {ji : JInfoTok}
    {rp : Param .impure} {info : CtorInfo}
    {u : Bool} (hJ : J rjp = some ji) (hps : ji.params = #[rp]) (hrb : rp.borrow = false)
    (hkind : ji.kind = reuseKind rp.type) (hrpty : IsObjTy rp.type)
    (hJt : ∀ j' ji', J j' = some ji' → ji'.ctx t = none ∧ ji'.toks t = none)
    (hfl : ∀ y q j, ji.flds y = some (q, j) → q ≠ t ∧ y ≠ t) (hcidx : info.cidx ≤ maxCtorTag)
    {Γ Δ : RcCtx} {X : TokCtx} {G : List Nat} (hX : X.toks t = some ⟨tobject, none, G⟩)
    (hJX : (X.setTok t none).JumpsTo ji) (hΓt : Γ t = none) (hao : ∀ a ∈ xs.toList, Γ.ArgObj a)
    (hc : Γ.consumeArgs ((selfIdx L xs p).map (xs[·]!) ++ nsArgs L xs p xs.size) = some Δ)
    (hwf : Δ.WF) (hd : Δ.DropsTo ji.ctx)
    (hG : (G = List.range xs.size
        ∧ ∀ s ∈ selfIdx L xs p, ∃ y, xs[s]! = .fvar y ∧ X.flds y = some (t, s))
      ∨ G = [])
    : RcTypedTok S rt rl? J Γ X (reuseFastF L t info u xs rjp p) := by
  have hcont
      : ∀ Γ',
        Γ.consumeArgs ((selfIdx L xs p).map (xs[·]!)) = some Γ'
          → Γ'.consumeArgs (nsArgs L xs p xs.size) = some Δ ∧ Γ' t = none
            ∧ ∀ a ∈ nsArgs L xs p xs.size, Γ'.ArgObj a := by
    intro Γ' h3
    have h4 : Γ'.consumeArgs (nsArgs L xs p xs.size) = some Δ := by
      rw [consumeArgs_append, h3] at hc; exact hc
    exact ⟨
      h4,
      (consumeArgs_weak h3).dom hΓt,
      fun a ha => argObj_afterArgs h3 h4 a ha (hao a (mem_nsArgs ha))
    ⟩
  rcases hG with ⟨rfl, hfa⟩ | rfl
  · refine covers_A hfl (selfIdx L xs p) Γ X _ (nsArgs L xs p xs.size) Δ (List.nodup_range.filter _)
      hfa hX hJX hΓt
      (fun a ha => hao a (mem_selfArgs ha))
      hc hwf
      fun Γ' X' h3 h4 h5 => ?_
    obtain ⟨h6, h7, h8⟩ := hcont Γ' h3
    refine fast_tail hJ hps hrb hkind hrpty hJt hfl hcidx h4 (fun g hg => ?_) h5 h7 h8 h6 hwf hd
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, selfIdx] at hg
    refine ⟨hg.1, ?_⟩
    cases e : isSelfOsetF L p g xs[g]!
    · rfl
    · exact absurd ⟨hg.1, e⟩ hg.2
  · refine leaks_B (selfIdx L xs p) Γ (nsArgs L xs p xs.size) Δ hc hwf fun Γ' h3 => ?_
    obtain ⟨h6, h7, h8⟩ := hcont Γ' h3
    exact fast_tail hJ hps hrb hkind hrpty hJt hfl hcidx hX
      (fun g hg => by cases hg)
      hJX h7 h8 h6 hwf hd

end

/-! ## The context of the join point of a `reuse` -/

theorem consPt_back
    {o : Option VarInfo} {k : Nat} {i : VarInfo} (h : consPt o k = some (some i))
    {n : Nat} {e : Bool} {ps : List FVarId} (hm : i.mode = .obj n e (some ps))
    : ∃ i₀ n₀ e₀, o = some i₀ ∧ i₀.mode = .obj n₀ e₀ (some ps) ∧ i₀.ty = i.ty := by
  rcases o with _ | ⟨m, ty, c⟩
  · cases k <;> simp [consPt] at h
  cases k with
  | zero => simp only [consPt, Option.some.injEq] at h; subst h; exact ⟨_, n, e, rfl, hm, rfl⟩
  | succ k =>
    cases m with
    | obj n₀ e₀ b =>
      simp only [consPt] at h
      split at h
      · simp only [Option.some.injEq] at h
        rw [obj?_eq] at h
        split at h
        · cases h
        · grind
      · cases h
    | nonref | persistent => simp only [consPt, Option.some.injEq] at h; subst h; cases hm
    | token => simp [consPt] at h

theorem consumeArgs_back
    {Γ Γ₁ : RcCtx} {as : List (Arg .impure)} (h : Γ.consumeArgs as = some Γ₁)
    {y : FVarId} {i : VarInfo} (hy : Γ₁ y = some i)
    {n : Nat} {e : Bool} {ps : List FVarId} (hm : i.mode = .obj n e (some ps))
    : ∃ i₀ n₀ e₀, Γ y = some i₀ ∧ i₀.mode = .obj n₀ e₀ (some ps) := by
  have := consumeArgs_iff.1 h y
  rw [hy] at this
  obtain ⟨i₀, n₀, e₀, h1, h2, -⟩ := consPt_back this hm
  exact ⟨i₀, n₀, e₀, h1, h2⟩

/-- Some entry of `o` is backed by `x`. -/
def BackX (o : Option VarInfo) (x : FVarId) : Prop :=
  ∃ i n e ps, o = some i ∧ i.mode = .obj n e (some ps) ∧ x ∈ ps

/--
`Γ''` without `x`, where the variables that `Γ''` backs by `x` keep their information of `Γ'`.
-/
noncomputable def xfree (Γ' Γ'' : RcCtx) (x : FVarId) : RcCtx := fun y =>
  if y = x then
    none
  else if BackX (Γ'' y) x then
    Γ' y
  else
    Γ'' y

theorem xfree_props
    {Γ' Γ'' : RcCtx} {x : FVarId} (hd : Γ'.DropsTo Γ'') (hwf : Γ''.WF)
    (hx : ∀ y i n e ps, y ≠ x → Γ' y = some i → i.mode = .obj n e (some ps) → x ∉ ps)
    : (∀ y, y ≠ x → DropPt (Γ' y) (xfree Γ' Γ'' x y)) ∧ (xfree Γ' Γ'' x).WF
      ∧ (∀ y, y ≠ x → DropPt (xfree Γ' Γ'' x y) (Γ'' y)) ∧ xfree Γ' Γ'' x x = none := by
  have hrepl : ∀ y, y ≠ x → BackX (Γ'' y) x → ∃ i, Γ' y = some i ∧ i.mode = .nonref := by
    rintro y hyx ⟨i'', n, e, ps, hy'', hm'', hxp⟩
    have := hd y
    rw [hy''] at this
    cases e' : Γ' y with
    | none => rw [e'] at this; cases this
    | some i =>
      rw [e'] at this
      obtain ⟨-, -, hm⟩ := this
      rcases i with ⟨m, ty, c⟩
      rcases i'' with ⟨m'', ty'', c''⟩
      simp only at hm hm'' ⊢
      subst hm''
      cases m with
      | nonref => exact ⟨_, rfl, rfl⟩
      | obj n₀ e₀ b₀ =>
        obtain ⟨-, -, hb⟩ := hm
        rcases hb with rfl | ⟨-, hb⟩
        · exact absurd hxp (hx y _ n₀ e₀ ps hyx e' rfl)
        · cases hb
      | persistent | token => exact hm.elim
  refine ⟨fun y hyx => ?_, fun y i n e ps hy hm q hq => ?_, fun y hyx => ?_, by simp [xfree]⟩
  · simp only [xfree, hyx, ↓ reduceIte]
    split
    · exact dropPt_refl _
    · exact hd y
  · simp only [xfree] at hy
    split at hy
    · cases hy
    · rename_i hyx
      split at hy
      · grind
      · rename_i hnb
        obtain ⟨j, hj, hl, hig⟩ := hwf y i n e ps hy hm q hq
        have hqx : q ≠ x := by rintro rfl; exact hnb ⟨i, n, e, ps, hy, hm, hq⟩
        simp only [xfree, hqx, ↓ reduceIte]
        split
        · obtain ⟨i₀, h0, hm0⟩ := hrepl q hqx (by assumption)
          refine ⟨i₀, h0, by simp [VarInfo.IsLive, hm0], ?_⟩
          have := hd q
          rw [h0, hj] at this
          rw [← this.1]
          exact hig
        · exact ⟨j, hj, hl, hig⟩
  · simp only [xfree, hyx, ↓ reduceIte]
    split
    · exact hd y
    · exact dropPt_refl _

/-! ## The cold path of a `reuse` -/

/-- The facts that a self set on the fresh object `a` needs about its operand. -/
def SetTyC (Γ : RcCtx) (a : FVarId) : CodeDecl .impure → Prop
  | .uset _ _ y => y ≠ a ∧ ∃ iy, Γ y = some iy ∧ iy.IsLive ∧ ScalarTy.ofExpr? iy.ty = some .usize
  | .sset _ _ _ y ty => y ≠ a ∧ ∃ iy, Γ y = some iy ∧ iy.IsLive ∧ iy.ty = ty ∧ ¬ IsObjTy ty
  | _ => False

def remapOne (a : FVarId) : CodeDecl .impure → CodeDecl .impure
  | .oset _ i y => .oset a i y
  | .sset _ i offset y ty => .sset a i offset y ty
  | .uset _ i y => .uset a i y
  | _ => unreachable!

theorem remapSetsF_toList (a : FVarId) (sets : Array (CodeDecl .impure))
    : (remapSetsF a sets).toList = sets.toList.map (remapOne a) := by
  simp only [remapSetsF, Array.toList_map]
  apply List.map_congr_left
  intro d _
  cases d <;> rfl

theorem slow_sets
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {ji : JInfoTok}
    {rp : Param .impure} {rjp a : FVarId}
    {ty : Expr} {info : CtorInfo} (hJ : J rjp = some ji) (hps : ji.params = #[rp])
    (hrb : rp.borrow = false) (hkind : ji.kind = reuseKind rp.type) (hrpty : rp.type = ty)
    (hJa : ∀ j ji', J j = some ji' → ji'.ctx a = none ∧ ji'.toks a = none) (hja : ji.ctx a = none)
    (hfla : ∀ y q j, ji.flds y = some (q, j) → y ≠ a)
    : ∀ (ds : List (CodeDecl .impure)) (X : TokCtx),
      (∀ d ∈ ds, SetTyC ji.ctx a d) → (ds ≠ [] → ty.isPossibleRef = true) → X.JumpsTo ji
        → RcTypedTok S rt rl? J (ji.ctx.bind a ty (.obj 1 true none) (some info)) X
          ((ds.map (remapOne a)).foldr attachCodeDecl (.jmp rjp #[.fvar a]))
  | [], X, _, _, hJX => by
    simp only [List.map_nil, List.foldr_nil]
    have hset : (ji.ctx.bind a ty (.obj 1 true none) (some info)).set a none = ji.ctx := by
      funext y
      by_cases e : y = a
      · subst e; simp [RcCtx.set, hja]
      · simp [RcCtx.bind, RcCtx.set, e]
    let ia : VarInfo := ⟨if ty.isPossibleRef then .obj 1 true none else .nonref, ty, some info⟩
    refine typed_jmp_r (ia := ia) hJ hps hrb hkind (by simp [RcCtx.bind, RcCtx.set, ia])
      ⟨ia, by simp [RcCtx.bind, RcCtx.set, ia], by rw [hrpty], fun h => by rw [hrpty]; exact .inl h⟩
      ?_ (by rw [hset]; exact RcCtx.DropsTo.refl _) hJX
    by_cases hp : ty.isPossibleRef = true
    · exact .inl (by simp [ia, hp])
    · exact .inr ⟨by simp [ia, hp], by rw [hrpty]; simpa using hp⟩
  | d :: ds, X, hs, hp, hJX => by
    have hp' : ty.isPossibleRef = true := hp (by simp)
    have hds : ∀ d ∈ ds, SetTyC ji.ctx a d := fun d hd => hs d (List.mem_cons_of_mem _ hd)
    have hJX' : (X.setFld a none).JumpsTo ji :=
      ⟨hJX.1, fun y q j h hq => by simp [TokCtx.setFld, hfla y q j h, hJX.2 y q j h hq]⟩
    have hrest :=
      slow_sets (S := S) (rt := rt) (rl? := rl?) (info := info) hJ hps hrb hkind hrpty hJa hja hfla ds
        (X.setFld a none) hds
        (fun _ => hp')
        hJX'
    have hax
        : (ji.ctx.bind a ty (.obj 1 true none) (some info)) a
          = some ⟨.obj 1 true none, ty, some info⟩ := by
      simp [RcCtx.bind, RcCtx.set, hp']
    have hyy
        : ∀ y,
          y ≠ a → (ji.ctx.bind a ty (.obj 1 true none) (some info)) y = ji.ctx y := fun y hy => by
      simp [RcCtx.bind, RcCtx.set, hy]
    have hsd := hs d List.mem_cons_self
    cases d with
    | uset x i y h' =>
      obtain ⟨hya, iy, hy, hl, hty⟩ := hsd
      exact .uset hax rfl (by rw [hyy y hya]; exact hy) hl hty hJa hrest
    | sset x i off y ty' h' =>
      obtain ⟨hya, iy, hy, hl, hyt, hty⟩ := hsd
      exact .sset hax rfl (by rw [hyy y hya]; exact hy) hl hyt hty hJa hrest
    | _ => exact hsd.elim

theorem typed_slow
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {ji : JInfoTok}
    {rp : Param .impure} {rjp a : FVarId}
    {abn : Name} {decl : LetDecl .impure} {info : CtorInfo} {xs : Array (Arg .impure)}
    {selfSets : Array (CodeDecl .impure)} {Γ Γ₁ : RcCtx} {X : TokCtx}
    (hJ : J rjp = some ji) (hps : ji.params = #[rp]) (hrb : rp.borrow = false)
    (hkind : ji.kind = reuseKind rp.type) (hrpty : rp.type = decl.type)
    (hJa : ∀ j ji', J j = some ji' → ji'.ctx a = none ∧ ji'.toks a = none) (hja : ji.ctx a = none)
    (hfla : ∀ y q j, ji.flds y = some (q, j) → y ≠ a) (hΓa : Γ a = none) (hXa : X.toks a = none)
    (hobj : IsObjTy decl.type) (hargs : ∀ x ∈ xs.toList, Γ.ArgObj x)
    (hcidx : info.isRef → info.cidx ≤ maxCtorTag) (hsize : info.size ≤ maxCtorNumObjs)
    (hc : Γ.consumeArgs xs.toList = some Γ₁)
    (hd : Γ₁.DropsTo ji.ctx) (hwfj : ji.ctx.WF) (hsets : ∀ d ∈ selfSets.toList, SetTyC ji.ctx a d)
    (hposs : selfSets.toList ≠ [] → decl.type.isPossibleRef = true) (hJX : X.JumpsTo ji)
    : RcTypedTok S rt rl? J Γ X (reuseSlowF decl info xs rjp a abn selfSets) := by
  unfold reuseSlowF
  refine .let_ hΓa hXa (.ctor hobj hargs hcidx hsize hc) (dt_bind_same hd a decl.type _ _)
    (wf_bind_fresh hwfj hja (by intro n e ps h; cases h)) ?_
  rw [attachCodeDecls_eq_foldr, remapSetsF_toList]
  refine slow_sets hJ hps hrb hkind hrpty hJa hja hfla _ _ hsets hposs ⟨hJX.1, fun y q j h hq => ?_⟩
  simp [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hfla y q j h, hJX.2 y q j h hq]

/-! ## Syntactic facts about the sets -/

theorem attach_sets_props {L : LetVals} {rs ns : List FVarId} {k : Code .impure}
    : ∀ {ds : List (CodeDecl .impure)},
      (∀ d ∈ ds, IsSet d)
        → (Code.LetsIn L (ds.foldr attachCodeDecl k) ↔ Code.LetsIn L k)
          ∧ (Code.NoReuseAnnot rs ns (ds.foldr attachCodeDecl k) ↔ Code.NoReuseAnnot rs ns k)
          ∧ (Code.RsOk rs ns (ds.foldr attachCodeDecl k) ↔ Code.RsOk rs ns k)
          ∧ (∀ t n, Code.ReusesSized t n (ds.foldr attachCodeDecl k) ↔ Code.ReusesSized t n k)
          ∧ Code.binders (ds.foldr attachCodeDecl k) = Code.binders k
          ∧ (Code.ResetsSized (ds.foldr attachCodeDecl k) ↔ Code.ResetsSized k)
  | [], _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, fun _ _ => Iff.rfl, rfl, Iff.rfl⟩
  | d :: ds, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      attach_sets_props (ds := ds) (k := k) (L := L) (rs := rs) (ns := ns) fun d hd =>
        h d (List.mem_cons_of_mem _ hd)
    have hd := h d List.mem_cons_self
    cases d with
    | oset | uset | sset =>
      simp only [List.foldr_cons, attachCodeDecl, Code.all_oset, Code.all_uset, Code.all_sset,
        Head.lift_oset, Head.lift_uset, Head.lift_sset, Head.LetsIn, true_and, Code.NoReuseAnnot,
        Code.RsOk, Code.ReusesSized, Code.binders, Code.ResetsSized]
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    | _ => exact hd.elim

/-- Pointwise form of `dt_back` for a single `DropPt` relation. -/
theorem dropPt_back {o : Option VarInfo} {i' : VarInfo} (h : DropPt o (some i'))
    : ∃ i,
      o = some i ∧ i'.ty = i.ty ∧ (i'.IsLive → i.IsLive) ∧ (i'.IsExcl → i.IsExcl)
        ∧ (i'.mode = .token ↔ i.mode = .token) :=
  dt_back (Γ := fun _ => o) (Γ₀ := fun _ => some i') (fun _ => h) (y := FVarId.mk .anonymous) rfl

/-! ## The `reuse` case -/

section
variable
  {L : LetVals} {rs ns fs : List FVarId} {TT : TTMap} {ρ : FVarId → Option FVarId} {J : RcJCtx}
  {J' : RcJCtxTok}

theorem typed_reuse
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {t : FVarId} {decl : LetDecl .impure}
    {info : CtorInfo} {u : Bool}
    {xs : Array (Arg .impure)} {h : Purity.impure = Purity.impure} {k : Code .impure}
    {sets : Array (CodeDecl .impure)} {k₀ b' : Code .impure} {rjp : FVarId} {bn : Name} {a : FVarId}
    {abn : Name} {rt' : Expr} {r : TokR} (hv : decl.value = .reuse t info u xs h)
    (hT : TT t = some r) (hcol : collectF decl.fvarId k = (sets, k₀))
    (ihb : Goal S rt rl? L rs ns fs (TT.set t none) ρ J J'
      (attachCodeDecls (partitionF L r.p sets).2 k₀) b')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.let decl k)
      (.jp ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt', b'⟩
        (mkIfF r.f uint8 rt' (reuseSlowF decl info xs rjp a abn (partitionF L r.p sets).1)
          (reuseFastF L t info u xs rjp r.p))) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | deadEnd hde => rw [hv] at hde; exact hde.elim
  | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
    have hlet0 := hlet
    rw [hv] at hlet
    cases hlet with
    | @reuse _ _ _ _ _ it Γ₁ hty hit hmt hisref hcidx hsize hargs hcons =>
      -- names and basic facts
      have hL : L decl.fvarId = some decl.value := hi₀.lets.1
      have hLx : L decl.fvarId = some (.reuse t info u xs h) := by rw [hL, hv]
      have hxrs
          : decl.fvarId ∈ rs ∧ decl.type.isPossibleRef = true
            ∧ (decl.fvarId ∉ ns → decl.type = object) := by
        have := hi₀.rsok.1; rw [hv] at this; exact this
      have htk : IsTok Γ₀ t := ⟨it, hit, hmt⟩
      have hF := hi₀.hF
      have htF : ¬ FlagOf TT Γ₀ t := fun e => by rw [hF t e] at hit; cases hit
      -- binders of the input and the output
      have hxb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
      have hk_eq : attachCodeDecls sets k₀ = k := by
        have := (collectF_props decl.fvarId k).1; rw [hcol] at this; exact this
      have hsetsIs : ∀ d ∈ sets.toList, IsSet d := collectF_isSet _ hcol
      have hsetOn : ∀ d ∈ sets.toList, SetOn decl.fvarId d := collectF_setOn hcol
      have hnecIs := partitionF_snd_isSet (L := L) (p := r.p) hsetsIs
      have hbk : Code.binders k = Code.binders k₀ := by
        rw [← hk_eq]; exact (sets_props hsetsIs k₀).1
      have hbnec : Code.binders (attachCodeDecls (partitionF L r.p sets).2 k₀) = Code.binders k₀ :=
        (sets_props hnecIs k₀).1
      have hB₀ : Code.binders (.let decl k) = decl.fvarId :: Code.binders k₀ := by
        simp [Code.binders, hbk]
      have hndi := hi₀.ndi
      rw [hB₀, List.nodup_cons] at hndi
      have hsubb : (Code.binders (attachCodeDecls (partitionF L r.p sets).2 k₀)).Sublist
          (Code.binders (.let decl k)) := by
        rw [hbnec, hB₀]; exact List.sublist_cons_self _ _
      let M :=
        mkIfF r.f uint8 rt' (reuseSlowF decl info xs rjp a abn (partitionF L r.p sets).1)
          (reuseFastF L t info u xs rjp r.p)
      have haM : a ∈ Code.binders M := by simp [M, binders_mkIfF, reuseSlowF, Code.binders]
      have hB'
          : Code.binders (.jp
              ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt', b'⟩ M)
            = rjp :: decl.fvarId :: (Code.binders b' ++ Code.binders M) := by
        simp [Code.binders]
      have hnd' := hi₀.nd
      rw [hB', List.nodup_cons, List.nodup_cons] at hnd'
      have hrjpb'
          : rjp ∈ Code.binders (.jp
            ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt', b'⟩ M) := by
        rw [hB']; simp
      have hxb'
          : decl.fvarId ∈ Code.binders (.jp
            ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt', b'⟩ M) := by
        rw [hB']; simp
      have hab'
          : a ∈ Code.binders (.jp
            ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt', b'⟩ M) := by
        rw [hB']; simp [haM]
      have hsubb' : (Code.binders b').Sublist
          (Code.binders (.jp ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt', b'⟩
            M)) := by
        rw [hB']
        exact ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)).trans
          (List.sublist_cons_self _ _)
      have hxa : decl.fvarId ≠ a := fun e => hnd'.2.1 (by rw [e]; simp [haM])
      have hΓa : Γ₀ a = none := (hi₀.fresh a hab').1
      have hxF : ¬ FlagOf TT Γ₀ decl.fvarId := hi₀.notFlag hxb'
      have haF : ¬ FlagOf TT Γ₀ a := hi₀.notFlag hab'
      have hat : a ≠ t := by rintro rfl; rw [hΓa] at hit; cases hit
      -- tokens and domains
      have hset_tok : ∀ t', IsTok (Γ₀.set t none) t' ↔ IsTok Γ₀ t' ∧ t' ≠ t := by
        intro t'
        by_cases e : t' = t
        · subst e; simp [IsTok, RcCtx.set]
        · simp [IsTok, RcCtx.set, e]
      have hdom₁ : ∀ {y}, (Γ₀.set t none) y = none → Γ₁ y = none := (consumeArgs_weak hcons).dom
      have hΓ₁x : Γ₁ decl.fvarId = none := hdom₁ (by simp only [RcCtx.set]; split; rfl; exact hx)
      have hΓ₁t : Γ₁ t = none := hdom₁ (by simp [RcCtx.set])
      have htok₁ : ∀ t', IsTok Γ₁ t' ↔ IsTok Γ₀ t' ∧ t' ≠ t := fun t' =>
        (consumeArgs_tok hcons t').trans (hset_tok t')
      have htok'
          : ∀ t',
            IsTok (Γ₁.bind decl.fvarId decl.type (.obj 1 true none)) t' ↔ IsTok Γ₀ t' ∧ t' ≠ t :=
        fun t' => (bind_tok' rfl (fun ⟨i, h, _⟩ => by rw [hΓ₁x] at h; cases h) t').trans (htok₁ t')
      have htok'' : ∀ t', IsTok Γ'' t' ↔ IsTok Γ₀ t' ∧ t' ≠ t := fun t' =>
        (dt_tok hd' t').symm.trans (htok' t')
      have hsome'' : ∀ {y}, (Γ'' y).isSome → y = decl.fvarId ∨ ((Γ₀ y).isSome ∧ y ≠ t) := by
        intro y hy
        by_cases e : y = decl.fvarId
        · exact .inl e
        · refine .inr ?_
          cases e' : (Γ₀.set t none) y with
          | none =>
            have h1 := hdom₁ e'
            have h2 : (Γ₁.bind decl.fvarId decl.type (.obj 1 true none)) y = none := by
              simp [RcCtx.bind, RcCtx.set, e, h1]
            rw [hd'.weak.dom h2] at hy
            cases hy
          | some _ =>
            have hyt : y ≠ t := by rintro rfl; simp [RcCtx.set] at e'
            simp only [RcCtx.set, hyt, ↓ reduceIte] at e'
            exact ⟨by simp [e'], hyt⟩
      have hΓ''t : Γ'' t = none := by
        cases e : Γ'' t with
        | none => rfl
        | some _ =>
          rcases hsome'' (by rw [e]; rfl) with h' | ⟨-, h'⟩
          · exact absurd (by rw [h']; exact hxb) (hi₀.ttok t r hT).1
          · exact absurd rfl h'
      have hΓ''a : Γ'' a = none := by
        cases e : Γ'' a with
        | none => rfl
        | some _ =>
          rcases hsome'' (by rw [e]; rfl) with h' | ⟨h', -⟩
          · exact absurd h'.symm hxa
          · rw [hΓa] at h'; cases h'
      -- decl.fvarId is no parent of anything
      have hxnp
          : ∀ y i n e ps,
            y ≠ decl.fvarId → (Γ₁.bind decl.fvarId decl.type (.obj 1 true none)) y = some i
              → i.mode = .obj n e (some ps)
              → decl.fvarId ∉ ps := by
        intro y i n e ps hyx hy hm hxp
        simp only [RcCtx.bind, RcCtx.set, hyx, ↓ reduceIte] at hy
        obtain ⟨i₀, n₀, e₀, h0, hm0⟩ := consumeArgs_back hcons hy hm
        have hyt : y ≠ t := by rintro rfl; simp [RcCtx.set] at h0
        simp only [RcCtx.set, hyt, ↓ reduceIte] at h0
        obtain ⟨j, hj, -⟩ := hi₀.wf y i₀ n₀ e₀ ps h0 hm0 decl.fvarId hxp
        rw [hx] at hj
        cases hj
      obtain ⟨hA, hWF₂, hC, hx₂⟩ := xfree_props hd' hwf hxnp
      generalize xfree (Γ₁.bind decl.fvarId decl.type (.obj 1 true none)) Γ'' decl.fvarId = Γ₂
        at hA hWF₂ hC hx₂
      have hΓ₁₂ : Γ₁.DropsTo Γ₂ := by
        intro y
        by_cases e : y = decl.fvarId
        · subst e; rw [hΓ₁x, hx₂]; trivial
        · have := hA y e; simp only [RcCtx.bind, RcCtx.set, e, ↓ reduceIte] at this; exact this
      have hbody_dt : (Γ₂.bind decl.fvarId decl.type (.obj 1 true none)).DropsTo Γ'' := by
        intro y
        by_cases e : y = decl.fvarId
        · subst e
          have := hd' decl.fvarId
          simp only [RcCtx.bind, RcCtx.set, ↓ reduceIte] at this ⊢
          exact this
        · have := hC y e; simp only [rcCtx_bind_ne _ _ _ _ e]; exact this
      have hdt'₂ : ((Γ₁.bind decl.fvarId decl.type (.obj 1 true none)).set decl.fvarId none).DropsTo
          Γ₂ := by
        intro y
        by_cases e : y = decl.fvarId
        · subst e; simp only [RcCtx.set, ↓ reduceIte]; rw [hx₂]; trivial
        · simp only [RcCtx.set, e, ↓ reduceIte]; exact hA y e
      have htok₂ : ∀ t', IsTok Γ₂ t' ↔ IsTok Γ₀ t' ∧ t' ≠ t := by
        intro t'
        refine (dt_tok hdt'₂ t').symm.trans ?_
        refine (set_none_tok (fun ⟨i, h, hm⟩ => ?_) t').trans (htok' t')
        simp only [RcCtx.bind, RcCtx.set, ↓ reduceIte, Option.some.injEq] at h
        subst h
        simp only at hm
        split at hm <;> cases hm
      have hdom₂ : ∀ {y}, (Γ₂ y).isSome → y ≠ decl.fvarId ∧ ∃ i₀, Γ₀ y = some i₀ ∧ y ≠ t := by
        intro y hy
        have hyx : y ≠ decl.fvarId := by rintro rfl; rw [hx₂] at hy; cases hy
        obtain ⟨i₂, hi₂⟩ := Option.isSome_iff_exists.1 hy
        obtain ⟨i', hi', -⟩ := dropPt_back (by have := hdt'₂ y; rw [hi₂] at this; exact this)
        simp only [RcCtx.set, RcCtx.bind, hyx, ↓ reduceIte] at hi'
        have := (consumeArgs_weak hcons).dom (x := y)
        cases e : (Γ₀.set t none) y with
        | none => rw [this e] at hi'; cases hi'
        | some i₀ =>
          have hyt : y ≠ t := by rintro rfl; simp [RcCtx.set] at e
          simp only [RcCtx.set, hyt, ↓ reduceIte] at e
          exact ⟨hyx, i₀, e, hyt⟩
      have hnt₂ : ∀ y, NT Γ₂ y → NT Γ₀ y := by
        rintro y ⟨i₂, hi₂, hnt⟩
        obtain ⟨-, i₀, h0, hyt⟩ := hdom₂ (by rw [hi₂]; rfl)
        refine ⟨i₀, h0, ?_⟩
        cases e : i₀.mode.isTok
        · rfl
        · exfalso
          have := (htok₂ y).2 ⟨tok_of_tokMode h0 e, hyt⟩
          obtain ⟨i', hi', hm⟩ := this
          rw [hi₂] at hi'
          cases hi'
          rw [hm] at hnt
          cases hnt
      -- the flags
      have hTTeq : ∀ t', t' ≠ t → (TT.set t none) t' = TT t' := fun t' h => by simp [TTMap.set, h]
      have hTTsub : ∀ t' r', (TT.set t none) t' = some r' → TT t' = some r' ∧ t' ≠ t := by
        intro t' r' h'
        simp only [TTMap.set] at h'
        split at h'
        · cases h'
        · rename_i h''; exact ⟨h', h''⟩
      have hF₂F : ∀ y, FlagOf (TT.set t none) Γ₂ y → FlagOf TT Γ₀ y := by
        rintro y ⟨t', r', ht', hr', rfl⟩
        obtain ⟨h1, h2⟩ := hTTsub t' r' hr'
        exact ⟨t', r', ((htok₂ t').1 ht').1, h1, rfl⟩
      have hF₂'' : FlagOf (TT.set t none) Γ'' = FlagOf (TT.set t none) Γ₂ :=
        flagOf_congr fun t' => (htok'' t').trans (htok₂ t').symm
      have hxF₂ : ¬ FlagOf (TT.set t none) Γ₂ decl.fvarId := fun h => hxF (hF₂F decl.fvarId h)
      have haF₂ : ¬ FlagOf (TT.set t none) Γ₂ a := fun h => haF (hF₂F a h)
      have htF₂ : ¬ FlagOf (TT.set t none) Γ₂ t := fun h => htF (hF₂F t h)
      -- the join point of the reuse
      let rp : Param .impure := ⟨decl.fvarId, decl.binderName, decl.type, false⟩
      let ji : JInfoTok :=
        JInfoTok.mk #[rp] (cΓ (FlagOf (TT.set t none) Γ₂) fs Γ₂)
          (fun _ => [])
          (cX L ρ (TT.set t none) Γ'').toks (factsOf L ρ Γ'') (reuseKind decl.type)
      have hΓ₂x : cΓ (FlagOf (TT.set t none) Γ₂) fs Γ₂ decl.fvarId = none := cΓ_none hx₂ hxF₂
      have hΓ₂t : Γ₂ t = none := by
        cases e : Γ₂ t with
        | none => rfl
        | some _ =>
          obtain ⟨-, i₀, -, hne⟩ := hdom₂ (by rw [e]; rfl)
          exact absurd rfl hne
      have hΓ₂a : Γ₂ a = none := by
        cases e : Γ₂ a with
        | none => rfl
        | some _ =>
          obtain ⟨-, i₀, h0, -⟩ := hdom₂ (by rw [e]; rfl)
          rw [hΓa] at h0
          cases h0
      have hjit : ji.ctx t = none ∧ ji.toks t = none := ⟨
        cΓ_none hΓ₂t htF₂,
        cX_toks_none (L := L) (ρ := ρ) fun ⟨_, h, _⟩ => by rw [hΓ''t] at h; cases h
      ⟩
      have hjia : ji.ctx a = none ∧ ji.toks a = none := ⟨
        cΓ_none hΓ₂a haF₂,
        cX_toks_none (L := L) (ρ := ρ) fun ⟨_, h, _⟩ => by rw [hΓ''a] at h; cases h
      ⟩
      have hLne : ∀ j q h', L decl.fvarId ≠ some (.oproj j q h') := fun j q h' e => by
        rw [hLx] at e; cases e
      -- the facts of the join point are facts at the reuse
      have hflds : ∀ y q j, factsOf L ρ Γ'' y = some (q, j) → factsOf L ρ Γ₀ y = some (q, j) := by
        intro y q j hy
        refine factsOf_sub_pt
          (fun j' q' h' hy' hL' => ?_)
          (fun j' q' h' hy' hL' hq' => ?_)
          (fun j' q' h' _ _ _ hρ => ?_)
          (fun t' h' => ((htok'' t').1 h').1)
          _ hy
        · rcases hsome'' hy' with e | ⟨h1, -⟩
          · subst e; exact absurd hL' (hLne _ _ _)
          · exact h1
        · rcases hsome'' hq' with e | ⟨h1, -⟩
          · rcases hsome'' hy' with e' | ⟨hy₀, -⟩
            · subst e'; exact absurd hL' (hLne _ _ _)
            · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 hy₀
              exact absurd (e ▸ hxb) (hi₀.pe y i₀ j' q' h' hi₀' hL')
          · exact h1
        · obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 hρ
          simp [(hi₀.ri q' t' ht').1]
      have hfl : ∀ y q j, ji.flds y = some (q, j) → q ≠ t ∧ y ≠ t := by
        intro y q j hy
        obtain ⟨h1, -, h3⟩ := factsOf_some hy
        exact
          ⟨fun e => (by rw [e, hΓ''t] at h3; cases h3), fun e => (by rw [e, hΓ''t] at h1; cases h1)⟩
      have hfla : ∀ y q j, ji.flds y = some (q, j) → y ≠ a := by
        intro y q j hy
        obtain ⟨h1, -, -⟩ := factsOf_some hy
        exact fun e => by rw [e, hΓ''a] at h1; cases h1
      have hjX
          : ∀ X : TokCtx,
            (∀ t', t' ≠ t → X.toks t' = (cX L ρ TT Γ₀).toks t')
              → (∀ y, y ≠ t → y ≠ a → X.flds y = factsOf L ρ Γ₀ y)
              → (X.setTok t none).JumpsTo ji := by
        intro X ht hf
        refine ⟨fun t' ti' h' => ?_, fun y q j h' hq => ?_⟩
        · simp only [ji, cX] at h'
          split at h'
          · rename_i h2
            obtain ⟨h3, h4⟩ := (htok'' t').1 h2
            refine ⟨ti', ?_, rfl, rfl, fun _ h => h⟩
            simp only [TokCtx.setTok, h4, ↓ reduceIte, ht t' h4, cX, h3]
            simpa [TTMap.set, h4] using h'
          · cases h'
        · simp only [TokCtx.setTok]
          obtain ⟨h1, h2⟩ := hfl y q j h'
          rw [hf y h2 (hfla y q j h')]
          exact hflds y q j h'
      -- the input of the body
      have hk' : k = sets.toList.foldr attachCodeDecl k₀ := by
        rw [← attachCodeDecls_eq_foldr, hk_eq]
      have hnec'
          : attachCodeDecls (partitionF L r.p sets).2 k₀
            = (partitionF L r.p sets).2.toList.foldr attachCodeDecl k₀ :=
        attachCodeDecls_eq_foldr _ _
      have hsk := attach_sets_props (L := L) (rs := rs) (ns := ns) (k := k₀) hsetsIs
      have hsp := attach_sets_props (L := L) (rs := rs) (ns := ns) (k := k₀) hnecIs
      have hska := attach_sets_props (L := L) (rs := fs) (ns := ns) (k := k₀) hsetsIs
      have hspa := attach_sets_props (L := L) (rs := fs) (ns := ns) (k := k₀) hnecIs
      have hl0 : Code.LetsIn L k₀ := by have := hi₀.lets.2; rw [hk'] at this; exact hsk.1.1 this
      have ha0 : Code.NoReuseAnnot fs ns k₀ := by
        have : Code.NoReuseAnnot fs ns k := hi₀.annot
        rw [hk'] at this
        exact hska.2.1.1 this
      have hr0 : Code.RsOk rs ns k₀ := by
        have := hi₀.rsok.2; rw [hk'] at this; exact hsk.2.2.1.1 this
      have hs0 : ∀ t' n, Code.ReusesSized t' n (.let decl k) → Code.ReusesSized t' n k₀ := by
        intro t' n h'; have := h'.2; rw [hk'] at this; exact (hsk.2.2.2.1 t' n).1 this
      have hnecTy : RcTyped S rt rl? J Γ'' (attachCodeDecls (partitionF L r.p sets).2 k₀) := by
        rw [hnec']
        have :=
          (sets_typed sets.toList Γ'' hsetOn (by rw [← hk']; exact hk)).2
            (fun d => ! isSelfSetF L r.p d)
        simpa [partitionF, Array.toList_filter] using this
      have hsty := (sets_typed sets.toList Γ'' hsetOn (by rw [← hk']; exact hk)).1
      have hx''nt : ¬ IsTok Γ'' decl.fvarId := fun h' => by
        obtain ⟨i₀, h0, -⟩ := ((htok'' _).1 h').1; rw [hx] at h0; cases h0
      have binv : Inv L rs ns fs (TT.set t none) ρ J J' Γ''
          (attachCodeDecls (partitionF L r.p sets).2 k₀) b' :=
        hi₀.step (· = decl.fvarId) hsubb hsubb' (fun _ h => h) (fun _ _ h => h)
          (fun y hy h0 => by
            cases e : Γ'' y with
            | none => rfl
            | some _ =>
              rcases hsome'' (by rw [e]; rfl) with e' | ⟨h3, -⟩
              · exact absurd e' hy
              · rw [h0] at h3; cases h3)
          (fun y hy => by subst hy; exact ⟨hxb, by rw [hbnec]; exact hndi.1⟩)
          (fun y hy => by subst hy; exact ⟨hxb', fun h => hnd'.2.1 (List.mem_append_left _ h)⟩)
          (by rw [hnec']; exact hsp.1.2 hl0)
          (by rw [hnec']; exact hspa.2.1.2 ha0)
          (by rw [hnec']; exact hsp.2.2.1.2 hr0)
          (by rw [hnec']; exact hsp.2.2.2.2.2.2 (by have := hi₀.rsz.2; rw [hk'] at this; exact hsk.2.2.2.2.2.1 this))
          hwf
          ((cons_letTyped hi₀.cons hx hlet0 hL fun _ hn => hxrs.2.2 hn).weak hd'.weak)
          ((hi₀.noShape.weak ((Weak.set_none _ _).trans (consumeArgs_weak hcons))).bind.weak hd'.weak)
          (fun t' r' h' hr' => by
            obtain ⟨h1, _⟩ := hTTsub t' r' hr'
            rw [hnec']
            exact (hsp.2.2.2.1 t' r'.n).2 (hs0 t' r'.n (hi₀.sized t' r' ((htok'' t').1 h').1 h1)))
          (fun t' h' => by
            obtain ⟨h1, h2⟩ := (htok'' t').1 h'; rw [hTTeq t' h2]; exact hi₀.toks t' h1)
          (fun t' h' => hi₀.tokL t' ((htok'' t').1 h').1)
          (fun t' r' h' hr' => hi₀.ab t' r' ((htok'' t').1 h').1 (hTTsub t' r' hr').1)
          (fun q t' h' => by
            obtain ⟨h1, h2⟩ := hi₀.ri q t' h'
            refine ⟨?_, fun hm => h2 (hsubb.subset hm)⟩
            cases e : Γ'' q with
            | none => rfl
            | some _ =>
              rcases hsome'' (by rw [e]; rfl) with e' | ⟨h3, -⟩
              · exact absurd (e' ▸ hxb) h2
              · rw [h1] at h3; cases h3)
          (fun y i j q h' hy hL' hm => by
            rcases hsome'' (by rw [hy]; rfl) with e | ⟨hy₀, -⟩
            · subst e; exact hLne _ _ _ hL'
            · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 hy₀
              exact hi₀.pe y i₀ j q h' hi₀' hL' (hsubb.subset hm))
          (fun t' r' hr' => by
            obtain ⟨h1, h2⟩ := hi₀.flag t' r' (hTTsub t' r' hr').1
            refine ⟨?_, fun hm => h2 (hsubb'.subset hm)⟩
            cases e : Γ'' r'.f with
            | none => rfl
            | some _ =>
              rcases hsome'' (by rw [e]; rfl) with e' | ⟨h3, -⟩
              · exact absurd (e' ▸ hxb') h2
              · rw [h1] at h3; cases h3)
          (fun j ji' hj hc ht' => by
            obtain ⟨fs₀, hfs₀, hj'⟩ :=
              hi₀.jrel j ji' hj hc fun t' ht'' => by
                have : t' ≠ t := fun e => by
                  have := ht' t' ht''; rw [e] at this; simp [TTMap.set] at this
                rw [← hTTeq t' this]; exact ht' t' ht''
            refine ⟨fs₀, hfs₀, ?_⟩
            rw [convJI_congr fun t' ht'' => by
              have : t' ≠ t := fun e => by
                have := ht' t' ht''; rw [e] at this; simp [TTMap.set] at this
              exact hTTeq t' this]
            exact hj')
          (fun t' r' hr' => by
            obtain ⟨h1, h2⟩ := hTTsub t' r' hr'
            obtain ⟨h3, h4⟩ := hi₀.ttok t' r' h1
            refine ⟨fun hm => h3 (hsubb.subset hm), fun i hi' => ?_⟩
            rcases hsome'' (by rw [hi']; rfl) with e | ⟨hy₀, -⟩
            · exact absurd (e ▸ hxb) h3
            · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 hy₀
              obtain ⟨i', hi'', hm'⟩ := (htok'' t').2 ⟨⟨i₀, hi₀', h4 i₀ hi₀'⟩, h2⟩
              rw [hi'] at hi''; cases hi''; exact hm')
          (fun q t' h' hm => hi₀.rng q t' h' (hsubb.subset hm))
      have hres := ihb Γ'' binv hnecTy
      simp only [oΓ, hF₂''] at hres
      -- the join point
      show RcTypedTok S rt rl? J' (oΓ TT fs Γ₀) (cX L ρ TT Γ₀) (.jp ⟨rjp, bn, #[rp], rt', b'⟩ M)
      refine .jp ji (hi₀.fresh rjp hrjpb').2.1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro y hy
        rcases cΓ_isSome hy with hnt | ⟨-, hf⟩
        · obtain ⟨i₀, h0, ht0⟩ := hnt₂ y hnt
          simp [oΓ, cΓ_some h0 ht0]
        · have := hF₂F y hf
          simp [oΓ, cΓ_flag (hF y this) this]
      · exact fun y i i' h' h'' => iff_of_false (cΓ_notTok h') (cΓ_notTok h'')
      · intro t' ht'
        simp only [ji, cX] at ht' ⊢
        split at ht'
        · rename_i h2
          obtain ⟨h3, h4⟩ := (htok'' t').1 h2
          simp only [h3, ↓ reduceIte, Option.isSome_map]
          simpa [TTMap.set, h4] using ht'
        · cases ht'
      · have some₂
            : ∀ {z}, (Γ'' z).isSome → z ≠ decl.fvarId
                → ∃ i₂, Γ₂ z = some i₂ ∧ (i₂.mode.isTok = true ↔ IsTok Γ'' z) := by
          intro z hz hzx
          obtain ⟨i'', hi''⟩ := Option.isSome_iff_exists.1 hz
          obtain ⟨i₂, hi₂, -, -, -, htk₂⟩ :=
            dropPt_back (by have := hC z hzx; rw [hi''] at this; exact this)
          refine ⟨i₂, hi₂, ⟨fun h3 => (htok'' z).2 ((htok₂ z).1 (tok_of_tokMode hi₂ h3)), ?_⟩⟩
          rintro ⟨i₃, hi₃, hm₃⟩; rw [hi''] at hi₃; cases hi₃; rw [htk₂.1 hm₃]; rfl
        refine JInfoTok.wf_of_cΓ hWF₂
          (fun q hq => by
            simp only [rp, List.mem_singleton] at hq; subst hq
            exact ⟨hΓ₂x, cX_toks_none (L := L) (ρ := ρ) (TT := TT.set t none) hx''nt⟩)
          (fun q hq hb => by simp only [rp, List.mem_singleton] at hq; subst hq; cases hb)
          (by by_cases hp : decl.type.isPossibleRef = true <;>
                simp [JInfoTok.KindOk, reuseKind, hp, rp, hty])
          (fun t' r' h2 hr' => by
            have ht₂ : IsTok Γ₂ t' := (htok₂ t').2 ((htok'' t').1 h2)
            refine ⟨ht₂, ?_, ⟨t', r', ht₂, hr', rfl⟩⟩
            cases e : Γ₂ r'.f with
            | none => rfl
            | some _ =>
              obtain ⟨-, i₀, h0, -⟩ := hdom₂ (by rw [e]; rfl)
              rw [(hi₀.flag t' r' (hTTsub t' r' hr').1).1] at h0; cases h0)
          (fun y j q₀ h'' hy hL' => by
            have hyx : y ≠ decl.fvarId := fun e => by subst e; exact hLne _ _ _ hL'
            obtain ⟨iy, hiy, hty'⟩ := some₂ hy hyx
            refine ⟨iy, hiy, ?_⟩
            cases e : iy.mode.isTok
            · rfl
            · exact absurd hL' (hi₀.tokL y ((htok'' y).1 (hty'.1 e)).1 j q₀ h''))
          (fun q hq hqp => by
            have hqx : q ≠ decl.fvarId := fun e => hqp (by simp [rp, e])
            obtain ⟨iq, hiq, htq⟩ := some₂ hq hqx
            refine ⟨iq, hiq, fun e => ?_⟩
            obtain ⟨htq₀, hqt⟩ := (htok'' q).1 (htq.1 e)
            obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (hi₀.toks q htq₀)
            exact ⟨htq.1 e, by simp [hqt, hr']⟩)
          (fun y q j h' hq => by
            exfalso
            simp only [rp, List.map_cons, List.map_nil, List.mem_singleton] at hq
            subst hq
            obtain ⟨hy, q₀, h'', hL', hcase⟩ := factsOf_cases h'
            rcases hcase with ⟨rfl, -⟩ | ⟨-, htq⟩
            · rcases hsome'' hy with e | ⟨hy₀, -⟩
              · subst e; exact hLne _ _ _ hL'
              · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 hy₀
                exact hi₀.pe y i₀ j _ h'' hi₀' hL' hxb
            · exact hx''nt htq)
      · intro q hq
        have hq' : q = rp := by simpa [FunDecl.params] using hq
        subst hq'
        exact ⟨cΓ_none hx hxF, cX_toks_none fun ⟨_, h', _⟩ => by rw [hx] at h'; cases h'⟩
      · -- the body of the join point
        have hbody
            : ji.bodyCtx
              = (cΓ (FlagOf (TT.set t none) Γ₂) fs Γ₂).bind decl.fvarId decl.type
                (.obj 1 true none) := by
          by_cases hp : decl.type.isPossibleRef = true
          · simp [JInfoTok.bodyCtx, ji, reuseKind, hp, rp]
          · simp [JInfoTok.bodyCtx, ji, reuseKind, hp, rp, RcCtx.bindParams, RcCtx.bind]
        have hbodyTok : ji.bodyTokCtx = { toks := ji.toks, flds := ji.flds } := by
          by_cases hp : decl.type.isPossibleRef = true
            <;> simp [JInfoTok.bodyTokCtx, ji, reuseKind, hp]
        rw [hbody, hbodyTok]
        have hc1
            : (cΓ (FlagOf (TT.set t none) Γ₂) fs Γ₂).bind decl.fvarId decl.type (.obj 1 true none)
              = cΓ (FlagOf (TT.set t none) Γ₂) fs
                (Γ₂.bind decl.fvarId decl.type (.obj 1 true none)) := by
          rw [cΓ_bind hxF₂ rfl]; simp [hi₀.fbind _ hxb hxrs.1, hxrs.2.1]
        rw [hc1]
        refine .weaken (cΓ_dropsTo hbody_dt fun y hy => ?_) (cΓ_wf hwf)
          (TokCtx.DropsTo.refl _)
          ?_
        · have hyx : y ≠ decl.fvarId := fun e => hxF₂ (e ▸ hy)
          cases e : Γ₂ y with
          | none => simp [RcCtx.bind, RcCtx.set, hyx, e]
          | some _ =>
            exfalso
            obtain ⟨t', r', ht', hr', rfl⟩ := hy
            obtain ⟨-, i₀, h0, -⟩ := hdom₂ (by rw [e]; rfl)
            rw [(hi₀.flag t' r' (hTTsub t' r' hr').1).1] at h0
            cases h0
        · exact hres
      · -- the cases on the flag
        show RcTypedTok S rt rl?
          (fun i => if i = rjp then some ji else J' i)
          (oΓ TT fs Γ₀) (cX L ρ TT Γ₀) M
        have hJ₁ : (fun i => if i = rjp then some ji else J' i) rjp = some ji := by simp
        have hFset : ∀ y, FlagOf TT Γ₀ y → (Γ₀.set t none) y = none := fun y hy => by
          simp only [RcCtx.set]
          split
          · rfl
          · exact hF y hy
        have hoΓ : oΓ TT fs Γ₀ = cΓ (FlagOf TT Γ₀) fs (Γ₀.set t none) := (cΓ_set_tok htk htF).symm
        have hntΓ₀ : ∀ y, Arg.fvar y ∈ xs.toList → NT Γ₀ y ∧ y ≠ t := by
          intro y hy
          obtain ⟨i₀, h0, ht0⟩ := consumeArgs_nt hcons y hy
          have hyt : y ≠ t := by rintro rfl; simp [RcCtx.set] at h0
          simp only [RcCtx.set, hyt, ↓ reduceIte] at h0
          exact ⟨⟨i₀, h0, ht0⟩, hyt⟩
        refine .flagCases (t := t) (ti := ⟨tobject, some r.f, r.G⟩) rfl (cX_toks_eq htk hT) rfl
          (fun info' k' h' hm hc => ?_)
          (fun info' k' h' hm hc => ?_)
          (fun k' hm => ?_)
        · -- the hot path
          simp [Cases.alts] at hm
          have hk' : k' = reuseFastF L t info u xs rjp r.p := by
            rcases hm with ⟨-, rfl⟩ | ⟨rfl, -⟩
            · rfl
            · simp at hc
          subst hk'
          refine .weakenJ
            (J' := fun j => if j = rjp then some ji else none)
            (fun j ji' h' => by by_cases e : j = rjp <;> simp_all)
            ?_
          obtain ⟨Δ, hwk, hΓwc, hΔwf, hΔ₂⟩ := consumeArgs_weaken hcons hΓ₁₂ hWF₂
          have hΓwc'
              : (wkn (Γ₀.set t none) Γ₂).consumeArgs
                  ((selfIdx L xs r.p).map (xs[·]!) ++ nsArgs L xs r.p xs.size)
                = some Δ := by
            rw [← consumeArgs_perm args_perm]; exact hΓwc
          have hFw : ∀ y, FlagOf TT Γ₀ y → wkn (Γ₀.set t none) Γ₂ y = none := fun y hy =>
            hwk.weak.dom (hFset y hy)
          refine .weaken (Γ' := cΓ (FlagOf TT Γ₀) fs (wkn (Γ₀.set t none) Γ₂))
            (by rw [hoΓ]; exact cΓ_dropsTo hwk hFset) (cΓ_wf (consumeArgs_wf_back hΓwc hΔwf))
            (TokCtx.DropsTo.refl _) ?_
          have hn : xs.size = r.n := by
            have := (hi₀.sized t r htk hT).1; rw [hv] at this; exact (this rfl).1
          refine typed_fast
            (J := fun j => if j = rjp then some ji else none)
            (ji := ji) (rp := rp) (G := r.G) (by simp) rfl rfl rfl hty
            (fun j' ji' h' => ?_)
            hfl hcidx (by simp [TokCtx.setTok, TokCtx.setBool])
            (hjX _ (fun t' ht' => by simp [TokCtx.setTok, TokCtx.setBool, ht']) (fun y _ _ => rfl))
            (cΓ_none (by simp [wkn, wknPt, RcCtx.set]) htF)
            (fun a' ha' => ?_)
            (cΓ_consumeArgs hΓwc' hFw) (cΓ_wf hΔwf)
            (cΓ_dropsTo' hΔ₂ (fun y hy => (consumeArgs_weak hΓwc).dom (hFw y hy)) hF₂F) ?_
          · by_cases e : j' = rjp
            · simp only [e, ↓ reduceIte, Option.some.injEq] at h'; subst h'; exact hjit
            · simp [e] at h'
          · cases a' with
            | fvar y =>
              obtain ⟨⟨i₀, h0, -⟩, hyt⟩ := hntΓ₀ y ha'
              obtain ⟨iw, hiw, hntw⟩ := consumeArgs_nt hΓwc _ ha'
              refine cΓ_argObj ⟨iw, hiw, ?_⟩ fun z e => by cases e; exact ⟨iw, hiw, hntw⟩
              obtain ⟨i₁, hi₁, hob⟩ := hargs _ ha'
              rw [h0] at hi₁
              cases hi₁
              have := hwk y
              simp only [RcCtx.set, hyt, ↓ reduceIte, h0, hiw] at this
              unfold VarInfo.IsObj at hob ⊢
              rw [this.1]
              exact hob
            | erased => trivial
            | type _ h' => cases h'
          · rcases hi₀.ab t r htk hT with ⟨hρ, hGr⟩ | hGr
            · refine .inl ⟨by rw [hGr, hn], fun s hs => ?_⟩
              simp only [selfIdx, List.mem_filter, List.mem_range] at hs
              obtain ⟨hs1, hs2⟩ := hs
              unfold isSelfOsetF at hs2
              split at hs2
              · rename_i y hxy
                split at hs2
                · rename_i i' q' h'' hLy
                  simp only [Bool.and_eq_true, beq_iff_eq] at hs2
                  obtain ⟨rfl, rfl⟩ := hs2
                  refine ⟨y, hxy, ?_⟩
                  have hmem : Arg.fvar y ∈ xs.toList := by
                    rw [← hxy, getElem!_pos xs s hs1]; exact Array.getElem_mem_toList ..
                  obtain ⟨⟨i₀, h0, -⟩, -⟩ := hntΓ₀ y hmem
                  simp only [TokCtx.setBool, TokCtx.setTok, cX, factsOf, h0, Option.isSome_some,
                    ↓ reduceIte, hLy, (hi₀.ri _ t hρ).1, Option.isSome_none, Bool.false_eq_true, hρ,
                    htk]
                · cases hs2
              · cases hs2
            · exact .inr hGr
        · -- the cold path
          simp [Cases.alts] at hm
          have hk' : k' = reuseSlowF decl info xs rjp a abn (partitionF L r.p sets).1 := by
            rcases hm with ⟨rfl, -⟩ | ⟨-, rfl⟩
            · simp at hc
            · rfl
          subst hk'
          refine typed_slow (ji := ji) (rp := rp) hJ₁ rfl rfl rfl rfl
            (fun j ji' h' => ?_)
            hjia.1 hfla (cΓ_none hΓa haF) ?_ hty
            (fun x' hx' => cΓ_argObj (hargs x' hx') fun y e => (hntΓ₀ y (e ▸ hx')).1)
            (fun _ => hcidx) hsize
            (by rw [hoΓ]; exact cΓ_consumeArgs hcons hFset)
            (cΓ_dropsTo' hΓ₁₂ (fun y hy => hdom₁ (hFset y hy)) hF₂F) (cΓ_wf hWF₂)
            (fun d hd => ?_)
            (fun hne => ?_)
            ?_
          · by_cases e : j = rjp
            · simp only [e, ↓ reduceIte, Option.some.injEq] at h'; subst h'; exact hjia
            · simp only [e, ↓ reduceIte] at h'; exact (hi₀.fresh a hab').2.2 j ji' h'
          · simp only [TokCtx.setBool, TokCtx.setTok, hat, ↓ reduceIte]
            exact cX_toks_none fun ⟨_, h', _⟩ => by rw [hΓa] at h'; cases h'
          · simp only [partitionF, Array.toList_filter, List.mem_filter] at hd
            obtain ⟨hd1, hd2⟩ := hd
            have hst := hsty d hd1
            have hback
                : ∀ {y iy}, Γ'' y = some iy → iy.IsLive → y ≠ decl.fvarId
                  → y ≠ a ∧ ∃ i₂, cΓ (FlagOf (TT.set t none) Γ₂) fs Γ₂ y = some i₂
                    ∧ i₂.IsLive ∧ i₂.ty = iy.ty := by
              intro y iy hy hl hyx
              obtain ⟨i₂, hi₂, h1, h2, -, -⟩ :=
                dropPt_back (by have := hC y hyx; rw [hy] at this; exact this)
              exact ⟨(fun e => by rw [e, hΓ''a] at hy; cases hy),
                _, cΓ_some hi₂ (isTok_of_live (h2 hl)), by simpa using h2 hl,
                by rw [fgt_ty, ← h1]⟩
            cases d with
            | uset x' i y =>
              obtain ⟨-, -, iy, hy, hl, hty'⟩ := hst
              have hyx : y ≠ decl.fvarId := by rintro rfl; simp [isSelfSetF, isSelfUsetF, hLx] at hd2
              obtain ⟨hya, i₂, hi₂, hl₂, ht₂⟩ := hback hy hl hyx
              exact ⟨hya, i₂, hi₂, hl₂, ht₂ ▸ hty'⟩
            | sset x' i off y ty' =>
              obtain ⟨-, -, iy, hy, hl, hyt, hty'⟩ := hst
              have hyx : y ≠ decl.fvarId := by rintro rfl; simp [isSelfSetF, isSelfSsetF, hLx] at hd2
              obtain ⟨hya, i₂, hi₂, hl₂, ht₂⟩ := hback hy hl hyx
              exact ⟨hya, i₂, hi₂, hl₂, ht₂.trans hyt, hty'⟩
            | _ => exact hst.elim
          · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
            simp only [partitionF, Array.toList_filter, List.mem_filter] at hd
            have hst := hsty d hd.1
            have hex : ∃ i, Γ'' decl.fvarId = some i ∧ i.IsExcl := by
              cases d with
              | uset => exact hst.1
              | sset => exact hst.1
              | _ => exact hst.elim
            obtain ⟨i, hi', he⟩ := hex
            obtain ⟨i₀, hi₀', -, -, he₀, -⟩ := dt_back hd' hi'
            simp only [RcCtx.bind, RcCtx.set, ↓ reduceIte, Option.some.injEq] at hi₀'
            subst hi₀'
            obtain ⟨n, b, hn⟩ := he₀ he
            simp only at hn
            by_cases hp : decl.type.isPossibleRef = true
            · exact hp
            · simp [hp] at hn
          · have :=
              hjX (((cX L ρ TT Γ₀).setTok t none).setBool r.f (some true))
                (fun t' ht' => by simp [TokCtx.setTok, TokCtx.setBool, ht'])
                (fun y _ _ => rfl)
            refine ⟨fun t' ti' h' => ?_, this.2⟩
            obtain ⟨ti, h1, h2⟩ := this.1 t' ti' h'
            refine ⟨ti, ?_, h2⟩
            simp only [TokCtx.setTok] at h1
            split at h1
            · cases h1
            · exact h1
        · simp [Cases.alts] at hm

end

end Lean.Compiler.LCNF.ERSpec
