module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Conv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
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

/-!
The invariant of the typing proof of the output of `expandResetReuse` (`Inv`) and the cases of the
proof for the rules that do not expand a `reset` or a `reuse`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

/-! ## Syntactic facts -/

mutual

/--
The results of `reuse`s are in `rs`, may be references, and are in `ns` unless their type is
`object`; other `let`s and join point parameters are not in `rs`.
-/
def Code.RsOk (rs ns : List FVarId) : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
        | .reuse .. =>
          decl.fvarId ∈ rs ∧ decl.type.isPossibleRef = true
            ∧ (decl.fvarId ∉ ns → decl.type = object)
        | _ => decl.fvarId ∉ rs)
      ∧ Code.RsOk rs ns k
  | .letValues ps _ _ k _ =>
    (∀ p ∈ ps.toList, p.fvarId ∉ rs) ∧ Code.RsOk rs ns k
  | .jp ⟨_, _, ps, _, b⟩ k =>
    (∀ p ∈ ps.toList, p.fvarId ∉ rs) ∧ Code.RsOk rs ns b ∧ Code.RsOk rs ns k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.RsOk rs ns alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.RsOk rs ns k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.RsOk (rs ns : List FVarId) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.RsOk rs ns k ∧ Alts.RsOk rs ns alts

end

theorem ESuf.declB
    {L : LetVals} {p : FVarId} {suf suf' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)}
    (h : ESuf L p suf suf' zs)
    : suf'.flatMap declB = suf.flatMap declB := by
  induction h with
  | nil => rfl
  | proj _ _ ih => simp [ih]
  | keep _ _ ih => simp only [List.flatMap_cons, ih]
  | erase _ _ _ ih =>
    split <;> simp only [List.flatMap_cons, List.nil_append, List.cons_append, ih] <;> rfl

theorem binders_mkIfF (d : FVarId) (dt rt : Expr) (a b : Code .impure)
    : Code.binders (mkIfF d dt rt a b) = Code.binders b ++ Code.binders a := by
  simp [mkIfF, Code.binders, Alts.binders]

theorem Code.ERT.binders_sub
    {L : LetVals} {T : TMap} {rt : Expr} {c₀ c' : Code .impure} (h : Code.ERT L T rt c₀ c')
    : ∀ x ∈ Code.binders c₀, x ∈ Code.binders c' := by
  induction h using
    Code.ERT.rec
      (motive_2 := fun _ _ as₀ as' _ => ∀ x ∈ Alts.binders as₀, x ∈ Alts.binders as') with
  | @reuseT _ _ t p f decl info u xs h k sets k₀ b' rjp bn a abn hv _ hcol hb ih =>
    have hsets := collectF_isSet _ hcol
    have h1 := (collectF_props decl.fvarId k).1
    rw [hcol] at h1
    have h2 := (sets_props hsets k₀).1
    have h3 := (sets_props (partitionF_snd_isSet (L := L) (p := p) hsets) k₀).1
    grind [Code.binders, binders_mkIfF]
  | reset hsuf _ _ _ ih =>
    rw [binders_attach, binders_attach, hsuf.declB]
    grind [Code.binders]
  | _ => grind [Code.binders, Alts.binders]

theorem Alts.ERT.binders_sub
    {L : LetVals} {T : TMap} {rt : Expr} {as₀ as' : List (Alt .impure)}
    (h : Alts.ERT L T rt as₀ as')
    : ∀ x ∈ Alts.binders as₀, x ∈ Alts.binders as' :=
  Code.ERT.binders_sub (Code.ERT.cases (rt := rt) (tn := .anonymous) (d := ⟨.anonymous⟩) h)

/-! ## Inversion of `RcTyped` -/

/-- A derivation of `RcTyped` whose last rule is syntactic. -/
inductive RcTypedH (S : Sigs) (retTy : Expr) (rl? : Option ResultLayout)
    : RcJCtx → RcCtx → Code .impure → Prop
  | let_ {J Γ decl k Γ' Γ''}
    : Γ decl.fvarId = none → LetTyped S Γ decl.fvarId decl.type decl.value Γ' → Γ'.DropsTo Γ''
      → Γ''.WF → RcTyped S retTy rl? J Γ'' k
      → RcTypedH S retTy rl? J Γ (.let decl k)
  | deadEnd {J Γ decl k} : LetValue.DeadEnd S Γ decl.value → RcTypedH S retTy rl? J Γ (.let decl k)
  | letValues {J Γ ps f as k h rl fps Γ₁ Γ₂}
    : (∀ p ∈ ps.toList, Γ p.fvarId = none ∧ p.borrow = false)
      → (ps.toList.map (·.fvarId)).Nodup
      → S.resultLayout f = some rl → 0 < rl.numObjs → ps.toList.map (·.type) = rl.types.toList
      → as ≠ #[] → borrowedDerived f = none → S.params f = some fps → fps.size = as.size
      → ArgsFit Γ fps.toList as.toList → Γ.consumeArgsWith fps.toList as.toList = some Γ₁
      → Γ₁.WF → BorrowArgsLive Γ₁ fps.toList as.toList
      → (Γ₁.unexcl.bindParams (fun _ => []) ps.toList).DropsTo Γ₂ → Γ₂.WF
      → RcTyped S retTy rl? J Γ₂ k
      → RcTypedH S retTy rl? J Γ (.letValues ps f as k h)
  | deadEndLetValues {J Γ ps f as k h fps} {i : Nat} {p : Param .impure} {a}
    : S.params f = some fps → fps[i]? = some p → p.type = ImpureType.object → as[i]? = some a
      → Γ.ArgNonPtr a → RcTypedH S retTy rl? J Γ (.letValues ps f as k h)
  | jp {J Γ decl k} (ji : JInfo)
    : J decl.fvarId = none → ji.params = decl.params → (∀ y, (ji.ctx y).isSome → (Γ y).isSome)
      → (∀ y i i', ji.ctx y = some i → Γ y = some i' → (i.mode = .token ↔ i'.mode = .token))
      → (∀ y i i', ji.ctx y = some i → Γ y = some i' → i.ctor? = none ∨ i.ctor? = i'.ctor?)
      → ji.ctx.WF → (∀ p ∈ decl.params.toList, ji.ctx p.fvarId = none ∧ Γ p.fvarId = none)
      → (∀ p ∈ decl.params.toList,
        p.borrow → ∀ q ∈ ji.backs p.fvarId, ∃ j, ji.ctx q = some j ∧ j.IsRef ∧ ¬j.IsExcl)
      → RcTyped S retTy rl? J (ji.ctx.bindParams ji.backs decl.params.toList) decl.value
      → RcTyped S retTy rl? (fun i => if i = decl.fvarId then some ji else J i) Γ k
      → RcTypedH S retTy rl? J Γ (.jp decl k)
  | jmp {J Γ j as ji Γ₁}
    : J j = some ji → ji.params.size = as.size → ArgsFit Γ ji.params.toList as.toList
      → Γ.consumeArgsWith ji.params.toList as.toList = some Γ₁
      → BorrowArgsBacked Γ₁ ji.backs ji.params.toList as.toList → Γ₁.DropsTo ji.ctx
      → RcTypedH S retTy rl? J Γ (.jmp j as)
  | cases {J Γ c i}
    : Γ c.discr = some i → i.IsLive → ¬ IsIgnoredTy i.ty
      → (∀ info k h,
        Alt.ctorAlt info k h ∈ c.alts.toList → ¬ i.Excludes info → (Γ.refine c.discr info).WF)
      → (∀ info k h,
        Alt.ctorAlt info k h ∈ c.alts.toList → ¬ i.Excludes info
          → RcTyped S retTy rl? J (Γ.refine c.discr info) k)
      → (∀ k, Alt.default k ∈ c.alts.toList → RcTyped S retTy rl? J Γ k)
      → RcTypedH S retTy rl? J Γ (.cases c)
  | ret {J Γ x i Γ₁}
    : Γ x = some i → (IsObjTy i.ty ↔ IsObjTy retTy) → Γ.consume x = some Γ₁ → Γ₁.NoOwned
      → RcTypedH S retTy rl? J Γ (.return x)
  | returnValues {J Γ as h rl objs t it Γ₁}
    : rl? = some rl → 0 < rl.numObjs → as.toList = objs ++ [.fvar t] → objs.length = rl.numObjs
      → (∀ a ∈ objs, Γ.ArgObj a) → Γ t = some it → it.IsLive
      → ScalarTy.ofExpr? it.ty = some .uint8
      → Γ.consumeArgs objs = some Γ₁ → Γ₁.NoOwned
      → RcTypedH S retTy rl? J Γ (.returnValues as h)
  | unreach {J Γ ty} : RcTypedH S retTy rl? J Γ (.unreach ty)
  | inc {J Γ x n check persistent k h i m}
    : Γ x = some i
      → (match i.mode with
        | .obj n' _ b => m = .obj (n' + n) false b
        | .persistent => m = .persistent
        | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
        | .token => False)
      → (persistent = true → i.mode = .persistent ∨ i.mode = .nonref) → (check = false → i.IsPtr)
      → i.IsObj → 0 < n → RcTyped S retTy rl? J (Γ.set x (some { i with mode := m })) k
      → RcTypedH S retTy rl? J Γ (.inc x n check persistent k h)
  | dec {J Γ x n check persistent objs? k h i Γ₁ Γ₂}
    : Γ x = some i
      → (match i.mode with
        | .token => n = 1 ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ.set x none
        | .nonref => i.IsObj ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ
        | _ => Γ.consumeN x n = some Γ₁)
      → Γ₁.DropsTo Γ₂ → Γ₂.WF → (persistent = true → i.mode = .persistent ∨ i.mode = .nonref)
      → (check = false → i.IsPtr) → (i.mode ≠ .token → i.IsObj)
      → (∀ s, objs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)
      → RcTyped S retTy rl? J Γ₂ k
      → RcTypedH S retTy rl? J Γ (.dec x n check persistent objs? k h)
  | uset {J Γ x i y k h ix iy}
    : Γ x = some ix → ix.mode = .obj 1 true none → Γ y = some iy → iy.IsLive
      → ScalarTy.ofExpr? iy.ty = some .usize → (∀ j ji, J j = some ji → ji.ctx x = none)
      → RcTyped S retTy rl? J Γ k
      → RcTypedH S retTy rl? J Γ (.uset x i y k h)
  | sset {J Γ x n off y ty k h ix iy}
    : Γ x = some ix → ix.mode = .obj 1 true none → Γ y = some iy → iy.IsLive → iy.ty = ty
      → ¬ IsObjTy ty → (∀ j ji, J j = some ji → ji.ctx x = none) → RcTyped S retTy rl? J Γ k
      → RcTypedH S retTy rl? J Γ (.sset x n off y ty k h)

/-- Every derivation is a weakening followed by a syntactic rule. -/
theorem rcTyped_inv
    {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {Γ : RcCtx}
    {c : Code .impure} (h : RcTyped S retTy rl? J Γ c)
    : ∃ Γ₀, Γ.DropsTo Γ₀ ∧ (Γ₀ = Γ ∨ Γ₀.WF) ∧ RcTypedH S retTy rl? J Γ₀ c := by
  induction h
  case weaken hd hwf _ ih =>
    obtain ⟨Γ₀, hd₀, hw₀, hh⟩ := ih
    exact ⟨Γ₀, dt_trans hd hd₀, .inr (hw₀.elim (· ▸ hwf) id), hh⟩
  case deadEnd hd => exact ⟨_, RcCtx.DropsTo.refl _, .inl rfl, .deadEnd hd⟩
  case let_ a b c d e _ => exact ⟨_, RcCtx.DropsTo.refl _, .inl rfl, .let_ a b c d e⟩
  case letValues a b c d e f g h i j k l m n o p _ =>
    exact ⟨_, RcCtx.DropsTo.refl _, .inl rfl, .letValues a b c d e f g h i j k l m n o p⟩
  case deadEndLetValues a b c d e =>
    exact ⟨_, RcCtx.DropsTo.refl _, .inl rfl, .deadEndLetValues a b c d e⟩
  case returnValues a b c d e f g h i j =>
    exact ⟨_, RcCtx.DropsTo.refl _, .inl rfl, .returnValues a b c d e f g h i j⟩
  all_goals exact ⟨_, RcCtx.DropsTo.refl _, .inl rfl, by constructor <;> assumption⟩

/-- Extracts the pre-weakening entry of a variable that survives a context weakening. -/
theorem dt_back {Γ Γ₀ : RcCtx} (hd : Γ.DropsTo Γ₀) {y : FVarId} {i₀ : VarInfo} (h : Γ₀ y = some i₀)
    : ∃ i,
      Γ y = some i ∧ i₀.ty = i.ty ∧ (i₀.IsLive → i.IsLive) ∧ (i₀.IsExcl → i.IsExcl)
        ∧ (i₀.mode = .token ↔ i.mode = .token) := by
  have := hd y
  rw [h] at this
  cases e : Γ y with
  | none => rw [e] at this; cases this
  | some i =>
    rw [e] at this
    obtain ⟨hty, -, hm⟩ := this
    refine ⟨i, rfl, hty, ?_, ?_, ?_⟩
    · grind [VarInfo.IsLive]
    · grind [VarInfo.IsExcl]
    · grind

/-! ## Consistent contexts -/

section
variable {L : LetVals} {rs ns : List FVarId}

theorem Cons.weak {Γ Γ' : RcCtx} (hc : Cons L rs ns Γ) (hW : Weak Γ Γ') : Cons L rs ns Γ' := by
  refine ⟨fun y i' h' he => ?_, fun y i' h' hr => ?_, fun y i' h' hy hn => ?_, fun y i' h' => ?_⟩
    <;> obtain ⟨i, h, hle⟩ := hW y i' h'
  · exact hc.excl y i h (hle.isExcl he)
  · rw [hle.1]; exact (hle.isRef hr).elim (hc.ref y i h) id
  · rw [hle.1]; exact hc.rsty y i h hy hn
  · exact hc.noSelf y i h

theorem cons_of_sub
    {Γ Γ' : RcCtx} (hc : Cons L rs ns Γ)
    (h : ∀ y i',
      Γ' y = some i'
        → ∃ i, Γ y = some i ∧ i'.ty = i.ty ∧ (i'.IsExcl → i.IsExcl) ∧ (i'.IsRef → i.IsRef))
    : Cons L rs ns Γ' := by
  refine ⟨fun y i' h' he => ?_, fun y i' h' hr => ?_, fun y i' h' hy hn => ?_, fun y i' h' => ?_⟩
  · obtain ⟨i, h, -, he', -⟩ := h y i' h'; exact hc.excl y i h (he' he)
  · obtain ⟨i, h, hty, -, hr'⟩ := h y i' h'; rw [hty]; exact hc.ref y i h (hr' hr)
  · obtain ⟨i, h, hty, -⟩ := h y i' h'; rw [hty]; exact hc.rsty y i h hy hn
  · obtain ⟨i, h, -⟩ := h y i' h'; exact hc.noSelf y i h

theorem cons_bind
    {Γ : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo}
    (hc : Cons L rs ns Γ) (he : (∃ n b, m = .obj n true b) → ∀ j q h, L x ≠ some (.oproj j q h))
    (hr : x ∈ rs → x ∉ ns → ty = object)
    (hns : ∀ j h, L x ≠ some (.oproj j x h))
    : Cons L rs ns (Γ.bind x ty m c) := by
  refine ⟨fun y i' h' hex => ?_, fun y i' h' href => ?_, fun y i' h' hy hn => ?_, fun y i' h' => ?_⟩
  · simp only [RcCtx.bind, RcCtx.set] at h'
    split at h'
    · subst y
      cases h'
      obtain ⟨n, b, hn⟩ := hex
      simp only at hn
      split at hn
      · exact he ⟨n, b, hn⟩
      · cases hn
    · exact hc.excl y i' h' hex
  · simp only [RcCtx.bind, RcCtx.set] at h'
    split at h'
    · cases h'
      by_cases hp : ty.isPossibleRef = true
      · exact hp
      · simp [hp, VarInfo.IsRef] at href
    · exact hc.ref y i' h' href
  · simp only [RcCtx.bind, RcCtx.set] at h'
    split at h'
    · subst y; cases h'; exact hr hy hn
    · exact hc.rsty y i' h' hy hn
  · simp only [RcCtx.bind, RcCtx.set] at h'
    split at h'
    · subst y; exact hns
    · exact hc.noSelf y i' h'

theorem cons_letTyped
    {S : Sigs} {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {v : LetValue .impure} (hc : Cons L rs ns Γ)
    (hx : Γ x = none)
    (h : LetTyped S Γ x ty v Γ') (hL : L x = some v) (hr : x ∈ rs → x ∉ ns → ty = object)
    : Cons L rs ns Γ' := by
  have hno : (∀ j q h', v ≠ .oproj j q h') → ∀ j q h', L x ≠ some (.oproj j q h') := by
    intro hv j q h' e; rw [hL] at e; cases e; exact hv _ _ _ rfl
  have hns : ∀ j h', L x ≠ some (.oproj j x h') := by
    intro j h' e
    rw [hL] at e
    cases e
    cases h with
    | oproj _ hy _ => rw [hx] at hy; cases hy
  have hb
      : ∀ {Δ : RcCtx} {m c},
        Weak Γ Δ → ((∃ n b, m = .obj n true b) → ∀ j q h, L x ≠ some (.oproj j q h))
          → Cons L rs ns (Δ.bind x ty m c) := fun hW he =>
    cons_bind (hc.weak hW) he hr hns
  cases h with
  | lit | erased | box => exact hb (.refl _) fun _ => hno fun _ _ _ h => nomatch h
  | ctor _ _ _ _ hc' | pap _ _ _ hc' =>
    exact hb (consumeArgs_weak hc') fun _ => hno fun _ _ _ h => nomatch h
  | reuse _ _ _ _ _ _ _ hc' =>
    exact hb ((Weak.set_none _ _).trans (consumeArgs_weak hc')) fun _ =>
      hno fun _ _ _ h => nomatch h
  | oproj | uproj | sproj | unbox =>
    exact hb (.refl _) fun ⟨_, _, h⟩ => by cases h
  | const =>
    exact hb Γ.weak_unexcl fun ⟨_, _, h⟩ => by cases h
  | fap _ _ _ _ _ _ _ _ hc' | fapDerived _ _ _ _ _ _ _ _ hc' =>
    exact hb ((consumeArgsWith_weak hc').trans (RcCtx.weak_unexcl _)) fun ⟨_, _, h⟩ => by cases h
  | ap _ _ _ h0 hc' =>
    exact hb (((consumeN_weak h0).trans (consumeArgs_weak hc')).trans (RcCtx.weak_unexcl _))
      fun ⟨_, _, h⟩ => by cases h
  | reset _ _ _ hc' => exact hb (consumeN_weak hc') fun ⟨_, _, h⟩ => by cases h

end

/-! ## Tokens and domains along `LetTyped` -/

theorem set_none_tok {Γ : RcCtx} {x : FVarId} (hx : ¬ IsTok Γ x) (t : FVarId)
    : IsTok (Γ.set x none) t ↔ IsTok Γ t := by
  by_cases ht : t = x
  · subst ht
    simp only [IsTok, RcCtx.set, ↓ reduceIte, reduceCtorEq, false_and, exists_false, false_iff]
    exact hx
  · simp [IsTok, RcCtx.set, ht]

theorem bind_tok'
    {Γ : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo}
    (hm : m.isTok = false) (hx : ¬ IsTok Γ x)
    (t : FVarId)
    : IsTok (Γ.bind x ty m c) t ↔ IsTok Γ t :=
  (bind_tok hm t).trans (set_none_tok hx t)

theorem letTyped_tok
    {S : Sigs} {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {v : LetValue .impure}
    (h : LetTyped S Γ x ty v Γ') (hx : Γ x = none) (hnr : ∀ n p h, v ≠ .reset n p h)
    (hnu : ∀ y info u xs h, v ≠ .reuse y info u xs h)
    (t : FVarId)
    : IsTok Γ' t ↔ IsTok Γ t := by
  have nx : ∀ {Γ₁ : RcCtx}, Weak Γ Γ₁ → ¬ IsTok Γ₁ x := fun hd ⟨i, hi, _⟩ => by
    rw [hd.dom hx] at hi; cases hi
  cases h with
  | lit | erased | oproj | uproj | sproj | unbox | box => exact bind_tok' rfl (nx (.refl _)) t
  | ctor _ _ _ _ hc | pap _ _ _ hc =>
    exact (bind_tok' rfl (nx (consumeArgs_weak hc)) t).trans (consumeArgs_tok hc t)
  | const =>
    exact (bind_tok' rfl (nx Γ.weak_unexcl) t).trans (unexcl_tok _ t)
  | fap _ _ _ _ _ _ _ _ hc | fapDerived _ _ _ _ _ _ _ _ hc =>
    exact (bind_tok' rfl (nx ((consumeArgsWith_weak hc).trans (RcCtx.weak_unexcl _))) t).trans
      ((unexcl_tok _ t).trans (consumeArgsWith_tok hc t))
  | ap _ _ _ h0 hc =>
    exact (bind_tok' rfl
        (nx (((consumeN_weak h0).trans (consumeArgs_weak hc)).trans (RcCtx.weak_unexcl _))) t).trans
      ((unexcl_tok _ t).trans ((consumeArgs_tok hc t).trans (consumeN_tok h0 t)))
  | reset => exact absurd rfl (hnr _ _ _)
  | reuse => exact absurd rfl (hnu _ _ _ _ _)

/-! ## The invariant -/

/-- The variables `fs` have no known shape in `Γ`. -/
def NoShape (fs : List FVarId) (Γ : RcCtx) : Prop := ∀ y ∈ fs, ∀ i, Γ y = some i → i.ctor? = none

theorem NoShape.weak {fs : List FVarId} {Γ Γ' : RcCtx} (h : NoShape fs Γ) (hW : Weak Γ Γ')
    : NoShape fs Γ' := fun y hy i' h' => by
  obtain ⟨i, hi, hle⟩ := hW y i' h'
  rcases hle.2.1 with e | e
  · exact e
  · rw [e]; exact h y hy i hi

theorem NoShape.set_some
    {fs : List FVarId} {Γ : RcCtx} {x : FVarId} {i j : VarInfo}
    (h : NoShape fs Γ) (hx : Γ x = some i) (hc : j.ctor? = i.ctor?)
    : NoShape fs (Γ.set x (some j)) := fun y hy k hk => by
  simp only [RcCtx.set] at hk
  split at hk
  · subst y; cases hk; rw [hc]; exact h _ hy i hx
  · exact h y hy k hk

theorem NoShape.bind
    {fs : List FVarId} {Γ : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} (h : NoShape fs Γ)
    : NoShape fs (Γ.bind x ty m) := fun y hy i h' => by
  simp only [RcCtx.bind, RcCtx.set] at h'
  split at h'
  · cases h'; rfl
  · exact h y hy i h'

theorem NoShape.at {fs : List FVarId} {Γ : RcCtx} {x : FVarId} (h : NoShape fs Γ)
    : x ∈ fs → ∀ i, Γ x = some i → i.ctor? = none :=
  h x

/-- `NoShape` after binding a variable outside of `fs`. -/
theorem NoShape.bind_off
    {fs : List FVarId} {Γ Γ' : RcCtx} {x : FVarId}
    (h : NoShape fs Γ) (hW : Weak Γ (Γ'.set x none)) (hx : x ∉ fs)
    : NoShape fs Γ' := fun y hy i h' => by
  have hyx : y ≠ x := fun e => hx (e ▸ hy)
  exact h.weak hW y hy i (by rw [RcCtx.set_ne _ _ hyx]; exact h')

/-- The output context of the input context `Γ`. -/
noncomputable abbrev oΓ (TT : TTMap) (rs : List FVarId) (Γ : RcCtx) : RcCtx := cΓ (FlagOf TT Γ) rs Γ

/--
The invariant of the typing proof at input code `c₀` with output `c'`, input contexts `J`, `Γ` and
output join point context `J'`, pending tokens `TT` and renaming `ρ` of the parents of fields. The
reuse results `rs` that no enclosing constructor alternative of a `cases` refines are `fs`; their
shape is forgotten in the output, and they have no known shape in the input either.
-/
structure Inv
    (L : LetVals) (rs ns fs : List FVarId) (TT : TTMap) (ρ : FVarId → Option FVarId) (J : RcJCtx)
    (J' : RcJCtxTok) (Γ : RcCtx) (c₀ c' : Code .impure)
    : Prop where
  lets : Code.LetsIn L c₀
  annot : Code.NoReuseAnnot fs ns c₀
  rsok : Code.RsOk rs ns c₀
  fsub : ∀ y ∈ fs, y ∈ rs
  fbind : ∀ y ∈ Code.binders c₀, y ∈ rs → y ∈ fs
  sized : ∀ t r, IsTok Γ t → TT t = some r → Code.ReusesSized t r.n c₀
  wf : Γ.WF
  cons : Cons L rs ns Γ
  toks : ∀ t, IsTok Γ t → (TT t).isSome
  tokL : ∀ t, IsTok Γ t → ∀ j q h, L t ≠ some (.oproj j q h)
  ab : ∀ t r, IsTok Γ t → TT t = some r → (ρ r.p = some t ∧ r.G = List.range r.n) ∨ r.G = []
  ri : ∀ q t, ρ q = some t → Γ q = none ∧ q ∉ Code.binders c₀
  pe : ∀ y i j q h, Γ y = some i → L y = some (.oproj j q h) → q ∉ Code.binders c₀
  flag : ∀ t r, TT t = some r → Γ r.f = none ∧ r.f ∉ Code.binders c'
  nd : (Code.binders c').Nodup
  ndi : (Code.binders c₀).Nodup
  bfresh : ∀ x ∈ Code.binders c₀, Γ x = none
  fresh
    : ∀ x ∈ Code.binders c',
      Γ x = none ∧ J' x = none ∧ ∀ j ji, J' j = some ji → ji.ctx x = none ∧ ji.toks x = none
  jrel
    : ∀ j ji,
      J j = some ji → Cons L rs ns ji.ctx → (∀ t, IsTok ji.ctx t → (TT t).isSome)
        → ∃ fs₀, (∀ y ∈ fs, y ∈ fs₀) ∧ J' j = some (convJI L ρ TT fs₀ ji)
  jbacks
    : ∀ j ji,
      J j = some ji
        → ∀ p ∈ ji.params.toList,
          p.borrow → ∀ q ∈ ji.backs p.fvarId, ∃ k, ji.ctx q = some k ∧ k.IsRef
  jdom : ∀ j ji, J j = some ji → ∀ x ∈ Code.binders c₀, ji.ctx x = none
  ttok : ∀ t r, TT t = some r → t ∉ Code.binders c₀ ∧ ∀ i, Γ t = some i → i.mode = .token
  jsub
    : ∀ j ji',
      J' j = some ji'
        → ∃ ji,
          J j = some ji ∧ (∀ y, (ji'.ctx y).isSome → (ji.ctx y).isSome ∨ Γ y = none)
            ∧ (∀ y, (ji'.toks y).isSome → (ji.ctx y).isSome)
  rsz : Code.ResetsSized c₀
  rng : ∀ q t, ρ q = some t → t ∉ Code.binders c₀
  noShape : NoShape fs Γ

section
variable
  {L : LetVals} {rs ns fs : List FVarId} {TT : TTMap} {ρ : FVarId → Option FVarId} {J : RcJCtx}
  {J' : RcJCtxTok}

theorem flagOf_congr {Γ Γ' : RcCtx} (h : ∀ t, IsTok Γ t ↔ IsTok Γ' t)
    : FlagOf TT Γ = FlagOf TT Γ' := by
  funext y; simp only [FlagOf, h]

theorem Inv.hF {Γ : RcCtx} {c₀ c' : Code .impure} (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c')
    : ∀ y, FlagOf TT Γ y → Γ y = none := by
  rintro y ⟨t, r, ht, hr, rfl⟩; exact (hi.flag t r hr).1

theorem Inv.notFlag
    {Γ : RcCtx} {c₀ c' : Code .impure} (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c')
    {x : FVarId} (hx : x ∈ Code.binders c')
    : ¬ FlagOf TT Γ x := by
  rintro ⟨t, r, ht, hr, rfl⟩; exact (hi.flag t r hr).2 hx

/-- The invariant survives a weakening of the context. -/
theorem Inv.drop
    {Γ Γ₀ : RcCtx} {c₀ c' : Code .impure}
    (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c') (hd : Γ.DropsTo Γ₀) (hw : Γ₀ = Γ ∨ Γ₀.WF)
    : Inv L rs ns fs TT ρ J J' Γ₀ c₀ c' := by
  have ht : ∀ t, IsTok Γ₀ t ↔ IsTok Γ t := fun t => (dt_tok hd t).symm
  have hn : ∀ {y}, Γ y = none → Γ₀ y = none := fun h => hd.weak.dom h
  refine {
    hi with
    sized := fun t r h => hi.sized t r ((ht t).1 h)
    wf := hw.elim (fun e => e ▸ hi.wf) id
    cons := hi.cons.weak hd.weak
    toks := fun t h => hi.toks t ((ht t).1 h)
    tokL := fun t h => hi.tokL t ((ht t).1 h)
    ab := fun t r h => hi.ab t r ((ht t).1 h)
    ri := fun q t h => ⟨hn (hi.ri q t h).1, (hi.ri q t h).2⟩
    pe := fun y i j q h hy hL => let ⟨i₀, e, _⟩ := hd.weak y i hy; hi.pe y i₀ j q h e hL
    flag := fun t r hr => ⟨hn (hi.flag t r hr).1, (hi.flag t r hr).2⟩
    fresh := fun x hx => ⟨hn (hi.fresh x hx).1, (hi.fresh x hx).2⟩
    bfresh := fun x hx => hn (hi.bfresh x hx)
    ttok := fun t r hr => ⟨
      (hi.ttok t r hr).1,
      fun i h => let ⟨i₀, e, hle⟩ := hd.weak t i h; hle.of_token ((hi.ttok t r hr).2 i₀ e)
    ⟩
    jsub := fun j ji' h => by
      obtain ⟨ji, h1, h2, h3⟩ := hi.jsub j ji' h
      exact ⟨ji, h1, fun y hy => (h2 y hy).imp_right hn, h3⟩
    noShape := hi.noShape.weak hd.weak
  }

/-- A weakening of the input context is a weakening of the output contexts. -/
theorem Inv.out_weaken
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {Γ Γ₀ : RcCtx} {c₀ c' : Code .impure}
    (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c') (hd : Γ.DropsTo Γ₀) (hw : Γ₀ = Γ ∨ Γ₀.WF)
    (h : RcTypedTok S rt rl? J' (oΓ TT fs Γ₀) (cX L ρ TT Γ₀) c')
    : RcTypedTok S rt rl? J' (oΓ TT fs Γ) (cX L ρ TT Γ) c' := by
  rcases hw with rfl | hw
  · exact h
  · have hf : FlagOf TT Γ₀ = FlagOf TT Γ := flagOf_congr fun t => (dt_tok hd t).symm
    simp only [oΓ, hf] at h
    exact .weaken (cΓ_dropsTo hd hi.hF) (cΓ_wf hw) (cX_dropsTo hd fun q t h => (hi.ri q t h).1) h

def Goal
    (S : Sigs) (rt : Expr) (rl? : Option ResultLayout) (L : LetVals) (rs ns fs : List FVarId)
    (TT : TTMap) (ρ : FVarId → Option FVarId) (J : RcJCtx) (J' : RcJCtxTok) (c₀ c' : Code .impure)
    : Prop :=
  ∀ Γ,
    Inv L rs ns fs TT ρ J J' Γ c₀ c' → RcTyped S rt rl? J Γ c₀
      → RcTypedTok S rt rl? J' (oΓ TT fs Γ) (cX L ρ TT Γ) c'

/-- How a `let` that is neither a `reset` nor a `reuse` changes the context. -/
theorem letCtx_facts
    {S : Sigs} {Γ₀ Γ' Γ'' : RcCtx} {decl : LetDecl .impure}
    (hx : Γ₀ decl.fvarId = none) (hlet : LetTyped S Γ₀ decl.fvarId decl.type decl.value Γ')
    (hd' : Γ'.DropsTo Γ'') (hnr : ∀ n p h, decl.value ≠ .reset n p h)
    (hnu' : ∀ y info u xs h, decl.value ≠ .reuse y info u xs h)
    : (∀ t, IsTok Γ'' t ↔ IsTok Γ₀ t) ∧ (∀ {y}, y ≠ decl.fvarId → Γ₀ y = none → Γ'' y = none)
      ∧ ∀ {y}, (Γ'' y).isSome → y = decl.fvarId ∨ (Γ₀ y).isSome := by
  have hdom : ∀ {y}, y ≠ decl.fvarId → Γ₀ y = none → Γ'' y = none := fun hy hn =>
    hd'.weak.dom (hlet.none_of_none hn hy)
  refine
    ⟨fun t => (dt_tok hd' t).symm.trans (letTyped_tok hlet hx hnr hnu' t), hdom, @fun y hy => ?_⟩
  by_cases e : y = decl.fvarId <;> cases e' : Γ₀ y <;> simp_all

/--
The core structural-step helper for `Inv`: moves from `(c₀, c')` at `(fs, TT, ρ, Γ)` to subcode
`(k, k')` at `(fs', TT', ρ', Γ₁)` where `S` identifies variables newly bound between `Γ` and `Γ₁`
(which are in `c₀`/`c'` binders but not in `k`/`k'` binders). Binders, freshness, `jsub`, `jbacks`,
and `jdom` are preserved automatically from the sublist and `S` conditions.
-/
theorem Inv.step
    {fs' : List FVarId} {TT' : TTMap} {ρ' : FVarId → Option FVarId} {Γ Γ₁ : RcCtx}
    {c₀ c' k k' : Code .impure} (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c')
    (S : FVarId → Prop)
    (hb : (Code.binders k).Sublist (Code.binders c₀))
    (hb' : (Code.binders k').Sublist (Code.binders c'))
    (hfs : ∀ y ∈ fs', y ∈ fs) (hfs' : ∀ y ∈ Code.binders k, y ∈ fs → y ∈ fs')
    (hdomS : ∀ y, ¬ S y → Γ y = none → Γ₁ y = none)
    (hS0 : ∀ y, S y → y ∈ Code.binders c₀ ∧ y ∉ Code.binders k)
    (hS1 : ∀ y, S y → y ∈ Code.binders c' ∧ y ∉ Code.binders k')
    (hl : Code.LetsIn L k) (ha : Code.NoReuseAnnot fs' ns k) (hr : Code.RsOk rs ns k)
    (hrz : Code.ResetsSized k) (hwf : Γ₁.WF) (hc : Cons L rs ns Γ₁) (hns : NoShape fs' Γ₁)
    (hsized : ∀ t r, IsTok Γ₁ t → TT' t = some r → Code.ReusesSized t r.n k)
    (htoks : ∀ t, IsTok Γ₁ t → (TT' t).isSome)
    (htokL : ∀ t, IsTok Γ₁ t → ∀ j q h, L t ≠ some (.oproj j q h))
    (hab : ∀ t r, IsTok Γ₁ t → TT' t = some r → (ρ' r.p = some t ∧ r.G = List.range r.n) ∨ r.G = [])
    (hri : ∀ q t, ρ' q = some t → Γ₁ q = none ∧ q ∉ Code.binders k)
    (hpe : ∀ y i j q h, Γ₁ y = some i → L y = some (.oproj j q h) → q ∉ Code.binders k)
    (hflag : ∀ t r, TT' t = some r → Γ₁ r.f = none ∧ r.f ∉ Code.binders k')
    (hjrel : ∀ j ji, J j = some ji → Cons L rs ns ji.ctx → (∀ t, IsTok ji.ctx t → (TT' t).isSome) →
      ∃ fs₀, (∀ y ∈ fs', y ∈ fs₀) ∧ J' j = some (convJI L ρ' TT' fs₀ ji))
    (httok : ∀ t r, TT' t = some r → t ∉ Code.binders k ∧ ∀ i, Γ₁ t = some i → i.mode = .token)
    (hrng : ∀ q t, ρ' q = some t → t ∉ Code.binders k)
    : Inv L rs ns fs' TT' ρ' J J' Γ₁ k k' where
  lets := hl
  annot := ha
  rsok := hr
  fsub y hy := hi.fsub y (hfs y hy)
  fbind y hy h := hfs' y hy (hi.fbind y (hb.subset hy) h)
  sized := hsized
  wf := hwf
  cons := hc
  toks := htoks
  tokL := htokL
  ab := hab
  ri := hri
  pe := hpe
  flag := hflag
  nd := hb'.nodup hi.nd
  ndi := hb.nodup hi.ndi
  bfresh x hx := hdomS x (fun h => (hS0 x h).2 hx) (hi.bfresh x (hb.subset hx))
  fresh x hx :=
    let ⟨h1, h2⟩ := hi.fresh x (hb'.subset hx)
    ⟨hdomS x (fun h => (hS1 x h).2 hx) h1, h2⟩
  jrel := hjrel
  jbacks := hi.jbacks
  jdom j ji h x hx := hi.jdom j ji h x (hb.subset hx)
  ttok := httok
  jsub j ji' h := by
    obtain ⟨ji, h1, h2, h3⟩ := hi.jsub j ji' h
    refine ⟨ji, h1, fun y hy => (h2 y hy).imp_right fun h0 => hdomS y (fun hSy => ?_) h0, h3⟩
    rw [((hi.fresh y (hS1 y hSy).1).2.2 j ji' h).1] at hy
    cases hy
  rsz := hrz
  rng := hrng
  noShape := hns

/--
Specializes `Inv.step` to subcode `(k, k')` where no new variables enter scope (`hdom`) and `ρ`
is unchanged.
-/
theorem Inv.contS
    {TT' : TTMap} {Γ Γ₁ : RcCtx} {c₀ c' k k' : Code .impure}
    (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c') (hb : (Code.binders k).Sublist (Code.binders c₀))
    (hb' : (Code.binders k').Sublist (Code.binders c'))
    {fs' : List FVarId} (hfs : ∀ y ∈ fs', y ∈ fs) (hfs' : ∀ y ∈ Code.binders k, y ∈ fs → y ∈ fs')
    (hl : Code.LetsIn L k) (ha : Code.NoReuseAnnot fs' ns k) (hr : Code.RsOk rs ns k)
    (hs : ∀ t n, Code.ReusesSized t n c₀ → Code.ReusesSized t n k)
    (hrz : Code.ResetsSized c₀ → Code.ResetsSized k) (hwf : Γ₁.WF) (hc : Cons L rs ns Γ₁)
    (hdom : ∀ y, Γ y = none → Γ₁ y = none) (htok : ∀ t, IsTok Γ₁ t → IsTok Γ t ∧ TT' t = TT t)
    (hTT : ∀ t r, TT' t = some r → TT t = some r)
    (hJ : ∀ j ji,
      J j = some ji → (∀ t, IsTok ji.ctx t → (TT' t).isSome)
        → ∀ fs₀, convJI L ρ TT' fs₀ ji = convJI L ρ TT fs₀ ji)
    (httok : ∀ t r, TT' t = some r → ∀ i, Γ₁ t = some i → i.mode = .token) (hns : NoShape fs' Γ₁)
    : Inv L rs ns fs' TT' ρ J J' Γ₁ k k' :=
  hi.step (fun _ => False) hb hb' hfs hfs' (fun y _ => hdom y) (fun _ h => h.elim) (fun _ h => h.elim)
    hl ha hr (hrz hi.rsz) hwf hc hns
    (fun t r h hr => hs t r.n (hi.sized t r (htok t h).1 (by rw [← (htok t h).2]; exact hr)))
    (fun t h => by rw [(htok t h).2]; exact hi.toks t (htok t h).1)
    (fun t h => hi.tokL t (htok t h).1)
    (fun t r h hr => hi.ab t r (htok t h).1 (by rw [← (htok t h).2]; exact hr))
    (fun q t h => ⟨hdom q (hi.ri q t h).1, fun hm => (hi.ri q t h).2 (hb.subset hm)⟩)
    (fun y i j q h hy hL => by
      cases e : Γ y with
      | none => rw [hdom y e] at hy; cases hy
      | some i₀ => exact fun hm => hi.pe y i₀ j q h e hL (hb.subset hm))
    (fun t r hr =>
      ⟨hdom _ (hi.flag t r (hTT t r hr)).1, fun hm => (hi.flag t r (hTT t r hr)).2 (hb'.subset hm)⟩)
    (fun j ji h hc' ht => by
      obtain ⟨fs₀, hfs₀, hj⟩ :=
        hi.jrel j ji h hc' fun t h' => by
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (ht t h'); rw [hTT t r hr]; rfl
      exact ⟨fs₀, fun y hy => hfs₀ y (hfs y hy), by rw [hJ j ji h ht]; exact hj⟩)
    (fun t r hr => ⟨fun hm => (hi.ttok t r (hTT t r hr)).1 (hb.subset hm), httok t r hr⟩)
    (fun q t h hm => hi.rng q t h (hb.subset hm))

/-- The invariant after a `let` that is neither a `reset` nor a `reuse`. -/
theorem Inv.letStep
    {S : Sigs} {Γ₀ Γ' Γ'' : RcCtx} {decl : LetDecl .impure} {k k' : Code .impure}
    (hi₀ : Inv L rs ns fs TT ρ J J' Γ₀ (.let decl k) (.let decl k')) (hx : Γ₀ decl.fvarId = none)
    (hlet : LetTyped S Γ₀ decl.fvarId decl.type decl.value Γ') (hd' : Γ'.DropsTo Γ'') (hwf : Γ''.WF)
    (hnr : ∀ n p h, decl.value ≠ .reset n p h)
    (hnu' : ∀ y info u xs h, decl.value ≠ .reuse y info u xs h)
    : Inv L rs ns fs TT ρ J J' Γ'' k k' := by
  have hxb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
  have hxb' : decl.fvarId ∈ Code.binders (.let decl k') := by simp [Code.binders]
  have hL : L decl.fvarId = some decl.value := hi₀.lets.1
  have hxrs : decl.fvarId ∉ rs := by
    have := hi₀.rsok.1; split at this; · exact absurd ‹_› (hnu' _ _ _ _ _)
    · exact this
  obtain ⟨htok, hdom, hsome⟩ := letCtx_facts hx hlet hd' hnr hnu'
  have hnd := hi₀.nd; have hndi := hi₀.ndi
  simp only [Code.binders, List.nodup_cons] at hnd hndi
  exact hi₀.step (· = decl.fvarId) (by simp [Code.binders]) (by simp [Code.binders])
    (fun _ h => h) (fun _ _ h => h) (fun y hy => hdom hy)
    (fun y hy => hy ▸ ⟨hxb, hndi.1⟩) (fun y hy => hy ▸ ⟨hxb', hnd.1⟩)
    hi₀.lets.2 hi₀.annot hi₀.rsok.2 hi₀.rsz.2 hwf
    ((cons_letTyped hi₀.cons hx hlet hL fun h => absurd h hxrs).weak hd'.weak)
    ((hi₀.noShape.bind_off hlet.weak fun h => hxrs (hi₀.fsub _ h)).weak hd'.weak)
    (fun t r h hr => (hi₀.sized t r ((htok t).1 h) hr).2)
    (fun t h => hi₀.toks t ((htok t).1 h))
    (fun t h => hi₀.tokL t ((htok t).1 h))
    (fun t r h => hi₀.ab t r ((htok t).1 h))
    (fun q t h => by have := hi₀.ri q t h; grind [Code.binders])
    (fun y i j q h hy hLy => by
      rcases hsome (y := y) (by simp [hy]) with rfl | hy₀
      · have hv : decl.value = .oproj j q h := Option.some.inj (hL.symm.trans hLy)
        rw [hv] at hlet
        cases hlet with
        | oproj _ hq _ =>
          exact fun hm => by
            have := hi₀.bfresh q (by simp [Code.binders, hm]); rw [hq] at this; cases this
      · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 hy₀
        exact fun hm => hi₀.pe y i₀ j q h hi₀' hLy (by simp [Code.binders, hm]))
    (fun t r hr => by have := hi₀.flag t r hr; grind [Code.binders])
    hi₀.jrel
    (fun t r hr => by
      obtain ⟨h1, h2⟩ := hi₀.ttok t r hr
      refine ⟨fun hm => h1 (by simp [Code.binders, hm]), fun i hti => ?_⟩
      obtain ⟨i₀, e⟩ :=
        Option.isSome_iff_exists.1 ((hsome (y := t) (by simp [hti])).resolve_left fun e =>
          h1 (e ▸ hxb))
      obtain ⟨i', hi', hm'⟩ := (htok t).2 ⟨i₀, e, h2 i₀ e⟩
      rw [hti] at hi'; cases hi'; exact hm')
    (fun q t h hm => hi₀.rng q t h (by simp [Code.binders, hm]))

/-- The facts after a `let` that is neither a `reset` nor a `reuse`. -/
theorem letX_dropsTo
    {S : Sigs} {Γ₀ Γ' Γ'' : RcCtx} {decl : LetDecl .impure} {k k' : Code .impure}
    (hi₀ : Inv L rs ns fs TT ρ J J' Γ₀ (.let decl k) (.let decl k')) (hx : Γ₀ decl.fvarId = none)
    (hlet : LetTyped S Γ₀ decl.fvarId decl.type decl.value Γ') (hd' : Γ'.DropsTo Γ'')
    (hnr : ∀ n p h, decl.value ≠ .reset n p h)
    (hnu' : ∀ y info u xs h, decl.value ≠ .reuse y info u xs h)
    : ((cX L ρ TT Γ₀).bindLet decl.fvarId decl.value).DropsTo (cX L ρ TT Γ'') := by
  obtain ⟨htok, -, hsome⟩ := letCtx_facts hx hlet hd' hnr hnu'
  have hxb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
  have hL : L decl.fvarId = some decl.value := hi₀.lets.1
  refine
    ⟨fun t ti' h => ⟨ti', ?_, rfl, rfl, fun _ h => h⟩, fun y f hy => ?_,
      fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, cX] at h ⊢
    split at h
    · rename_i htt; simp only [(htok t).1 htt, ↓ reduceIte]; exact h
    · cases h
  · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, cX]
    by_cases e : y = decl.fvarId
    · subst e
      simp only [↓ reduceIte]
      change factsOf L ρ Γ'' decl.fvarId = some f at hy
      unfold factsOf at hy
      simp only [hL] at hy
      split at hy
      · split at hy
        · rename_i hv
          split at hy
          · have hv' := Option.some.inj hv; simp only [hv']; exact hy
          · rename_i hq
            rw [show decl.value = _ from (Option.some.inj hv)] at hlet
            cases hlet with
            | oproj _ hq' _ =>
              split at hy
              · rename_i t hρ; exact absurd (hi₀.ri _ t hρ).1 (by rw [hq']; simp)
              · cases hy
        · cases hy
      · cases hy
    · simp only [e, ↓ reduceIte]
      refine factsOf_sub_pt
        (fun j q h hy' _ => ?_)
        (fun j q h hy' hLy hq => ?_)
        (fun j q h _ _ _ hρ => ?_)
        (fun t ht => (htok t).1 ht)
        f hy
      · rcases hsome hy' with e' | h'
        · exact absurd e' e
        · exact h'
      · rcases hsome hq with rfl | h'
        · rcases hsome hy' with e' | hy₀
          · exact absurd e' e
          · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 hy₀
            exact absurd hxb (hi₀.pe y i₀ j decl.fvarId h hi₀' hLy)
        · exact h'
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hρ
        simp [(hi₀.ri q t ht).1]

theorem typed_let
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {decl : LetDecl .impure}
    {k k' : Code .impure}
    (hnr : ∀ n p h, decl.value ≠ .reset n p h)
    (hnu : ∀ t info u xs h, decl.value = .reuse t info u xs h → TT.toT t = none)
    (ih : Goal S rt rl? L rs ns fs TT ρ J J' k k')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.let decl k) (.let decl k') := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | deadEnd hde => exact .deadEnd (LetValue.DeadEnd.cΓ hde)
  | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
    have hnu' : ∀ y info u xs h, decl.value ≠ .reuse y info u xs h := by
      intro y info u xs h hv
      rw [hv] at hlet
      cases hlet with
      | reuse _ hy hm =>
        have := hi₀.toks y ⟨_, hy, hm⟩
        have h2 := hnu y info u xs h hv
        simp [TTMap.toT] at h2
        rw [h2] at this
        cases this
    have htok := (letCtx_facts hx hlet hd' hnr hnu').1
    have hxrs : decl.fvarId ∉ rs := by
      have := hi₀.rsok.1
      split at this
      · rename_i hv; exact absurd hv (hnu' _ _ _ _ _)
      · exact this
    have hinv : Inv L rs ns fs TT ρ J J' Γ'' k k' := hi₀.letStep hx hlet hd' hwf hnr hnu'
    have hF : FlagOf TT Γ'' = FlagOf TT Γ₀ := flagOf_congr htok
    have hres := ih Γ'' hinv hk
    simp only [oΓ, hF] at hres
    have hxF : ¬ FlagOf TT Γ₀ decl.fvarId := hi₀.notFlag (by simp [Code.binders])
    refine .let_ (cΓ_none hx hxF) (cX_toks_none fun ⟨i, h, _⟩ => by rw [hx] at h; cases h)
      (cΓ_letTyped hlet hi₀.hF hxF (fun h => hxrs (hi₀.fsub _ h)) hnr hnu')
      (cΓ_dropsTo hd' fun y hy => ?_) (cΓ_wf hwf) ?_
    · by_cases e : y = decl.fvarId
      · subst e; exact absurd hy hxF
      · exact hlet.none_of_none (hi₀.hF y hy) e
    · exact .weaken (RcCtx.DropsTo.refl _) (cΓ_wf hwf) (letX_dropsTo hi₀ hx hlet hd' hnr hnu') hres

/-- The invariant at the continuation of an instruction without binders. -/
theorem Inv.cont
    {TT' : TTMap} {Γ Γ₁ : RcCtx} {c₀ c' k k' : Code .impure} (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c')
    (hb : Code.binders c₀ = Code.binders k) (hb' : Code.binders c' = Code.binders k')
    (hl : Code.LetsIn L k) (ha : Code.NoReuseAnnot fs ns k) (hr : Code.RsOk rs ns k)
    (hs : ∀ t n, Code.ReusesSized t n c₀ → Code.ReusesSized t n k)
    (hrz : Code.ResetsSized c₀ → Code.ResetsSized k) (hwf : Γ₁.WF) (hc : Cons L rs ns Γ₁)
    (hdom : ∀ y, Γ y = none → Γ₁ y = none) (htok : ∀ t, IsTok Γ₁ t → IsTok Γ t ∧ TT' t = TT t)
    (hTT : ∀ t r, TT' t = some r → TT t = some r)
    (hJ : ∀ j ji,
      J j = some ji → (∀ t, IsTok ji.ctx t → (TT' t).isSome)
        → ∀ fs₀, convJI L ρ TT' fs₀ ji = convJI L ρ TT fs₀ ji)
    (httok : ∀ t r, TT' t = some r → ∀ i, Γ₁ t = some i → i.mode = .token) (hns : NoShape fs Γ₁)
    : Inv L rs ns fs TT' ρ J J' Γ₁ k k' :=
  hi.contS (hb ▸ .refl _) (hb' ▸ .refl _) (fun _ h => h) (fun _ _ h => h)
    hl ha hr hs hrz hwf hc hdom htok hTT hJ httok hns

theorem cX_congr
    {TT' : TTMap} {Γ Γ' : RcCtx} (hd : ∀ y, (Γ y).isSome = (Γ' y).isSome)
    (ht : ∀ t, IsTok Γ t ↔ IsTok Γ' t) (hT : ∀ t, IsTok Γ t → TT t = TT' t)
    : cX L ρ TT Γ = cX L ρ TT' Γ' := by
  have hf : factsOf L ρ Γ = factsOf L ρ Γ' := by funext y; simp only [factsOf, hd, ht]
  simp only [cX, hf]
  congr 1
  funext t
  by_cases h : IsTok Γ t
  · simp [h, (ht t).1 h, hT t h]
  · simp [h, show ¬ IsTok Γ' t from fun h' => h ((ht t).2 h')]

theorem cΓ_dropsTo'
    {F F' : FVarId → Prop} {Γ Γ' : RcCtx}
    (hd : Γ.DropsTo Γ') (hF : ∀ y, F y → Γ y = none) (hFF : ∀ y, F' y → F y)
    : (cΓ F rs Γ).DropsTo (cΓ F' rs Γ') := by
  intro y
  have := cΓ_dropsTo (rs := rs) hd hF y
  cases h : Γ y with
  | none =>
    have h' := hd.weak.dom h
    by_cases hf' : F' y
    · rw [cΓ_flag h (hFF y hf'), cΓ_flag h' hf']; exact ⟨rfl, .inr rfl, trivial⟩
    · rw [cΓ_none h' hf']
      by_cases hf : F y
      · rw [cΓ_flag h hf]; simp [flagInfo]
      · rw [cΓ_none h hf]; trivial
  | some i =>
    have hfy : ¬ F y := fun e => by rw [hF y e] at h; cases h
    have hfy' : ¬ F' y := fun e => hfy (hFF y e)
    have e1 : cΓ F' rs Γ' y = cΓ F rs Γ' y := by
      cases h' : Γ' y with
      | none => rw [cΓ_none h' hfy', cΓ_none h' hfy]
      | some i' => simp [cΓ, h']
    rw [e1]
    exact this

theorem cΓ_set_tok {F : FVarId → Prop} {Γ : RcCtx} {t : FVarId} (ht : IsTok Γ t) (hF : ¬ F t)
    : cΓ F rs (Γ.set t none) = cΓ F rs Γ := by
  rw [cΓ_set hF]
  funext y
  simp only [RcCtx.set, Option.bind_none]
  split
  · subst y; obtain ⟨i, hi, hm⟩ := ht; rw [cΓ_tok hi (by rw [hm]; rfl)]
  · rfl

theorem fgt_setMode (y : FVarId) (i : VarInfo) (m : Mode) (hm : m.isNonref = i.mode.isNonref)
    : fgt rs y { i with mode := m } = { fgt rs y i with mode := m } := by
  unfold fgt; dsimp only; rw [hm]; split <;> rfl

theorem isPtr_fgt
    {fs : List FVarId} {Γ : RcCtx} {x : FVarId} {i : VarInfo} (hc : Cons L rs ns Γ)
    (hfs : ∀ y ∈ fs, y ∈ rs) (hx : Γ x = some i) (hns : x ∈ fs → x ∉ ns) (h : i.IsPtr)
    : (fgt fs x i).IsPtr := by
  unfold fgt
  split
  · rename_i hr; exact .inl (hc.rsty x i hx (hfs x hr.1) (hns hr.1))
  · exact h

/-- Changing the mode of a variable keeps well-formedness if liveness and backing stay. -/
theorem wf_setMode
    {Γ : RcCtx} {x : FVarId} {i : VarInfo} {m : Mode}
    (hwf : Γ.WF) (hx : Γ x = some i) (hl : VarInfo.IsLive { i with mode := m } ↔ i.IsLive)
    (hb : ∀ n e ps, m = .obj n e (some ps) → ∃ n' e', i.mode = .obj n' e' (some ps))
    : (Γ.set x (some { i with mode := m })).WF := by
  intro y j n e ps hy hm p hp
  have back
      : ∀ q k,
        Γ q = some k → k.IsLive → ¬ IsIgnoredTy k.ty
          → ∃ k',
            (Γ.set x (some { i with mode := m })) q = some k' ∧ k'.IsLive
              ∧ ¬ IsIgnoredTy k'.ty := by
    intro q k hq hl' hig
    by_cases e : q = x
    · subst e
      rw [hx] at hq
      cases hq
      exact ⟨_, by simp [RcCtx.set], hl.2 hl', hig⟩
    · exact ⟨k, by simp [RcCtx.set, e, hq], hl', hig⟩
  simp only [RcCtx.set] at hy
  split at hy
  · cases hy
    obtain ⟨n', e', hm'⟩ := hb n e ps hm
    obtain ⟨k, hk, hl', hig⟩ := hwf _ i n' e' ps hx hm' p hp
    exact back p k hk hl' hig
  · obtain ⟨k, hk, hl', hig⟩ := hwf y j n e ps hy hm p hp
    exact back p k hk hl' hig

theorem setMode_tok
    {Γ : RcCtx} {x : FVarId} {i : VarInfo} {m : Mode}
    (hx : Γ x = some i) (hm : m.isTok = i.mode.isTok)
    (t : FVarId)
    : IsTok (Γ.set x (some { i with mode := m })) t ↔ IsTok Γ t := by
  by_cases e : t = x
  · subst e
    simp only [IsTok, RcCtx.set, ↓ reduceIte, Option.some.injEq, exists_eq_left', hx]
    constructor
    · intro h; rw [h] at hm; rcases i with ⟨m', _, _⟩; cases m' <;> simp_all [Mode.isTok]
    · intro h; rw [h] at hm; cases m <;> simp_all [Mode.isTok]
  · simp [IsTok, RcCtx.set, e]

theorem setMode_dom
    {Γ : RcCtx} {x : FVarId} {i : VarInfo} {m : Mode} (hx : Γ x = some i) (y : FVarId)
    : (Γ.set x (some { i with mode := m }) y).isSome = (Γ y).isSome := by
  by_cases e : y = x
  · subst e; simp [RcCtx.set, hx]
  · simp [RcCtx.set, e]

/-- Extracts the mode flags preserved by an `inc` step. -/
theorem incMode_props {i : VarInfo} {m : Mode} {k : Nat} {check : Bool}
    (hm : match i.mode with
      | .obj n' _ b => m = .obj (n' + k) false b
      | .persistent => m = .persistent
      | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
      | .token => False)
    : i.mode.isTok = false ∧ m.isTok = false ∧ m.isNonref = i.mode.isNonref := by
  rcases i with ⟨im, _, _⟩; cases im <;> simp at hm <;> simp_all [Mode.isTok]

theorem cons_inc
    {Γ : RcCtx} {x : FVarId} {i : VarInfo} {m : Mode} {k : Nat} {check : Bool}
    (hc : Cons L rs ns Γ) (hx : Γ x = some i)
    (hm : match i.mode with
      | .obj n' _ b => m = .obj (n' + k) false b
      | .persistent => m = .persistent
      | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
      | .token => False)
    : Cons L rs ns (Γ.set x (some { i with mode := m })) := by
  refine cons_of_sub hc fun y j hy => ?_
  simp only [RcCtx.set] at hy
  split at hy
  · subst y
    cases hy
    refine ⟨i, hx, rfl, ?_, ?_⟩
    · rintro ⟨n₁, b₁, h₁⟩
      rcases i with ⟨im, _, _⟩
      cases im <;> simp at hm <;> simp_all
    · intro hr; rcases i with ⟨im, _, _⟩; cases im <;> simp at hm <;> simp_all [VarInfo.IsRef]
  · exact ⟨j, hy, rfl, id, id⟩

/-- The invariant after an `inc` instruction. -/
theorem Inv.incStep
    {Γ₀ : RcCtx} {x : FVarId} {n : Nat} {check persistent : Bool} {k k' c' : Code .impure}
    {h : Purity.impure = Purity.impure} {i : VarInfo} {m : Mode}
    (hi₀ : Inv L rs ns fs TT ρ J J' Γ₀ (.inc x n check persistent k h) c')
    (hb' : Code.binders c' = Code.binders k') (hx : Γ₀ x = some i)
    (hm : match i.mode with
      | .obj n' _ b => m = .obj (n' + n) false b
      | .persistent => m = .persistent
      | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
      | .token => False)
    : Inv L rs ns fs TT ρ J J' (Γ₀.set x (some { i with mode := m })) k k' := by
  obtain ⟨hnt, hmt, -⟩ := incMode_props hm
  have htok := setMode_tok hx (hmt.trans hnt.symm)
  have hwf₁ : (Γ₀.set x (some { i with mode := m })).WF := by
    refine wf_setMode hi₀.wf hx ?_ ?_
    · rcases i with ⟨im, _, _⟩; cases im <;> simp at hm <;> simp_all [VarInfo.IsLive]
    · intro n₁ e₁ ps₁ he; rcases i with ⟨im, _, _⟩; cases im <;> simp at hm <;> simp_all
  exact hi₀.cont rfl hb' hi₀.lets.2 hi₀.annot.2 hi₀.rsok
    (fun _ _ h => h) id hwf₁ (cons_inc hi₀.cons hx hm)
    (fun y hy => by by_cases e : y = x <;> simp_all)
    (fun t h => ⟨(htok t).1 h, rfl⟩) (fun _ _ h => h) (fun _ _ _ _ _ => rfl)
    (fun t r hr j hj => by
      by_cases e : t = x
      · subst e; have := (hi₀.ttok t r hr).2 i hx; rw [this] at hnt; cases hnt
      · simp only [rcCtx_set_ne e] at hj; exact (hi₀.ttok t r hr).2 j hj)
    (hi₀.noShape.set_some hx rfl)

theorem typed_inc
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {x : FVarId} {n : Nat}
    {check persistent : Bool} {h : Purity.impure = Purity.impure} {k k' : Code .impure}
    (ih : Goal S rt rl? L rs ns fs TT ρ J J' k k')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.inc x n check persistent k h)
      (.inc x n check persistent k' h) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @inc _ _ _ _ _ _ i m hx hm hpers hchk hobj hn hk =>
    obtain ⟨hnt, hmt, hmn⟩ := incMode_props hm
    have htok := setMode_tok hx (hmt.trans hnt.symm)
    have hres := ih _ (hi₀.incStep rfl hx hm) hk
    have hF : FlagOf TT (Γ₀.set x (some { i with mode := m })) = FlagOf TT Γ₀ := flagOf_congr htok
    have hX : cX L ρ TT (Γ₀.set x (some { i with mode := m })) = cX L ρ TT Γ₀ :=
      cX_congr (setMode_dom hx) htok (fun _ _ => rfl)
    have hxF : ¬ FlagOf TT Γ₀ x := fun e => by rw [hi₀.hF x e] at hx; cases hx
    simp only [oΓ, hF, hX] at hres
    rw [cΓ_set hxF] at hres
    simp only [Option.bind_some, hmt, Bool.false_eq_true, ↓ reduceIte, fgt_setMode _ _ _ hmn]
      at hres
    refine .inc (cΓ_some hx hnt) (by simp only [fgt_mode, fgt_isObj]; revert hm; cases i.mode <;> exact id)
      (by simpa using hpers)
      (fun hc => isPtr_fgt hi₀.cons hi₀.fsub hx (hi₀.annot.1 hc) (hchk hc))
      (by simpa using hobj) hn hres

theorem typed_unreach {S : Sigs} {rt ty : Expr} {rl? : Option ResultLayout}
    : Goal S rt rl? L rs ns fs TT ρ J J' (.unreach ty) (.unreach ty) := fun _ _ _ =>
  .unreach

theorem typed_ret {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {x : FVarId}
    : Goal S rt rl? L rs ns fs TT ρ J J' (.return x) (.return x) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @ret _ i Γ₁ hx hk hcons hno =>
    obtain ⟨i', hi', ht'⟩ := consumeN_some hcons
    rw [hx] at hi'
    cases hi'
    exact .ret (cΓ_some hx ht') (by simpa using hk) (cΓ_consumeN hcons hi₀.hF) (cΓ_noOwned hno)

theorem typed_returnValues {S : Sigs} {rt : Expr} {rl? : Option ResultLayout}
    {as : Array (Arg .impure)} {h : Purity.impure = Purity.impure}
    : Goal S rt rl? L rs ns fs TT ρ J J' (.returnValues as h) (.returnValues as h) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @returnValues _ _ rl objs t it Γ₁ hrl hpos has hlen hobjs ht' hlt hty hcons hno =>
    exact .returnValues hrl hpos has hlen
      (fun a ha => cΓ_argObj (hobjs a ha) fun x hax => consumeArgs_nt hcons x (hax ▸ ha))
      (cΓ_some ht' (isTok_of_live hlt))
      (by simpa using hlt)
      (by simpa using hty)
      (cΓ_consumeArgs hcons hi₀.hF)
      (cΓ_noOwned hno)

private theorem bindParams_tok_iff {Γ : RcCtx} {ps : List (Param .impure)}
    (hps : ∀ p ∈ ps, Γ p.fvarId = none) (t : FVarId)
    : IsTok (Γ.bindParams (fun _ => []) ps) t ↔ IsTok Γ t := by
  refine ⟨bindParams_tok t, fun ⟨i, hi, hm⟩ => ?_⟩
  have hnt : t ∉ ps.map (·.fvarId) := fun hmem => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
    rw [hps p hp] at hi; cases hi
  exact ⟨i, by rw [RcCtx.bindParams_not_mem hnt]; exact hi, hm⟩

private theorem tokCtx_bindParams_flds (X : TokCtx)
    : ∀ (ps : List (Param .impure)) (y : FVarId),
      (X.bindParams ps).flds y = if y ∈ ps.map (·.fvarId) then none else X.flds y
  | [], y => by simp [TokCtx.bindParams]
  | p :: ps, y => by
    simp only [TokCtx.bindParams, tokCtx_bindParams_flds, List.map_cons, List.mem_cons]
    by_cases hps : y ∈ ps.map (·.fvarId)
    · simp [hps]
    · by_cases hyp : y = p.fvarId
      · subst hyp; simp [hps, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
      · simp [hps, hyp, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]

private theorem cons_bindParams_unborrowed
    : ∀ {Γ : RcCtx} {ps : List (Param .impure)},
      Cons L rs ns Γ
        → (∀ p ∈ ps, L p.fvarId = none ∧ p.fvarId ∉ rs ∧ p.borrow = false)
        → Cons L rs ns (Γ.bindParams (fun _ => []) ps)
  | _, [], hc, _ => hc
  | _, p :: ps, hc, hps => by
    obtain ⟨hLp, hprs, hpb⟩ := hps p List.mem_cons_self
    simp only [RcCtx.bindParams]
    refine cons_bindParams_unborrowed ?_ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    refine cons_bind hc ?_ (fun h => absurd h hprs) (fun j h e => by rw [hLp] at e; cases e)
    intro _ j q h e; rw [hLp] at e; cases e

private theorem noShape_bindParams
    : ∀ {Γ : RcCtx} (ps : List (Param .impure)),
      NoShape fs Γ → NoShape fs (Γ.bindParams (fun _ => []) ps)
  | _, [], h => h
  | _, p :: ps, h => by
    simp only [RcCtx.bindParams]
    refine noShape_bindParams ps (fun y hy i hi => ?_)
    simp only [RcCtx.bind, RcCtx.set] at hi
    split at hi
    · cases hi; rfl
    · exact h y hy i hi

theorem typed_letValues
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {ps : Array (Param .impure)}
    {f : Name} {as : Array (Arg .impure)} {k k' : Code .impure} {h : Purity.impure = Purity.impure}
    (ih : Goal S rt rl? L rs ns fs TT ρ J J' k k')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.letValues ps f as k h) (.letValues ps f as k' h) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | deadEndLetValues hfps hi' hty ha hnp =>
    rename_i fps' i' p' a
    refine .deadEndLetValues hfps hi' hty ha ?_
    cases a with
    | erased => exact hnp
    | fvar x => exact cΓ_nonPtr hnp
    | type _ h' => cases h'
  | letValues hps hnd hrl hpos hty hne hbd hfps hsz hfit hcons hwf1 hbl hd' hwf2 hk =>
    rename_i rl fps Γ₁ Γ₂
    have hW1 : Weak Γ₀ Γ₁.unexcl := (consumeArgsWith_weak hcons).trans (RcCtx.weak_unexcl _)
    have hdom1 : ∀ {y}, Γ₀ y = none → Γ₁.unexcl y = none := fun hy => hW1.dom hy
    have hdom2 : ∀ {y}, y ∉ ps.toList.map (·.fvarId) → Γ₀ y = none → Γ₂ y = none := fun hnp hy =>
      hd'.weak.dom (by rw [RcCtx.bindParams_not_mem hnp]; exact hdom1 hy)
    have hsome2 : ∀ {y}, (Γ₂ y).isSome → y ∈ ps.toList.map (·.fvarId) ∨ (Γ₀ y).isSome := by
      intro y hy
      by_cases hp : y ∈ ps.toList.map (·.fvarId)
      · exact .inl hp
      · cases e : Γ₀ y with
        | none => rw [hdom2 hp e] at hy; cases hy
        | some _ => exact .inr rfl
    have htok2 : ∀ t, IsTok Γ₂ t ↔ IsTok Γ₀ t := fun t =>
      (dt_tok hd' t).symm.trans
        ((bindParams_tok_iff (fun p hp => hdom1 (hps p hp).1) t).trans
          ((unexcl_tok Γ₁ t).trans (consumeArgsWith_tok hcons t)))
    have hlets := hi₀.lets
    simp only [Code.all_letValues, Head.lift_letValues, Head.LetsIn] at hlets
    have hnd0 := hi₀.ndi
    have hnd' := hi₀.nd
    simp only [Code.binders, List.nodup_append] at hnd0 hnd'
    have hinv : Inv L rs ns fs TT ρ J J' Γ₂ k k' :=
      hi₀.step (· ∈ ps.toList.map (·.fvarId))
        (by simp [Code.binders]) (by simp [Code.binders])
        (fun _ h => h) (fun _ _ h => h)
        (fun y hnp hy => hdom2 hnp hy)
        (fun y hy => ⟨by simp [Code.binders, hy], fun hk => hnd0.2.2 y hy y hk rfl⟩)
        (fun y hy => ⟨by simp [Code.binders, hy], fun hk => hnd'.2.2 y hy y hk rfl⟩)
        hlets.2 hi₀.annot hi₀.rsok.2 hi₀.rsz hwf2
        ((cons_bindParams_unborrowed (hi₀.cons.weak hW1) fun p hp =>
            ⟨hlets.1 p hp, hi₀.rsok.1 p hp, (hps p hp).2⟩).weak hd'.weak)
        ((noShape_bindParams ps.toList (hi₀.noShape.weak hW1)).weak hd'.weak)
        (fun t r ht hr => hi₀.sized t r ((htok2 t).1 ht) hr)
        (fun t ht => hi₀.toks t ((htok2 t).1 ht))
        (fun t ht => hi₀.tokL t ((htok2 t).1 ht))
        (fun t r ht => hi₀.ab t r ((htok2 t).1 ht))
        (fun q t hρ =>
          have hq := hi₀.ri q t hρ
          have hqnp : q ∉ ps.toList.map (·.fvarId) := fun hm => hq.2 (by simp [Code.binders, hm])
          ⟨hdom2 hqnp hq.1, fun hm => hq.2 (by simp [Code.binders, hm])⟩)
        (fun y i j q h' hy hLy => by
          rcases hsome2 (y := y) (by simp [hy]) with hyp | hy0
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hyp
            rw [hlets.1 p hp] at hLy; cases hLy
          · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 hy0
            exact fun hm => hi₀.pe y i₀ j q h' hi₀' hLy (by simp [Code.binders, hm]))
        (fun t r hr =>
          have hf := hi₀.flag t r hr
          have hfnp : r.f ∉ ps.toList.map (·.fvarId) := fun hm => hf.2 (by simp [Code.binders, hm])
          ⟨hdom2 hfnp hf.1, fun hm => hf.2 (by simp [Code.binders, hm])⟩)
        hi₀.jrel
        (fun t r hr => by
          obtain ⟨h1, h2⟩ := hi₀.ttok t r hr
          refine ⟨fun hm => h1 (by simp [Code.binders, hm]), fun i hti => ?_⟩
          obtain ⟨i₀, e⟩ := Option.isSome_iff_exists.1
            ((hsome2 (y := t) (by simp [hti])).resolve_left fun hm => h1 (by simp [Code.binders, hm]))
          obtain ⟨i', hi', hm'⟩ := (htok2 t).2 ⟨i₀, e, h2 i₀ e⟩
          rw [hti] at hi'; cases hi'; exact hm')
        (fun q t hρ hm => hi₀.rng q t hρ (by simp [Code.binders, hm]))
    have hF2 : FlagOf TT Γ₂ = FlagOf TT Γ₀ := flagOf_congr htok2
    have hres := ih Γ₂ hinv hk
    simp only [oΓ, hF2] at hres
    have hpF : ∀ p ∈ ps.toList, ¬ FlagOf TT Γ₀ p.fvarId := fun p hp =>
      hi₀.notFlag (by simp [Code.binders, List.mem_map_of_mem hp])
    have hXdrops : ((cX L ρ TT Γ₀).bindParams ps.toList).DropsTo (cX L ρ TT Γ₂) := by
      refine ⟨fun t ti' ht => ⟨ti', ?_, rfl, rfl, fun _ h => h⟩, fun y f hy => ?_,
        fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · rw [TokCtx.bindParams_toks]
        simp only [cX] at ht ⊢
        split at ht
        · rename_i htt; simp only [(htok2 t).1 htt, ↓ reduceIte]; exact ht
        · cases ht
      · rw [tokCtx_bindParams_flds]
        by_cases hyp : y ∈ ps.toList.map (·.fvarId)
        · exfalso
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hyp
          have hy' : factsOf L ρ Γ₂ p.fvarId = some f := hy
          unfold factsOf at hy'
          split at hy'
          · rw [hlets.1 p hp] at hy'; cases hy'
          · cases hy'
        · simp only [hyp, ↓ reduceIte]
          refine factsOf_sub_pt
            (fun j q h' hy' _ => (hsome2 hy').resolve_left hyp)
            (fun j q h' hy' hLy hq => ?_)
            (fun j q h' _ _ _ hρ => by
              obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hρ
              simp [(hi₀.ri q t ht).1])
            (fun t ht => (htok2 t).1 ht)
            f hy
          rcases hsome2 hq with hqp | hq0
          · obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 ((hsome2 hy').resolve_left hyp)
            exact absurd (by simp [Code.binders, hqp]) (hi₀.pe y i₀ j q h' hi₀' hLy)
          · exact hq0
    have hFbp : ∀ y, FlagOf TT Γ₀ y → (Γ₁.unexcl.bindParams (fun _ => []) ps.toList) y = none := by
      intro y hy
      have hynp : y ∉ ps.toList.map (·.fvarId) := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        exact hpF p hp hy
      rw [RcCtx.bindParams_not_mem hynp]
      exact hdom1 (hi₀.hF y hy)
    refine .letValues
      (fun p hp => ⟨cΓ_none (hps p hp).1 (hpF p hp),
        (cX_toks_none fun ⟨i, h', _⟩ => by rw [(hps p hp).1] at h'; cases h'),
        (hps p hp).2⟩)
      hnd hrl hpos hty hne hbd hfps hsz
      (cΓ_argsFit hfit (consumeArgsWith_nt (by simpa using hsz) hcons hbl))
      (cΓ_consumeArgsWith hcons hi₀.hF)
      (cΓ_wf hwf1)
      (cΓ_borrowArgsLive hbl)
      ?_ (cΓ_wf hwf2)
      (.weaken (RcCtx.DropsTo.refl _) (cΓ_wf hwf2) hXdrops hres)
    rw [← cΓ_unexcl, ← cΓ_bindParams hpF]
    exact cΓ_dropsTo hd' hFbp

/-- The facts after an update of `x` in place: `x` is no projection, so it has no fact. -/
theorem cX_setFld_dropsTo {Γ : RcCtx} {x : FVarId} (hx : factsOf L ρ Γ x = none)
    : ((cX L ρ TT Γ).setFld x none).DropsTo (cX L ρ TT Γ) := by
  refine ⟨fun t ti h => ⟨ti, h, rfl, rfl, fun _ h => h⟩, fun y f hy => ?_, fun _ _ h => h, fun _ h => h⟩
  simp only [TokCtx.setFld, cX] at hy ⊢
  split
  · subst y; simp [hx] at hy
  · exact hy

theorem factsOf_excl
    {Γ : RcCtx} {x : FVarId} {i : VarInfo} (hc : Cons L rs ns Γ) (hx : Γ x = some i) (he : i.IsExcl)
    : factsOf L ρ Γ x = none := by
  unfold factsOf
  split
  · split
    · rename_i j q h hL; exact absurd hL (hc.excl x i hx he j q h)
    · rfl
  · rfl

theorem Inv.same
    {Γ : RcCtx} {c₀ c' k k' : Code .impure} (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c')
    (hb : Code.binders c₀ = Code.binders k) (hb' : Code.binders c' = Code.binders k')
    (hl : Code.LetsIn L k) (ha : Code.NoReuseAnnot fs ns k) (hr : Code.RsOk rs ns k)
    (hs : ∀ t n, Code.ReusesSized t n c₀ → Code.ReusesSized t n k)
    (hrz : Code.ResetsSized c₀ → Code.ResetsSized k)
    : Inv L rs ns fs TT ρ J J' Γ k k' :=
  hi.cont hb hb' hl ha hr hs hrz hi.wf hi.cons
    (fun _ h => h)
    (fun _ h => ⟨h, rfl⟩)
    (fun _ _ h => h)
    (fun _ _ _ _ _ => rfl)
    (fun t r hr => (hi.ttok t r hr).2)
    hi.noShape

theorem jctx_none
    {Γ : RcCtx} {c₀ c' : Code .impure} (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c')
    {x : FVarId} (hx : (Γ x).isSome) (hJ : ∀ j ji, J j = some ji → ji.ctx x = none)
    : ∀ j ji', J' j = some ji' → ji'.ctx x = none ∧ ji'.toks x = none := by
  intro j ji' h
  obtain ⟨ji, h1, h2, h3⟩ := hi.jsub j ji' h
  have := hJ j ji h1
  constructor
  · cases e : ji'.ctx x with
    | none => rfl
    | some _ => rcases h2 x (by simp [e]) with h | h <;> simp_all
  · cases e : ji'.toks x with
    | none => rfl
    | some _ => have := h3 x (by simp [e]); simp_all

theorem typed_uset
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {x : FVarId} {i : Nat} {y : FVarId}
    {h : Purity.impure = Purity.impure} {k k' : Code .impure}
    (ih : Goal S rt rl? L rs ns fs TT ρ J J' k k')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.uset x i y k h) (.uset x i y k' h) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @uset _ _ _ _ _ ix iy hx hm hy hl hty hJ hk =>
    have hres := ih Γ₀ (hi₀.same rfl rfl hi₀.lets.2 hi₀.annot hi₀.rsok (fun _ _ h => h) id) hk
    refine .uset (cΓ_some hx (by rw [hm]; rfl)) (by simpa using hm) (cΓ_some hy (isTok_of_live hl))
      (by simpa using hl) (by simpa using hty) (jctx_none hi₀ (by simp [hx]) hJ) ?_
    exact .weaken (RcCtx.DropsTo.refl _) (cΓ_wf hi₀.wf)
      (cX_setFld_dropsTo (factsOf_excl hi₀.cons hx ⟨1, none, hm⟩)) hres

theorem typed_sset
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {x : FVarId} {i off : Nat} {y : FVarId}
    {ty : Expr} {h : Purity.impure = Purity.impure} {k k' : Code .impure}
    (ih : Goal S rt rl? L rs ns fs TT ρ J J' k k')
    : Goal S rt rl? L rs ns fs TT ρ J J' (.sset x i off y ty k h) (.sset x i off y ty k' h) := by
  intro Γ hi ht
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  refine hi.out_weaken hd hw ?_
  cases hh with
  | @sset _ _ _ _ _ _ _ ix iy hx hm hy hl hyt hty hJ hk =>
    have hres := ih Γ₀ (hi₀.same rfl rfl hi₀.lets.2 hi₀.annot hi₀.rsok (fun _ _ h => h) id) hk
    refine .sset (cΓ_some hx (by rw [hm]; rfl)) (by simpa using hm) (cΓ_some hy (isTok_of_live hl))
      (by simpa using hl) (by simpa using hyt) hty (jctx_none hi₀ (by simp [hx]) hJ) ?_
    exact .weaken (RcCtx.DropsTo.refl _) (cΓ_wf hi₀.wf)
      (cX_setFld_dropsTo (factsOf_excl hi₀.cons hx ⟨1, none, hm⟩)) hres

theorem factsOf_sub_of
    {Γ Γ₁ : RcCtx} (hri : ∀ q t, ρ q = some t → Γ q = none) (hdom : ∀ y, Γ y = none → Γ₁ y = none)
    (htok : ∀ t, IsTok Γ₁ t → IsTok Γ t)
    : ∀ y f, factsOf L ρ Γ₁ y = some f → factsOf L ρ Γ y = some f := by
  have hs : ∀ y, (Γ₁ y).isSome → (Γ y).isSome := fun y hy => by
    cases e : Γ y with
    | none => rw [hdom y e] at hy; cases hy
    | some _ => rfl
  refine factsOf_sub
    (fun y _ _ _ hy _ => hs y hy)
    (fun _ _ q _ _ _ hq => hs q hq)
    (fun _ _ q _ _ _ _ hρ => ?_)
    htok
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hρ
  simp [hri q t ht]

end

end Lean.Compiler.LCNF.ERSpec
