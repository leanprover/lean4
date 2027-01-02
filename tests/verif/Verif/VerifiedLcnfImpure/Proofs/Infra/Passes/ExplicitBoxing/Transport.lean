module

public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpAlphaEqv
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Lemmas about the closure convention after `explicitBoxing` (`Semantics/Heap/Contracts.lean`). A
closure of a function `g` whose partial applications the pass retargets (`NeedsBoxed env bsigs g`)
calls `g._boxed` afterwards. `Impure.Val.BoxedClos env bsigs v₁ v₂` relates a value before the pass to
its form after it, deeply and functionally, and `Impure.Env.boxCloTransport env sigs Δ` are the
contracts `Δ` of the input stated for the values after the pass: a call with arguments `args₂` is a
call of the input with arguments whose form is `args₂`, with a result of the result type in `sigs`,
and the contract of `g._boxed` is the one of `g`. Related values have the same representation kind,
so the type claims of the Impure level hold for both or neither (`Impure.Val.BoxedClos.hasTy_iff`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Impure

theorem unboxedName_boxed
    {env : Environment} {bsigs : Sigs} {f : Name} (hB : NeedsBoxed env bsigs f)
    : unboxedName env bsigs (mkBoxedName f) = f := by
  have h : ∃ g, NeedsBoxed env bsigs g ∧ mkBoxedName f = mkBoxedName g := ⟨f, hB, rfl⟩
  simp only [unboxedName, h, ↓ reduceDIte]
  exact (mkBoxedName_inj h.choose_spec.2).symm

theorem unboxedName_of_not {env : Environment} {bsigs : Sigs} {f : Name} (hf : ¬ IsBoxedName f)
    : unboxedName env bsigs f = f := by
  grind [IsBoxedName, unboxedName]

namespace Impure.Vals.BoxedClos

variable {env : Environment} {bsigs : Sigs}

theorem length_eq : {xs ys : List Val} → Vals.BoxedClos env bsigs xs ys → ys.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [length_eq h]

theorem append
    : {xs ys xs' ys' : List Val} → Vals.BoxedClos env bsigs xs ys → Vals.BoxedClos env bsigs xs' ys'
      → Vals.BoxedClos env bsigs (xs ++ xs') (ys ++ ys')
  | _, _, _, _, .nil, h' => h'
  | _, _, _, _, .cons hx h, h' => .cons hx (append h h')

theorem take
    : {xs ys : List Val} → Vals.BoxedClos env bsigs xs ys → (n : Nat)
      → Vals.BoxedClos env bsigs (xs.take n) (ys.take n)
  | _, _, .nil, _ => by simpa using Vals.BoxedClos.nil
  | _, _, .cons _ _, 0 => by simpa using Vals.BoxedClos.nil
  | _, _, .cons hx h, n + 1 => by simpa using Vals.BoxedClos.cons hx (take h n)

theorem drop
    : {xs ys : List Val} → Vals.BoxedClos env bsigs xs ys → (n : Nat)
      → Vals.BoxedClos env bsigs (xs.drop n) (ys.drop n)
  | _, _, .nil, _ => by simpa using Vals.BoxedClos.nil
  | _, _, .cons hx h, 0 => by simpa using Vals.BoxedClos.cons hx h
  | _, _, .cons _ h, n + 1 => by simpa using drop h n

theorem getElem?
    : {xs ys : List Val} → Vals.BoxedClos env bsigs xs ys → (i : Nat)
      → Option.Rel (Val.BoxedClos env bsigs) xs[i]? ys[i]?
  | _, _, .nil, _ => .none
  | _, _, .cons hx _, 0 => by simpa using Option.Rel.some hx
  | _, _, .cons _ h, i + 1 => by simpa using getElem? h i

theorem set
    : {xs ys : List Val} → Vals.BoxedClos env bsigs xs ys → (i : Nat) → {x y : Val}
      → Val.BoxedClos env bsigs x y
      → Vals.BoxedClos env bsigs (xs.set i x) (ys.set i y)
  | _, _, .nil, _, _, _, _ => .nil
  | _, _, .cons _ h, 0, _, _, hxy => by simpa using Vals.BoxedClos.cons hxy h
  | _, _, .cons hx h, i + 1, _, _, hxy => by simpa using Vals.BoxedClos.cons hx (set h i hxy)

theorem dropLast
    : {xs ys : List Val} → Vals.BoxedClos env bsigs xs ys
      → Vals.BoxedClos env bsigs xs.dropLast ys.dropLast
  | _, _, .nil => .nil
  | _, _, .cons _ .nil => .nil
  | _, _, .cons hx (.cons hy h) => .cons hx (dropLast (.cons hy h))

theorem getLast
    : {xs ys : List Val} → (h : Vals.BoxedClos env bsigs xs ys) → (hxs : xs ≠ [])
      → Val.BoxedClos env bsigs (xs.getLast hxs)
          (ys.getLast (by intro he; exact hxs (List.eq_nil_of_length_eq_zero (by rw [← h.length_eq, he]; rfl))))
  | _, _, .nil, hxs => absurd rfl hxs
  | _, _, .cons hx .nil, _ => hx
  | _, _, .cons _ (.cons hy h), _ => getLast (.cons hy h) (List.cons_ne_nil _ _)

end Impure.Vals.BoxedClos

namespace Impure.Val.BoxedClos

variable {env : Environment} {bsigs : Sigs}

theorem tag? {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) : v₂.tag? = v₁.tag? := by
  cases h <;> rfl

theorem isPtrKind_iff {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂)
    : v₂.IsPtrKind ↔ v₁.IsPtrKind := by
  cases h with
  | ctor _ h => simp only [Val.IsPtrKind, ← List.length_eq_zero_iff, h.length_eq]
  | _ => simp [Val.IsPtrKind]

theorem isBoxKind_iff {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂)
    : v₂.IsBoxKind ↔ v₁.IsBoxKind := by
  cases h with
  | ctor _ h => simp only [Val.IsBoxKind, ← List.length_eq_zero_iff, h.length_eq]
  | _ => simp [Val.IsBoxKind]

theorem scalar_iff {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (s : ScalarVal)
    : v₂ = .scalar s ↔ v₁ = .scalar s := by
  cases h <;> simp

theorem hasTy_iff {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (ty : Expr)
    : v₂.HasTy ty ↔ v₁.HasTy ty := by
  unfold Val.HasTy
  split
  · exact h.isPtrKind_iff
  · exact h.isBoxKind_iff
  · exact Iff.rfl
  · cases h <;> simp
  · cases h <;> simp
  · split
    · exact exists_congr fun _ => h.scalar_iff _
    · exact Iff.rfl

theorem hasShape_iff {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (info : CtorInfo)
    : v₂.HasShape info ↔ v₁.HasShape info := by
  cases h with
  | ctor _ h => simp only [Val.HasShape, h.length_eq]
  | _ => simp [Val.HasShape]

theorem discrOk_iff {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (tn : Name) (tag : Nat)
    : v₂.DiscrOk tn tag ↔ v₁.DiscrOk tn tag := by
  refine and_congr (h.hasTy_iff _) (and_congr (by rw [h.tag?]) ?_)
  cases h <;> exact Iff.rfl

theorem eq_of_scalar {v₂ : Val} {s : ScalarVal} (h : Val.BoxedClos env bsigs (.scalar s) v₂)
    : v₂ = .scalar s := by
  cases h; rfl

theorem getObj? {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (i : Nat)
    : Option.Rel (Val.BoxedClos env bsigs) (v₁.getObj? i) (v₂.getObj? i) := by
  cases h with
  | ctor _ h => exact h.getElem? i
  | _ => exact .none

theorem getUSize? {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (i : Nat)
    : v₂.getUSize? i = v₁.getUSize? i := by
  cases h with
  | ctor _ h => simp only [Val.getUSize?, h.length_eq]
  | _ => rfl

theorem getScalar? {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (n off : Nat) (t : ScalarTy)
    : v₂.getScalar? n off t = v₁.getScalar? n off t := by
  cases h with
  | ctor _ h => simp only [Val.getScalar?, h.length_eq]
  | _ => rfl

theorem setObj?
    {v₁ v₂ y₁ y₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (hy : Val.BoxedClos env bsigs y₁ y₂)
    (i : Nat)
    : Option.Rel (Val.BoxedClos env bsigs) (v₁.setObj? i y₁) (v₂.setObj? i y₂) := by
  cases h with
  | ctor _ h =>
    simp only [Val.setObj?, h.length_eq]
    split
    · exact .some (.ctor _ (h.set i hy))
    · exact .none
  | _ => exact .none

theorem setUSize?
    {v₁ v₂ y₁ y₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (hy : Val.BoxedClos env bsigs y₁ y₂)
    (i : Nat)
    : Option.Rel (Val.BoxedClos env bsigs) (v₁.setUSize? i y₁) (v₂.setUSize? i y₂) := by
  cases h with
  | ctor _ h =>
    cases hy with
    | scalar s =>
      rcases s with ⟨t, u⟩
      cases t <;> simp only [Val.setUSize?] <;> try exact .none
      rw [h.length_eq]
      split
      · exact .some (.ctor _ h)
      · exact .none
    | _ => exact .none
  | _ => exact .none

theorem setScalar?
    {v₁ v₂ y₁ y₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (hy : Val.BoxedClos env bsigs y₁ y₂)
    (n off : Nat) (t : ScalarTy)
    : Option.Rel (Val.BoxedClos env bsigs) (v₁.setScalar? n off t y₁)
      (v₂.setScalar? n off t y₂) := by
  cases h with
  | ctor _ h =>
    cases hy with
    | scalar s =>
      simp only [Val.setScalar?]
      rw [h.length_eq]
      split
      · exact .some (.ctor _ h)
      · exact .none
    | _ => exact .none
  | _ => exact .none

theorem setTag? {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (cidx : Nat)
    : Option.Rel (Val.BoxedClos env bsigs) (v₁.setTag? cidx) (v₂.setTag? cidx) := by
  cases h with
  | ctor _ h => exact .some (.ctor _ h)
  | _ => exact .none

theorem mkCtor {objs₁ objs₂ : List Val} (h : Vals.BoxedClos env bsigs objs₁ objs₂) (info : CtorInfo)
    : Option.Rel (Val.BoxedClos env bsigs) (Val.mkCtor info objs₁) (Val.mkCtor info objs₂) := by
  simp only [Val.mkCtor, h.length_eq]
  split
  · exact .some (.ctor _ h)
  · exact .none

theorem hasResultLayout_iff {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂) (rl : ResultLayout)
    : v₂.HasResultLayout rl ↔ v₁.HasResultLayout rl := by
  cases h with
  | ctor c hc =>
    simp only [Val.HasResultLayout, Option.Holds, ne_eq, ← List.length_eq_zero_iff, hc.length_eq]
  | _ => simp [Val.HasResultLayout, Option.Holds]

theorem mkUnboxedRetCtor {vs₁ vs₂ : List Val} (h : Vals.BoxedClos env bsigs vs₁ vs₂)
    : Option.Rel (Val.BoxedClos env bsigs) (Val.mkUnboxedRetCtor vs₁) (Val.mkUnboxedRetCtor vs₂) := by
  simp only [Val.mkUnboxedRetCtor, h.length_eq]
  split
  · rename_i hlt
    have hne₁ : vs₁ ≠ [] := fun he => by simp [he] at hlt
    have hgl := h.getLast hne₁
    generalize hg₁ : vs₁.getLast _ = g₁ at hgl
    generalize hg₂ : vs₂.getLast _ = g₂ at hgl
    cases hgl with
    | scalar sv =>
      rcases sv with ⟨t, v⟩
      cases t <;> try exact .none
      simp only
      split
      · exact mkCtor h.dropLast _
      · exact .none
    | _ => exact .none
  · exact .none

theorem unpackUnboxedRet {v₁ v₂ : Val} (h : Val.BoxedClos env bsigs v₁ v₂)
    : Option.Rel (Vals.BoxedClos env bsigs) (Val.unpackUnboxedRet v₁) (Val.unpackUnboxedRet v₂) := by
  cases h with
  | @ctor c objs' hc =>
    have hne : (c.objs ≠ []) ↔ (objs' ≠ []) := by
      simp only [ne_eq, ← List.length_eq_zero_iff, hc.length_eq]
    unfold Val.unpackUnboxedRet
    dsimp only
    by_cases hcond : c.tag ≤ maxCtorTag ∧ objs' ≠ [] ∧ c.usizes = [] ∧ c.scalars = ScalarArea.empty 0
    · have hcond' : c.tag ≤ maxCtorTag ∧ c.objs ≠ [] ∧ c.usizes = [] ∧ c.scalars = ScalarArea.empty 0 :=
        ⟨hcond.1, hne.2 hcond.2.1, hcond.2.2⟩
      rw [ite_eq_left hcond', ite_eq_left hcond]
      exact .some (hc.append (.cons (.scalar _) .nil))
    · have hcond' : ¬(c.tag ≤ maxCtorTag ∧ c.objs ≠ [] ∧ c.usizes = [] ∧ c.scalars = ScalarArea.empty 0) :=
        fun h => hcond ⟨h.1, hne.1 h.2.1, h.2.2⟩
      rw [ite_eq_right hcond', ite_eq_right hcond]
      exact .none
  | _ => exact .none

end Impure.Val.BoxedClos

theorem Impure.Vals.BoxedClos.hasTys_iff {env : Environment} {bsigs : Sigs}
    : {vs₁ vs₂ : List Val} → Vals.BoxedClos env bsigs vs₁ vs₂ → (ps : List (Param .impure))
      → (Val.HasTys ps vs₂ ↔ Val.HasTys ps vs₁)
  | _, _, .nil, [] => Iff.rfl
  | _, _, .nil, _ :: _ => by simp [Val.HasTys]
  | _, _, .cons _ _, [] => by simp [Val.HasTys]
  | _, _, .cons hx h, p :: ps => by
    simp only [Val.HasTys]
    exact and_congr (hx.hasTy_iff _) (hasTys_iff h ps)

/-! ## Types -/

theorem Impure.Val.HasTy.boxed {ty : Expr} {v : Val} (h : v.HasTy ty) : v.HasTy ty.boxed := by
  have htob := Val.hasTy_tobject v
  unfold Val.HasTy at h
  split at h
  · exact h
  · exact h
  · exact htob
  · exact htob
  · subst h; trivial
  · rename_i ty _ _ _ _ _
    split at h
    · rename_i t ht
      obtain ⟨b, rfl⟩ := h
      unfold ScalarTy.ofExpr? at ht
      split at ht <;> cases ht
      all_goals
        first
        | (show Val.HasTy ImpureType.tagged _; trivial)
        | (show Val.HasTy ImpureType.object _; trivial)
        | exact htob
    · exact h.elim

theorem Impure.Val.HasTy.of_beq {ty ty' : Expr} {v : Val} (h : v.HasTy ty) (he : (ty' == ty) = true)
    : v.HasTy ty' := by
  obtain ⟨n, rfl⟩ := h.const
  rw [exprBEq_symm] at he
  rw [exprBEq_const _ _ _ he]
  exact h

/-- The parameter types `ps'` accept every value that the parameter types `ps` accept. -/
def ParamsWeaker : List (Param .impure) → List (Param .impure) → Prop
  | [], [] => True
  | p :: ps, p' :: ps' => (∀ v : Val, v.HasTy p.type → v.HasTy p'.type) ∧ ParamsWeaker ps ps'
  | _, _ => False

theorem ParamsWeaker.refl : (ps : List (Param .impure)) → ParamsWeaker ps ps
  | [] => trivial
  | _ :: ps => ⟨fun _ => id, ParamsWeaker.refl ps⟩

theorem Impure.Val.HasTys.weaken
    : {ps ps' : List (Param .impure)} → {vs : List Val} → ParamsWeaker ps ps' → Val.HasTys ps vs
      → Val.HasTys ps' vs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨hp, h⟩, ⟨hv, hvs⟩ => ⟨hp _ hv, Val.HasTys.weaken h hvs⟩
  | [], _ :: _, _, h, _
  | _ :: _, [], _, h, _ =>
    h.elim
  | _ :: _, _ :: _, [], _, h
  | [], [], _ :: _, _, h =>
    h.elim

theorem ParamsWeaker.length_eq
    : {ps ps' : List (Param .impure)} → ParamsWeaker ps ps' → ps'.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [ParamsWeaker.length_eq h]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem ParamsWeaker.of_boxed
    : {ps ps' : List (Param .impure)} → ps'.length = ps.length
      → (∀ (i : Nat) (h : i < ps'.length) (h' : i < ps.length), ps'[i].type = ps[i].type.boxed)
      → ParamsWeaker ps ps'
  | [], [], _, _ => trivial
  | p :: ps, p' :: ps', hl, h => by
    refine ⟨fun v hv => ?_, ParamsWeaker.of_boxed (by simpa using hl) fun i hi hi' => ?_⟩
    · have := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at this
      rw [this]
      exact hv.boxed
    · have := h (i + 1) (by simpa using hi) (by simpa using hi')
      simp only [List.getElem_cons_succ] at this
      exact this
  | [], _ :: _, hl, _
  | _ :: _, [], hl, _ => by
    simp at hl

/-! ## Calls -/

/--
The forms after the pass of the results of a call of `f` that satisfy `P` with the same segment
and have the result type of `f` in `sigs`, as the caller of `f` may assume.
-/
abbrev Impure.Post.boxedClos (env : Environment) (bsigs : Sigs) (sigs : Sigs) (f : Name) (P : Impure.Post)
    : Impure.Post := fun t r₂ =>
  ∃ r₁, P t r₁ ∧ (∀ rt, sigs.ret f = some rt → r₁.HasTy rt)
    ∧ (∀ rl, sigs.resultLayout f = some rl → r₁.HasResultLayout rl)
    ∧ Val.BoxedClos env bsigs r₁ r₂

theorem Impure.Call.boxedClos
    {env : Environment} {bsigs : Sigs} {sig₁ sig₂ : Sigs} {Δ₁ Δ₂ : Env} {f₁ f₂ : Name}
    {args₁ args₂ : List Val} {t : Impure.Trace} (hargs : Vals.BoxedClos env bsigs args₁ args₂)
    (hps : ∀ ps₂,
      sig₂.params f₂ = some ps₂
        → ∃ ps₁, sig₁.params f₁ = some ps₁ ∧ ParamsWeaker ps₁.toList ps₂.toList)
    (hΔ : ∀ P, Δ₁ f₁ args₁ t P → Δ₂ f₂ args₂ t (Post.boxedClos env bsigs sig₁ f₁ P))
    {K₁ K₂ : Impure.Post}
    (hK : ∀ t r₁ r₂,
      Val.BoxedClos env bsigs r₁ r₂ → (∀ rt, sig₁.ret f₁ = some rt → r₁.HasTy rt)
        → (∀ rl, sig₁.resultLayout f₁ = some rl → r₁.HasResultLayout rl) → K₁ t r₁
        → K₂ t r₂)
    (h : Impure.Call sig₁ Δ₁ f₁ args₁ t K₁)
    : Impure.Call sig₂ Δ₂ f₂ args₂ t K₂ :=
  let ⟨hty, P, hP, hPK⟩ := h
  ⟨
    fun ps₂ h₂ =>
      let ⟨ps₁, h₁, hw⟩ := hps ps₂ h₂
      (hargs.hasTys_iff _).2 ((hty ps₁ h₁).weaken hw),
    _,
    hΔ P hP,
    fun t' r₂ ⟨r₁, hr₁, ht, hrl, hb⟩ _ _ => hK _ r₁ r₂ hb ht hrl (hPK t' r₁ hr₁ ht hrl)
  ⟩

theorem Impure.ValuesCall.boxedClos
    {env : Environment} {bsigs : Sigs} {sig₁ sig₂ : Sigs} {Δ₁ Δ₂ : Env}
    {rs : List (Param .impure)} {f₁ f₂ : Name}
    {args₁ args₂ : List Val} {t : Impure.Trace} (hargs : Vals.BoxedClos env bsigs args₁ args₂)
    (hps : ∀ ps₂,
      sig₂.params f₂ = some ps₂
        → ∃ ps₁, sig₁.params f₁ = some ps₁ ∧ ParamsWeaker ps₁.toList ps₂.toList)
    (hΔ : ∀ P, Δ₁ f₁ args₁ t P → Δ₂ f₂ args₂ t (Post.boxedClos env bsigs sig₁ f₁ P))
    {K₁ K₂ : Trace → List Val → Prop}
    (hK : ∀ t rvs₁ rvs₂,
      Vals.BoxedClos env bsigs rvs₁ rvs₂ → K₁ t rvs₁ → K₂ t rvs₂)
    (h : Impure.ValuesCall sig₁ Δ₁ rs f₁ args₁ t K₁)
    : Impure.ValuesCall sig₂ Δ₂ rs f₂ args₂ t K₂ := by
  refine Impure.Call.boxedClos hargs hps hΔ (fun t' r₁ r₂ hb _ _ h₁ => ?_) h
  have hu := hb.unpackUnboxedRet
  cases h1 : r₁.unpackUnboxedRet with
  | none => simp [h1, Option.Holds] at h₁
  | some rvs₁ =>
    cases h2 : r₂.unpackUnboxedRet with
    | none => rw [h1, h2] at hu; cases hu
    | some rvs₂ =>
      rw [h1, h2] at hu
      cases hu with
      | some hrvs =>
        simp only [h1, Option.Holds, bind, Option.bind, pure] at h₁ ⊢
        exact ⟨hrvs.length_eq.trans h₁.1, (hrvs.hasTys_iff rs).2 h₁.2.1, hK t' rvs₁ rvs₂ hrvs h₁.2.2⟩

/-- A call of `g` in the input gives a transported call, typed as in `sigs` if `sigs'` agrees. -/
theorem Impure.Env.boxCloTransport_call
    {env : Environment} {sigs sigs' : Sigs} {Δ : Env} {f g : Name}
    (hg : unboxedName env sigs' f = g)
    (hret : ∀ rt, sigs.ret g = some rt → sigs'.ret g = some rt)
    (hrl : ∀ rl, sigs.resultLayout g = some rl → sigs'.resultLayout g = some rl)
    {args₁ args₂ : List Val} (hargs : Vals.BoxedClos env sigs' args₁ args₂)
    {t : Impure.Trace} {P : Impure.Post} (h : Δ g args₁ t P)
    : Env.boxCloTransport env sigs' Δ f args₂ t (Post.boxedClos env sigs' sigs g P) := by
  subst hg
  exact ⟨args₁, P, hargs, h, fun _ r₁ hr₁ ht hl _ hb =>
    ⟨r₁, hr₁, fun rt h => ht rt (hret rt h), fun rl h => hl rl (hrl rl h), hb⟩⟩

/-- Applications of related closures to related arguments. -/
theorem Impure.Apply.boxedClos
    {env : Environment} {bsigs : Sigs} {sig₁ sig₂ : Sigs} {Δ₁ Δ₂ : Env}
    (hcall : ∀ g args₁ args₂ t P,
      ¬ NeedsBoxed env bsigs g → ¬ IsBoxedName g → (∃ ps, sig₁.params g = some ps)
        → Vals.BoxedClos env bsigs args₁ args₂ → Δ₁ g args₁ t P
        → Δ₂ g args₂ t (Post.boxedClos env bsigs sig₁ g P))
    (hboxed : ∀ g,
      NeedsBoxed env bsigs g
        → ∀ args₁ args₂ t P,
          Vals.BoxedClos env bsigs args₁ args₂ → Δ₁ g args₁ t P
            → Δ₂ (mkBoxedName g) args₂ t (Post.boxedClos env bsigs sig₁ g P))
    (hclo : ∀ g ps, ¬ IsBoxedName g → sig₁.params g = some ps → sig₂.params g = some ps)
    (hcloB : ∀ g ps,
      NeedsBoxed env bsigs g → sig₁.params g = some ps
        → ∃ ps', sig₂.params (mkBoxedName g) = some ps' ∧ ParamsWeaker ps.toList ps'.toList)
    {K₁ K₂ : Impure.Post} (hK : ∀ t r₁ r₂, Val.BoxedClos env bsigs r₁ r₂ → K₁ t r₁ → K₂ t r₂)
    : ∀ {fn₁ fn₂ : Val} {args₁ args₂ : List Val} {t : Impure.Trace},
      Val.BoxedClos env bsigs fn₁ fn₂ → Vals.BoxedClos env bsigs args₁ args₂
        → Impure.Apply sig₁ Δ₁ fn₁ args₁ t K₁
        → Impure.Apply sig₂ Δ₂ fn₂ args₂ t K₂ := by
  intro fn₁ fn₂ args₁ args₂ t hfn hargs
  induction h : args₁.length using Nat.strongRecOn generalizing fn₁ fn₂ args₁ args₂ t with
  | _ n ih =>
    subst h
    have hlen := hargs.length_eq
    have key
        : ∀ f a xs ys g,
          Vals.BoxedClos env bsigs xs ys
            → (∀ zs₁ zs₂,
              Vals.BoxedClos env bsigs zs₁ zs₂
                → Val.BoxedClos env bsigs (.clo f a zs₁) (.clo g a zs₂))
            → ((∃ ps, sig₁.params f = some ps)
              → ∀ args₁ args₂ t P,
                Vals.BoxedClos env bsigs args₁ args₂ → Δ₁ f args₁ t P
                  → Δ₂ g args₂ t (Post.boxedClos env bsigs sig₁ f P))
            → (∀ ps,
              sig₁.params f = some ps → ps.size = a → 0 < a - xs.length
                → ∃ ps', sig₂.params g = some ps' ∧ ParamsWeaker ps.toList ps'.toList)
            → Impure.Apply sig₁ Δ₁ (.clo f a xs) args₁ t K₁
            → Impure.Apply sig₂ Δ₂ (.clo g a ys) args₂ t K₂ := by
      intro f a xs ys g hxs hclo' hfg hsig
      have hxl := hxs.length_eq
      rw [Impure.Apply, Impure.Apply]
      simp only [hlen, hxl, List.isEmpty_iff, ← List.length_eq_zero_iff]
      split
      · exact id
      rintro ⟨⟨ps, hps, hsz⟩, h⟩
      by_cases hrem : a - xs.length = 0
      · simp only [hrem, ↓ reduceIte] at h
      obtain ⟨ps', hps', hw⟩ := hsig ps hps hsz (Nat.pos_of_ne_zero hrem)
      have hps₂
          : ∀ ps₂,
            sig₂.params g = some ps₂
              → ∃ ps₁, sig₁.params f = some ps₁ ∧ ParamsWeaker ps₁.toList ps₂.toList := fun _ h =>
        ⟨ps, hps, Option.some.inj (hps'.symm.trans h) ▸ hw⟩
      refine
        ⟨⟨ps', hps', by rw [← hsz, ← Array.length_toList, hw.length_eq, Array.length_toList]⟩, ?_⟩
      revert h
      simp only [hrem, ↓ reduceIte]
      split
      · exact hK _ _ _ (hclo' _ _ (hxs.append hargs))
      split
      · exact Impure.Call.boxedClos (hxs.append hargs) hps₂
          (fun P => hfg ⟨ps, hps⟩ _ _ _ P (hxs.append hargs))
          fun t' r₁ r₂ hr _ _ => hK t' r₁ r₂ hr
      · refine Impure.Call.boxedClos (hxs.append (hargs.take _)) hps₂
          (fun P => hfg ⟨ps, hps⟩ _ _ _ P (hxs.append (hargs.take _)))
          fun t' r₁ r₂ hr _ _ hr₁ => ?_
        refine ih _ ?_ hr (hargs.drop _) rfl hr₁
        simp only [List.length_drop]
        omega
    cases hfn with
    | erased =>
      rw [Impure.Apply, Impure.Apply]
      simp only [hlen, List.isEmpty_iff, ← List.length_eq_zero_iff]
      split
      · exact id
      · exact hK _ _ _ .erased
    | clo f a hB hn hxs =>
      exact key f a _ _ f hxs
        (fun _ _ => .clo f a hB hn)
        (fun hs _ _ _ P h => hcall f _ _ _ P hB hn hs h)
        fun ps hps _ _ => ⟨ps, hclo f ps hn hps, ParamsWeaker.refl _⟩
    | boxedClo f a hB hxs =>
      exact key f a _ _ _ hxs
        (fun _ _ => .boxedClo f a hB)
        (fun _ => hboxed f hB)
        fun ps hps _ _ => hcloB f ps hB hps
    | _ =>
      intro h
      rw [Impure.Apply.eq_def] at h
      split at h <;> exact h.elim

end Lean.Compiler.LCNF.Sem
