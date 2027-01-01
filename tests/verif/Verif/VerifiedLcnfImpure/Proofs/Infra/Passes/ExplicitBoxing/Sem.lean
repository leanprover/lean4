module

public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Transport
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The output of `explicitBoxing` (`Shape`) satisfies the typed contracts of its input, transported to
the closure convention after the pass (`Impure.Env.boxCloTransport`).

`Code.Box Br Aux S retTy Γ σ Λ Θ c₁ c₂` refines at the Impure level (`Refines`) when the environment of
`c₂` binds the free variables of `c₁` and the cast variables of `σ` to the forms after the pass
(`Impure.Val.BoxedClos env bsigs`) of the values of `c₁`, and the variables of `Γ` bound to constants
that an auxiliary declaration boxes have their values (`ConstInv`). The source code only calls
functions whose names are not of the form of new declarations.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType

/-! ## The assumptions -/

/-- After the pass, every callee `f` with `NeedsBoxed` has a boxed version in the store. -/
def BoxedSigsExist (env : Environment) (sigs sigs' : Std.HashMap Name (Signature .impure))
    (rls rls' : Std.HashMap Name ResultLayout) : Prop :=
  ∀ f sig,
    NeedsBoxed env (mkSigs sigs rls) f → sigs[f]? = some sig
      → ∃ sig', sigs'[mkBoxedName f]? = some sig' ∧ sig'.IsBoxedOf sig
        ∧ rls'[mkBoxedName f]? = none

end Lean.Compiler.LCNF.ExplicitBoxingSpec

namespace Lean.Compiler.LCNF.Sem

open ImpureType ExplicitBoxingSpec
open Impure

/-! ## Values -/

variable {env : Environment} {bsigs : Sigs} {ρ₁ ρ₂ : ValEnv} {i : Nat}

/-- `r` is its own and only form after the pass. -/
def Impure.Val.BoxedClosId (env : Environment) (bsigs : Sigs) (r : Val) : Prop :=
  ∀ r', Val.BoxedClos env bsigs r r' ↔ r' = r

theorem Impure.Val.boxedClosId_scalar (env : Environment) (bsigs : Sigs) (s : ScalarVal)
    : Val.BoxedClosId env bsigs (.scalar s) := fun _ =>
  ⟨fun h => h.eq_of_scalar, fun h => by subst h; exact .scalar s⟩

theorem _root_.Lean.Compiler.LCNF.Sem.Impure.Val.boxedClosId_ofLit
    (env : Environment) (bsigs : Sigs) (l : LitValue)
    : Val.BoxedClosId env bsigs (Val.ofLit l) := by
  cases l <;> simp only [Val.ofLit]
    <;> first
      | exact Val.boxedClosId_scalar env bsigs _
      | exact fun _ => ⟨fun h => by cases h; rfl, fun h => by subst h; constructor⟩

theorem Impure.Val.BoxedClosId.boxedClos {r : Val} (h : Val.BoxedClosId env bsigs r)
    : Val.BoxedClos env bsigs r r :=
  (h r).2 rfl

abbrev ORelB (env : Environment) (bsigs : Sigs) : Option Val → Option Val → Prop :=
  Option.Rel (Val.BoxedClos env bsigs)

theorem ORelB.some_left {o : Option Val} {v₁ : Val} (h : ORelB env bsigs (some v₁) o)
    : ∃ v₂, o = some v₂ ∧ Val.BoxedClos env bsigs v₁ v₂ := by
  rcases orel_cases h with ⟨h₁, -⟩ | ⟨a, b, h₁, h₂, hr⟩
  · cases h₁
  · cases h₁; exact ⟨b, h₂, hr⟩

theorem VarRel.orelB
    {σ : CastVars} {x y : FVarId} (hx : ORelB env bsigs (ρ₁ x) (ρ₂ x))
    (hσ : ∀ y x, σ y = some x → ORelB env bsigs (ρ₁ x) (ρ₂ y)) (h : VarRel σ x y)
    : ORelB env bsigs (ρ₁ x) (ρ₂ y) := by
  rcases h with rfl | h
  · exact hx
  · exact hσ _ _ h

theorem ArgsRel.evalArgsB
    {σ : CastVars} (hσ : ∀ y x, σ y = some x → ORelB env bsigs (ρ₁ x) (ρ₂ y))
    {as₁ as₂ : Array (Arg .impure)}
    (h : ArgsRel σ as₁ as₂) (hρ : ∀ x, Arg.fvar x ∈ as₁ → ORelB env bsigs (ρ₁ x) (ρ₂ x))
    : Option.Rel (Vals.BoxedClos env bsigs) (ρ₁.evalArgs as₁) (ρ₂.evalArgs as₂) := by
  rcases as₁ with ⟨l₁⟩
  rcases as₂ with ⟨l₂⟩
  simp only [ArgsRel, ValEnv.evalArgs, List.mem_toArray] at h hρ ⊢
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact .some .nil
    | cons => exact h.elim
  | cons a₁ l₁ ih =>
    cases l₂ with
    | nil => exact h.elim
    | cons a₂ l₂ =>
      obtain ⟨ha, hl⟩ := h
      have hr := ih l₂ hl fun x hx => hρ x (List.mem_cons_of_mem _ hx)
      have ha' : Option.Rel (Val.BoxedClos env bsigs) (ρ₁.evalArg a₁) (ρ₂.evalArg a₂) := by
        cases a₁ with
        | erased => simp only [ArgRel] at ha; subst ha; exact .some .erased
        | fvar x =>
          cases a₂ with
          | fvar y => exact VarRel.orelB (hρ x List.mem_cons_self) hσ ha
          | erased => simp [ArgRel] at ha
          | type _ h => nomatch h
        | type _ h => nomatch h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
      rcases orel_cases ha' with ⟨h₁, h₂⟩ | ⟨v₁, v₂, h₁, h₂, hv⟩ <;> simp only [h₁, h₂]
      · exact .none
      rcases orel_cases hr with ⟨h₁, h₂⟩ | ⟨vs₁, vs₂, h₁, h₂, hvs⟩ <;> simp only [h₁, h₂]
      · exact .none
      · exact .some (.cons hv hvs)

theorem bindAll_orelB {env : Environment} {bsigs : Sigs} {ρ₁ ρ₂ : ValEnv}
    : {ps : List (Param .impure)} → {vs₁ vs₂ : List Val} → Vals.BoxedClos env bsigs vs₁ vs₂
      → vs₁.length = ps.length
      → ∀ y,
        (y ∉ ps.map (·.fvarId) → ORelB env bsigs (ρ₁ y) (ρ₂ y))
          → ORelB env bsigs (ρ₁.bindAll ps vs₁ y) (ρ₂.bindAll ps vs₂ y)
  | [], _, _, _, _, y, h => by simpa using h (by simp)
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | p :: ps, _ :: _, _ :: _, .cons hv hvs, hlen, y, h => by
    simp only [ValEnv.bindAll_cons]
    refine bindAll_orelB hvs (by simpa using hlen) y fun hy => ?_
    by_cases hp : y = p.fvarId
    · subst hp; simp only [ValEnv.set_same]; exact .some hv
    · grind [ValEnv.set_ne]

/-! ## Types -/

theorem Impure.Val.hasTy_scalar_of
    {ty : Expr} {t : ScalarTy} (h : ScalarTy.ofExpr? ty = some t) (b : BitVec t.width)
    : Val.HasTy ty (.scalar ⟨t, b⟩) := by
  unfold ScalarTy.ofExpr? at h
  split at h <;> cases h <;> exact ⟨_, rfl⟩

theorem Impure.Val.hasTy_usize (u : USizeVal) : Val.HasTy ImpureType.usize (.scalar ⟨.usize, u⟩) :=
  ⟨_, rfl⟩

theorem Expr.isScalar_eq_false {e : Expr} (h : ImpureType.Lean.Expr.isScalar e = false)
    : ScalarTy.ofExpr? e = none := by
  unfold ScalarTy.ofExpr?
  split <;> first | rfl | exact absurd h (by rw [Bool.not_eq_false]; rfl)

theorem Expr.boxed_ofExpr? (e : Expr) : ScalarTy.ofExpr? e.boxed = none := by
  unfold ImpureType.Lean.Expr.boxed
  split <;> rfl

theorem Expr.boxed_not_ignored (e : Expr) : ¬ IsIgnoredTy e.boxed := by
  unfold IsIgnoredTy ImpureType.Lean.Expr.boxed
  split <;> simp [ImpureType.object, ImpureType.tagged, ImpureType.tobject, ImpureType.erased,
    ImpureType.void]

theorem Impure.Val.hasTy_nat_tagged {n : Nat} (h : Nat.isPossibleRef n = false)
    : (Val.nat n).HasTy ImpureType.tagged := by
  show n ≤ maxSmallNat
  simp only [Nat.isPossibleRef, decide_eq_false_iff_not, Nat.not_lt] at h
  unfold maxSmallNat
  rcases System.Platform.numBits_eq with h' | h' <;> rw [h'] <;> omega

theorem Impure.Val.getUSize?_hasTy {v r : Val} (h : v.getUSize? i = some r)
    : r.HasTy ImpureType.usize := by
  simp only [Val.getUSize?] at h
  split at h
  · grind [Val.hasTy_usize]
  · cases h

end Lean.Compiler.LCNF.Sem

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType
open Sem.Impure

/-! ## Related environments -/

variable
  {f : Name} {env : Environment} {bsigs : Sigs} {Br : Name → Prop}
  {S : Std.HashMap Name (Signature .impure)} {R : Std.HashMap Name ResultLayout}
  {Θ : TyCtx} {σ : CastVars} {v : LetValue .impure}
  {Aux : AuxName} {sig : Sigs} {x : FVarId} {Δ : Env} {ρ : ValEnv} {Q : Impure.Post}

/-- The value `r` of a constant `v` that an auxiliary declaration boxes. -/
def ConstOk (env : Environment) (bsigs : Sigs) (Δ : Env) (v : LetValue .impure) (r : Val) : Prop :=
  ConstVal Δ v r ∧ Val.BoxedClosId env bsigs r ∧ ¬ Val.IsCtor r

/--
What the simulation needs from the typed contracts `Δ₁` of the input with signatures `S`, `R` and the
contracts `Δ₂` and signatures `sig` of the output.
-/
structure SimHyps
    (env : Environment) (bsigs : Sigs) (Aux : AuxName) (S : Std.HashMap Name (Signature .impure))
    (R : Std.HashMap Name ResultLayout) (sig : Sigs) (Δ₁ Δ₂ : Env)
    : Prop where
  typed : TypedContracts (mkSigs S R) Δ₁
  nullRL : ∀ (g : Name) (sg : Signature .impure), S[g]? = some sg → sg.params = #[] → R[g]? = none
  call
    : ∀ g args₁ args₂ tr P,
      ¬ IsBoxedName g → (¬ BoxingNameForm g ∨ (S[g]?).isSome) → Vals.BoxedClos env bsigs args₁ args₂
        → Δ₁ g args₁ tr P
        → Δ₂ g args₂ tr (Post.boxedClos env bsigs (mkSigs S R) g P)
  boxed
    : ∀ g,
      NeedsBoxed env bsigs g
        → ∀ args₁ args₂ tr P,
          Vals.BoxedClos env bsigs args₁ args₂ → Δ₁ g args₁ tr P
            → Δ₂ (mkBoxedName g) args₂ tr (Post.boxedClos env bsigs (mkSigs S R) g P)
  arity
    : ∀ g,
      NeedsBoxed env bsigs g
        → (sig.params (mkBoxedName g)).map (·.size) = (Sigs.params (mkSigs S R) g).map (·.size)
  det
    : ∀ f tr P, Δ₁ f [] tr P → ∃ r, P [] r ∧ ConstVal Δ₁ (.fap f #[]) r
  aux
    : ∀ a v t₁ t₂,
      Aux a v t₁ t₂ → IsConst v → (∀ c as, v = .fap c as → ¬ BoxingNameForm c)
        → ∀ r,
          ConstOk env bsigs Δ₁ v r → r.HasTy t₁ → r.HasTy t₂
            → (∀ ps, sig.params a = some ps → Val.HasTys ps.toList [])
              ∧ ∀ tr, Δ₂ a [] tr (fun tr' r' => tr' = [] ∧ r' = r)
  params : ∀ f, ¬ BoxingNameForm f → sig.params f = Sigs.params (mkSigs S R) f
  clo : ∀ g ps, ¬ IsBoxedName g → Sigs.params (mkSigs S R) g = some ps → sig.params g = some ps
  cloB
    : ∀ g ps,
      NeedsBoxed env bsigs g → Sigs.params (mkSigs S R) g = some ps
        → ∃ ps', sig.params (mkBoxedName g) = some ps' ∧ ParamsWeaker ps.toList ps'.toList

private theorem exists_scalar_of_isScalar {ty : Expr} {v : Val}
    (hs : ty.isScalar = true) (ht : v.HasTy ty) : ∃ s, v = .scalar s := by
  unfold ImpureType.Lean.Expr.isScalar at hs
  split at hs
  all_goals first
    | exact absurd hs (by decide)
    | (simp [Val.HasTy, ScalarTy.ofExpr?] at ht; obtain ⟨bv, rfl⟩ := ht; exact ⟨_, rfl⟩)

/--
The variables of `Γ` bound to scalar constants that auxiliary declarations box have their values,
which have the types of the variables in `Θ`.
-/
def ConstInv
    (_env : Environment) (_bsigs : Sigs) (Aux : AuxName) (Δ : Env) (Γ : Binds) (Θ : TyCtx)
    (ρ : ValEnv)
    : Prop :=
  ∀ x v,
    Γ x = some v → IsConst v → (∃ a t₁ t₂, Aux a v t₁ t₂) → (∃ t, Θ x = some t ∧ t.isScalar = true)
      → (∀ c as, v = .fap c as → ¬ BoxingNameForm c)
        ∧ ∃ r, ρ x = some r ∧ ConstVal Δ v r ∧ ∀ t, Θ x = some t → r.HasTy t

/-- Jumps of the input pass values of the parameter types, and related jumps are related. -/
def JRel (env : Environment) (bsigs : Sigs) (Λ : JpParams) (J₁ J₂ : JEnv) : Prop :=
  (∀ j tr vs, J₁ j tr vs → ∀ ps, Λ j = some ps → Val.HasTys ps.toList vs)
    ∧ ∀ j tr vs₁ vs₂, Vals.BoxedClos env bsigs vs₁ vs₂ → J₁ j tr vs₁ → J₂ j tr vs₂

/-- `c₂` refines `c₁` in related environments, at the Impure level. -/
def Refines
    (env : Environment) (bsigs : Sigs) (Aux : AuxName) (S : Std.HashMap Name (Signature .impure))
    (R : Std.HashMap Name ResultLayout)
    (sig : Sigs) (Δ₁ Δ₂ : Env) (Q₁ Q₂ : Impure.Post) (Λ : JpParams) (Γ : Binds) (σ : CastVars)
    (Θ : TyCtx) (c₁ c₂ : Code .impure)
    : Prop :=
  ∀ J₁ J₂ ρ₁ ρ₂ tr,
    JRel env bsigs Λ J₁ J₂ → (∀ y, Code.fv c₁ y → ORelB env bsigs (ρ₁ y) (ρ₂ y))
      → (∀ y x, σ y = some x → ORelB env bsigs (ρ₁ x) (ρ₂ y)) → ConstInv env bsigs Aux Δ₁ Γ Θ ρ₁
      → SimInv Γ σ c₁ c₂ → (∀ f, Code.Refs c₁ f → ¬ BoxingNameForm f)
      → Code.Wp (mkSigs S R) Δ₁ J₁ ρ₁ tr Q₁ c₁
      → Code.Wp sig Δ₂ J₂ ρ₂ tr Q₂ c₂

theorem not_isBoxedName (h : ¬ BoxingNameForm f) : ¬ IsBoxedName f := fun ⟨m, hm⟩ =>
  h (.inl ⟨m, hm⟩)

/-- The parameters of a function without a boxing name form are the same after the pass. -/
theorem SimHyps.paramsWeaker
    {Δ₁ Δ₂ : Env} (hs : SimHyps env bsigs Aux S R sig Δ₁ Δ₂) (hf : ¬ BoxingNameForm f)
    : ∀ ps,
      sig.params f = some ps
        → ∃ ps₁, Sigs.params (mkSigs S R) f = some ps₁ ∧ ParamsWeaker ps₁.toList ps.toList := fun ps h =>
  ⟨ps, hs.params f hf ▸ h, .refl _⟩

/-! ## Let values -/

theorem LetValue.Box.impureWp
    (hB : ∀ f, ¬ IsBoxedName f → (Br f ↔ NeedsBoxed env bsigs f))
    {Δ₁ Δ₂ : Env} (hs : SimHyps env bsigs Aux S R sig Δ₁ Δ₂)
    {ρ₁ ρ₂ : ValEnv} (hσ : ∀ y x, σ y = some x → ORelB env bsigs (ρ₁ x) (ρ₂ y))
    {v' : LetValue .impure} {t t' : Expr} (hv : LetValue.Box Br S Θ σ v v') (ht : SprojType v t t')
    (hρ : ∀ y, LetValue.fv v y → ORelB env bsigs (ρ₁ y) (ρ₂ y))
    (hnm : ∀ f, (∃ args, v = .fap f args ∨ v = .pap f args) → ¬ BoxingNameForm f)
    {tr : Impure.Trace} {K₁ K₂ : Impure.Post}
    (hK : ∀ tr r₁ r₂,
      Val.BoxedClos env bsigs r₁ r₂ → (∀ ty, r₁.HasTy ty → r₁.HasTy (correctType S ty v))
        → (IsConst v → (∃ a t₁ t₂, Aux a v t₁ t₂) → ConstVal Δ₁ v r₁) → K₁ tr r₁
        → K₂ tr r₂)
    : LetValue.wp (mkSigs S R) Δ₁ ρ₁ t v tr K₁ → LetValue.wp sig Δ₂ ρ₂ t' v' tr K₂ := by
  have hK'
      : ∀ tr r₁ r₂,
        Val.BoxedClos env bsigs r₁ r₂ → ¬ IsConst v
          → (∀ ty, r₁.HasTy ty → r₁.HasTy (correctType S ty v)) → K₁ tr r₁
          → K₂ tr r₂ := fun tr r₁ r₂ hr hc hct =>
    hK tr r₁ r₂ hr hct (absurd · hc)
  have hargs
      : ∀ {tf : Nat → Expr} {as₁ as₂ : Array (Arg .impure)} {vs₁ : List Val},
        ArgsExpect Θ σ tf as₁ as₂ → (∀ x, Arg.fvar x ∈ as₁ → LetValue.fv v x)
          → ρ₁.evalArgs as₁ = some vs₁
          → ∃ vs₂,
            ρ₂.evalArgs as₂ = some vs₂ ∧ Vals.BoxedClos env bsigs vs₁ vs₂ := fun ha hfv h₁ => by
    rcases orel_cases (ArgsRel.evalArgsB hσ ha.argsRel fun x hx => hρ x (hfv x hx)) with
        ⟨h, -⟩ | ⟨_, vs₂, h, h₂, hvs⟩
      <;> rw [h₁] at h <;> cases h
    exact ⟨vs₂, h₂, hvs⟩
  have hvar
      : ∀ {y v₁},
        LetValue.fv v y → ρ₁ y = some v₁ → ∃ v₂, ρ₂ y = some v₂ ∧ Val.BoxedClos env bsigs v₁ v₂ :=
    fun hy h₁ => ORelB.some_left (h₁ ▸ hρ _ hy)
  cases hv with
  | lit l =>
    simp only [LetValue.wp]
    refine hK _ _ _ (Val.boxedClosId_ofLit env bsigs l).boxedClos
      (fun ty h => ?_)
      (fun _ _ => rfl)
    cases l <;> simp only [correctType] <;> try exact h
    · split
      · exact h
      · next hn => exact Val.hasTy_nat_tagged (by simpa using hn)
    · exact (trivial : Val.IsPtrKind (.str _))
    · exact (trivial : Val.IsPtrKind (.barr _))
  | erased =>
    simp only [LetValue.wp]
    exact hK' _ _ _ .erased (by simp [IsConst]) fun _ _ => (trivial : Val.IsBoxKind .erased)
  | sproj n off x =>
    simp only [SprojType] at ht
    subst ht
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure]
    rintro ⟨ty, hty, v₁, h₁, r, hr, hk⟩
    obtain ⟨v₂, h₂, hx⟩ := hvar rfl h₁
    obtain ⟨s, rfl⟩ : ∃ s, r = .scalar s := by
      simp only [Val.getScalar?] at hr
      split at hr
      · split at hr
        · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hr; exact ⟨_, rfl⟩
        · cases hr
      · cases hr
    exact ⟨
      ty,
      hty,
      v₂,
      h₂,
      _,
      (hx.getScalar? n off ty).trans hr,
      hK' _ _ _ (.scalar s) (by simp [IsConst]) (fun _ h => h) hk
    ⟩
  | uproj i x =>
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure]
    rintro ⟨v₁, h₁, r, hr, hk⟩
    obtain ⟨v₂, h₂, hx⟩ := hvar rfl h₁
    obtain ⟨u, rfl⟩ : ∃ u, r = .scalar ⟨.usize, u⟩ := by
      simp only [Val.getUSize?] at hr
      split at hr
      · grind
      · cases hr
    exact ⟨
      v₂,
      h₂,
      _,
      (hx.getUSize? i).trans hr,
      hK' _ _ _ (.scalar _) (by simp [IsConst]) (fun _ _ => Val.hasTy_usize _) hk
    ⟩
  | oproj i x =>
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure]
    rintro ⟨v₁, h₁, r₁, hr₁, hk⟩
    obtain ⟨v₂, h₂, hx⟩ := hvar rfl h₁
    obtain ⟨r₂, hr₂, hr⟩ := ORelB.some_left (hr₁ ▸ hx.getObj? i)
    exact ⟨v₂, h₂, r₂, hr₂, hK' _ _ _ hr (by simp [IsConst]) (fun _ h => h) hk⟩
  | reset n x =>
    simp only [LetValue.wp_reset]
    rintro ⟨c, h₁, ⟨hne, hn⟩, hk⟩
    obtain ⟨v₂, h₂, hb⟩ := hvar rfl h₁
    cases hb with
    | ctor _ hobjs =>
      refine ⟨
        _,
        h₂,
        ⟨fun ⟨h0, h1, h2⟩ => hne ⟨?_, h1, h2⟩, by rw [hobjs.length_eq]; exact hn⟩,
        hK' _ _ _ (.token _ hobjs) (by simp [IsConst]) (fun _ h => h) hk
      ⟩
      rw [← List.length_eq_zero_iff, ← hobjs.length_eq, List.length_eq_zero_iff]
      exact h0
  | @fap f sig' as₁ as₂ hS ha =>
    have hf := hnm f ⟨as₁, .inl rfl⟩
    have hfb := not_isBoxedName hf
    have hct
        : ∀ r : Val,
          r.HasTy sig'.type
            → ∀ ty, r.HasTy ty → r.HasTy (correctType S ty (.fap f as₁)) := fun r hr _ _ => by
      simp only [correctType, hS]; exact hr
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure]
    rintro ⟨vs₁, h₁, hw⟩
    obtain ⟨vs₂, h₂, hvs⟩ := hargs ha (fun _ => id) h₁
    refine ⟨vs₂, h₂, ?_⟩
    have hcall := fun tr P' hP' => hs.call f _ _ tr P' hfb (.inl hf) hvs hP'
    have hret : Sigs.ret (mkSigs S R) f = some sig'.type := by simp [Sigs.ret, mkSigs, hS]
    by_cases hc : as₁ = #[] ∧ ∃ a t₁ t₂, Aux a (.fap f as₁) t₁ t₂
    · obtain ⟨rfl, a, t₁, t₂, haux⟩ := hc
      rw [Impure.ValEnv.evalArgs_empty] at h₁
      cases h₁
      have := hvs.length_eq
      rw [List.length_nil, List.length_eq_zero_iff] at this
      subst this
      obtain ⟨hcl, P, hP, hPK⟩ := hw
      have hps0 : sig'.params = #[] := by
        have ht0 := hcl sig'.params (by simp [Sigs.params, mkSigs, hS])
        cases hp : sig'.params.toList with
        | nil => exact Array.toList_eq_nil_iff.1 hp
        | cons _ _ => rw [hp] at ht0; simp [Val.HasTys] at ht0
      have hrl0 : (mkSigs S R).resultLayout f = none := by
        simp [Sigs.resultLayout, mkSigs, hS, hs.nullRL f sig' hS hps0]
      obtain ⟨r, hPr, hdet⟩ := hs.det f _ _ hP
      refine Impure.Call.boxedClos .nil (hs.paramsWeaker hf) (hcall _)
        (K₁ := fun tr r' => r' = r ∧ K₁ tr r')
        (fun _ r₁ r₂ hb hty _ ⟨hr₁, hk⟩ => ?_)
        ⟨hcl, _, hdet _, fun tr' r' ⟨he, hr⟩ ht _ =>
          ⟨hr, hPK tr' r' (by rw [he, hr]; exact hPr) ht (fun rl h => by rw [hrl0] at h; cases h)⟩⟩
      subst hr₁
      exact hK _ _ _ hb (hct _ (hty _ hret)) (fun _ _ => hdet) hk
    · refine Impure.Call.boxedClos hvs (hs.paramsWeaker hf) (hcall _)
        (fun tr' r₁ r₂ hr hty _ hr₁ =>
          hK tr' r₁ r₂ hr (hct r₁ (hty _ hret))
            (fun h₁ h₂ => (hc ⟨by simpa [IsConst] using h₁, h₂⟩).elim)
            hr₁)
        hw
  | pap f hBr ha =>
    have hf := hnm f ⟨_, .inr rfl⟩
    have hBf : ¬ NeedsBoxed env bsigs f := fun h => hBr ((hB f (not_isBoxedName hf)).2 h)
    simp only [LetValue.wp, hs.params f hf, Option.Holds_bind, Option.Holds_pure]
    rintro ⟨a, har, vs₁, h₁, hl, hk⟩
    obtain ⟨vs₂, h₂, hvs⟩ := hargs ha (fun _ => id) h₁
    exact ⟨
      a,
      har,
      vs₂,
      h₂,
      hvs.length_eq ▸ hl,
      hK' _ _ _ (.clo f a hBf (not_isBoxedName hf) hvs) (by simp [IsConst])
        (fun _ _ => (trivial : Val.IsPtrKind (.clo _ _ _)))
        hk
    ⟩
  | papBoxed f hBr ha =>
    have hf := hnm f ⟨_, .inr rfl⟩
    have hBf : NeedsBoxed env bsigs f := (hB f (not_isBoxedName hf)).1 hBr
    simp only [LetValue.wp, hs.arity f hBf, Option.Holds_bind, Option.Holds_pure]
    rintro ⟨a, har, vs₁, h₁, hl, hk⟩
    obtain ⟨vs₂, h₂, hvs⟩ := hargs ha (fun _ => id) h₁
    exact ⟨
      a,
      har,
      vs₂,
      h₂,
      hvs.length_eq ▸ hl,
      hK' _ _ _ (.boxedClo f a hBf hvs) (by simp [IsConst])
        (fun _ _ => (trivial : Val.IsPtrKind (.clo _ _ _)))
        hk
    ⟩
  | ctor i ha =>
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure]
    rintro ⟨vs₁, h₁, r₁, hm, hk⟩
    obtain ⟨vs₂, h₂, hvs⟩ := hargs ha (fun _ => id) h₁
    obtain ⟨r₂, hr₂, hr⟩ := ORelB.some_left (hm ▸ Val.BoxedClos.mkCtor hvs i)
    exact ⟨
      vs₂,
      h₂,
      r₂,
      hr₂,
      hK' _ _ _ hr (by simp [IsConst])
        (fun _ _ => by simp only [correctType]; exact Val.mkCtor_hasTy hm)
        hk
    ⟩
  | reuse x i u ha =>
    simp only [LetValue.wp_reuse]
    rintro ⟨c, vs₁, r₁, h₃, h₁, hm, ⟨hsh, htag⟩, hk⟩
    obtain ⟨v₂, h₄, hb⟩ := hvar (.inl rfl) h₃
    obtain ⟨vs₂, h₂, hvs⟩ := hargs ha (fun _ => .inr) h₁
    obtain ⟨r₂, hr₂, hr⟩ := ORelB.some_left (hm ▸ Val.BoxedClos.mkCtor hvs i)
    cases hb with
    | token _ hobjs =>
      refine
        ⟨_, vs₂, r₂, h₄, h₂, hr₂, ⟨?_, htag⟩, hK' _ _ _ hr (by simp [IsConst]) (fun _ h => h) hk⟩
      simpa only [Val.HasShape, ← hobjs.length_eq] using hsh
  | fvar f ha =>
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure]
    rintro ⟨fn₁, h₃, vs₁, h₁, hw⟩
    obtain ⟨fn₂, h₄, hfn⟩ := hvar (.inl rfl) h₃
    obtain ⟨vs₂, h₂, hvs⟩ := hargs ha (fun _ => .inr) h₁
    refine ⟨
      fn₂,
      h₄,
      vs₂,
      h₂,
      Impure.Apply.boxedClos
        (fun g a₁ a₂ tr' P _ hn ⟨ps, hps⟩ ha' hd => hs.call g a₁ a₂ tr' P hn (.inr ?_) ha' hd)
        hs.boxed hs.clo hs.cloB
        (fun tr' r₁ r₂ hr => hK' tr' r₁ r₂ hr (by simp [IsConst]) fun _ h => h)
        hfn hvs hw
    ⟩
    simp only [Sigs.params, mkSigs] at hps
    cases hSg : S[g]? with
    | none => simp [hSg] at hps
    | some _ => simp

/-! ## Code -/

theorem Code.HeadReads.isSome
    {sig Δ J ρ tr Q} {c : Code .impure} (h : Code.HeadReads c x) (hw : Code.Wp sig Δ J ρ tr Q c)
    : (ρ x).isSome := by
  cases hw <;> simp only [Code.HeadReads] at h
  all_goals
    first
    | exact LetValue.wp_isSome_of_fv h ‹_›
    | exact ValEnv.evalArgs_isSome ‹_› h
    | (subst h; exact Option.isSome_iff_exists.2 ⟨_, ‹_›⟩)

theorem Impure.Val.setScalar?_hasTy
    {xv yv xv' : Val} {n off : Nat} {t : ScalarTy} {ty : Expr}
    (ht : ScalarTy.ofExpr? ty = some t) (h : xv.setScalar? n off t yv = some xv')
    : yv.HasTy ty := by
  simp only [Val.setScalar?] at h
  split at h
  · grind [Val.hasTy_scalar_of]
  · cases h

theorem Impure.Val.setUSize?_hasTy {xv yv xv' : Val} {i : Nat} (h : xv.setUSize? i yv = some xv')
    : yv.HasTy ImpureType.usize := by
  simp only [Val.setUSize?] at h
  split at h
  · exact Val.hasTy_usize _
  · cases h

/--
The type claims of `c` include that the value of `x` has the type that the first instruction
expects of it.
-/
theorem Code.HeadExpects.hasTy
    {retTy : Expr} {rl? : Option ResultLayout} {Λ : JpParams} {c : Code .impure} {T : Expr}
    (h : Code.HeadExpects S retTy rl? Λ c x T)
    {J : JEnv} {tr : Impure.Trace} (hQ : ∀ tr v, Q tr v → v.HasTy retTy)
    (hQrl : ∀ tr v, Q tr v → ∀ rl, rl? = some rl → v.HasResultLayout rl)
    (hJ : ∀ j tr vs, J j tr vs → ∀ ps, Λ j = some ps → Val.HasTys ps.toList vs)
    (hw : Code.Wp (mkSigs S R) Δ J ρ tr Q c)
    : ∃ v, ρ x = some v ∧ v.HasTy T := by
  have hx := Code.HeadReads.isSome h.headReads hw
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
  refine ⟨v, hv, ?_⟩
  cases c with
  | «let» decl k =>
    rcases decl with ⟨y, n, t, val⟩
    simp only [Code.HeadExpects] at h
    obtain ⟨_, hw, -, -⟩ := hw
    cases val <;> simp only at h
    case fap f as _ =>
      obtain ⟨sig, i, hS, hi, rfl⟩ := h
      simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure] at hw
      obtain ⟨vs, he, hcl, -⟩ := hw
      have hvi : _ = _ := ValEnv.evalArgs_getElem? he hi
      rw [ValEnv.evalArg, hv] at hvi
      have htys := hcl sig.params (by simp [Sigs.params, mkSigs, hS])
      obtain ⟨hlt, hty⟩ := htys.getElem? hvi
      simp only [Array.length_toList] at hlt
      rw [getElem!_pos sig.params i hlt]
      simpa using hty
    all_goals (obtain ⟨-, rfl⟩ := h; exact Val.hasTy_tobject v)
  | letValues rs f as k _ =>
    simp only [Code.HeadExpects] at h
    obtain ⟨sig, i, hS, hi, rfl⟩ := h
    let .letValues _ he hvc _ := hw
    have hvi : _ = _ := ValEnv.evalArgs_getElem? he hi
    rw [ValEnv.evalArg, hv] at hvi
    have htys := hvc.1 sig.params (by simp [Sigs.params, mkSigs, hS])
    obtain ⟨hlt, hty⟩ := htys.getElem? hvi
    simp only [Array.length_toList] at hlt
    rw [getElem!_pos sig.params i hlt]
    simpa using hty
  | cases cs =>
    simp only [Code.HeadExpects] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hw with
    | cases hd hs => exact Option.some.inj (hd.symm.trans hv) ▸ hs.hasTy
  | «return» y =>
    simp only [Code.HeadExpects] at h
    obtain ⟨rfl, rfl⟩ := h
    let .ret hy hq := hw
    exact Option.some.inj (hy.symm.trans hv) ▸ hQ _ _ hq
  | returnValues as _ =>
    simp only [Code.HeadExpects] at h
    obtain ⟨rl, i, hrl, hi, rfl⟩ := h
    let .returnValues he hmk hq := hw
    have hrlv := hQrl _ _ hq rl hrl
    have hvi : _ = _ := ValEnv.evalArgs_getElem? he hi
    rw [ValEnv.evalArg, hv] at hvi
    rename_i vs vret
    unfold Val.mkUnboxedRetCtor at hmk
    split at hmk
    · rename_i hlen1
      split at hmk
      · rename_i cidx hlast
        split at hmk
        · unfold Val.mkCtor at hmk
          dsimp only at hmk
          split at hmk
          · cases hmk
            simp only [Val.HasResultLayout, Option.Holds] at hrlv
            have hvslen : vs.length = rl.numObjs + 1 := by
              have := hrlv.2.2.1
              simp only [List.length_dropLast] at this
              omega
            obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hvi
            by_cases hi' : i < rl.numObjs
            · rw [getElem!_pos rl.types i (by simp [ResultLayout.types]; omega)]
              have : rl.types[i]'(by simp [ResultLayout.types]; omega) = ImpureType.tobject := by
                change ((Array.replicate rl.numObjs ImpureType.tobject).push ImpureType.uint8)[i]'(by simp; omega) = ImpureType.tobject
                rw [Array.getElem_push_lt (by simpa using hi'), Array.getElem_replicate]
              rw [this]
              exact Val.hasTy_tobject v
            · have hieq : i = rl.numObjs := by omega
              subst hieq
              rw [getElem!_pos rl.types rl.numObjs (by simp [ResultLayout.types])]
              have : rl.types[rl.numObjs]'(by simp [ResultLayout.types]) = ImpureType.uint8 := by
                change ((Array.replicate rl.numObjs ImpureType.tobject).push ImpureType.uint8)[rl.numObjs]'(by simp) = ImpureType.uint8
                rw [Array.getElem_push]; simp
              rw [this]
              have hv_last : v = vs.getLast (by intro h0; simp [h0] at hlen1) := by
                rw [← hget, List.getLast_eq_getElem]
                congr 1; omega
              rw [hv_last, hlast]
              exact Val.hasTy_scalar_of rfl cidx
          · cases hmk
        · cases hmk
      · cases hmk
    · cases hmk
  | jmp j as =>
    simp only [Code.HeadExpects] at h
    obtain ⟨ps, i, hΛ, hi, rfl⟩ := h
    let .jmp he hw := hw
    have hvi : _ = _ := ValEnv.evalArgs_getElem? he hi
    rw [ValEnv.evalArg, hv] at hvi
    obtain ⟨hlt, hty⟩ := (hJ j _ _ hw ps hΛ).getElem? hvi
    simp only [Array.length_toList] at hlt
    rw [getElem!_pos ps i hlt]
    simpa using hty
  | sset y n off z ty k =>
    simp only [Code.HeadExpects] at h
    obtain ⟨rfl, rfl⟩ := h
    let .sset _ hy ht hs _ := hw
    rw [hv] at hy
    cases hy
    exact Impure.Val.setScalar?_hasTy ht hs
  | uset y i z k =>
    simp only [Code.HeadExpects] at h
    obtain ⟨rfl, rfl⟩ := h
    let .uset _ hy hs _ := hw
    rw [hv] at hy
    cases hy
    exact Impure.Val.setUSize?_hasTy hs
  | _ => simp [Code.HeadExpects] at h

theorem ConstInv.mono
    {Γ : Binds} {Θ' : TyCtx} {ρ' : ValEnv} (h : ConstInv env bsigs Aux Δ Γ Θ ρ)
    (hΘ : ∀ z u, Γ z = some u → Θ' z = Θ z) (hρ : ∀ z u, Γ z = some u → ρ' z = ρ z)
    : ConstInv env bsigs Aux Δ Γ Θ' ρ' := by
  intro z u hz hc ha ⟨ts, hts, hsc⟩
  obtain ⟨hn, r, hr, hok, ht⟩ := h z u hz hc ha ⟨ts, (hΘ z u hz).symm.trans hts, hsc⟩
  exact ⟨hn, r, (hρ z u hz).trans hr, hok, fun t h' => ht t ((hΘ z u hz).symm.trans h')⟩

/-- `ConstInv` after binding `x` to a value `r` of `v`. -/
theorem ConstInv.set
    {Γ : Binds} {Θ' : TyCtx} (h : ConstInv env bsigs Aux Δ Γ Θ ρ)
    (x : FVarId) (v : LetValue .impure) (r : Val) (hn : ∀ c as, v = .fap c as → ¬ BoxingNameForm c)
    (hr : IsConst v → (∃ a t₁ t₂, Aux a v t₁ t₂) → ConstVal Δ v r)
    (hΘ : ∀ z u, Γ z = some u → z ≠ x → Θ' z = Θ z) (hΘx : ∀ t, Θ' x = some t → r.HasTy t)
    : ConstInv env bsigs Aux Δ (Γ.set x v) Θ' (ρ.set x r) := by
  intro z u hz hc ha ⟨ts, hts, hsc⟩
  by_cases hzx : z = x
  · subst hzx
    simp only [Binds.set, ↓ reduceIte, Option.some.injEq] at hz
    subst hz
    exact ⟨hn, r, by simp, hr hc ha, hΘx⟩
  · simp only [Binds.set, hzx, ↓ reduceIte] at hz
    obtain ⟨hn', r', hr', hok, ht⟩ := h z u hz hc ha ⟨ts, (hΘ z u hz hzx).symm.trans hts, hsc⟩
    exact ⟨
      hn',
      r',
      by rw [ValEnv.set_ne _ _ hzx]; exact hr',
      hok,
      fun t h' => ht t ((hΘ z u hz hzx).symm.trans h')
    ⟩

theorem TyCtx.set_apply_same (Θ : TyCtx) (x : FVarId) (t : Expr) : Θ.set x t x = some t := by
  simp [TyCtx.set]

theorem Alts.refs_of_mem
    {alts : List (Alt .impure)} {a : Alt .impure} (ha : a ∈ alts) (h : Code.Refs a.getCode f)
    : Alts.Refs alts f := by
  have hiff
      : ∀ alts : List (Alt .impure), Alts.Refs alts f ↔ ∃ a ∈ alts, Code.Refs a.getCode f := by
    intro alts
    induction alts with
    | nil => simp [Alts.Refs]
    | cons a as ih => cases a <;> simp [Alts.Refs, ih, Alt.getCode]
  exact (hiff alts).2 ⟨a, ha, h⟩

mutual

theorem Code.Box.refines
    {Br : Name → Prop} {env : Environment} {bsigs : Sigs}
    (hB : ∀ f, ¬ IsBoxedName f → (Br f ↔ NeedsBoxed env bsigs f))
    {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout} {sig : Sigs} {Δ₁ Δ₂ : Env}
    (hs : SimHyps env bsigs Aux S R sig Δ₁ Δ₂)
    {retTy : Expr} {rl? : Option ResultLayout} {Q₁ Q₂ : Impure.Post}
    (hQ : ∀ tr v₁ v₂, Val.BoxedClos env bsigs v₁ v₂ → Q₁ tr v₁ → Q₂ tr v₂)
    (hQty : ∀ tr v, Q₁ tr v → v.HasTy retTy)
    (hQrl : ∀ tr v, Q₁ tr v → ∀ rl, rl? = some rl → v.HasResultLayout rl)
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}
    : Code.Box Br Aux S retTy rl? Γ σ Λ Θ c₁ c₂
      → Refines env bsigs Aux S R sig Δ₁ Δ₂ Q₁ Q₂ Λ Γ σ Θ c₁ c₂
  | @Code.Box.cast _ _ _ _ _ _ _ _ _ _ c₂ y n t x w hr' hc hk => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    obtain ⟨hnd, hfv, hσi, hΓi⟩ := hi
    have hb : Code.binders (.let ⟨y, n, t, w⟩ c₂) = y :: Code.binders c₂ := rfl
    rw [hb] at hnd hfv hσi hΓi
    have hnd' := List.nodup_cons.1 hnd
    have hr := hr'.headReads
    have hxfv := hr.fv
    have hyfv : ¬ Code.fv c₁ y := fun h => hfv y h List.mem_cons_self
    have hi' : SimInv Γ (σ.set y x) c₁ c₂ := by
      refine ⟨
        hnd'.2,
        fun z hz hm => hfv z hz (List.mem_cons_of_mem _ hm),
        ?_,
        fun z u hz hm => hΓi z u hz (List.mem_cons_of_mem _ hm)
      ⟩
      intro z x' hz
      unfold CastVars.set at hz
      split at hz
      · next he =>
          subst he
          cases hz
          exact ⟨hnd'.1, fun hm => hfv _ hxfv (List.mem_cons_of_mem _ hm), hyfv⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hσi z x' hz
        exact
          ⟨fun hm => h₁ (List.mem_cons_of_mem _ hm), fun hm => h₂ (List.mem_cons_of_mem _ hm), h₃⟩
    have hρ' : ∀ v z, Code.fv c₁ z → ORelB env bsigs (ρ₁ z) ((ρ₂.set y v) z) := by
      intro v z hz
      have hzy : z ≠ y := fun h => hyfv (h ▸ hz)
      rw [ValEnv.set_ne _ _ hzy]
      exact hρ z hz
    have hσ'
        : ∀ v,
          ORelB env bsigs (ρ₁ x) (some v)
            → ∀ z x', (σ.set y x) z = some x' → ORelB env bsigs (ρ₁ x') ((ρ₂.set y v) z) := by
      intro v hv z x' hz
      unfold CastVars.set at hz
      split at hz
      · next he => subst he; cases hz; simpa using hv
      · next he => rw [ValEnv.set_ne _ _ he]; exact hσ z x' hz
    have hΓ' : ConstInv env bsigs Aux Δ₁ Γ (Θ.set y t) ρ₁ :=
      hΓ.mono
        (fun z u hz => TyCtx.set_ne _ fun h => hΓi z u hz (h ▸ List.mem_cons_self))
        fun _ _ _ => rfl
    have ih := Code.Box.refines hB hs hQ hQty hQrl hk
    obtain ⟨v₁, hv₁, hty₁⟩ := hr'.hasTy hQty hQrl hJ.1 hwp
    obtain ⟨v₂, hv₂, hbx⟩ := ORelB.some_left (hv₁ ▸ hρ x hxfv)
    simp only [impureWp_unfold]
    cases hc with
    | box _ | unbox =>
      simp only [LetValue.wp, hv₂, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
        exists_eq_left']
      exact ⟨
        (hbx.hasTy_iff t).2 hty₁,
        ih J₁ J₂ ρ₁ _ _ hJ (hρ' v₂) (hσ' v₂ (hv₁ ▸ .some hbx)) hΓ' hi' hnm hwp
      ⟩
    | aux a v t₁ hΓx hconst hΘx haux hne hns =>
      have hts : t₁.isScalar = true := by
        simp only [TypesEqv, hns, beq_false] at hne
        cases ht : t₁.isScalar <;> simp_all
      obtain ⟨hcn, r, hr₁, hcv, htyΘ⟩ := hΓ x v hΓx hconst ⟨a, _, _, haux⟩ ⟨t₁, hΘx, hts⟩
      rw [hv₁] at hr₁
      cases hr₁
      obtain ⟨s, hs_eq⟩ := exists_scalar_of_isScalar hts (htyΘ t₁ hΘx)
      have hok : ConstOk env bsigs Δ₁ v v₁ :=
        ⟨hcv, hs_eq ▸ Val.boxedClosId_scalar env bsigs s, by simp [hs_eq, Val.IsCtor]⟩
      simp only [LetValue.wp, Impure.ValEnv.evalArgs_empty, Option.Holds_bind, Option.Holds_pure,
        Option.some.injEq, exists_eq_left']
      obtain ⟨hps, hΔa⟩ := hs.aux a v t₁ t haux hconst hcn v₁ hok (htyΘ t₁ hΘx) hty₁
      refine ⟨hps, _, hΔa tr, fun t' r' ⟨ht', hr'⟩ _ _ => ?_⟩
      subst ht' hr'
      rw [List.append_nil]
      exact
        ⟨hty₁, ih J₁ J₂ ρ₁ _ _ hJ (hρ' _) (hσ' _ (hv₁ ▸ .some hok.2.1.boxedClos)) hΓ' hi' hnm hwp⟩
  | @Code.Box.let _ _ _ _ _ _ _ _ _ x n t t' v v' _ k₂ hv hst _ hk => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    obtain ⟨hnd, hfv, hσi, hΓi⟩ := hi
    have hb : Code.binders (.let ⟨x, n, t', v'⟩ k₂) = x :: Code.binders k₂ := rfl
    rw [hb] at hnd hfv hσi hΓi
    have hnd' := List.nodup_cons.1 hnd
    simp only [impureWp_unfold] at hwp ⊢
    have hρv : ∀ z, LetValue.fv v z → ORelB env bsigs (ρ₁ z) (ρ₂ z) := fun z hz => hρ z (.inl hz)
    have hnmv : ∀ f, (∃ args, v = .fap f args ∨ v = .pap f args) → ¬ BoxingNameForm f := fun f h =>
      hnm f (.inl h)
    refine LetValue.Box.impureWp hB hs hσ hv (hst ▸ correctType_sprojType _ _ _) hρv hnmv
      (fun _ r₁ r₂ hr hct hcv hk₁ => ?_)
      hwp
    obtain ⟨hty, hk₁⟩ := hk₁
    have hty' : r₁.HasTy t' := by rw [hst]; exact hct t hty
    refine ⟨(hr.hasTy_iff t').2 hty', ?_⟩
    refine Code.Box.refines hB hs hQ hQty hQrl hk J₁ J₂ _ _ _ hJ ?_
      (fun _ _ h => by cases h)
      (hΓ.set x v r₁
        (fun c as he => hnmv c ⟨as, .inl he⟩)
        hcv
        (fun z u hz hzx => TyCtx.set_ne _ hzx)
        (fun t'' h => by rw [TyCtx.set_apply_same] at h; cases h; exact hty'))
      ?_
      (fun f hf => hnm f (.inr hf))
      hk₁
    · intro z hz
      by_cases hzx : z = x
      · subst hzx; simp only [ValEnv.set_same]; exact .some hr
      · rw [ValEnv.set_ne _ _ hzx, ValEnv.set_ne _ _ hzx]; exact hρ z (.inr ⟨hzx, hz⟩)
    · refine ⟨hnd'.2, ?_, (fun _ _ h => by cases h), ?_⟩
      · intro z hz hm
        by_cases hzx : z = x
        · subst hzx; exact hnd'.1 hm
        · exact hfv z (.inr ⟨hzx, hz⟩) (List.mem_cons_of_mem _ hm)
      · intro z u hz hm
        unfold Binds.set at hz
        split at hz
        · next he => subst he; exact hnd'.1 hm
        · exact hΓi z u hz (List.mem_cons_of_mem _ hm)
  | @Code.Box.letCast _ _ _ _ _ _ _ _ _ x n t t' f as c n' v' _ k₂ hv hct' _ hk => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    obtain ⟨hnd, hfv, hσi, hΓi⟩ := hi
    have hb
        : Code.binders (.let ⟨c, n', ImpureType.tobject, v'⟩ (.let ⟨x, n, t', .unbox c⟩ k₂))
          = c :: x :: Code.binders k₂ :=
      rfl
    rw [hb] at hnd hfv hσi hΓi
    have hnd' := List.nodup_cons.1 hnd
    have hnd'' := List.nodup_cons.1 hnd'.2
    have hcx : c ≠ x := fun h => hnd'.1 (h ▸ List.mem_cons_self)
    simp only [impureWp_unfold] at hwp ⊢
    have hρv : ∀ z, LetValue.fv (.fvar f as) z → ORelB env bsigs (ρ₁ z) (ρ₂ z) := fun z hz =>
      hρ z (.inl hz)
    have hnmv
        : ∀ g,
          (∃ args, LetValue.fvar f as = .fap g args ∨ LetValue.fvar f as = .pap g args)
            → ¬ BoxingNameForm g := fun g h =>
      hnm g (.inl h)
    refine LetValue.Box.impureWp hB hs hσ hv trivial hρv hnmv (fun tr' r₁ r₂ hr hct hcv hk₁ => ?_) hwp
    obtain ⟨hty, hk₁⟩ := hk₁
    have hty' : r₁.HasTy t' := by rw [hct']; exact hct t hty
    refine ⟨(hr.hasTy_iff ImpureType.tobject).2 (Val.hasTy_tobject r₁), ?_⟩
    have cont
        : ∀ r',
          Val.BoxedClos env bsigs r₁ r' → Code.Wp sig Δ₂ J₂ ((ρ₂.set c r₂).set x r') tr' Q₂ k₂ := by
      intro r' hr'
      refine Code.Box.refines hB hs hQ hQty hQrl hk J₁ J₂ _ _ _ hJ ?_
        (fun _ _ h => by cases h)
        (hΓ.set x _ r₁
          (fun c as he => hnmv c ⟨as, .inl he⟩)
          hcv
          (fun z u hz hzx => by
            rw [TyCtx.set_ne _ hzx,
              TyCtx.set_ne _ fun h => hΓi z u hz (by rw [h]; exact List.mem_cons_self)])
          (fun t₀ h => by rw [TyCtx.set_apply_same] at h; cases h; exact hty'))
        ?_
        (fun f hf => hnm f (.inr hf))
        ?_
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp only [ValEnv.set_same]; exact .some hr'
        · have hzc : z ≠ c := fun h => hfv z (.inr ⟨hzx, hz⟩) (by rw [h]; exact List.mem_cons_self)
          rw [ValEnv.set_ne _ _ hzx, ValEnv.set_ne _ _ hzx, ValEnv.set_ne _ _ hzc]
          exact hρ z (.inr ⟨hzx, hz⟩)
      · refine ⟨hnd''.2, ?_, (fun _ _ h => by cases h), ?_⟩
        · intro z hz hm
          by_cases hzx : z = x
          · subst hzx; exact hnd''.1 hm
          · exact hfv z (.inr ⟨hzx, hz⟩) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
        · intro z u hz hm
          unfold Binds.set at hz
          split at hz
          · next he => subst he; exact hnd''.1 hm
          · exact hΓi z u hz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      · exact hk₁
    simp only [LetValue.wp, ValEnv.set_same, Option.Holds_bind, Option.Holds_pure,
      Option.some.injEq, exists_eq_left']
    exact ⟨(hr.hasTy_iff t').2 hty', cont r₂ hr⟩
  | @Code.Box.letValues _ _ _ _ _ _ _ _ _ ps f sig' as₁ as₂ _ k₂ _ ha hk => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    let .letValues K₁ he hvc hk₁ := hwp
    have hf := hnm f (.inl rfl)
    have hfb := not_isBoxedName hf
    have hbin : Code.binders (.letValues ps f as₂ k₂) = ps.toList.map (·.fvarId) ++ Code.binders k₂ :=
      rfl
    have hsubk : (Code.binders k₂).Sublist (Code.binders (.letValues ps f as₂ k₂)) := by
      rw [hbin]; exact List.sublist_append_right _ _
    have hps : ∀ z ∈ ps.toList.map (·.fvarId), z ∈ Code.binders (.letValues ps f as₂ k₂) := by
      intro z hz; rw [hbin]; exact List.mem_append_left _ hz
    have hdisj : ∀ z ∈ ps.toList.map (·.fvarId), z ∉ Code.binders k₂ := by
      intro z hz hm
      have hnd := hi.1
      rw [hbin, List.nodup_append] at hnd
      exact hnd.2.2 z hz z hm rfl
    rcases orel_cases (ArgsRel.evalArgsB hσ ha.argsRel fun z hz => hρ z (.inl hz)) with
      ⟨h₁', -⟩ | ⟨vs₁, vs₂, h₁', h₂, hvs⟩
    · cases he.symm.trans h₁'
    · cases he.symm.trans h₁'
      refine .letValues
        (fun tr' rvs₂ => ∃ rvs₁, Vals.BoxedClos env bsigs rvs₁ rvs₂ ∧ rvs₁.length = ps.toList.length
          ∧ K₁ tr' rvs₁)
        h₂ ?_ ?_
      · refine Impure.Call.boxedClos hvs (hs.paramsWeaker hf)
          (fun P hP => hs.call f _ _ _ P hfb (.inl hf) hvs hP) (fun tr' r₁ r₂ hb _ _ h₁ => ?_) hvc
        have hu := hb.unpackUnboxedRet
        cases hu1 : r₁.unpackUnboxedRet with
        | none => simp [hu1, Option.Holds] at h₁
        | some rvs₁ =>
          cases hu2 : r₂.unpackUnboxedRet with
          | none => rw [hu1, hu2] at hu; cases hu
          | some rvs₂ =>
            rw [hu1, hu2] at hu
            cases hu with
            | some hrvs =>
              simp only [hu1, Option.Holds, bind, Option.bind, pure] at h₁ ⊢
              exact ⟨hrvs.length_eq.trans h₁.1, (hrvs.hasTys_iff ps.toList).2 h₁.2.1,
                rvs₁, hrvs, h₁.1, h₁.2.2⟩
      · rintro tr' rvs₂ ⟨rvs₁, hrvs, hlen, hK₁⟩
        refine Code.Box.refines hB hs hQ hQty hQrl hk J₁ J₂ _ _ _ hJ ?_
          (fun _ _ h => by cases h)
          (hΓ.mono
            (fun z u hz => TyCtx.bindParams_of_not_mem _ _ _ fun hm => hi.2.2.2 z u hz (hps _ hm))
            (fun z u hz => ValEnv.bindAll_apply_of_not_mem (fun hm => hi.2.2.2 z u hz (hps _ hm)) _))
          ?_
          (fun g hg => hnm g (.inr hg))
          (hk₁ tr' rvs₁ hK₁)
        · intro z hz
          exact bindAll_orelB hrvs hlen z fun hn => hρ z (.inr ⟨hn, hz⟩)
        · refine ⟨
            hi.1.sublist hsubk,
            ?_,
            (fun _ _ h => by cases h),
            fun z u hz hm => hi.2.2.2 z u hz (hsubk.subset hm)
          ⟩
          intro z hz hm
          by_cases hzp : z ∈ ps.toList.map (·.fvarId)
          · exact hdisj z hzp hm
          · exact hi.2.1 z (.inr ⟨hzp, hz⟩) (hsubk.subset hm)
  | @Code.Box.jp _ _ _ _ _ _ _ _ _ j n ps t _ b₂ _ k₂ hb hk => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    have hbin
        : Code.binders (.jp ⟨j, n, ps, retTy, b₂⟩ k₂)
          = j :: ps.toList.map (·.fvarId) ++ Code.binders b₂ ++ Code.binders k₂ :=
      rfl
    have hsubb : (Code.binders b₂).Sublist (Code.binders (.jp ⟨j, n, ps, retTy, b₂⟩ k₂)) := by
      rw [hbin]; exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    have hsubk : (Code.binders k₂).Sublist (Code.binders (.jp ⟨j, n, ps, retTy, b₂⟩ k₂)) := by
      rw [hbin]; exact List.sublist_append_right _ _
    have hps : ∀ z ∈ ps.toList.map (·.fvarId), z ∈ Code.binders (.jp ⟨j, n, ps, retTy, b₂⟩ k₂) := by
      intro z hz; rw [hbin]; simp [hz]
    have hdisj : ∀ z ∈ ps.toList.map (·.fvarId), z ∉ Code.binders b₂ := by
      intro z hz hm
      have hnd := hi.1
      rw [hbin, List.nodup_append, List.nodup_append] at hnd
      exact hnd.1.2.2 z (List.mem_cons_of_mem _ hz) z hm rfl
    simp only [impureWp_unfold] at hwp ⊢
    intro Jj₂ hJj₂
    let Jj₁ : Impure.Trace → List Val → Prop := fun tr' vs₁ =>
      Val.HasTys ps.toList vs₁ ∧ ∀ vs₂, Vals.BoxedClos env bsigs vs₁ vs₂ → Jj₂ tr' vs₂
    have hJ' : JRel env bsigs (Λ.set j ps) (J₁.set j Jj₁) (J₂.set j Jj₂) := by
      refine ⟨fun i tr' vs h ps' hps' => ?_, fun i tr' vs₁ vs₂ hvs h => ?_⟩
      · by_cases hij : i = j
        · subst hij
          simp only [JEnv.set_same] at h
          simp only [JpParams.set, ↓ reduceIte, Option.some.injEq] at hps'
          subst hps'
          exact h.1
        · simp only [JEnv.set_ne _ _ hij] at h
          simp only [JpParams.set, hij, ↓ reduceIte] at hps'
          exact hJ.1 i _ vs h ps' hps'
      · by_cases hij : i = j
        · subst hij; simp only [JEnv.set_same] at h ⊢; exact h.2 vs₂ hvs
        · simp only [JEnv.set_ne _ _ hij] at h ⊢; exact hJ.2 i _ vs₁ vs₂ hvs h
    refine Code.Box.refines hB hs hQ hQty hQrl hk _ _ ρ₁ ρ₂ _ hJ'
      (fun z hz => hρ z (.inr hz))
      (fun _ _ h => by cases h)
      hΓ (hi.sub hsubk (fun z hz => .inr hz) fun _ _ h => by cases h)
      (fun f hf => hnm f (.inr hf))
      (hwp Jj₁ ?_)
    intro tr' vs₁ hlen htys hb₁
    refine ⟨htys, fun vs₂ hvs => hJj₂ tr' vs₂ (hvs.length_eq ▸ hlen) ((hvs.hasTys_iff _).2 htys) ?_⟩
    refine Code.Box.refines hB hs hQ hQty hQrl hb _ _ _ _ _ hJ' ?_
      (fun _ _ h => by cases h)
      ?_ ?_
      (fun f hf => hnm f (.inl hf))
      hb₁
    · intro z hz
      exact bindAll_orelB hvs (by simpa using hlen) z fun hn => hρ z (.inl ⟨hn, hz⟩)
    · exact hΓ.mono
        (fun z u hz => TyCtx.bindParams_of_not_mem _ _ _ fun hm => hi.2.2.2 z u hz (hps _ hm))
        (fun z u hz => ValEnv.bindAll_apply_of_not_mem (fun hm => hi.2.2.2 z u hz (hps _ hm)) _)
    · refine ⟨
        hi.1.sublist hsubb,
        ?_,
        (fun _ _ h => by cases h),
        fun z u hz hm => hi.2.2.2 z u hz (hsubb.subset hm)
      ⟩
      intro z hz hm
      by_cases hzp : z ∈ ps.toList.map (·.fvarId)
      · exact hdisj z hzp hm
      · exact hi.2.1 z (.inl ⟨hzp, hz⟩) (hsubb.subset hm)
  | @Code.Box.cases _ _ _ _ _ _ _ _ _ tn rt d d' alts₁ alts₂ hd ha => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    have hra := Alts.Box.refines hB hs hQ hQty hQrl ha
    let .cases h₁ hsc hsh hsel hk := hwp
    obtain ⟨v₂, h₂, hv⟩ := ORelB.some_left (h₁ ▸ VarRel.orelB (hρ d (.inl rfl)) hσ hd.varRel)
    have hR
        : ∀ a ∈ alts₁, ∀ b ∈ alts₂,
          Refines env bsigs Aux S R sig Δ₁ Δ₂ Q₁ Q₂ Λ Γ (fun _ => none) Θ a.getCode b.getCode
            → Code.Wp (mkSigs S R) Δ₁ J₁ ρ₁ tr Q₁ a.getCode
            → Code.Wp sig Δ₂ J₂ ρ₂ tr Q₂ b.getCode := by
      intro a ha b hb hR hw
      have hfv : ∀ z, Code.fv a.getCode z → Code.fv (.cases ⟨tn, rt, d, ⟨alts₁⟩⟩) z := fun z hz =>
        .inr ((Alts.fv_iff _ _).2 ⟨a, ha, hz⟩)
      exact hR J₁ J₂ ρ₁ ρ₂ tr hJ
        (fun z hz => hρ z (hfv z hz))
        (fun _ _ h => by cases h)
        hΓ (hi.sub (Alts.binders_sublist_of_mem hb) hfv fun _ _ h => by cases h)
        (fun f hf => hnm f (Alts.refs_of_mem ha hf))
        hw
    obtain ⟨hsh', k', hsel', hk'⟩ :=
      Alts.impureWp_of_altsRel (fun _ => (hv.hasShape_iff _).2) hra hR hsh hsel hk
    exact .cases h₂ ((hv.discrOk_iff _ _).2 hsc) hsh' hsel' hk'
  | .sset x i off y y' ty hy hk | .uset x i y y' hy hk => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    have hcont := fun {xv₁ xv₁' xv₂' : Val} (hx₁ : ρ₁ x = some xv₁) (hct : Val.IsCtor xv₁)
        (hxr' : Val.BoxedClos env bsigs xv₁' xv₂') (hk₁ : Code.Wp (mkSigs S R) Δ₁ J₁ (ρ₁.set x xv₁') tr Q₁ _) =>
      Code.Box.refines hB hs hQ hQty hQrl hk J₁ J₂ (ρ₁.set x xv₁') (ρ₂.set x xv₂') tr hJ
        (fun z hz => by
          by_cases hzx : z = x
          · subst hzx; simp only [ValEnv.set_same]; exact .some hxr'
          · rw [ValEnv.set_ne _ _ hzx, ValEnv.set_ne _ _ hzx]; exact hρ z (.inr (.inr hz)))
        (fun _ _ h => by cases h)
        (fun z u hz hc ha ⟨ts, hts, hsc⟩ => by
          by_cases hzx : z = x
          · subst hzx; obtain ⟨-, r, hr, -, hty⟩ := hΓ z u hz hc ha ⟨ts, hts, hsc⟩
            rw [hx₁] at hr; cases hr
            obtain ⟨s, hs⟩ := exists_scalar_of_isScalar hsc (hty ts hts)
            simp [hs, Val.IsCtor] at hct
          · rw [show (ρ₁.set x xv₁') z = ρ₁ z from ValEnv.set_ne _ _ hzx]
            exact hΓ z u hz hc ha ⟨ts, hts, hsc⟩)
        (hi.sub (List.Sublist.refl _) (fun z hz => .inr (.inr hz)) fun _ _ h => by cases h) hnm hk₁
    first
    | (let .sset (xv := xv₁) (st := st) (xv' := xv₁') hx₁ hy₁ hst hset hk₁ := hwp
       obtain ⟨xv₂, hx₂, hxr⟩ := ORelB.some_left (hx₁ ▸ hρ x (.inl rfl))
       obtain ⟨yv₂, hy₂, hyr⟩ :=
         ORelB.some_left (hy₁ ▸ VarRel.orelB (hρ y (.inr (.inl rfl))) hσ hy.varRel)
       obtain ⟨xv₂', hset₂, hxr'⟩ := ORelB.some_left (hset ▸ hxr.setScalar? hyr i off st)
       exact .sset hx₂ hy₂ hst hset₂ (hcont hx₁ (Val.setScalar?_isCtor hset) hxr' hk₁))
    | (let .uset (xv := xv₁) (xv' := xv₁') hx₁ hy₁ hset hk₁ := hwp
       obtain ⟨xv₂, hx₂, hxr⟩ := ORelB.some_left (hx₁ ▸ hρ x (.inl rfl))
       obtain ⟨yv₂, hy₂, hyr⟩ :=
         ORelB.some_left (hy₁ ▸ VarRel.orelB (hρ y (.inr (.inl rfl))) hσ hy.varRel)
       obtain ⟨xv₂', hset₂, hxr'⟩ := ORelB.some_left (hset ▸ hxr.setUSize? hyr i)
       exact .uset hx₂ hy₂ hset₂ (hcont hx₁ (Val.setUSize?_isCtor hset) hxr' hk₁))
  | .return x y hr => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    let .ret h₁ hq := hwp
    obtain ⟨v₂, h₂, hv⟩ := ORelB.some_left (h₁ ▸ VarRel.orelB (hρ x rfl) hσ hr.varRel)
    exact .ret h₂ (hQ _ _ _ hv hq)
  | .returnValues _ _ ha => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    let .returnValues h₁ hmk hq := hwp
    rcases orel_cases (ArgsRel.evalArgsB hσ ha.argsRel fun z hz => hρ z hz) with
      ⟨h₁', -⟩ | ⟨vs₁, vs₂, h₁', h₂, hvs⟩
    · cases h₁.symm.trans h₁'
    · cases h₁.symm.trans h₁'
      obtain ⟨v₂, hmk₂, hv⟩ := ORelB.some_left (hmk ▸ Val.BoxedClos.mkUnboxedRetCtor hvs)
      exact .returnValues h₂ hmk₂ (hQ _ _ _ hv hq)
  | .jmp j _ _ ha => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    let .jmp h₁ hj := hwp
    rcases orel_cases (ArgsRel.evalArgsB hσ ha.argsRel fun z hz => hρ z hz) with
      ⟨h₁', -⟩ | ⟨vs₁, vs₂, h₁', h₂, hvs⟩
    · cases h₁.symm.trans h₁'
    · cases h₁.symm.trans h₁'; exact .jmp h₂ (hJ.2 j _ _ vs₂ hvs hj)
  | .unreach _ => by
    intro J₁ J₂ ρ₁ ρ₂ tr hJ hρ hσ hΓ hi hnm hwp
    nomatch hwp

theorem Alts.Box.refines
    {Br : Name → Prop} {env : Environment} {bsigs : Sigs}
    (hB : ∀ f, ¬ IsBoxedName f → (Br f ↔ NeedsBoxed env bsigs f))
    {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout} {sig : Sigs} {Δ₁ Δ₂ : Env}
    (hs : SimHyps env bsigs Aux S R sig Δ₁ Δ₂)
    {retTy : Expr} {rl? : Option ResultLayout} {Q₁ Q₂ : Impure.Post}
    (hQ : ∀ tr v₁ v₂, Val.BoxedClos env bsigs v₁ v₂ → Q₁ tr v₁ → Q₂ tr v₂)
    (hQty : ∀ tr v, Q₁ tr v → v.HasTy retTy)
    (hQrl : ∀ tr v, Q₁ tr v → ∀ rl, rl? = some rl → v.HasResultLayout rl)
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {alts₁ alts₂ : List (Alt .impure)}
    : Alts.Box Br Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂
      → AltsRel (fun _ => Refines env bsigs Aux S R sig Δ₁ Δ₂ Q₁ Q₂ Λ Γ σ Θ) alts₁ alts₂
  | .nil => trivial
  | .ctorAlt _ hk ha =>
    ⟨⟨rfl, Code.Box.refines hB hs hQ hQty hQrl hk⟩, Alts.Box.refines hB hs hQ hQty hQrl ha⟩
  | .default hk ha => ⟨Code.Box.refines hB hs hQ hQty hQrl hk, Alts.Box.refines hB hs hQ hQty hQrl ha⟩

end

/-! ## Declarations -/

theorem Decl.boxF_refines
    (hB : ∀ f, ¬ IsBoxedName f → (Br f ↔ NeedsBoxed env bsigs f))
    {Δ₁ Δ₂ : Env} (hs : SimHyps env bsigs Aux S R sig Δ₁ Δ₂)
    {d₁ mid : Decl .impure} {Q₁ Q₂ : Impure.Post}
    (hS_d : (S[d₁.name]?).isSome) (hsig_rl : sig.resultLayout d₁.name = R[d₁.name]?)
    (hQ : ∀ tr v₁ v₂,
      Val.BoxedClos env bsigs v₁ v₂ → v₁.HasTy d₁.type
        → (∀ rl, (mkSigs S R).resultLayout d₁.name = some rl → v₁.HasResultLayout rl)
        → Q₁ tr v₁ → Q₂ tr v₂)
    (hm : mid = { d₁ with value := mid.value })
    (hv : DeclValue.Box Br Aux S d₁.type R[d₁.name]? d₁.params d₁.value mid.value)
    (hu : Decl.UniqueBinders mid)
    (hcl : Decl.Closed d₁) (hnm : ∀ c, d₁.value = .code c → ∀ f, Code.Refs c f → ¬ BoxingNameForm f)
    (hdn : ¬ BoxingNameForm d₁.name)
    {args₁ args₂ : List Val} (hargs : Vals.BoxedClos env bsigs args₁ args₂)
    {tr : Impure.Trace}
    (hext : ∀ P,
      Δ₁ d₁.name args₁ tr P → Δ₂ d₁.name args₂ tr (Post.boxedClos env bsigs (mkSigs S R) d₁.name P))
    : Decl.wp (mkSigs S R) Δ₁ d₁ args₁ tr Q₁ → Decl.wp sig Δ₂ mid args₂ tr Q₂ := by
  have hn : mid.name = d₁.name := congrArg (·.name) hm
  have hps : mid.params = d₁.params := congrArg (·.params) hm
  have hty : mid.type = d₁.type := congrArg (·.type) hm
  have hids : Decl.paramIds mid = Decl.paramIds d₁ := by simp only [Decl.paramIds, hps]
  obtain ⟨sg, hsg⟩ := Option.isSome_iff_exists.1 hS_d
  have hrl_eq : (mkSigs S R).resultLayout d₁.name = R[d₁.name]? := by
    simp [Sigs.resultLayout, mkSigs, hsg]
  have hQ'
      : ∀ t v₁ v₂,
        Val.BoxedClos env bsigs v₁ v₂
          → (∃ seg, t = tr ++ seg ∧ v₁.HasTy d₁.type
              ∧ (∀ rl, (mkSigs S R).resultLayout d₁.name = some rl → v₁.HasResultLayout rl)
              ∧ Q₁ seg v₁)
          → ∃ seg, t = tr ++ seg ∧ v₂.HasTy d₁.type
              ∧ (∀ rl, sig.resultLayout d₁.name = some rl → v₂.HasResultLayout rl)
              ∧ Q₂ seg v₂ :=
    fun _ v₁ v₂ hb ⟨seg, he, h₁, hrl₁, h₂⟩ =>
      ⟨seg, he, (hb.hasTy_iff _).2 h₁,
        fun rl hrl => (hb.hasResultLayout_iff rl).2 (hrl₁ rl (by rw [hrl_eq, ← hsig_rl]; exact hrl)),
        hQ seg v₁ v₂ hb h₁ hrl₁ h₂⟩
  unfold Decl.UniqueBinders at hu
  unfold Decl.Closed at hcl
  unfold Decl.wp
  rw [hn, hps, hty]
  rintro ⟨htys, hw⟩
  have hlen : args₁.length = d₁.params.size := by simpa using htys.length_eq
  refine ⟨(hargs.hasTys_iff _).2 htys, ?_⟩
  revert hw
  unfold DeclValue.Box at hv
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : mid.value with c₂ | e₂
    <;> simp only [hv₁, hv₂] at hv hu hcl ⊢
  · rw [hids, List.nodup_append] at hu
    refine Code.Box.refines hB hs hQ'
      (fun _ _ ⟨_, _, h, _, _⟩ => h)
      (fun _ _ ⟨_, _, _, h, _⟩ rl hrl => h rl (by rw [hrl_eq]; exact hrl))
      hv _ _ _ _ _ ⟨fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
      (fun y _ => bindAll_orelB hargs (by simpa using hlen) y fun _ => .none)
      (fun _ _ h => by simp at h)
      (fun _ _ h => by simp at h)
      ?_ (hnm c₁ hv₁)
    exact ⟨
      hu.2.1,
      fun y hy hm => hu.2.2 y (hcl.1 y hy) y hm rfl,
      fun _ _ h => by simp at h,
      fun _ _ h => by simp at h
    ⟩
  · exact Impure.Call.boxedClos hargs (hs.paramsWeaker hdn) hext fun t v₁ v₂ hb _ _ => hQ' t v₁ v₂ hb
  all_goals exact hv.elim

/--
An output declaration refines its input at the Impure level, where the contract of an `extern`
declaration carries over from `Δe₁` to `Δe₂`.
-/
theorem Rel.refines
    (hB : ∀ f, ¬ IsBoxedName f → (Br f ↔ NeedsBoxed env bsigs f))
    {Δ₁ Δ₂ : Env} (hs : SimHyps env bsigs Aux S R sig Δ₁ Δ₂) (hT : Env.NullaryTotal sig Δ₂)
    (hnull : ∀ (f : Name) (ps : Array (Param .impure)),
      sig.params f = some ps → ps.isEmpty = true → sig.resultLayout f = none)
    {d₁ d₂ : Decl .impure} {Q₁ Q₂ : Impure.Post}
    (hS_d : (S[d₁.name]?).isSome) (hsig_rl : sig.resultLayout d₁.name = R[d₁.name]?)
    (hQ : ∀ tr v₁ v₂,
      Val.BoxedClos env bsigs v₁ v₂ → v₁.HasTy d₁.type
        → (∀ rl, (mkSigs S R).resultLayout d₁.name = some rl → v₁.HasResultLayout rl)
        → Q₁ tr v₁ → Q₂ tr v₂)
    (h : Rel Br Aux S R d₁ d₂) (hwf : Decl.WF d₁)
    (hnm : ∀ c, d₁.value = .code c → ∀ f, Code.Refs c f → ¬ BoxingNameForm f)
    (hdn : ¬ BoxingNameForm d₁.name)
    {args₁ args₂ : List Val} (hargs : Vals.BoxedClos env bsigs args₁ args₂)
    {tr : Impure.Trace}
    (hext : ∀ P,
      Δ₁ d₁.name args₁ tr P → Δ₂ d₁.name args₂ tr (Post.boxedClos env bsigs (mkSigs S R) d₁.name P))
    : Decl.wp (mkSigs S R) Δ₁ d₁ args₁ tr Q₁ → Decl.wp sig Δ₂ d₂ args₂ tr Q₂ := by
  obtain ⟨mid, hm, hv, hu, rfl⟩ := h
  exact fun hw =>
    ElimDeadSpec.Decl.elimDeadVars_refines hT hnull
      (Decl.boxF_refines hB hs hS_d hsig_rl hQ hm hv hu hwf.closed hnm hdn hargs hext hw)

/-! ## Auxiliary declarations -/

/--
The Impure-level semantics of a nullary declaration that boxes the constant `v` from `t₁` to `t₂`.
-/
theorem boxConstDecl_impureWp_iff
    {t₁ t₂ : Expr} {d : Decl .impure} (hd : BoxConstDecl v t₁ t₂ d)
    (hc : IsConst v) (hrl : sig.resultLayout d.name = none)
    {tr : Impure.Trace}
    : Decl.wp sig Δ d [] tr Q
      ↔ ConstImpureWp sig Δ v tr
        (fun t r => r.HasTy t₁ ∧ r.HasTy t₂ ∧ ∃ seg, t = tr ++ seg ∧ Q seg r) := by
  obtain ⟨hp, hty, c, hv, hcode⟩ := hd
  unfold Decl.wp
  rw [hv, hp, hrl]
  simp only [ValEnv.bindAll_nil_left, Val.HasTys, true_and, reduceCtorEq, false_implies, forall_const]
  match c, hcode with
  | .let ⟨x₁, n₁, t₁', v'⟩ (.let ⟨x₂, n₂, t₂', .box ty y⟩ (.return z)),
      ⟨he, hy, hz, hne, h₁, h₂, _⟩ =>
    subst he y z
    have e₁ : ∀ r : Val, r.HasTy t₁' ↔ r.HasTy t₁ := fun r =>
      ⟨fun h => h.of_beq (by rw [exprBEq_symm]; exact h₁), fun h => h.of_beq h₁⟩
    have e₂ : ∀ r : Val, r.HasTy t₂' ↔ r.HasTy t₂ := fun r =>
      ⟨fun h => h.of_beq (by rw [exprBEq_symm]; exact h₂), fun h => h.of_beq h₂⟩
    have e₃ : ∀ r : Val, r.HasTy t₂ → r.HasTy d.type := fun r h => h.of_beq hty
    have e₄
        : ∀ t (r : Val),
          (r.HasTy t₁ ∧ r.HasTy t₂ ∧ ∃ seg, t = tr ++ seg ∧ r.HasTy d.type ∧ Q seg r)
            ↔ (r.HasTy t₁ ∧ r.HasTy t₂ ∧ ∃ seg, t = tr ++ seg ∧ Q seg r) := fun _ r => ⟨
      fun ⟨a, b, seg, he, _, d⟩ => ⟨a, b, seg, he, d⟩,
      fun ⟨a, b, seg, he, d⟩ => ⟨a, b, seg, he, e₃ r b, d⟩
    ⟩
    cases v' <;> simp only [IsConst] at hc
    · simp only [impureWp_unfold, LetValue.wp, ValEnv.set_same, ConstImpureWp, e₁, e₂]
      exact e₄ _ _
    · subst hc
      simp only [impureWp_unfold, LetValue.wp, ValEnv.set_same, ConstImpureWp, e₁, e₂,
        Impure.ValEnv.evalArgs_empty, Option.Holds_bind, Option.Holds_pure, Option.some.injEq,
        exists_eq_left']
      exact ⟨
        Impure.Call.mono (.refl _) (fun t r hr => (e₄ t r).1 hr),
        Impure.Call.mono (.refl _) (fun t r hr => (e₄ t r).2 hr)
      ⟩

/-! ## Boxed versions -/

theorem BoxedCode.impureWp
    {ps qs : Array (Param .impure)} {rt : Expr} {c : Code .impure} (hc : BoxedCode f ps qs rt σ c)
    {J : JEnv} {args : List Val} (hlen : args.length = ps.size)
    (hps : ∀ i (h : i < ps.size) (h' : i < args.length), ρ ps[i].fvarId = some args[i])
    (hσρ : ∀ u p, σ u = some p → ρ u = ρ p ∧ p ∈ ps.toList.map (·.fvarId))
    (hnd : (ps.toList.map (·.fvarId) ++ Code.binders c).Nodup)
    (hσd : ∀ u p, σ u = some p → u ∉ Code.binders c) (htys : Val.HasTys qs.toList args)
    (hsig : ∀ ps', sig.params f = some ps' → Val.HasTys ps'.toList args)
    {tr : Impure.Trace} {P : Impure.Post} (hΔ : Δ f args tr P)
    (hP : ∀ t r,
      P t r → (∀ rt', sig.ret f = some rt' → r.HasTy rt')
        → (∀ rl, sig.resultLayout f = some rl → r.HasResultLayout rl)
        → r.HasTy rt ∧ r.HasTy rt.boxed ∧ Q (tr ++ t) r)
    : Code.Wp sig Δ J ρ tr Q c := by
  induction hc generalizing ρ with
  | @unbox σ u n t p c hp hk ih =>
    have hb : Code.binders (.let ⟨u, n, t, .unbox p⟩ c) = u :: Code.binders c := rfl
    rw [hb] at hnd hσd
    have hdisj := (List.nodup_append.1 hnd)
    have hu : u ∉ ps.toList.map (·.fvarId) := fun h => hdisj.2.2 u h u List.mem_cons_self rfl
    obtain ⟨i, hi, hiq, rfl, rfl, -⟩ := hp
    have hmem : ∀ j (hj : j < ps.size), ps[j].fvarId ∈ ps.toList.map (·.fvarId) := fun j hj =>
      List.mem_map.2 ⟨ps[j], by simp, rfl⟩
    have hpv := hps i hi (hlen ▸ hi)
    simp only [impureWp_unfold, LetValue.wp, hpv]
    have hpu : ps[i].fvarId ≠ u := fun h => hu (h ▸ hmem i hi)
    refine ⟨htys.getElem i (by simpa using hiq) (hlen ▸ hi), ih ?_ ?_ ?_ ?_⟩
    · intro j hj hj'
      have : ps[j].fvarId ≠ u := fun h => hu (h ▸ hmem j hj)
      rw [ValEnv.set_ne _ _ this]
      exact hps j hj hj'
    · intro w q hw
      unfold CastVars.set at hw
      split at hw
      · next he =>
          subst he
          cases hw
          refine ⟨?_, hmem i hi⟩
          rw [ValEnv.set_same, ValEnv.set_ne _ _ hpu, hpv]
      · next he =>
          obtain ⟨h₁, h₂⟩ := hσρ w q hw
          have hq : q ≠ u := fun h => hu (h ▸ h₂)
          rw [ValEnv.set_ne _ _ he, ValEnv.set_ne _ _ hq]
          exact ⟨h₁, h₂⟩
    · exact List.Nodup.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _) hnd
    · intro w q hw hm
      unfold CastVars.set at hw
      split at hw
      · next he => subst he; exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 hm
      · exact hσd w q hw (List.mem_cons_of_mem _ hm)
  | @call σ res n t as tail hsize hqs hvar htype htail =>
    have he : ρ.evalArgs as = some args := by
      refine mapM_evalArg_eq_some _ _ (by simp [hsize, hlen]) fun i hi hi' => ?_
      have hi₀ : i < ps.size := by simpa [hsize] using hi
      rcases hvar i hi₀ (by simpa using hi) (hqs ▸ hi₀) with ⟨h, -⟩ | ⟨u, h, hu, -⟩
      · simp only [Array.getElem_toList] at h ⊢
        rw [h]
        exact hps i hi₀ hi'
      · simp only [Array.getElem_toList] at h ⊢
        rw [h]
        simp only [ValEnv.evalArg]
        rw [(hσρ u _ hu).1]
        exact hps i hi₀ hi'
    subst htype
    simp only [impureWp_unfold, LetValue.wp, he, Option.Holds_bind, Option.Holds_pure,
      Option.some.injEq, exists_eq_left']
    refine ⟨hsig, P, hΔ, fun t r hr ht hrl => ?_⟩
    obtain ⟨hr₁, hr₂, hq⟩ := hP t r hr ht hrl
    refine ⟨hr₁, ?_⟩
    unfold BoxedTail at htail
    split at htail
    · obtain ⟨rfl, -⟩ := htail; simp [impureWp_unfold, hq]
    · obtain ⟨rfl, rfl, rfl, -⟩ := htail
      simp [impureWp_unfold, LetValue.wp, hr₂, hq]
    · exact htail.elim

theorem isBoxedVersion_impureWp
    {d b : Decl .impure} (hb : IsBoxedVersion d b)
    {c : Code .impure} (hv : b.value = .code c)
    (hc : BoxedCode d.name b.params d.params d.type (fun _ => none) c)
    (hrl_b : sig.resultLayout b.name = none)
    {args : List Val} (htys : Val.HasTys d.params.toList args)
    (hsig : ∀ ps', sig.params d.name = some ps' → Val.HasTys ps'.toList args)
    {tr : Impure.Trace} {P : Impure.Post} (hΔ : Δ d.name args tr P)
    (hP : ∀ t r,
      P t r → (∀ rt, sig.ret d.name = some rt → r.HasTy rt)
        → (∀ rl, sig.resultLayout d.name = some rl → r.HasResultLayout rl)
        → r.HasTy d.type ∧ Q t r)
    : Decl.wp sig Δ b args tr Q := by
  have hu := hb.uniqueBinders
  have hlen : args.length = b.params.size := by rw [htys.length_eq, Array.length_toList, hb.params]
  have hw : ParamsWeaker d.params.toList b.params.toList :=
    ParamsWeaker.of_boxed (by simpa using hb.params) fun i hi hi' => by
      simpa using (hb.paramTypes i (by simpa using hi) (by simpa using hi')).1
  unfold Decl.UniqueBinders at hu
  unfold Decl.wp
  rw [hv] at hu ⊢
  simp only at hu ⊢
  have hnd : (b.params.toList.map (·.fvarId)).Nodup := (List.nodup_append.1 hu).1
  refine ⟨
    htys.weaken hw,
    hc.impureWp hlen
      (fun i hi hi' => ?_)
      (fun _ _ h => by cases h)
      hu
      (fun _ _ h => by cases h)
      htys hsig hΔ
      fun t r hr ht hrl =>
        ⟨(hP t r hr ht hrl).1, (hP t r hr ht hrl).1.boxed,
          ⟨t, rfl, ?_, (fun rl h => by rw [hrl_b] at h; cases h), (hP t r hr ht hrl).2⟩⟩
  ⟩
  · have := bindAll_getElem (ρ := ValEnv.empty) b.params.toList args hnd i (by simpa using hi) hi'
    simpa using this
  · rw [hb.type]; exact (hP t r hr ht hrl).1.boxed

theorem isBoxedSelector_impureWp
    {d b : Decl .impure} (hb : IsBoxedVersion d b)
    (hd_ub : Decl.UniqueBinders d) (hrl_b : sig.resultLayout b.name = none)
    {i : Nat} (h₁ : i < b.params.size) (h₂ : i < d.params.size)
    (hd : d.value = .code (.return d.params[i].fvarId))
    (hbc : b.value = .code (.return b.params[i].fvarId))
    {args : List Val} {tr : Impure.Trace} {Q : Impure.Post}
    (hwp : Decl.wp sig Δ d args tr Q)
    : Decl.wp sig Δ b args tr Q := by
  unfold Decl.wp at hwp ⊢
  rw [hd] at hwp
  rw [hbc]
  simp only at hwp ⊢
  obtain ⟨htys, hcode⟩ := hwp
  have hlen : i < args.length := by rw [htys.length_eq, Array.length_toList]; exact h₂
  have hw : ParamsWeaker d.params.toList b.params.toList :=
    ParamsWeaker.of_boxed (by simpa using hb.params) fun j hj hj' => by
      simpa using (hb.paramTypes j (by simpa using hj) (by simpa using hj')).1
  unfold Decl.UniqueBinders at hd_ub
  rw [hd] at hd_ub
  have hd_nd : (d.params.toList.map (·.fvarId)).Nodup := (List.nodup_append.1 hd_ub).1
  have hu := hb.uniqueBinders
  unfold Decl.UniqueBinders at hu
  rw [hbc] at hu
  have hnd : (b.params.toList.map (·.fvarId)).Nodup := (List.nodup_append.1 hu).1
  have hρd : ValEnv.bindAll ValEnv.empty d.params.toList args d.params[i].fvarId = some args[i] := by
    have := bindAll_getElem (ρ := ValEnv.empty) d.params.toList args hd_nd i (by simpa using h₂) hlen
    simpa using this
  have hρb : ValEnv.bindAll ValEnv.empty b.params.toList args b.params[i].fvarId = some args[i] := by
    have := bindAll_getElem (ρ := ValEnv.empty) b.params.toList args hnd i (by simpa using h₁) hlen
    simpa using this
  simp only [impureWp_unfold, hρd] at hcode
  obtain ⟨tr', htr', htyr, -, hq⟩ := hcode
  refine ⟨htys.weaken hw, ?_⟩
  simp only [impureWp_unfold, hρb]
  exact ⟨tr', htr', by rw [hb.type]; exact htyr.boxed, (fun rl h => by rw [hrl_b] at h; cases h), hq⟩

end Lean.Compiler.LCNF.ExplicitBoxingSpec
