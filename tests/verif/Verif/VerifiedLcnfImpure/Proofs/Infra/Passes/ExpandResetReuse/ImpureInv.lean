module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Conv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSets
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSets
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Lean.Compiler.LCNF.Semantics.Impure.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
import all Lean.Compiler.LCNF.Semantics.Impure.Base
import all Lean.Compiler.LCNF.Semantics.Impure.Value
import all Lean.Compiler.LCNF.Basic

/-!
The invariant of the Impure-level refinement proof of `expandResetReuse` (`ImpureInv`), relating the input
state `ρ`, `J` at input code `c₀` to the output state `ρ'`, `J'` at output code `c'`:

* the output agrees with the input on every variable that is not the result of a `reset`, except in
  the parts that the sets on the variable at the start of `c₀` complete (`PendRel`);
* for each pending token `t ↦ (p, f)`, the flag `f` is a boolean, and `t` holds the reset object
  of the token `t` (the value of `p`) if `f` is false and `erased` otherwise;
* the in-scope projections `y := oproj/uproj/sproj q` hold the field of the current value of `q`;
* the output agrees with the input on the join points that are jumped to.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem
open Sem.Impure

/-! ## Reading variables -/

theorem evalArgs_transfer
    {ρ ρ' : ValEnv} {as : Array (Arg .impure)} {vs : List Val}
    (ht : ∀ x, Arg.fvar x ∈ as → ∀ w, ρ x = some w → ρ' x = some w) (h : ρ.evalArgs as = some vs)
    : ρ'.evalArgs as = some vs := by
  rw [← h]
  symm
  refine ValEnv.evalArgs_congr fun x hx => ?_
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (ValEnv.evalArgs_isSome h hx)
  rw [hw, ht x hx w hw]

theorem Impure.LetValue.wp_transfer
    {sig : Sigs} {Δ : Env} {ty : Expr} {t : Impure.Trace} {K : Impure.Post} {ρ ρ' : ValEnv}
    {v : LetValue .impure} (ht : ∀ x, LetValue.fv v x → ∀ w, ρ x = some w → ρ' x = some w)
    (h : LetValue.wp sig Δ ρ ty v t K)
    : LetValue.wp sig Δ ρ' ty v t K := by
  refine (LetValue.wp_congr_env fun x hx => ?_) ▸ h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (LetValue.wp_isSome_of_fv hx h)
  rw [hw, ht x hx w hw]

/-! ## Projections -/

/-- The value `r` of `let x := v` is the field of the projected object. -/
def ProjOk (ρ : ValEnv) (v : LetValue .impure) (r : Val) : Prop :=
  match v with
  | .oproj i q _ => ∃ qv, ρ q = some qv ∧ qv.getObj? i = some r
  | .uproj i q _ => ∃ qv, ρ q = some qv ∧ qv.getUSize? i = some r
  | .sproj n off q _ => ∃ qv t, ρ q = some qv ∧ qv.getScalar? n off t = some r
  | _ => True

theorem Impure.LetValue.wp_proj
    {sig : Sigs} {Δ : Env} {ρ : ValEnv} {ty : Expr} {v : LetValue .impure} {t : Impure.Trace}
    {K : Impure.Post} (h : LetValue.wp sig Δ ρ ty v t K)
    : LetValue.wp sig Δ ρ ty v t (fun t' r => K t' r ∧ ProjOk ρ v r) := by
  cases v
  case oproj | uproj | sproj =>
    simp only [LetValue.wp, ProjOk, Option.Holds_bind, Option.Holds_pure] at h ⊢
    grind
  all_goals exact LetValue.wp_mono' (fun _ r hr => ⟨hr, trivial⟩) h

theorem getUSize?_scalar {v r : Val} {i : Nat} (h : v.getUSize? i = some r)
    : ∃ sv, r = .scalar sv := by
  unfold Val.getUSize? at h
  split at h
  · grind
  · cases h

theorem getScalar?_scalar
    {v r : Val} {n off : Nat} {t : ScalarTy} (h : v.getScalar? n off t = some r)
    : ∃ sv, r = .scalar sv := by
  unfold Val.getScalar? at h
  split at h
  · grind [Option.map_eq_some_iff]
  · cases h

/-! ## The sets at the start of the code -/

/-- The sets on each variable at the start of `c₀` continue in `k₀`, or there are none. -/
def WinSub (c₀ k₀ : Code .impure) : Prop :=
  ∀ z, Code.setsAfterW z c₀ = Code.setsAfterW z k₀ ∨ Code.setsAfterW z c₀ = ([], [])

theorem PendRel.winSub
    {c₀ k₀ : Code .impure} (h : WinSub c₀ k₀)
    {z : FVarId} {v w : Val} (hp : PendRel (Code.setsAfterW z c₀) v w)
    : PendRel (Code.setsAfterW z k₀) v w := by
  rcases h z with e | e
  · rwa [← e]
  · rw [e] at hp; rw [hp.nil]; exact .refl _ _

theorem WinSub.refl (c : Code .impure) : WinSub c c := fun _ => .inl rfl

theorem WinSub.of_nil {c₀ k₀ : Code .impure} (h : ∀ z, Code.setsAfterW z c₀ = ([], []))
    : WinSub c₀ k₀ := fun z =>
  .inr (h z)

theorem WinSub.let_ (decl : LetDecl .impure) (k : Code .impure) : WinSub (.let decl k) k := by
  grind [WinSub, LetValue.SkipsSets, Code.setsAfterW]

theorem WinSub.inc
    (x : FVarId) (n : Nat) (c p : Bool) (k : Code .impure) (h : Purity.impure = .impure)
    : WinSub (.inc x n c p k h) k := by
  intro z; simp only [Code.setsAfterW]; split <;> simp

theorem WinSub.dec
    (x : FVarId) (n : Nat) (c p : Bool) (o : Option Nat) (k : Code .impure)
    (h : Purity.impure = .impure)
    : WinSub (.dec x n c p o k h) k := by
  intro z; simp only [Code.setsAfterW]; split <;> simp

theorem setsAfterW_let_fv
    {decl : LetDecl .impure} {k : Code .impure} {z : FVarId} (h : LetValue.fv decl.value z)
    : Code.setsAfterW z (.let decl k) = ([], []) := by
  grind [LetValue.fv, Code.setsAfterW, LetValue.SkipsSets]

theorem setsAfterW_let_reuse
    {decl : LetDecl .impure} {k : Code .impure} {w : FVarId} {info : CtorInfo} {u : Bool}
    {as : Array (Arg .impure)} {h : Purity.impure = .impure}
    (hv : decl.value = .reuse w info u as h)
    (z : FVarId)
    : Code.setsAfterW z (.let decl k) = ([], []) := by
  grind [Code.setsAfterW, LetValue.SkipsSets]

/-! ## The invariant -/

/-- The object that the token `t` was reset from. -/
def tokenObj (ρ : ValEnv) (t : FVarId) : Option Val :=
  match ρ t with
  | some (.token c) => some (.ctor c)
  | _ => none

theorem tokenObj_set_ne {ρ : ValEnv} {x t : FVarId} (v : Val) (h : t ≠ x)
    : tokenObj (ρ.set x v) t = tokenObj ρ t := by
  simp [tokenObj, ValEnv.set_ne _ _ h]

/--
The simulation invariant relating an input state `(ρ, J)` at code `c₀` and an output state
`(ρ', J')` at code `c'` during the Impure-level refinement proof of `expandResetReuse`.

* Every non-reset variable bound in `ρ` is also bound in `ρ'`, agreeing up to the pending scalar
  and USize sets at the head of `c₀` (`PendRel`).
* Every active token `t ↦ (p, f)` in `T` has a boolean flag `f` in `ρ'` that determines whether
  `t` currently holds the original constructor value of `p` (`false`) or `erased` (`true`).
* In-scope projections recorded in `L` evaluate to the corresponding field of their parent object.
* Reachable join points in `c₀` preserve their postcondition relation from `J` to `J'`.
-/
structure ImpureInv
    (L : LetVals) (R OP : List FVarId) (T : TMap) (K ps : List FVarId) (J J' : JEnv) (ρ ρ' : ValEnv)
    (c₀ c' : Code .impure)
    : Prop where
  tok : Code.TokOk R OP K c₀
  kdom : ∀ t ∈ K, (T t).isSome
  sets : Code.SetsUnprojected ps c₀
  pscope : ∀ y v q, ρ y = some v → (L y).bind LetValue.fieldsOf? = some q → q ∈ ps
  lets : Code.LetsIn L c₀
  cov : Code.ReuseCoveredW c₀
  ndi : (Code.binders c₀).Nodup
  nd : (Code.binders c').Nodup
  bsub : ∀ x ∈ Code.binders c₀, x ∈ Code.binders c'
  rsub : ∀ x ∈ Code.resetVars c₀, x ∈ R
  osub : ∀ x ∈ Code.oprojVars c₀, x ∈ OP
  bfresh : ∀ x ∈ Code.binders c₀, ρ x = none
  ofresh : ∀ x, (ρ x).isSome → x ∉ Code.binders c'
  jfresh : ∀ j t vs, J j t vs → j ∉ Code.binders c'
  r1 : ∀ x v, x ∉ R → ρ x = some v → ∃ w, ρ' x = some w ∧ PendRel (Code.setsAfterW x c₀) v w
  rJ : ∀ j t vs, Code.LJ c₀ j → J j t vs → J' j t vs
  tflag
    : ∀ t p f,
      T t = some (p, f)
        → ∃ b,
          ρ' f = some (.bool b) ∧ (b = false → ρ' t = tokenObj ρ t)
            ∧ (b = true → ρ' t = some .erased)
  tctor
    : ∀ t p f,
      T t = some (p, f)
        → ∃ c, tokenObj ρ t = some (.ctor c) ∧ ¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0)
  treset : ∀ t p f, T t = some (p, f) → tokenObj ρ t = ρ p
  tlet : ∀ t p f, T t = some (p, f) → ∃ n h, L t = some (.reset n p h)
  tdom : ∀ t p f, T t = some (p, f) → t ∈ R ∧ (ρ t).isSome ∧ ρ f = none ∧ f ∉ Code.binders c'
  piO
    : ∀ y v i q h,
      ρ y = some v → L y = some (.oproj i q h) → ∃ qv, ρ q = some qv ∧ qv.getObj? i = some v
  piU
    : ∀ y v i q h,
      ρ y = some v → L y = some (.uproj i q h) → ∃ qv, ρ q = some qv ∧ qv.getUSize? i = some v
  piS
    : ∀ y v n off q h,
      ρ y = some v → L y = some (.sproj n off q h)
        → ∃ qv t, ρ q = some qv ∧ qv.getScalar? n off t = some v
  opi : ∀ y i q h, (ρ y).isSome → L y = some (.oproj i q h) → y ∈ OP

section
variable
  {L : LetVals} {R OP : List FVarId} {T : TMap} {K ps : List FVarId} {J J' : JEnv} {ρ ρ' : ValEnv}

/--
Re-index `ImpureInv` to subcode `(k₀, k')` with a restricted token map `T₁`, updated join-point
environments `(J₁, J₁')`, and narrower syntactic invariants, keeping the value environments
`(ρ, ρ')` unchanged.
-/
theorem ImpureInv.gen
    {c₀ c' k₀ k' : Code .impure} (hi : ImpureInv L R OP T K ps J J' ρ ρ' c₀ c')
    {T₁ : TMap} {J₁ J₁' : JEnv} (hT : ∀ t pf, T₁ t = some pf → T t = some pf)
    (hrJ : ∀ j t vs, Code.LJ k₀ j → J₁ j t vs → J₁' j t vs)
    (hjf : ∀ j t vs, J₁ j t vs → j ∉ Code.binders k')
    {K₁ ps₁ : List FVarId} (htok : Code.TokOk R OP K₁ k₀) (hkd : ∀ t ∈ K₁, (T₁ t).isSome)
    (hsets : Code.SetsUnprojected ps₁ k₀) (hps : ∀ q ∈ ps, q ∈ ps₁)
    (hlets : Code.LetsIn L k₀) (hcov : Code.ReuseCoveredW k₀) (hnd₀ : (Code.binders k₀).Nodup)
    (hnd' : (Code.binders k').Nodup) (hb₀ : ∀ x ∈ Code.binders k₀, x ∈ Code.binders c₀)
    (hb' : ∀ x ∈ Code.binders k', x ∈ Code.binders c')
    (hbs : ∀ x ∈ Code.binders k₀, x ∈ Code.binders k')
    (hrs : ∀ x ∈ Code.resetVars k₀, x ∈ Code.resetVars c₀)
    (hop : ∀ x ∈ Code.oprojVars k₀, x ∈ Code.oprojVars c₀) (hwin : WinSub c₀ k₀)
    : ImpureInv L R OP T₁ K₁ ps₁ J₁ J₁' ρ ρ' k₀ k' :=
  { hi with
    tok := htok
    kdom := hkd
    sets := hsets
    pscope := fun y v q h1 h2 => hps q (hi.pscope y v q h1 h2)
    lets := hlets
    cov := hcov
    ndi := hnd₀
    nd := hnd'
    bsub := hbs
    rsub := fun x hx => hi.rsub x (hrs x hx)
    osub := fun x hx => hi.osub x (hop x hx)
    bfresh := fun x hx => hi.bfresh x (hb₀ x hx)
    ofresh := fun x hx hx' => hi.ofresh x hx (hb' x hx')
    jfresh := hjf
    r1 := fun x v hx h => let ⟨w, h1, h2⟩ := hi.r1 x v hx h; ⟨w, h1, h2.winSub hwin⟩
    rJ := hrJ
    tflag := fun t p f h => hi.tflag t p f (hT _ _ h)
    tctor := fun t p f h => hi.tctor t p f (hT _ _ h)
    treset := fun t p f h => hi.treset t p f (hT _ _ h)
    tlet := fun t p f h => hi.tlet t p f (hT _ _ h)
    tdom := fun t p f h => by
      obtain ⟨h1, h2, h3, h4⟩ := hi.tdom t p f (hT _ _ h)
      exact ⟨h1, h2, h3, fun hf => h4 (hb' f hf)⟩ }

/-- Narrow `ImpureInv` to subcode `(k₀, k')` while keeping the join-point environments unchanged. -/
theorem ImpureInv.sub
    {c₀ c' k₀ k' : Code .impure} (hi : ImpureInv L R OP T K ps J J' ρ ρ' c₀ c')
    {T₁ : TMap} {K₁ ps₁ : List FVarId} (htok : Code.TokOk R OP K₁ k₀)
    (hkd : ∀ t ∈ K₁, (T₁ t).isSome) (hT : ∀ t pf, T₁ t = some pf → T t = some pf)
    (hsets : Code.SetsUnprojected ps₁ k₀) (hps : ∀ q ∈ ps, q ∈ ps₁)
    (hlets : Code.LetsIn L k₀) (hcov : Code.ReuseCoveredW k₀) (hnd₀ : (Code.binders k₀).Nodup)
    (hnd' : (Code.binders k').Nodup) (hb₀ : ∀ x ∈ Code.binders k₀, x ∈ Code.binders c₀)
    (hb' : ∀ x ∈ Code.binders k', x ∈ Code.binders c')
    (hbs : ∀ x ∈ Code.binders k₀, x ∈ Code.binders k')
    (hrs : ∀ x ∈ Code.resetVars k₀, x ∈ Code.resetVars c₀)
    (hop : ∀ x ∈ Code.oprojVars k₀, x ∈ Code.oprojVars c₀) (hlj : ∀ j, Code.LJ k₀ j → Code.LJ c₀ j)
    (hwin : WinSub c₀ k₀)
    : ImpureInv L R OP T₁ K₁ ps₁ J J' ρ ρ' k₀ k' :=
  hi.gen hT (fun j t vs hl h => hi.rJ j t vs (hlj j hl) h)
    (fun j t vs h hj => hi.jfresh j t vs h (hb' j hj))
    htok hkd hsets hps hlets hcov hnd₀ hnd' hb₀ hb' hbs hrs hop hwin

/-- Narrow `ImpureInv` to subcode `(k₀, k')` with updated join-point environments and the same `T`. -/
theorem ImpureInv.subJ
    {c₀ c' k₀ k' : Code .impure} (hi : ImpureInv L R OP T K ps J J' ρ ρ' c₀ c')
    {J₁ J₁' : JEnv} (hrJ : ∀ j t vs, Code.LJ k₀ j → J₁ j t vs → J₁' j t vs)
    (hjf : ∀ j t vs, J₁ j t vs → j ∉ Code.binders k')
    {K₁ ps₁ : List FVarId} (htok : Code.TokOk R OP K₁ k₀) (hkd : ∀ t ∈ K₁, (T t).isSome)
    (hsets : Code.SetsUnprojected ps₁ k₀) (hps : ∀ q ∈ ps, q ∈ ps₁)
    (hlets : Code.LetsIn L k₀) (hcov : Code.ReuseCoveredW k₀) (hnd₀ : (Code.binders k₀).Nodup)
    (hnd' : (Code.binders k').Nodup) (hb₀ : ∀ x ∈ Code.binders k₀, x ∈ Code.binders c₀)
    (hb' : ∀ x ∈ Code.binders k', x ∈ Code.binders c')
    (hbs : ∀ x ∈ Code.binders k₀, x ∈ Code.binders k')
    (hrs : ∀ x ∈ Code.resetVars k₀, x ∈ Code.resetVars c₀)
    (hop : ∀ x ∈ Code.oprojVars k₀, x ∈ Code.oprojVars c₀) (hwin : WinSub c₀ k₀)
    : ImpureInv L R OP T K₁ ps₁ J₁ J₁' ρ ρ' k₀ k' :=
  hi.gen (fun _ _ h => h) hrJ hjf htok hkd hsets hps hlets hcov hnd₀ hnd' hb₀ hb' hbs hrs hop hwin

/--
Step `ImpureInv` past a non-binding instruction whose continuation `(k₀, k')` has the same binders,
reset/oproj variables, and reachable join points as `(c₀, c')`, possibly dropping pending tokens.
-/
theorem ImpureInv.cont
    {c₀ c' k₀ k' : Code .impure} (hi : ImpureInv L R OP T K ps J J' ρ ρ' c₀ c')
    {T₁ : TMap} {K₁ : List FVarId} (htok : Code.TokOk R OP K₁ k₀)
    (hkd : ∀ t ∈ K₁, (T₁ t).isSome) (hT : ∀ t pf, T₁ t = some pf → T t = some pf)
    (hsets : Code.SetsUnprojected ps k₀) (hlets : Code.LetsIn L k₀) (hcov : Code.ReuseCoveredW k₀)
    (hwin : WinSub c₀ k₀)
    (hb₀ : Code.binders k₀ = Code.binders c₀ := by rfl)
    (hb' : Code.binders k' = Code.binders c' := by rfl)
    (hrs : Code.resetVars k₀ = Code.resetVars c₀ := by rfl)
    (hop : Code.oprojVars k₀ = Code.oprojVars c₀ := by rfl)
    (hlj : ∀ j, Code.LJ k₀ j → Code.LJ c₀ j := by exact fun _ h => h)
    : ImpureInv L R OP T₁ K₁ ps J J' ρ ρ' k₀ k' :=
  hi.sub htok hkd hT hsets (fun _ h => h) hlets hcov (hb₀ ▸ hi.ndi) (hb' ▸ hi.nd)
    (fun _ h => hb₀ ▸ h) (fun _ h => hb' ▸ h) (fun x hx => hb' ▸ hi.bsub x (hb₀ ▸ hx))
    (fun _ h => hrs ▸ h) (fun _ h => hop ▸ h) hlj hwin

/--
A non-reset variable with no pending sets at the start of `c₀` evaluates to the exact same value
in the input and output environments.
-/
theorem ImpureInv.r1_eq
    {c₀ c' : Code .impure} (hi : ImpureInv L R OP T K ps J J' ρ ρ' c₀ c')
    {x : FVarId} {v : Val} (hw : Code.setsAfterW x c₀ = ([], [])) (hx : x ∉ R) (h : ρ x = some v)
    : ρ' x = some v := by
  obtain ⟨w, hw', hp⟩ := hi.r1 x v hx h
  rw [hw] at hp
  rw [hp.nil]
  exact hw'

/--
Extend `ImpureInv` on the same code `(c₀, c')` by binding a fresh variable `x` to `r` in the input
and `r'` in the output, where pending sets on `x` at the head of `c₀` complete `r'` to `r`.
-/
theorem ImpureInv.bind
    {c₀ c' : Code .impure} (hi : ImpureInv L R OP T K ps J J' ρ ρ' c₀ c')
    {x : FVarId} {r r' : Val} (hrr : PendRel (Code.setsAfterW x c₀) r r')
    (hxps : ∀ q, (L x).bind LetValue.fieldsOf? = some q → q ∈ ps)
    (hρx : ρ x = none) (hfx : ∀ t p f, T t = some (p, f) → f ≠ x)
    (hx₀ : x ∉ Code.binders c₀) (hx' : x ∉ Code.binders c')
    (hpO : ∀ i q h, L x = some (.oproj i q h) → ∃ qv, ρ q = some qv ∧ qv.getObj? i = some r)
    (hpU : ∀ i q h, L x = some (.uproj i q h) → ∃ qv, ρ q = some qv ∧ qv.getUSize? i = some r)
    (hpS : ∀ n off q h,
      L x = some (.sproj n off q h) → ∃ qv t, ρ q = some qv ∧ qv.getScalar? n off t = some r)
    (hop' : ∀ i q h, L x = some (.oproj i q h) → x ∈ OP)
    : ImpureInv L R OP T K ps J J' (ρ.set x r) (ρ'.set x r') c₀ c' := by
  have hne : ∀ {y}, (ρ y).isSome → y ≠ x := fun hy he => by rw [he, hρx] at hy; cases hy
  have hpv : ∀ t p f, T t = some (p, f) → (ρ p).isSome := fun t p f h => by
    obtain ⟨c, h1, -⟩ := hi.tctor t p f h
    rw [← hi.treset t p f h, h1]
    rfl
  exact { hi with
    pscope := fun y v q h1 h2 => by
      by_cases hyx : y = x
      · subst hyx; exact hxps q h2
      · rw [ValEnv.set_ne _ _ hyx] at h1; exact hi.pscope y v q h1 h2
    bfresh := fun z hz => by
      have : z ≠ x := fun he => hx₀ (he ▸ hz)
      rw [ValEnv.set_ne _ _ this]
      exact hi.bfresh z hz
    ofresh := fun z hz hz' => by
      by_cases hzx : z = x
      · subst hzx; exact hx' hz'
      · rw [ValEnv.set_ne _ _ hzx] at hz; exact hi.ofresh z hz hz'
    r1 := fun z v hz h => by
      by_cases hzx : z = x
      · subst hzx
        simp only [ValEnv.set_same, Option.some.injEq] at h ⊢
        subst h
        exact ⟨r', rfl, hrr⟩
      · rw [ValEnv.set_ne _ _ hzx] at h ⊢
        exact hi.r1 z v hz h
    tflag := fun t p f h => by
      obtain ⟨b, h1, h2, h3⟩ := hi.tflag t p f h
      have htx : t ≠ x := hne (hi.tdom t p f h).2.1
      refine ⟨b, by rw [ValEnv.set_ne _ _ (hfx t p f h)]; exact h1, fun hb => ?_, fun hb => ?_⟩
      · rw [ValEnv.set_ne _ _ htx, tokenObj_set_ne _ htx]; exact h2 hb
      · rw [ValEnv.set_ne _ _ htx]; exact h3 hb
    tctor := fun t p f h => by
      rw [tokenObj_set_ne _ (hne (hi.tdom t p f h).2.1)]; exact hi.tctor t p f h
    treset := fun t p f h => by
      rw [ValEnv.set_ne _ _ (hne (hpv t p f h)), tokenObj_set_ne _ (hne (hi.tdom t p f h).2.1)]
      exact hi.treset t p f h
    tdom := fun t p f h => by
      obtain ⟨h1, h2, h3, h4⟩ := hi.tdom t p f h
      refine ⟨h1, ?_, ?_, h4⟩
      · rw [ValEnv.set_ne _ _ (hne h2)]; exact h2
      · rw [ValEnv.set_ne _ _ (hfx t p f h)]; exact h3
    piO := fun y v i q h h1 h2 => by
      by_cases hyx : y = x
      · grind [ValEnv.set_same, Option.some.injEq, ValEnv.set_ne]
      · rw [ValEnv.set_ne _ _ hyx] at h1
        obtain ⟨qv, hq, hg⟩ := hi.piO y v i q h h1 h2
        exact ⟨qv, by rw [ValEnv.set_ne _ _ (hne (by rw [hq]; rfl))]; exact hq, hg⟩
    piU := fun y v i q h h1 h2 => by
      by_cases hyx : y = x
      · grind [ValEnv.set_same, Option.some.injEq, ValEnv.set_ne]
      · rw [ValEnv.set_ne _ _ hyx] at h1
        obtain ⟨qv, hq, hg⟩ := hi.piU y v i q h h1 h2
        exact ⟨qv, by rw [ValEnv.set_ne _ _ (hne (by rw [hq]; rfl))]; exact hq, hg⟩
    piS := fun y v n off q h h1 h2 => by
      by_cases hyx : y = x
      · grind [ValEnv.set_same, Option.some.injEq, ValEnv.set_ne]
      · rw [ValEnv.set_ne _ _ hyx] at h1
        obtain ⟨qv, t, hq, hg⟩ := hi.piS y v n off q h h1 h2
        exact ⟨qv, t, by rw [ValEnv.set_ne _ _ (hne (by rw [hq]; rfl))]; exact hq, hg⟩
    opi := fun y i q h h1 h2 => by
      by_cases hyx : y = x
      · subst hyx; exact hop' i q h h2
      · rw [ValEnv.set_ne _ _ hyx] at h1; exact hi.opi y i q h h1 h2 }

theorem ImpureInv.fx
    {c₀ c' : Code .impure} (hi : ImpureInv L R OP T K ps J J' ρ ρ' c₀ c')
    {x : FVarId} (hx : x ∈ Code.binders c')
    : ∀ t p f, T t = some (p, f) → f ≠ x := fun t p f h hf =>
  (hi.tdom t p f h).2.2.2 (hf ▸ hx)

/-- Extend `ImpureInv` by binding fresh parameters to the same values in the input and output. -/
theorem ImpureInv.bindAll {k₀ k' : Code .impure}
    : ∀ (qs : List (Param .impure)) (vs : List Val) {ρ ρ' : ValEnv},
      ImpureInv L R OP T K ps J J' ρ ρ' k₀ k' → (qs.map (·.fvarId)).Nodup
        → (∀ q ∈ qs,
          ρ q.fvarId = none ∧ (∀ t p f, T t = some (p, f) → f ≠ q.fvarId)
            ∧ q.fvarId ∉ Code.binders k₀ ∧ q.fvarId ∉ Code.binders k' ∧ L q.fvarId = none)
        → ImpureInv L R OP T K ps J J' (ρ.bindAll qs vs) (ρ'.bindAll qs vs) k₀ k'
  | [], _, _, _, hi, _, _ => by simpa using hi
  | _ :: _, [], _, _, hi, _, _ => by simpa using hi
  | q :: qs, v :: vs, ρ, ρ', hi, hnd, hq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq q List.mem_cons_self
    have hi' :=
      hi.bind (x := q.fvarId) (r := v) (.refl _ _)
        (fun _ h => by rw [h5] at h; cases h)
        h1 h2 h3 h4
        (fun _ _ _ h => by rw [h5] at h; cases h)
        (fun _ _ _ h => by rw [h5] at h; cases h)
        (fun _ _ _ _ h => by rw [h5] at h; cases h)
        (fun _ _ _ h => by rw [h5] at h; cases h)
    refine ImpureInv.bindAll qs vs hi' hnd.2 fun q' hq' => ?_
    obtain ⟨g1, g2, g3, g4, g5⟩ := hq q' (List.mem_cons_of_mem _ hq')
    have hne : q'.fvarId ≠ q.fvarId := fun he => hnd.1 (he ▸ List.mem_map_of_mem hq')
    exact ⟨by rw [ValEnv.set_ne _ _ hne]; exact g1, g2, g3, g4, g5⟩

/--
Step `ImpureInv` across an in-place scalar or USize update (`uset`/`sset`) on `x`, updating `x` to
`xv'` in the input and `wv'` in the output where pending sets at the head of `k₀` complete `wv'`
to `xv'`.
-/
theorem ImpureInv.setVar
    {c₀ c' k₀ k' : Code .impure} (hi : ImpureInv L R OP T K ps J J' ρ ρ' c₀ c')
    {x : FVarId} {xv xv' wv' : Val} (hx : ρ x = some xv) (hxR : x ∉ R) (hxO : x ∉ OP)
    (hxps : x ∉ ps) (hpx : PendRel (Code.setsAfterW x k₀) xv' wv')
    (hwin : ∀ z, z ≠ x → Code.setsAfterW z c₀ = ([], []))
    (htok : Code.TokOk R OP K k₀) (hsets : Code.SetsUnprojected ps k₀) (hlets : Code.LetsIn L k₀)
    (hcov : Code.ReuseCoveredW k₀)
    (hobj : ∀ i, xv'.getObj? i = xv.getObj? i := by exact fun _ => rfl)
    (hnsc : ∀ sv, xv ≠ .scalar sv := by exact fun _ h => nomatch h)
    (hb₀ : Code.binders k₀ = Code.binders c₀ := by rfl)
    (hb' : Code.binders k' = Code.binders c' := by rfl)
    (hrs : Code.resetVars k₀ = Code.resetVars c₀ := by rfl)
    (hop : Code.oprojVars k₀ = Code.oprojVars c₀ := by rfl)
    (hlj : ∀ j, Code.LJ k₀ j → Code.LJ c₀ j := by exact fun _ h => h)
    : ImpureInv L R OP T K ps J J' (ρ.set x xv') (ρ'.set x wv') k₀ k' := by
  have hxs : (ρ x).isSome := by rw [hx]; rfl
  have hne : ∀ {y}, ρ y = none → y ≠ x := fun hy he => by rw [he, hx] at hy; cases hy
  exact { hi with
    tok := htok
    sets := hsets
    pscope := fun y v q h1 h2 => by
      by_cases hyx : y = x
      · subst hyx; exact hi.pscope y xv q hx h2
      · rw [ValEnv.set_ne _ _ hyx] at h1; exact hi.pscope y v q h1 h2
    lets := hlets
    cov := hcov
    ndi := hb₀ ▸ hi.ndi
    nd := hb' ▸ hi.nd
    bsub := fun z hz => hb' ▸ hi.bsub z (hb₀ ▸ hz)
    rsub := fun z hz => hi.rsub z (hrs ▸ hz)
    osub := fun z hz => hi.osub z (hop ▸ hz)
    bfresh := fun z hz => by
      have h0 := hi.bfresh z (hb₀ ▸ hz)
      rw [ValEnv.set_ne _ _ (hne h0)]
      exact h0
    ofresh := fun z hz hz' => by
      by_cases hzx : z = x
      · subst hzx; exact hi.ofresh z hxs (hb' ▸ hz')
      · rw [ValEnv.set_ne _ _ hzx] at hz; exact hi.ofresh z hz (hb' ▸ hz')
    jfresh := fun j t vs h hj => hi.jfresh j t vs h (hb' ▸ hj)
    r1 := fun z v hz h => by
      by_cases hzx : z = x
      · subst hzx
        simp only [ValEnv.set_same, Option.some.injEq] at h ⊢
        subst h
        exact ⟨wv', rfl, hpx⟩
      · rw [ValEnv.set_ne _ _ hzx] at h ⊢
        exact ⟨v, hi.r1_eq (hwin z hzx) hz h, .refl _ _⟩
    rJ := fun j t vs hl h => hi.rJ j t vs (hlj j hl) h
    tflag := fun t p f h => by
      obtain ⟨b, h1, h2, h3⟩ := hi.tflag t p f h
      obtain ⟨g1, -, g3, -⟩ := hi.tdom t p f h
      have htx : t ≠ x := fun he => hxR (he ▸ g1)
      refine ⟨b, by rw [ValEnv.set_ne _ _ (hne g3)]; exact h1, fun hb => ?_, fun hb => ?_⟩
      · rw [ValEnv.set_ne _ _ htx, tokenObj_set_ne _ htx]; exact h2 hb
      · rw [ValEnv.set_ne _ _ htx]; exact h3 hb
    tctor := fun t p f h => by
      rw [tokenObj_set_ne _ fun (he : t = x) => hxR (he ▸ (hi.tdom t p f h).1)]
      exact hi.tctor t p f h
    treset := fun t p f h => by
      rw [tokenObj_set_ne _ fun (he : t = x) => hxR (he ▸ (hi.tdom t p f h).1)]
      have hpx : p ≠ x := by
        rintro rfl
        obtain ⟨n, hh, hL⟩ := hi.tlet t p f h
        obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.1 (hi.tdom t p f h).2.1
        exact hxps (hi.pscope t tv p htv (by rw [hL]; rfl))
      rw [ValEnv.set_ne _ _ hpx]
      exact hi.treset t p f h
    tdom := fun t p f h => by
      obtain ⟨h1, h2, h3, h4⟩ := hi.tdom t p f h
      refine ⟨h1, ?_, ?_, fun hf => h4 (hb' ▸ hf)⟩
      · by_cases htx : t = x
        · subst htx; simp
        · rw [ValEnv.set_ne _ _ htx]; exact h2
      · rw [ValEnv.set_ne _ _ (hne h3)]; exact h3
    piO := fun y v i q h h1 h2 => by
      by_cases hyx : y = x
      · subst hyx; exact absurd (hi.opi y i q h hxs h2) hxO
      · rw [ValEnv.set_ne _ _ hyx] at h1
        obtain ⟨qv, hq, hg⟩ := hi.piO y v i q h h1 h2
        by_cases hqx : q = x
        · subst hqx
          rw [hx] at hq
          cases hq
          exact ⟨xv', by simp, by rw [hobj]; exact hg⟩
        · exact ⟨qv, by rw [ValEnv.set_ne _ _ hqx]; exact hq, hg⟩
    piU := fun y v i q h h1 h2 => by
      by_cases hyx : y = x
      · subst hyx
        obtain ⟨qv, -, hg⟩ := hi.piU y xv i q h hx h2
        obtain ⟨sv, rfl⟩ := getUSize?_scalar hg
        exact absurd rfl (hnsc sv)
      · rw [ValEnv.set_ne _ _ hyx] at h1
        obtain ⟨qv, hq, hg⟩ := hi.piU y v i q h h1 h2
        have hqx : q ≠ x := by rintro rfl; exact hxps (hi.pscope y v q h1 (by rw [h2]; rfl))
        exact ⟨qv, by rw [ValEnv.set_ne _ _ hqx]; exact hq, hg⟩
    piS := fun y v n off q h h1 h2 => by
      by_cases hyx : y = x
      · subst hyx
        obtain ⟨qv, t, -, hg⟩ := hi.piS y xv n off q h hx h2
        obtain ⟨sv, rfl⟩ := getScalar?_scalar hg
        exact absurd rfl (hnsc sv)
      · rw [ValEnv.set_ne _ _ hyx] at h1
        obtain ⟨qv, t, hq, hg⟩ := hi.piS y v n off q h h1 h2
        have hqx : q ≠ x := by rintro rfl; exact hxps (hi.pscope y v q h1 (by rw [h2]; rfl))
        exact ⟨qv, t, by rw [ValEnv.set_ne _ _ hqx]; exact hq, hg⟩
    opi := fun y i q h h1 h2 => by
      by_cases hyx : y = x
      · subst hyx; exact hi.opi y i q h hxs h2
      · rw [ValEnv.set_ne _ _ hyx] at h1; exact hi.opi y i q h h1 h2 }

end

end Lean.Compiler.LCNF.ERSpec
