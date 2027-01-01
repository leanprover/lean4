module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedCases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Consume
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Typed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Conv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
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

/-!
The suffix in front of a `reset` in the typing proof of the output of `expandResetReuse`:
projections (including `oproj`) and `inc`s of projections of the reset object whose count drops by
one in the output. The output context `Γo` tracks each erased variable `z` with its recorded
`(check, persistent)` flags and one fewer reference than in the input (`RelP`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

/-! ## Erased increments and the two-context invariant -/

/-- The entry after an `inc` by one. -/
def incI (i : VarInfo) : VarInfo :=
  match i.mode with
  | .obj k _ b => { i with mode := .obj (k + 1) false b }
  | _ => i

@[simp]
theorem incI_ty (i : VarInfo) : (incI i).ty = i.ty := by
  rcases i with ⟨m, _, _⟩; cases m <;> rfl

@[simp]
theorem incI_ctor (i : VarInfo) : (incI i).ctor? = i.ctor? := by
  rcases i with ⟨m, _, _⟩; cases m <;> rfl

@[simp]
theorem incI_isObj (i : VarInfo) : (incI i).IsObj = i.IsObj := by
  simp [VarInfo.IsObj]

@[simp]
theorem incI_isPtr (i : VarInfo) : (incI i).IsPtr = i.IsPtr := by
  simp [VarInfo.IsPtr]

/-- The `inc` flags `(chk, pe)` are valid for an entry `i`. -/
def IncFlagOk (chk pe : Bool) (i : VarInfo) : Prop :=
  i.IsObj ∧ i.mode ≠ .token ∧ (pe = true → i.mode = .persistent ∨ i.mode = .nonref)
    ∧ (chk = false → i.IsPtr) ∧ (i.mode = .nonref → chk = true)

theorem IncFlagOk.incI {chk pe : Bool} {i : VarInfo} (h : IncFlagOk chk pe i)
    : IncFlagOk chk pe (incI i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simpa using h1, ?_, ?_, by simpa using h4, ?_⟩ <;>
    (rcases i with ⟨m, ty, c⟩; cases m <;> simp_all [ERSpec.incI])

theorem dropPt_trans {o₁ o₂ o₃ : Option VarInfo} (h₁ : DropPt o₁ o₂) (h₂ : DropPt o₂ o₃)
    : DropPt o₁ o₃ :=
  dt_trans (Γ₁ := fun _ : FVarId => o₁) (Γ₂ := fun _ => o₂) (Γ₃ := fun _ => o₃)
    (fun _ => h₁) (fun _ => h₂) ⟨.anonymous⟩

theorem isLive_of_notTok {i : VarInfo} (h : i.mode ≠ .token) : i.IsLive := by
  rcases i with ⟨m, _, _⟩; cases m <;> simp_all [VarInfo.IsLive]

/-- `E` with the erased `inc` flags of `z`. -/
def pset (E : FVarId → Option (Bool × Bool)) (z : FVarId) (fl : Bool × Bool)
    : FVarId → Option (Bool × Bool) :=
  fun y => if y = z then some fl else E y

/--
Relates the input context `Γ` and output context `Γo` across the suffix before a `reset`, where `E`
records the variables whose final `inc` has been decremented by one along with its `(check,
persistent)` flags.
-/
structure RelP
    (TT : TTMap) (fs : List FVarId) (E : FVarId → Option (Bool × Bool))
    (Γ Γo : RcCtx) (c₀ c' : Code .impure)
    : Prop where
  wf : Γo.WF
  notTok : ∀ y i, Γo y = some i → i.mode ≠ .token
  fresh : ∀ x ∈ Code.binders c', Γo x = none
  noB : ∀ z, (E z).isSome → z ∉ Code.binders c₀
  noneE : ∀ y, E y = none → DropPt (Γo y) (oΓ TT fs Γ y)
  someE : ∀ y ch pe, E y = some (ch, pe) →
    ∃ j, Γo y = some j ∧ IncFlagOk ch pe j ∧ DropPt (some (incI j)) (oΓ TT fs Γ y)

section
variable
  {L : LetVals} {rs ns fs : List FVarId} {TT : TTMap} {ρ : FVarId → Option FVarId} {J : RcJCtx}
  {J' : RcJCtxTok} {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {Γ Γ₀ Γo : RcCtx}
  {x p : FVarId} {n : Nat}
  {h : Purity.impure = Purity.impure} {k k' c' c₀ : Code .impure}
  {E : FVarId → Option (Bool × Bool)} {decl : LetDecl .impure}

theorem RcTypedH.typed {c : Code .impure} (h : RcTypedH S rt rl? J Γ c)
    : RcTyped S rt rl? J Γ c := by
  cases h <;>
    (first | exact .unreach | exact .deadEnd ‹_› | exact .deadEndLetValues ‹_› ‹_› ‹_› ‹_› ‹_›
           | apply RcTyped.let_ | apply RcTyped.letValues | apply RcTyped.jp ‹_›
           | apply RcTyped.jmp | apply RcTyped.cases | apply RcTyped.ret
           | apply RcTyped.returnValues | apply RcTyped.inc
           | apply RcTyped.dec | apply RcTyped.uset | apply RcTyped.sset) <;> assumption

theorem xdt_trans {X₁ X₂ X₃ : TokCtx} (h₁ : X₁.DropsTo X₂) (h₂ : X₂.DropsTo X₃)
    : X₁.DropsTo X₃ := by
  refine ⟨
    fun t ti h => ?_,
    fun y f h => h₁.2.1 y f (h₂.2.1 y f h),
    fun y b h => h₁.2.2.1 y b (h₂.2.2.1 y b h),
    fun y h => h₁.2.2.2 y (h₂.2.2.2 y h)
  ⟩
  obtain ⟨ti₂, h2, l2⟩ := h₂.1 t ti h
  obtain ⟨ti₁, h1, l1⟩ := h₁.1 t ti₂ h2
  exact ⟨ti₁, h1, l2.1.trans l1.1, l2.2.1.trans l1.2.1, fun j hj => l2.2.2 j (l1.2.2 j hj)⟩

theorem set_set_ctx (Γ : RcCtx) (x : FVarId) (o o' : Option VarInfo)
    : (Γ.set x o).set x o' = Γ.set x o' := by
  funext y; by_cases e : y = x <;> simp [RcCtx.set, e]

/-- A projection binds a variable and changes nothing else. -/
theorem letTyped_proj
    {Γ' : RcCtx} {ty : Expr} {v : LetValue .impure} (h : LetTyped S Γ x ty v Γ')
    (hv : (∃ i y h, v = .oproj i y h) ∨ (∃ i y h, v = .uproj i y h)
      ∨ ∃ n off y h, v = .sproj n off y h)
    : ∀ y, y ≠ x → Γ' y = Γ y := by
  intro y hy
  rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h
    <;> simp [RcCtx.bind, RcCtx.set, hy]

theorem proj_nr
    {v : LetValue .impure}
    (hv : (∃ i y h, v = .oproj i y h) ∨ (∃ i y h, v = .uproj i y h)
      ∨ ∃ n off y h, v = .sproj n off y h)
    : (∀ n p h, v ≠ .reset n p h) ∧ ∀ y info u xs h, v ≠ .reuse y info u xs h := by
  grind

theorem RelP.drop
    (hR : RelP TT fs E Γ Γo c₀ c') (hi : Inv L rs ns fs TT ρ J J' Γ c₀ c') (hd : Γ.DropsTo Γ₀)
    : RelP TT fs E Γ₀ Γo c₀ c' := by
  have hF : FlagOf TT Γ₀ = FlagOf TT Γ := flagOf_congr fun t => (dt_tok hd t).symm
  have hcd := cΓ_dropsTo (rs := fs) hd hi.hF
  refine {
    hR with
    noneE := fun y hy => by
      simp only [oΓ, hF]
      exact dropPt_trans (hR.noneE y hy) (dropsTo_iff.1 hcd y)
    someE := fun y ch pe hy => by
      obtain ⟨j, hj, hfl, hdp⟩ := hR.someE y ch pe hy
      simp only [oΓ, hF]
      exact ⟨j, hj, hfl, dropPt_trans hdp (dropsTo_iff.1 hcd y)⟩
  }

theorem RelP.nonPtr (hR : RelP TT fs E Γ Γo c₀ c') {y : FVarId} (h : Γ.NonPtr y) : Γo.NonPtr y := by
  obtain ⟨j', hj', hm', ho', hi'⟩ := cΓ_nonPtr (F := FlagOf TT Γ) (rs := fs) h
  cases hEy : E y with
  | none =>
    have hd := hR.noneE y hEy
    rw [oΓ, hj'] at hd
    cases hgy : Γo y with
    | none => rw [hgy] at hd; cases hd
    | some j =>
      rw [hgy] at hd
      obtain ⟨hty, -, hmd⟩ := hd
      have hjm : j.mode = .nonref := by rcases j with ⟨m, _, _⟩; cases m <;> simp_all
      exact ⟨j, hgy, hjm, hty ▸ ho', hty ▸ hi'⟩
  | some fl =>
    obtain ⟨ch, pe⟩ := fl
    obtain ⟨j, hgy, -, hd⟩ := hR.someE y ch pe hEy
    rw [oΓ, hj'] at hd
    obtain ⟨hty, -, hmd⟩ := hd
    have hjm : j.mode = .nonref := by rcases j with ⟨m, _, _⟩; cases m <;> simp_all [incI]
    exact ⟨j, hgy, hjm, by simpa [hty] using ho', by simpa [hty] using hi'⟩

theorem RelP.live_of_in
    (hR : RelP TT fs E Γ Γo c₀ c') {q : FVarId} {jq' : VarInfo}
    (hq : oΓ TT fs Γ q = some jq') (_ : jq'.IsLive) (hig : ¬ IsIgnoredTy jq'.ty)
    : ∃ jq, Γo q = some jq ∧ jq.IsLive ∧ ¬ IsIgnoredTy jq.ty := by
  cases hEq : E q with
  | none =>
    have hd := hR.noneE q hEq
    rw [hq] at hd
    cases hgq : Γo q with
    | none => rw [hgq] at hd; cases hd
    | some jq =>
      rw [hgq] at hd
      obtain ⟨hty, -, -⟩ := hd
      exact ⟨jq, rfl, isLive_of_notTok (hR.notTok q jq hgq), hty ▸ hig⟩
  | some fl =>
    obtain ⟨ch, pe⟩ := fl
    obtain ⟨jq, hgq, -, hd⟩ := hR.someE q ch pe hEq
    rw [hq] at hd
    obtain ⟨hty, -, -⟩ := hd
    exact ⟨jq, hgq, isLive_of_notTok (hR.notTok q jq hgq), by simpa [hty] using hig⟩

/-- Weakens `Γo` at a single non-erased variable `x` to match `oΓ TT fs Γ x`. -/
theorem RelP.weakenVar
    (hR : RelP TT fs E Γ Γo c₀ c') (hwf : Γ.WF) {j₀ : VarInfo}
    (hxE : E x = none) (hx : oΓ TT fs Γ x = some j₀)
    : Γo.DropsTo (Γo.set x (some j₀)) ∧ (Γo.set x (some j₀)).WF
      ∧ ∀ y i, (Γo.set x (some j₀)) y = some i → i.mode ≠ .token := by
  have hd : Γo.DropsTo (Γo.set x (some j₀)) := fun y => by
    by_cases e : y = x
    · subst e; rw [RcCtx.set_same]; have := hR.noneE y hxE; rwa [hx] at this
    · rw [RcCtx.set_ne _ _ e]; exact dropPt_refl _
  have hnt0 : j₀.mode ≠ .token := cΓ_notTok hx
  have hnt : ∀ y i, (Γo.set x (some j₀)) y = some i → i.mode ≠ .token := fun y i hy => by
    by_cases e : y = x
    · subst e; simp only [RcCtx.set_same, Option.some.injEq] at hy; exact hy ▸ hnt0
    · rw [RcCtx.set_ne _ _ e] at hy; exact hR.notTok y i hy
  have hlive : ∀ q jq, Γo q = some jq → jq.IsLive → ¬ IsIgnoredTy jq.ty →
      ∃ jq', (Γo.set x (some j₀)) q = some jq' ∧ jq'.IsLive ∧ ¬ IsIgnoredTy jq'.ty := by
    intro q jq hq hl hig
    by_cases e : q = x
    · subst e
      have hdx := hR.noneE q hxE
      rw [hq, hx] at hdx
      exact ⟨j₀, RcCtx.set_same .., isLive_of_notTok hnt0, hdx.1.symm ▸ hig⟩
    · exact ⟨jq, by rw [RcCtx.set_ne _ _ e]; exact hq, hl, hig⟩
  have hwf1 : (Γo.set x (some j₀)).WF := by
    intro y i n' e' ps hy hm q hq
    by_cases eyx : y = x
    · subst eyx
      simp only [RcCtx.set_same, Option.some.injEq] at hy
      subst hy
      obtain ⟨jq', hq', hql, hqi⟩ := cΓ_wf hwf y j₀ n' e' ps hx hm q hq
      obtain ⟨jq, hgq, hjl, hji⟩ := hR.live_of_in hq' hql hqi
      exact hlive q jq hgq hjl hji
    · rw [RcCtx.set_ne _ _ eyx] at hy
      obtain ⟨jq, hgq, hjl, hji⟩ := hR.wf y i n' e' ps hy hm q hq
      exact hlive q jq hgq hjl hji
  exact ⟨hd, hwf1, hnt⟩

/--
The goal of the typing proof in front of a `reset`, parameterized by the output context `Γo`
related to `Γ` via `RelP`.
-/
def GoalP
    (S : Sigs) (rt : Expr) (rl? : Option ResultLayout) (L : LetVals) (rs ns fs : List FVarId)
    (TT : TTMap) (ρ : FVarId → Option FVarId) (J : RcJCtx) (J' : RcJCtxTok)
    (E : FVarId → Option (Bool × Bool)) (c₀ c' : Code .impure)
    : Prop :=
  ∀ Γ Γo,
    Inv L rs ns fs TT ρ J J' Γ c₀ c' → RcTyped S rt rl? J Γ c₀ → RelP TT fs E Γ Γo c₀ c'
      → RcTypedTok S rt rl? J' Γo (cX L ρ TT Γ) c'

theorem RelP.isSome_of_in
    (hR : RelP TT fs E Γ Γo c₀ c') {y : FVarId} (h : (oΓ TT fs Γ y).isSome)
    : (Γo y).isSome := by
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 h
  cases hEy : E y with
  | none =>
    have hd := hR.noneE y hEy
    rw [hj'] at hd
    cases hgy : Γo y with
    | none => rw [hgy] at hd; cases hd
    | some _ => rfl
  | some fl =>
    obtain ⟨ch, pe⟩ := fl
    obtain ⟨j, hgy, -⟩ := hR.someE y ch pe hEy
    simp [hgy]

/-- Helper for extracting an entry in `Γo` from a ref or non-pointer entry in `Γ`. -/
theorem RelP.entry_of_ref
    (hR : RelP TT fs E Γ Γo c₀ c') {y : FVarId} {iy : VarInfo}
    (hy : Γ y = some iy) (hr : iy.IsRef)
    : ∃ jy, Γo y = some jy ∧ jy.ty = iy.ty ∧ (jy.IsRef ∨ (jy.mode = .nonref ∧ iy.ty.isPossibleRef = true)) := by
  have hnt : iy.mode.isTok = false := isTok_of_ref hr
  have ho : oΓ TT fs Γ y = some (fgt fs y iy) := cΓ_some hy hnt
  have extract : ∀ (j : VarInfo), DropPt (some j) (some (fgt fs y iy)) →
      j.ty = iy.ty ∧ (j.IsRef ∨ (j.mode = .nonref ∧ iy.ty.isPossibleRef = true)) := by
    intro j hd
    obtain ⟨hty, -, hmd⟩ := hd
    simp only [fgt_ty, fgt_mode] at hty hmd
    refine ⟨hty.symm, ?_⟩
    rcases j with ⟨jm, jty, jc⟩
    rcases iy with ⟨im, ity, ic⟩
    simp only [VarInfo.IsRef] at hr hty hmd ⊢
    cases jm <;> cases im <;> simp_all
  cases hEy : E y with
  | none =>
    have hd := hR.noneE y hEy
    rw [ho] at hd
    cases hgy : Γo y with
    | none => rw [hgy] at hd; cases hd
    | some jy => rw [hgy] at hd; exact ⟨jy, rfl, extract jy hd⟩
  | some fl =>
    obtain ⟨ch, pe⟩ := fl
    obtain ⟨jy, hgy, -, hd⟩ := hR.someE y ch pe hEy
    rw [ho] at hd
    obtain ⟨hty, hcase⟩ := extract (incI jy) hd
    refine ⟨jy, hgy, by simpa using hty, ?_⟩
    rcases jy with ⟨jm, jty, jc⟩
    cases jm <;> simp_all [incI, VarInfo.IsRef]

theorem RelP.entry_of_refOrNonPtr
    (hR : RelP TT fs E Γ Γo c₀ c') {y : FVarId} {iy : VarInfo}
    (hy : Γ y = some iy) (hr : iy.IsRef ∨ iy.NonPtr)
    : ∃ jy, Γo y = some jy ∧ (jy.IsRef ∨ jy.NonPtr) := by
  rcases hr with hr | hn
  · obtain ⟨jy, hgy, hty, hr' | ⟨hm, hpr⟩⟩ := hR.entry_of_ref hy hr
    · exact ⟨jy, hgy, .inl hr'⟩
    · exact ⟨jy, hgy, .inr ⟨hm, hty ▸ isObjTy_of_possibleRef hpr, hty ▸ not_ignored_of_possibleRef hpr⟩⟩
  · obtain ⟨jy, hgy, hm, ho, hi⟩ := hR.nonPtr ⟨iy, hy, hn⟩
    exact ⟨jy, hgy, .inr ⟨hm, ho, hi⟩⟩

theorem walk_proj
    (hv : (∃ i y h, decl.value = .oproj i y h) ∨ (∃ i y h, decl.value = .uproj i y h)
      ∨ ∃ n off y h, decl.value = .sproj n off y h)
    (ih : GoalP S rt rl? L rs ns fs TT ρ J J' E k k')
    : GoalP S rt rl? L rs ns fs TT ρ J J' E (.let decl k) (.let decl k') := by
  intro Γ Γo hi ht hR
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hR₀ := hR.drop hi hd
  refine .weaken (RcCtx.DropsTo.refl Γo) hR.wf (cX_dropsTo hd fun q t h => (hi.ri q t h).1) ?_
  cases hh with
  | deadEnd hde =>
    rcases hv with ⟨_, _, _, hdv⟩ | ⟨_, _, _, hdv⟩ | ⟨_, _, _, _, hdv⟩
    · exact .deadEnd (by rw [hdv] at hde ⊢; exact hR₀.nonPtr hde)
    · rw [hdv] at hde; exact hde.elim
    · rw [hdv] at hde; exact hde.elim
  | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
    obtain ⟨hnr, hnu'⟩ := proj_nr hv
    have hxb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
    have hxb' : decl.fvarId ∈ Code.binders (.let decl k') := by simp [Code.binders]
    have hxo : Γo decl.fvarId = none := hR₀.fresh decl.fvarId hxb'
    have hxE : E decl.fvarId = none := by
      cases e : E decl.fvarId with
      | none => rfl
      | some _ => exact absurd hxb (hR₀.noB _ (by simp [e]))
    have hxF : ¬ FlagOf TT Γ₀ decl.fvarId := hi₀.notFlag hxb'
    have hxrs : decl.fvarId ∉ rs := by
      have := hi₀.rsok.1; split at this; · exact absurd ‹_› (hnu' _ _ _ _ _)
      · exact this
    have htok : ∀ t, IsTok Γ'' t ↔ IsTok Γ₀ t := fun t =>
      ((dt_tok hd' t).symm).trans (letTyped_tok hlet hx hnr hnu' t)
    have hF : FlagOf TT Γ'' = FlagOf TT Γ₀ := flagOf_congr htok
    have hF' : ∀ y, FlagOf TT Γ₀ y → Γ' y = none := fun y hy => by
      by_cases e : y = decl.fvarId
      · subst e; exact absurd hy hxF
      · exact hlet.none_of_none (hi₀.hF y hy) e
    have hcd' := cΓ_dropsTo (rs := fs) hd' hF'
    have hinv := hi₀.letStep hx hlet hd' hwf hnr hnu'
    have finish : ∀ (m₀ : Mode), m₀.isTok = false →
        Γ' = Γ₀.bind decl.fvarId decl.type m₀ →
        LetTyped S Γo decl.fvarId decl.type decl.value (Γo.bind decl.fvarId decl.type m₀) →
        (Γo.bind decl.fvarId decl.type m₀).WF →
        RcTypedTok S rt rl? J' Γo (cX L ρ TT Γ₀) (.let decl k') := by
      intro m₀ hm₀ hΓ' hletO hwfO
      have hR'' : RelP TT fs E Γ'' (Γo.bind decl.fvarId decl.type m₀) k k' := {
        wf := hwfO
        notTok := fun y i hy => by
          by_cases e : y = decl.fvarId
          · subst e
            simp only [rcCtx_bind_same, Option.some.injEq] at hy
            subst hy
            intro h'
            split at h' <;> cases m₀ <;> simp_all [Mode.isTok]
          · rw [rcCtx_bind_ne _ _ _ _ e] at hy; exact hR₀.notTok y i hy
        fresh := fun x hx' => by
          have hne : x ≠ decl.fvarId := by
            have hnd := hi₀.nd; simp only [Code.binders, List.nodup_cons] at hnd
            rintro rfl; exact hnd.1 hx'
          rw [rcCtx_bind_ne _ _ _ _ hne]
          exact hR₀.fresh x (by simp [Code.binders, hx'])
        noB := fun z hz hm => hR₀.noB z hz (by simp [Code.binders, hm])
        noneE := fun y hy => by
          simp only [oΓ, hF]
          refine dropPt_trans ?_ (dropsTo_iff.1 hcd' y)
          by_cases e : y = decl.fvarId
          · subst e
            rw [hΓ', cΓ_bind hxF hm₀]
            have hnf : decl.fvarId ∉ fs := fun h => hxrs (hi₀.fsub _ h)
            simp only [hnf, false_and, ↓ reduceIte, rcCtx_bind_same]
            exact dropPt_refl _
          · rw [rcCtx_bind_ne _ _ _ _ e, hΓ', cΓ_bind hxF hm₀, rcCtx_bind_ne _ _ _ _ e]
            exact hR₀.noneE y hy
        someE := fun y ch pe hy => by
          have hne : y ≠ decl.fvarId := fun e => by rw [e, hxE] at hy; cases hy
          obtain ⟨j, hj, hfl, hdp⟩ := hR₀.someE y ch pe hy
          refine ⟨j, by rw [rcCtx_bind_ne _ _ _ _ hne]; exact hj, hfl, ?_⟩
          simp only [oΓ, hF]
          refine dropPt_trans ?_ (dropsTo_iff.1 hcd' y)
          rw [hΓ', cΓ_bind hxF hm₀, rcCtx_bind_ne _ _ _ _ hne]
          exact hdp
      }
      exact .let_ hxo (cX_toks_none fun ⟨i, h, _⟩ => by rw [hx] at h; cases h)
        hletO (RcCtx.DropsTo.refl _) hwfO
        (.weaken (RcCtx.DropsTo.refl _) hwfO (letX_dropsTo hi₀ hx hlet hd' hnr hnu')
          (ih Γ'' _ hinv hk hR''))
    rcases hv with ⟨idx, y, hh', hdv⟩ | ⟨idx, y, hh', hdv⟩ | ⟨n', off, y, hh', hdv⟩
    · have hlet1 := hlet; rw [hdv] at hlet1
      cases hlet1 with
      | oproj hty hy hr =>
        obtain ⟨jy, hjy, hty', hr' | ⟨hm, hpr⟩⟩ := hR₀.entry_of_ref hy hr
        · refine finish (.obj 0 false (some [y])) rfl rfl (by rw [hdv]; exact .oproj hty hjy hr') ?_
          intro w iw n'' e'' ps hw hmb q hq
          by_cases ew : w = decl.fvarId
          · subst ew
            simp only [rcCtx_bind_same, Option.some.injEq] at hw
            subst hw
            split at hmb
            · cases hmb
              simp only [List.mem_singleton] at hq
              subst hq
              have hpr := hi₀.cons.ref q _ hy hr
              have hne : q ≠ decl.fvarId := fun e => by rw [← e, hy] at hx; cases hx
              exact ⟨jy, by rw [rcCtx_bind_ne _ _ _ _ hne]; exact hjy,
                isLive_of_notTok (hR₀.notTok q jy hjy),
                hty' ▸ not_ignored_of_possibleRef hpr⟩
            · cases hmb
          · rw [rcCtx_bind_ne _ _ _ _ ew] at hw
            obtain ⟨jq, hq', hjl, hji⟩ := hR₀.wf w iw n'' e'' ps hw hmb q hq
            have hne : q ≠ decl.fvarId := fun e => by rw [e, hxo] at hq'; cases hq'
            exact ⟨jq, by rw [rcCtx_bind_ne _ _ _ _ hne]; exact hq', hjl, hji⟩
        · exact .deadEnd (by
            rw [hdv]
            exact ⟨jy, hjy, hm, hty' ▸ isObjTy_of_possibleRef hpr,
              hty' ▸ not_ignored_of_possibleRef hpr⟩)
    · have hlet1 := hlet; rw [hdv] at hlet1
      cases hlet1 with
      | uproj hty hy hr =>
        obtain ⟨jy, hjy, hr'⟩ := hR₀.entry_of_refOrNonPtr hy hr
        refine finish .nonref rfl rfl (by rw [hdv]; exact .uproj hty hjy hr') ?_
        exact wf_bind_fresh hR₀.wf hxo fun _ _ _ hmb => nomatch hmb
    · have hlet1 := hlet; rw [hdv] at hlet1
      cases hlet1 with
      | sproj hty hy hr =>
        obtain ⟨jy, hjy, hr'⟩ := hR₀.entry_of_refOrNonPtr hy hr
        refine finish .nonref rfl rfl (by rw [hdv]; exact .sproj hty hjy hr') ?_
        exact wf_bind_fresh hR₀.wf hxo fun _ _ _ hmb => nomatch hmb

theorem walk_keep
    {z : FVarId} {chk pe : Bool} {hh : Purity.impure = Purity.impure}
    (hzE : E z = none)
    (ih : GoalP S rt rl? L rs ns fs TT ρ J J' E k k')
    : GoalP S rt rl? L rs ns fs TT ρ J J' E (.inc z n chk pe k hh) (.inc z n chk pe k' hh) := by
  intro Γ Γo hi ht hR
  obtain ⟨Γ₀, hd, hw, hh₀⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hR₀ := hR.drop hi hd
  cases hh₀ with
  | @inc _ _ _ _ _ _ i m hz hm hpers hchk hobj hn hk =>
    obtain ⟨hnt, hmt, hmn⟩ := incMode_props hm
    have htok := setMode_tok hz (hmt.trans hnt.symm)
    have hF : FlagOf TT (Γ₀.set z (some { i with mode := m })) = FlagOf TT Γ₀ := flagOf_congr htok
    have hX : cX L ρ TT (Γ₀.set z (some { i with mode := m })) = cX L ρ TT Γ₀ :=
      cX_congr (setMode_dom hz) htok (fun _ _ => rfl)
    have hzF : ¬ FlagOf TT Γ₀ z := fun e => by rw [hi₀.hF z e] at hz; cases hz
    have hoz : oΓ TT fs Γ₀ z = some (fgt fs z i) := cΓ_some hz hnt
    obtain ⟨hd1, hwf1, hnt1⟩ := hR₀.weakenVar hi₀.wf hzE hoz
    refine .weaken hd1 hwf1 (cX_dropsTo hd fun q t h => (hi.ri q t h).1) ?_
    let Γo₁ := Γo.set z (some (fgt fs z i))
    have hwf2 : (Γo₁.set z (some { fgt fs z i with mode := m })).WF :=
      wf_setMode hwf1 (RcCtx.set_same ..)
        (by
          rcases i with ⟨im, _, _⟩
          cases im <;> simp_all [VarInfo.IsLive])
        (fun n' e' ps hmb => by
          rcases i with ⟨im, _, _⟩
          cases im <;> simp_all)
    have hinv := hi₀.incStep (k' := k') rfl hz hm
    have hR₂ : RelP TT fs E (Γ₀.set z (some { i with mode := m }))
        (Γo₁.set z (some { fgt fs z i with mode := m })) k k' := {
      wf := hwf2
      notTok := fun y j hy => by
        by_cases e : y = z
        · subst e
          simp only [RcCtx.set_same, Option.some.injEq] at hy
          subst hy
          intro hm'
          dsimp only at hm'
          rw [hm'] at hmt
          simp [Mode.isTok] at hmt
        · rw [RcCtx.set_ne _ _ e] at hy; exact hnt1 y j hy
      fresh := fun x hx' => by
        have hne : x ≠ z := by rintro rfl; rw [(hi₀.fresh x hx').1] at hz; cases hz
        simp only [Γo₁, RcCtx.set_ne _ _ hne]
        exact hR₀.fresh x hx'
      noB := hR₀.noB
      noneE := fun y hy => by
        simp only [oΓ, hF]
        rw [cΓ_set hzF]
        by_cases e : y = z
        · subst e
          simp only [RcCtx.set_same, Option.bind_some, hmt, Bool.false_eq_true, ↓ reduceIte,
            fgt_setMode _ _ _ hmn]
          exact dropPt_refl _
        · simp only [Γo₁, RcCtx.set_ne _ _ e]
          exact hR₀.noneE y hy
      someE := fun y ch pe' hy => by
        have hne : y ≠ z := fun e => by rw [e, hzE] at hy; cases hy
        obtain ⟨j, hj, hfl, hdp⟩ := hR₀.someE y ch pe' hy
        refine ⟨j, by simp only [Γo₁, RcCtx.set_ne _ _ hne]; exact hj, hfl, ?_⟩
        simp only [oΓ, hF]
        rw [cΓ_set hzF, RcCtx.set_ne _ _ hne]
        exact hdp
    }
    have hres := ih _ _ hinv hk hR₂
    rw [hX] at hres
    refine .inc (RcCtx.set_same ..)
      (by simp only [fgt_mode, fgt_isObj]; revert hm; cases i.mode <;> exact id)
      (by simpa using hpers)
      (fun hc => isPtr_fgt hi₀.cons hi₀.fsub hz (hi₀.annot.1 hc) (hchk hc))
      (by simpa using hobj) hn hres

theorem walk_erase
    {z : FVarId} {chk pe : Bool} {hh : Purity.impure = Purity.impure}
    (hzE : E z = none)
    (ih : GoalP S rt rl? L rs ns fs TT ρ J J' (pset E z (chk, pe)) k k')
    : GoalP S rt rl? L rs ns fs TT ρ J J' E (.inc z n chk pe k hh)
      (if n = 1 then k' else .inc z (n - 1) chk pe k' hh) := by
  intro Γ Γo hi ht hR
  obtain ⟨Γ₀, hd, hw, hh₀⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hR₀ := hR.drop hi hd
  cases hh₀ with
  | @inc _ _ _ _ _ _ i m hz hm hpers hchk hobj hn hk =>
    obtain ⟨hnt, hmt, hmn⟩ := incMode_props hm
    have htok := setMode_tok hz (hmt.trans hnt.symm)
    have hF : FlagOf TT (Γ₀.set z (some { i with mode := m })) = FlagOf TT Γ₀ := flagOf_congr htok
    have hX : cX L ρ TT (Γ₀.set z (some { i with mode := m })) = cX L ρ TT Γ₀ :=
      cX_congr (setMode_dom hz) htok (fun _ _ => rfl)
    have hzF : ¬ FlagOf TT Γ₀ z := fun e => by rw [hi₀.hF z e] at hz; cases hz
    have hoz : oΓ TT fs Γ₀ z = some (fgt fs z i) := cΓ_some hz hnt
    obtain ⟨hd1, hwf1, hnt1⟩ := hR₀.weakenVar hi₀.wf hzE hoz
    refine .weaken hd1 hwf1 (cX_dropsTo hd fun q t h => (hi.ri q t h).1) ?_
    have hb' : Code.binders (if n = 1 then k' else Code.inc z (n - 1) chk pe k' hh)
        = Code.binders k' := by
      split <;> rfl
    have hinv := hi₀.incStep hb' hz hm
    have hfl0 : IncFlagOk chk pe (fgt fs z i) := ⟨
      by simpa using hobj,
      cΓ_notTok hoz,
      by simpa using hpers,
      fun hc => isPtr_fgt hi₀.cons hi₀.fsub hz (hi₀.annot.1 hc) (hchk hc),
      fun hnr => by rcases i with ⟨im, _, _⟩; simp only [fgt_mode] at hnr; subst hnr; exact hm.2.1
    ⟩
    have hznotB : z ∉ Code.binders k := fun hm' => by
      have := hi₀.bfresh z hm'; rw [hz] at this; cases this
    have hznotB' : z ∉ Code.binders k' := fun hm' => by
      have := (hi₀.fresh z (hb'.symm ▸ hm')).1; rw [hz] at this; cases this
    let Γo₁ := Γo.set z (some (fgt fs z i))
    split
    · rename_i hn1
      subst hn1
      have hinc : incI (fgt fs z i) = fgt fs z { i with mode := m } := by
        rw [fgt_setMode _ _ _ hmn]
        rcases i with ⟨im, ty, c⟩
        cases im <;> simp_all [incI, fgt_eq]
      have hR₁ : RelP TT fs (pset E z (chk, pe)) (Γ₀.set z (some { i with mode := m })) Γo₁ k k' := {
        wf := hwf1
        notTok := hnt1
        fresh := fun x hx' => by
          have hne : x ≠ z := fun e => hznotB' (e ▸ hx')
          simp only [Γo₁, RcCtx.set_ne _ _ hne]
          exact hR₀.fresh x (hb'.symm ▸ hx')
        noB := fun w hw' => by
          by_cases e : w = z
          · subst e; exact hznotB
          · simp only [pset, e, ↓ reduceIte] at hw'; exact hR₀.noB w hw'
        noneE := fun y hy => by
          have hne : y ≠ z := fun e => by simp [pset, e] at hy
          simp only [pset, hne, ↓ reduceIte] at hy
          simp only [oΓ, hF]
          rw [cΓ_set hzF]
          simp only [Γo₁, RcCtx.set_ne _ _ hne]
          exact hR₀.noneE y hy
        someE := fun y ch pe' hy => by
          simp only [pset] at hy
          split at hy
          · rename_i e
            subst e
            cases hy
            refine ⟨fgt fs y i, RcCtx.set_same .., hfl0, ?_⟩
            simp only [oΓ, hF]
            rw [cΓ_set hzF, RcCtx.set_same]
            simp only [Option.bind_some, hmt, Bool.false_eq_true, ↓ reduceIte, hinc]
            exact dropPt_refl _
          · rename_i hne
            obtain ⟨j, hj, hfl, hdp⟩ := hR₀.someE y ch pe' hy
            refine ⟨j, by simp only [Γo₁, RcCtx.set_ne _ _ hne]; exact hj, hfl, ?_⟩
            simp only [oΓ, hF]
            rw [cΓ_set hzF, RcCtx.set_ne _ _ hne]
            exact hdp
      }
      have hres := ih _ _ hinv hk hR₁
      rwa [hX] at hres
    · rename_i hn1
      let m' : Mode :=
        match i.mode with
        | .obj n' _ b => .obj (n' + (n - 1)) false b
        | .persistent => .persistent
        | .nonref => .nonref
        | .token => .token
      have hm' : match (fgt fs z i).mode with
          | .obj n' _ b => m' = .obj (n' + (n - 1)) false b
          | .persistent => m' = .persistent
          | .nonref => (fgt fs z i).IsObj ∧ chk = true ∧ m' = .nonref
          | .token => False := by
        simp only [fgt_mode, fgt_isObj, m']
        rcases i with ⟨im, ty, c⟩
        cases im <;> simp_all
      have hinc : incI { fgt fs z i with mode := m' } = fgt fs z { i with mode := m } := by
        rw [fgt_setMode _ _ _ hmn]
        rcases i with ⟨im, ty, c⟩
        cases im with
        | obj n' e' b' =>
          simp only [m', incI] at hm ⊢
          subst hm
          congr 1
          simp only [Mode.obj.injEq, and_true]
          omega
        | persistent => simp_all [m', incI]
        | nonref => simp_all [m', incI]
        | token => simp at hm
      have hfl1 : IncFlagOk chk pe { fgt fs z i with mode := m' } := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hfl0
        refine ⟨by unfold VarInfo.IsObj at h1 ⊢; exact h1, ?_, ?_,
          fun hc => by unfold VarInfo.IsPtr at h4 ⊢; exact h4 hc, ?_⟩ <;>
          (rcases i with ⟨im, _, _⟩; cases im <;> simp_all [m', fgt_mode])
      have hwf2 : (Γo₁.set z (some { fgt fs z i with mode := m' })).WF :=
        wf_setMode hwf1 (RcCtx.set_same ..)
          (by
            simp only [m']
            rcases i with ⟨im, _, _⟩
            cases im <;> simp_all [VarInfo.IsLive])
          (fun n' e' ps hmb => by
            simp only [fgt_mode, m'] at hmb ⊢
            rcases i with ⟨im, _, _⟩
            cases im <;> simp_all)
      have hR₂ : RelP TT fs (pset E z (chk, pe)) (Γ₀.set z (some { i with mode := m }))
          (Γo₁.set z (some { fgt fs z i with mode := m' })) k k' := {
        wf := hwf2
        notTok := fun y j hy => by
          by_cases e : y = z
          · subst e
            simp only [RcCtx.set_same, Option.some.injEq] at hy
            subst hy
            exact hfl1.2.1
          · rw [RcCtx.set_ne _ _ e] at hy; exact hnt1 y j hy
        fresh := fun x hx' => by
          have hne : x ≠ z := fun e => hznotB' (e ▸ hx')
          simp only [Γo₁, RcCtx.set_ne _ _ hne]
          exact hR₀.fresh x (hb'.symm ▸ hx')
        noB := fun w hw' => by
          by_cases e : w = z
          · subst e; exact hznotB
          · simp only [pset, e, ↓ reduceIte] at hw'; exact hR₀.noB w hw'
        noneE := fun y hy => by
          have hne : y ≠ z := fun e => by simp [pset, e] at hy
          simp only [pset, hne, ↓ reduceIte] at hy
          simp only [oΓ, hF]
          rw [cΓ_set hzF]
          simp only [Γo₁, RcCtx.set_ne _ _ hne]
          exact hR₀.noneE y hy
        someE := fun y ch pe' hy => by
          simp only [pset] at hy
          split at hy
          · rename_i e
            subst e
            cases hy
            refine ⟨{ fgt fs y i with mode := m' }, RcCtx.set_same .., hfl1, ?_⟩
            simp only [oΓ, hF]
            rw [cΓ_set hzF, RcCtx.set_same]
            simp only [Option.bind_some, hmt, Bool.false_eq_true, ↓ reduceIte, hinc]
            exact dropPt_refl _
          · rename_i hne
            obtain ⟨j, hj, hfl, hdp⟩ := hR₀.someE y ch pe' hy
            refine ⟨j, by simp only [Γo₁, RcCtx.set_ne _ _ hne]; exact hj, hfl, ?_⟩
            simp only [oΓ, hF]
            rw [cΓ_set hzF, RcCtx.set_ne _ _ hne]
            exact hdp
      }
      have hres := ih _ _ hinv hk hR₂
      rw [hX] at hres
      refine .inc (RcCtx.set_same ..) hm' (by simpa using hpers)
        (fun hc => isPtr_fgt hi₀.cons hi₀.fsub hz (hi₀.annot.1 hc) (hchk hc))
        (by simpa using hobj) (by omega) hres

theorem walk {out : Code .impure}
    : ∀ {suf suf' : List (CodeDecl .impure)} {zs : List (Nat × FVarId × Bool × Bool)},
      ESuf L p suf suf' zs
        → ∀ E : FVarId → Option (Bool × Bool),
          (∀ z, (E z).isSome → ∀ d ∈ suf, ∀ n' c' pe' hh, d ≠ .inc z n' c' pe' hh)
          → (∀ E',
              (∀ z ch pe, E' z = some (ch, pe) ↔ E z = some (ch, pe) ∨ ∃ i, (i, z, ch, pe) ∈ zs)
                → GoalP S rt rl? L rs ns fs TT ρ J J' E' (.let decl k) out)
            → GoalP S rt rl? L rs ns fs TT ρ J J' E (suf.foldr attachCodeDecl (.let decl k))
              (suf'.foldr attachCodeDecl out)
  | _, _, _, .nil, E, _, hc => hc E (fun _ _ _ => by simp)
  | _, _, _, @ESuf.proj _ _ d ds ds' zs hd hs, E, hno, hc => by
    cases d with
    | «let» decl' =>
      have hpv
          : (∃ i y h, decl'.value = .oproj i y h) ∨ (∃ i y h, decl'.value = .uproj i y h)
            ∨ ∃ n off y h, decl'.value = .sproj n off y h := by
        rcases decl' with ⟨x', bn', ty', v'⟩
        cases v' <;> simp only [IsProj] at hd <;> simp
      exact walk_proj hpv
        (walk hs E (fun z hz d' hd' => hno z hz d' (List.mem_cons_of_mem _ hd')) hc)
    | _ => exact hd.elim
  | _, _, _, @ESuf.keep _ _ z i h' n' c pe ds ds' zs _ hs, E, hno, hc => by
    have hzE : E z = none := by
      cases e : E z with
      | none => rfl
      | some _ => exact absurd rfl (hno z (by simp [e]) _ List.mem_cons_self n' c pe _)
    exact walk_keep hzE
      (walk hs E (fun w hw d' hd' => hno w hw d' (List.mem_cons_of_mem _ hd')) hc)
  | _, _, _, @ESuf.erase _ _ z i h' n' c pe ds ds' zs _ hno_z hs, E, hno, hc => by
    have hzE : E z = none := by
      cases e : E z with
      | none => rfl
      | some _ => exact absurd rfl (hno z (by simp [e]) _ List.mem_cons_self n' c pe _)
    have e
        : ((if n' == 1 then [] else [CodeDecl.inc z (n' - 1) c pe]) ++ ds').foldr
            attachCodeDecl out
          = if n' = 1 then
              ds'.foldr attachCodeDecl out
            else
              .inc z (n' - 1) c pe (ds'.foldr attachCodeDecl out) := by
      by_cases hn : n' = 1 <;> simp [hn, attachCodeDecl]
    show GoalP S rt rl? L rs ns fs TT ρ J J' E _ _
    rw [e]
    refine walk_erase hzE (walk hs (pset E z (c, pe)) ?_ fun E' h1 => hc E' ?_)
    · intro w hw d' hd'
      by_cases ew : w = z
      · subst ew; exact hno_z d' hd'
      · simp only [pset, ew, ↓ reduceIte] at hw
        exact hno w hw d' (List.mem_cons_of_mem _ hd')
    · intro w ch pe'
      rw [h1]
      by_cases ew : w = z
      · subst ew
        simp [pset, hzE]
        try grind
      · simp [pset, ew]
        try grind

end

end Lean.Compiler.LCNF.ERSpec
