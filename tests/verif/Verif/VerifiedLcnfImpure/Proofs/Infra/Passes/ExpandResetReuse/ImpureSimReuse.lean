module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSim
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSim
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureInv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSets
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Pass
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
import all Lean.Compiler.LCNF.Types
import all Lean.Expr

/-!
The `reuse` case of the Impure-level refinement proof of `expandResetReuse`. The cold path (a fresh
object with the self sets) reaches the value of the input after its self sets, and the hot path (the
reset object with its non-self fields updated) a value that differs from it only in the parts that
later sets write (`PendRel`). Both continue with the necessary sets.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem
open Sem.Impure

/-! ## The sets after a `reuse` -/

theorem collectF_sets
    {r : FVarId} {k k₀ : Code .impure} {sets : Array (CodeDecl .impure)}
    (h : collectF r k = (sets, k₀))
    : k = sets.toList.foldr attachCodeDecl k₀ ∧ ∀ d ∈ sets.toList, SetOn r d := by
  have h1 := (collectF_props r k).1
  rw [h, attachCodeDecls_eq_foldr] at h1
  exact ⟨h1.symm, collectF_setOn h⟩

/--
The sets on `r` at the start of sets on `r` followed by `k` are theirs followed by those of `k`.
-/
theorem setsAfterW_attach {r : FVarId} {k : Code .impure}
    : ∀ {ds : List (CodeDecl .impure)},
      (∀ d ∈ ds, SetOn r d)
        → Code.setsAfterW r (ds.foldr attachCodeDecl k)
          = (
            ds.filterMap ouslot ++ (Code.setsAfterW r k).1,
            ds.filterMap srange ++ (Code.setsAfterW r k).2
          )
  | [], _ => rfl
  | d :: ds, h => by
    have ih := setsAfterW_attach (k := k) fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hd := h d List.mem_cons_self
    cases d <;> simp only [SetOn] at hd <;> subst hd
      <;> simp [attachCodeDecl, Code.setsAfterW, ih, ouslot, srange] <;> rfl

/-- The facts of `Code.TokOk` about a set. -/
def SetTok (R OP : List FVarId) : CodeDecl .impure → Prop
  | .uset x _ y _ | .sset x _ _ y _ _ => x ∉ R ∧ y ∉ R ∧ x ∉ OP
  | _ => False

/-- The target of a `uset`/`sset` is not in `ps`. -/
def SetUnproj (ps : List FVarId) : CodeDecl .impure → Prop
  | .uset x .. | .sset x .. => x ∉ ps
  | _ => True

section
variable {k : Code .impure}

theorem attach_usets_props {R OP K ps : List FVarId} {L : LetVals}
    : ∀ ds : List (CodeDecl .impure),
      (∀ d ∈ ds, IsSet d)
        → (Code.TokOk R OP K (ds.foldr attachCodeDecl k)
            ↔ (∀ d ∈ ds, SetTok R OP d) ∧ Code.TokOk R OP K k)
          ∧ (Code.SetsUnprojected ps (ds.foldr attachCodeDecl k)
            ↔ (∀ d ∈ ds, SetUnproj ps d) ∧ Code.SetsUnprojected ps k)
          ∧ (Code.LetsIn L (ds.foldr attachCodeDecl k) ↔ Code.LetsIn L k)
          ∧ (Code.ReuseCoveredW (ds.foldr attachCodeDecl k) ↔ Code.ReuseCoveredW k)
          ∧ Code.binders (ds.foldr attachCodeDecl k) = Code.binders k
          ∧ Code.resetVars (ds.foldr attachCodeDecl k) = Code.resetVars k
          ∧ Code.oprojVars (ds.foldr attachCodeDecl k) = Code.oprojVars k
          ∧ (∀ j, Code.LJ (ds.foldr attachCodeDecl k) j ↔ Code.LJ k j)
  | [], _ => by simp
  | d :: ds, hs => by
    have ih :=
      attach_usets_props (R := R) (OP := OP) (K := K) (ps := ps) (L := L) ds fun d hd =>
        hs d (List.mem_cons_of_mem _ hd)
    have hd := hs d List.mem_cons_self
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    cases d <;> simp only [IsSet] at hd
    all_goals
      simp only [attachCodeDecl, Code.TokOk, Code.SetsUnprojected, Code.all_oset, Code.all_uset,
        Code.all_sset, Head.lift_oset, Head.lift_uset, Head.lift_sset, Head.LetsIn,
        Code.ReuseCoveredW, Code.binders, Code.resetVars, Code.oprojVars, Code.LJ, SetTok,
        SetUnproj, ih]
    all_goals simp only [false_and, true_and, and_assoc, implies_true, and_self, iff_self]

end

section
variable
  {sig : Sigs} {Δ : Env} {J : JEnv} {tr : Impure.Trace} {Q : Impure.Post} {r : FVarId} {k : Code .impure}

theorem impureWp_attach_sets
    : ∀ (ds : List (CodeDecl .impure)) (ρ : ValEnv) (v : Val),
      (∀ d ∈ ds, IsUS d ∧ SetOn r d) → (∀ d ∈ ds, ∀ y, opnd d = some y → y ≠ r)
        → (Code.Wp sig Δ J (ρ.set r v) tr Q (ds.foldr attachCodeDecl k)
          ↔ ∃ v', applySets ρ v ds = some v' ∧ Code.Wp sig Δ J (ρ.set r v') tr Q k)
  | [], ρ, v, _, _ => by simp [applySets]
  | d :: ds, ρ, v, hs, hy => by
    have ih := fun v =>
      impureWp_attach_sets ds ρ v
        (fun d hd => hs d (List.mem_cons_of_mem _ hd))
        (fun d hd => hy d (List.mem_cons_of_mem _ hd))
    obtain ⟨hus, hon⟩ := hs d List.mem_cons_self
    have hyd := hy d List.mem_cons_self
    rw [applySets_cons]
    cases d with
    | uset x i y _ =>
      simp only [SetOn] at hon
      subst hon
      have hyx : y ≠ x := hyd y rfl
      simp only [List.foldr_cons, attachCodeDecl, impureWp_unfold, ValEnv.set_same,
        ValEnv.set_ne _ _ hyx, setStep]
      cases ρ y with
      | none => simp
      | some yv =>
        simp only
        cases v.setUSize? i yv with
        | none => simp
        | some v₁ => simp only [ValEnv.set_set_same, Option.bind_some]; exact ih v₁
    | sset x n off y ty _ =>
      simp only [SetOn] at hon
      subst hon
      have hyx : y ≠ x := hyd y rfl
      simp only [List.foldr_cons, attachCodeDecl, impureWp_unfold, ValEnv.set_same,
        ValEnv.set_ne _ _ hyx, setStep]
      cases ρ y with
      | none => simp
      | some yv =>
        cases ScalarTy.ofExpr? ty with
        | none => simp
        | some t =>
          simp only
          cases v.setScalar? n off t yv with
          | none => simp
          | some v₁ => simp only [ValEnv.set_set_same, Option.bind_some]; exact ih v₁
    | _ => simp [IsUS] at hus

theorem opnd_ne
    : ∀ (ds : List (CodeDecl .impure)) (ρ : ValEnv) (v : Val),
      (∀ d ∈ ds, IsUS d ∧ SetOn r d) → Code.Wp sig Δ J (ρ.set r v) tr Q (ds.foldr attachCodeDecl k)
        → ∀ d ∈ ds, ∀ y, opnd d = some y → y ≠ r
  | [], _, _, _, _, _, hd, _, _ => by cases hd
  | d :: ds, ρ, v, hs, hw, d', hd', y, hy => by
    obtain ⟨hus, hon⟩ := hs d List.mem_cons_self
    have hs' := fun d hd => hs d (List.mem_cons_of_mem _ hd)
    have hrest
        : ∀ v₁, Code.Wp sig Δ J (ρ.set r v₁) tr Q (ds.foldr attachCodeDecl k) → d' ∈ ds → y ≠ r :=
      fun v₁ hw₁ hd₁ => opnd_ne ds ρ v₁ hs' hw₁ d' hd₁ y hy
    cases d with
    | uset x i z _ =>
      simp only [SetOn] at hon
      subst hon
      let .uset hx hz hs₁ hw := hw
      obtain ⟨_, _, rfl, rfl, -, -, rfl⟩ := setUSize?_eq_some.1 hs₁
      have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
      rcases List.mem_cons.1 hd' with rfl | hd'
      · simp only [opnd, Option.some.injEq] at hy; subst hy; exact hzx
      · rw [ValEnv.set_set_same] at hw; exact hrest _ hw hd'
    | sset x n off z ty _ =>
      simp only [SetOn] at hon
      subst hon
      let .sset hx hz _ hs₁ hw := hw
      obtain ⟨_, _, rfl, rfl, -, -, -, rfl⟩ := setScalar?_eq_some.1 hs₁
      have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
      rcases List.mem_cons.1 hd' with rfl | hd'
      · simp only [opnd, Option.some.injEq] at hy; subst hy; exact hzx
      · rw [ValEnv.set_set_same] at hw; exact hrest _ hw hd'
    | _ => simp [IsUS] at hus

end

theorem applySets_congr {ρ₁ ρ₂ : ValEnv}
    : ∀ (ds : List (CodeDecl .impure)) (v : Val),
      (∀ d ∈ ds, ∀ y, opnd d = some y → ρ₁ y = ρ₂ y) → applySets ρ₁ v ds = applySets ρ₂ v ds
  | [], _, _ => rfl
  | d :: ds, v, h => by
    rw [applySets_cons, applySets_cons]
    have ih := fun v => applySets_congr ds v fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hd := h d List.mem_cons_self
    have : setStep ρ₁ v d = setStep ρ₂ v d := by
      cases d <;> simp only [setStep] <;> (try rw [hd _ rfl]) <;> rfl
    rw [this]
    congr 1
    funext v'
    exact ih v'

theorem applySets_defined {ρ : ValEnv}
    : ∀ (ds : List (CodeDecl .impure)) (v vf : Val),
      applySets ρ v ds = some vf → ∀ d ∈ ds, ∀ y, opnd d = some y → (ρ y).isSome
  | [], _, _, _, _, hd, _, _ => by cases hd
  | d :: ds, v, vf, h, d', hd', y, hy => by
    rw [applySets_cons] at h
    obtain ⟨v₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_cons.1 hd' with rfl | hd'
    · cases d' with
      | uset x i z _ =>
        simp only [opnd, Option.some.injEq] at hy
        subst hy
        obtain ⟨yv, hy, -⟩ := setStep_uset.1 h₁
        rw [hy]
        rfl
      | sset x n off z ty _ =>
        simp only [opnd, Option.some.injEq] at hy
        subst hy
        obtain ⟨yv, t, hy, -⟩ := setStep_sset.1 h₁
        rw [hy]
        rfl
      | _ => simp [opnd] at hy
    · exact applySets_defined ds v₁ vf h₂ d' hd' y hy

/-- The sets of `remapSetsF`, retargeted to `a`. -/
def retarget (a : FVarId) : CodeDecl .impure → CodeDecl .impure
  | .oset _ i y h => .oset a i y h
  | .sset _ i offset y ty h => .sset a i offset y ty h
  | .uset _ i y h => .uset a i y h
  | _ => unreachable!

theorem applySets_retarget {ρ : ValEnv} {a : FVarId}
    : ∀ (ds : List (CodeDecl .impure)) (v : Val),
      (∀ d ∈ ds, IsUS d) → applySets ρ v (ds.map (retarget a)) = applySets ρ v ds
  | [], _, _ => rfl
  | d :: ds, v, h => by
    rw [List.map_cons, applySets_cons, applySets_cons]
    have ih := fun v =>
      applySets_retarget (ρ := ρ) (a := a) ds v fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hd := h d List.mem_cons_self
    have : setStep ρ v (retarget a d) = setStep ρ v d := by
      cases d <;> simp only [IsUS] at hd <;> rfl
    rw [this]
    congr 1
    funext v'
    exact ih v'

theorem retarget_props {a : FVarId} {d : CodeDecl .impure} (h : IsUS d)
    : IsUS (retarget a d) ∧ SetOn a (retarget a d) ∧ opnd (retarget a d) = opnd d := by
  cases d <;> simp_all [IsUS, retarget, SetOn, opnd]

theorem remapSetsF_toList' (a : FVarId) (sets : Array (CodeDecl .impure))
    : (remapSetsF a sets).toList = sets.toList.map (retarget a) := by
  simp only [remapSetsF, Array.toList_map]
  congr 1
  funext d
  cases d <;> rfl

theorem Impure.Val.hasTy_ctor
    {ty : Expr} {c₁ c₂ : Ctor} (h : Val.HasTy ty (.ctor c₁)) (ho : c₁.objs.length = c₂.objs.length)
    (hu : c₁.usizes.length = c₂.usizes.length) (hs : c₁.scalars.size = c₂.scalars.size)
    : Val.HasTy ty (.ctor c₂) := by
  have e1 : c₁.objs = [] ↔ c₂.objs = [] := by
    rw [← List.length_eq_zero_iff, ho, List.length_eq_zero_iff]
  have e2 : c₁.usizes = [] ↔ c₂.usizes = [] := by
    rw [← List.length_eq_zero_iff, hu, List.length_eq_zero_iff]
  revert h
  unfold Val.HasTy
  split <;> simp [Val.IsPtrKind, Val.IsBoxKind, e1, e2, hs]

/-! ## The hot path of a `reuse` -/

theorem evalArgs_get
    {ρ : ValEnv} {as : Array (Arg .impure)} {vs : List Val} (h : ρ.evalArgs as = some vs)
    : ∀ i < as.size, ρ.evalArg as[i]! = vs[i]? := by
  rcases as with ⟨as⟩
  simp only [ValEnv.evalArgs, List.size_toArray] at *
  induction as generalizing vs with
  | nil => intro i hi; simp at hi
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq]
      at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    intro i hi
    cases i with
    | zero => simpa using hb
    | succ i =>
      have := ih hbs i (by simp at hi; omega)
      simpa using this

/-- The objects of the reset object after the in-place updates of the hot path. -/
def updObjs (sel : Nat → Bool) (xvs : List Val) : Nat → List Val → List Val
  | 0, objs => objs
  | n + 1, objs => updObjs sel xvs n (if sel n then objs.set n xvs[n]! else objs)

theorem updObjs_length (sel : Nat → Bool) (xvs : List Val)
    : ∀ n objs, (updObjs sel xvs n objs).length = objs.length
  | 0, _ => rfl
  | n + 1, objs => by simp only [updObjs]; rw [updObjs_length]; split <;> simp

theorem updObjs_get (sel : Nat → Bool) (xvs : List Val)
    : ∀ n objs i,
      i < objs.length → i < xvs.length
        → (updObjs sel xvs n objs)[i]? = if i < n ∧ sel i = true then xvs[i]? else objs[i]?
  | 0, objs, i, _, _ => by simp [updObjs]
  | n + 1, objs, i, hi, hx => by
    simp only [updObjs]
    rw [updObjs_get sel xvs n _ i (by split <;> simp [hi]) hx]
    by_cases hin : i = n <;> grind

section
variable {sig : Sigs} {Δ : Env} {J : JEnv} {tr : Impure.Trace} {Q : Impure.Post}

theorem wp_fastFold
    {L : LetVals} {t rjp p : FVarId} {xs : Array (Arg .impure)} {xvs : List Val} {ρ₀ : ValEnv}
    (hxt : ∀ x, Arg.fvar x ∈ xs → x ≠ t) (hev : ρ₀.evalArgs xs = some xvs)
    {tag : Nat} {us : List (Option USizeVal)} {sc : ScalarArea}
    : ∀ n ≤ xs.size, ∀ objs : List Val,
      objs.length = xs.size
        → J rjp tr
          [.ctor ⟨tag, updObjs (fun idx => ! isSelfOsetF L p idx xs[idx]!) xvs n objs, us, sc⟩]
        → Code.Wp sig Δ J (ρ₀.set t (.ctor ⟨tag, objs, us, sc⟩)) tr Q
          ((List.range n).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
            if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code)
  | 0, _, objs, _, hJ => by
    simp only [List.range_zero, List.foldl_nil, impureWp_unfold, ValEnv.evalArgs, List.mapM_cons,
      ValEnv.evalArg, ValEnv.set_same]
    simpa [updObjs] using hJ
  | n + 1, hn, objs, hl, hJ => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [updObjs] at hJ
    have hlen := ValEnv.evalArgs_length hev
    split
    · rename_i hsel
      simp only [hsel, ite_true] at hJ
      simp only [impureWp_unfold, ValEnv.set_same]
      have hn' : n < xs.size := by omega
      have hxn : xs[n]! = xs[n] := getElem!_pos xs n hn'
      have hev' : (ρ₀.set t (.ctor ⟨tag, objs, us, sc⟩)).evalArg xs[n]! = xvs[n]? := by
        rw [← evalArgs_get hev n hn']
        refine ValEnv.evalArg_congr fun x hx => ValEnv.set_ne _ _ (hxt x ?_)
        rw [← hx, hxn]
        exact Array.getElem_mem hn'
      have hxv : xvs[n]? = some xvs[n]! := by
        rw [getElem!_pos xvs n (by omega)]; exact List.getElem?_eq_getElem _
      rw [hev', hxv]
      simp only [Val.setObj?, show n < objs.length by omega, ite_true, ValEnv.set_set_same]
      exact wp_fastFold hxt hev n (by omega) _ (by simp [hl]) hJ
    · rename_i hsel
      simp only [Bool.not_eq_true'] at hsel
      simp only [hsel, Bool.not_true, Bool.false_eq_true, ite_false] at hJ
      exact wp_fastFold hxt hev n (by omega) objs hl hJ

end

theorem wp_mkIf
    {sig : Sigs} {Δ : Env} {J : JEnv} {ρ : ValEnv} {tr : Impure.Trace} {Q : Impure.Post} {f : FVarId}
    {rt : Expr} {c₁ c₂ : Code .impure} {b : Bool} (hf : ρ f = some (.bool b))
    (h₁ : b = true → Code.Wp sig Δ J ρ tr Q c₁) (h₂ : b = false → Code.Wp sig Δ J ρ tr Q c₂)
    : Code.Wp sig Δ J ρ tr Q (mkIfF f ImpureType.uint8 rt c₁ c₂) := by
  simp only [mkIfF, impureWp_unfold, hf]
  refine ⟨_, ⟨?_, rfl, ?_⟩, ?_⟩
  · rw [show mkConst ImpureType.uint8.getAppFn.constName! = ImpureType.uint8 from rfl]
    simp [Val.HasTy, Val.bool, ScalarTy.ofExpr?, ImpureType.uint8, ScalarVal.ofNat]
  · simp [Val.bool, Val.IsPtrKind, ScalarVal.ofNat]
  · cases b
    · simp [Val.bool, ScalarVal.ofNat, ScalarTy.width, Alts.ShapeClaim, selectAlt, Val.HasShape,
        h₂ rfl]
    · simp [Val.bool, ScalarVal.ofNat, ScalarTy.width, Alts.ShapeClaim, selectAlt, Val.HasShape,
        h₁ rfl]

theorem SetTok.isUS {R OP : List FVarId} {d : CodeDecl .impure} (h : SetTok R OP d) : IsUS d := by
  cases d <;> simp_all [SetTok, IsUS]

theorem applySets_shape {ρ : ValEnv}
    : ∀ (ds : List (CodeDecl .impure)) {c : Ctor} {v' : Val},
      applySets ρ (.ctor c) ds = some v'
        → ∃ us sc,
          v' = .ctor { c with usizes := us, scalars := sc } ∧ us.length = c.usizes.length
            ∧ sc.size = c.scalars.size
  | [], _, _, h => by
    simp only [applySets, Option.some.injEq] at h; exact ⟨_, _, by simp [← h], rfl, rfl⟩
  | d :: ds, _, _, h => by
    rw [applySets_cons] at h
    obtain ⟨v₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, he, us₁, sc₁, rfl, hl₁, hs₁⟩ := setStep_ctor h₁
    cases he
    obtain ⟨us', sc', rfl, hl, hs⟩ := applySets_shape ds h₂
    exact ⟨us', sc', rfl, hl.trans hl₁, hs.trans hs₁⟩

/-! ## The `reuse` case -/

section
variable {sig : Sigs} {Δ : Env} {L : LetVals} {R OP : List FVarId}

theorem sim_reuse
    {T : TMap} {rt : Expr} {t p f : FVarId} {decl : LetDecl .impure} {info : CtorInfo} {u : Bool}
    {xs : Array (Arg .impure)} {h : Purity.impure = Purity.impure} {k k₀ b' : Code .impure}
    {sets : Array (CodeDecl .impure)} {rjp a : FVarId} {bn abn : Name}
    (hv : decl.value = .reuse t info u xs h) (hT : T t = some (p, f))
    (hcol : collectF decl.fvarId k = (sets, k₀))
    (hbb : ∀ z ∈ Code.binders (attachCodeDecls (partitionF L p sets).2 k₀), z ∈ Code.binders b')
    (ih : SimGoal sig Δ L R OP (T.set t none) (attachCodeDecls (partitionF L p sets).2 k₀) b')
    : SimGoal sig Δ L R OP T (.let decl k)
      (.jp ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt, b'⟩
        (mkIfF f uint8 rt (reuseSlowF decl info xs rjp a abn (partitionF L p sets).1)
          (reuseFastF L t info u xs rjp p))) := by
  intro K ps J J' ρ ρ' tr Q hi hw
  obtain ⟨hk, hon⟩ := collectF_sets hcol
  have hset : ∀ d ∈ sets.toList, IsSet d := by
    have := (collectF_props decl.fvarId k).2; rw [hcol] at this; exact this
  have hP :=
    attach_usets_props (k := k₀) (R := R) (OP := OP) (K := K.filter (· != t)) (ps := ps) (L := L)
      sets.toList hset
  -- syntactic facts of the input
  have htok := hi.tok
  simp only [Code.TokOk, hv, LetValue.rd, tokArg, nextK] at htok
  obtain ⟨hxsR, htK, htk⟩ := htok
  rw [hk] at htk
  obtain ⟨hstok, htk₀⟩ := hP.1.1 htk
  have hus : ∀ d ∈ sets.toList, IsUS d := fun d hd => (hstok d hd).isUS
  have hsets := hi.sets
  simp only [Code.SetsUnprojected, hv, LetValue.fieldsOf?, Option.toList, List.nil_append] at hsets
  rw [hk] at hsets
  obtain ⟨hsun, hsets₀⟩ := hP.2.1.1 hsets
  have hlets := Code.letsIn_let.1 hi.lets
  rw [hk] at hlets
  have hlets₀ := hP.2.2.1.1 hlets.2
  have hcov := hi.cov
  simp only [Code.ReuseCoveredW, hv] at hcov
  have hcovR := hcov.1
  rw [hk] at hcov
  have hcov₀ := hP.2.2.2.1.1 hcov.2
  have hpw := disj_of hcol hcovR.after.1 hcovR.after.2 hus
  have hwk
      : Code.setsAfterW decl.fvarId k
        = (
          sets.toList.filterMap uslot ++ (Code.setsAfterW decl.fvarId k₀).1,
          sets.toList.filterMap srange ++ (Code.setsAfterW decl.fvarId k₀).2
        ) := by
    rw [hk, setsAfterW_attach hon, filterMap_ouslot hus]
  have hcu := hcovR.2.1
  have hcb := hcovR.2.2.2
  rw [hwk] at hcu hcb
  -- binders
  have hndi := hi.ndi
  simp only [Code.binders, List.nodup_cons] at hndi
  rw [hk, hP.2.2.2.2.1] at hndi
  have hndo := hi.nd
  simp only [Code.binders, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      not_or, List.mem_append, List.map_cons, List.map_nil, List.nodup_append]
    at hndo
  have hbo
      : ∀ z,
        z = rjp ∨ z = decl.fvarId ∨ z ∈ Code.binders b'
            ∨ z ∈ Code.binders (mkIfF f uint8 rt
              (reuseSlowF decl info xs rjp a abn (partitionF L p sets).1)
              (reuseFastF L t info u xs rjp p))
          → z ∈ Code.binders (.jp
            ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt, b'⟩
            (mkIfF f uint8 rt (reuseSlowF decl info xs rjp a abn (partitionF L p sets).1)
              (reuseFastF L t info u xs rjp p))) := by
    intro z hz
    simp only [Code.binders, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.map_cons, List.map_nil]
    rcases hz with h | h | h | h <;> simp [h]
  have haX
      : a
        ∈ Code.binders (mkIfF f uint8 rt (reuseSlowF decl info xs rjp a abn (partitionF L p sets).1)
          (reuseFastF L t info u xs rjp p)) := by
    simp [mkIfF, Code.binders, Alts.binders, reuseSlowF]
  -- the input semantics
  simp only [impureWp_unfold] at hw
  rw [hv, LetValue.wp_reuse] at hw
  obtain ⟨tc, xvs, r0, htc, hev, hmk, ⟨hshape, htag⟩, hty0, hk'⟩ := hw
  have hxl
      : xvs.length = info.size
        ∧ r0 = .ctor ⟨info.cidx, xvs, List.replicate info.usize none, .empty info.ssize⟩ := by
    simp only [Val.mkCtor] at hmk
    split at hmk
    · cases hmk; exact ⟨‹_ ∧ _›.1, rfl⟩
    · cases hmk
  obtain ⟨hxl, rfl⟩ := hxl
  rw [hk] at hk'
  have hds : ∀ d ∈ sets.toList, IsUS d ∧ SetOn decl.fvarId d := fun d hd => ⟨hus d hd, hon d hd⟩
  have hne := opnd_ne sets.toList ρ _ hds hk'
  obtain ⟨vf, happ, hk₀⟩ := (impureWp_attach_sets sets.toList ρ _ hds hne).1 hk'
  -- the token
  obtain ⟨b, hfb, hb0, hb1⟩ := hi.tflag t p f hT
  obtain ⟨⟨tag, objs, us, sc⟩, htg, -⟩ := hi.tctor t p f hT
  have hρp : ρ p = some (.ctor ⟨tag, objs, us, sc⟩) := by rw [← hi.treset t p f hT, htg]
  simp only [tokenObj, htc, Option.some.injEq, Val.ctor.injEq] at htg
  subst htg
  simp only [Val.HasShape] at hshape
  obtain ⟨hol, hul, hss, hscwf⟩ := hshape
  -- the self and necessary sets
  have hnecL
      : (partitionF L p sets).2.toList = sets.toList.filter (fun d => ! isSelfSetF L p d) := by
    simp [partitionF]
  have hselfL : (partitionF L p sets).1.toList = sets.toList.filter (isSelfSetF L p) := by
    simp [partitionF]
  obtain ⟨vc, hself, hnec⟩ := applySets_partition hus hpw (isSelfSetF L p) happ
  have hnecS : ∀ d ∈ (partitionF L p sets).2.toList, IsSet d := fun d hd => by
    rw [hnecL] at hd; exact hset d (List.mem_filter.1 hd).1
  have hPn :=
    attach_usets_props (k := k₀) (R := R) (OP := OP) (K := K.filter (· != t)) (ps := ps) (L := L) _
      hnecS
  have hev' : ρ'.evalArgs xs = some xvs :=
    evalArgs_transfer (fun x hx w hw => hi.r1_eq (setsAfterW_let_reuse hv x) (hxsR x hx) hw) hev
  simp only [impureWp_unfold]
  intro Jj' hJj'
  have hrjp
      : rjp
        ∈ Code.binders (.jp ⟨rjp, bn, #[⟨decl.fvarId, decl.binderName, decl.type, false⟩], rt, b'⟩
          (mkIfF f uint8 rt (reuseSlowF decl info xs rjp a abn (partitionF L p sets).1)
            (reuseFastF L t info u xs rjp p))) :=
    hbo rjp (.inl rfl)
  have hrin : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
  have hrout := hbo decl.fvarId (.inr (.inl rfl))
  have hi1 : ImpureInv L R OP (T.set t none) (K.filter (· != t)) ps J (J'.set rjp Jj') ρ ρ'
      (attachCodeDecls (partitionF L p sets).2 k₀) b' := by
    rw [attachCodeDecls_eq_foldr]
    refine hi.gen
      (fun t' pf h' => ?_)
      (fun j tr' vs hl h' => ?_)
      (fun j tr' vs h' hj => ?_)
      (hPn.1.2 ⟨fun d hd => ?_, htk₀⟩)
      (fun t' ht => ?_)
      (hPn.2.1.2 ⟨fun d hd => ?_, hsets₀⟩)
      (fun _ h => h)
      (hPn.2.2.1.2 hlets₀) (hPn.2.2.2.1.2 hcov₀) (by rw [hPn.2.2.2.2.1]; exact hndi.2) hndo.2.2.1
      (fun z hz => ?_)
      (fun z hz => hbo z (.inr (.inr (.inl hz))))
      (fun z hz => hbb z (by rw [attachCodeDecls_eq_foldr]; exact hz))
      (fun z hz => ?_)
      (fun z hz => ?_)
      (WinSub.of_nil (setsAfterW_let_reuse hv))
    · simp only [TMap.set] at h'
      split at h'
      · cases h'
      · exact h'
    · have hjr : j ≠ rjp := fun he => hi.jfresh j tr' vs h' (he ▸ hrjp)
      simp only [JEnv.set, hjr, ite_false]
      refine hi.rJ j tr' vs ?_ h'
      simp only [Code.LJ]
      rw [hk, hP.2.2.2.2.2.2.2]
      exact (hPn.2.2.2.2.2.2.2 j).1 hl
    · exact hi.jfresh j tr' vs h' (hbo j (.inr (.inr (.inl hj))))
    · rw [hnecL] at hd; exact hstok d (List.mem_filter.1 hd).1
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
      have : t' ≠ t := by simpa using h2
      simp only [TMap.set, this, ite_false]
      exact hi.kdom t' h1
    · rw [hnecL] at hd; exact hsun d (List.mem_filter.1 hd).1
    · rw [hPn.2.2.2.2.1] at hz
      simp only [Code.binders, List.mem_cons]
      rw [hk, hP.2.2.2.2.1]
      exact .inr hz
    · rw [hPn.2.2.2.2.2.1] at hz
      simp only [Code.resetVars, hv]
      rw [hk, hP.2.2.2.2.2.1]
      simpa using hz
    · rw [hPn.2.2.2.2.2.2.1] at hz
      simp only [Code.oprojVars, hv]
      rw [hk, hP.2.2.2.2.2.2.1]
      simpa using hz
  have hrfresh : ρ decl.fvarId = none := hi.bfresh _ hrin
  have hrb' : decl.fvarId ∉ Code.binders b' := fun h => hndo.2.1.1 h
  have hrk₀ : decl.fvarId ∉ Code.binders (attachCodeDecls (partitionF L p sets).2 k₀) := by
    rw [attachCodeDecls_eq_foldr, hPn.2.2.2.2.1]; exact hndi.1
  have hdsn : ∀ d ∈ (partitionF L p sets).2.toList, IsUS d ∧ SetOn decl.fvarId d := fun d hd => by
    rw [hnecL] at hd; exact hds d (List.mem_filter.1 hd).1
  have hnen
      : ∀ d ∈ (partitionF L p sets).2.toList, ∀ y,
        opnd d = some y → y ≠ decl.fvarId := fun d hd => by
    rw [hnecL] at hd; exact hne d (List.mem_filter.1 hd).1
  have hclose
      : ∀ v0 w0,
        Val.HasTy decl.type w0
          → applySets ρ v0 (sets.toList.filter (fun d => ! isSelfSetF L p d)) = some vf
          → PendRel (Code.setsAfterW decl.fvarId (attachCodeDecls (partitionF L p sets).2 k₀)) v0 w0
          → Jj' tr [w0] := by
    intro v0 w0 hty happ0 hpend
    refine hJj' tr [w0] rfl ⟨hty, trivial⟩ ?_
    simp only [ValEnv.bindAll_cons, ValEnv.bindAll_nil_left]
    refine ih _ ps J (J'.set rjp Jj') (ρ.set decl.fvarId v0) (ρ'.set decl.fvarId w0) tr Q
      (hi1.bind hpend
        (fun q hq => by rw [hlets.1, hv] at hq; simp [LetValue.fieldsOf?] at hq)
        hrfresh
        (fun t' p' f' h' =>
          hi.fx hrout t' p' f' (by simp only [TMap.set] at h'; split at h' <;> first | cases h' | exact h'))
        hrk₀ hrb'
        (fun _ _ _ hL => by rw [hlets.1, hv] at hL; cases hL)
        (fun _ _ _ hL => by rw [hlets.1, hv] at hL; cases hL)
        (fun _ _ _ _ hL => by rw [hlets.1, hv] at hL; cases hL)
        (fun _ _ _ hL => by rw [hlets.1, hv] at hL; cases hL))
      ?_
    rw [attachCodeDecls_eq_foldr]
    refine (impureWp_attach_sets _ ρ v0 hdsn hnen).2 ⟨vf, ?_, hk₀⟩
    rw [hnecL]
    exact happ0
  have hstR : ∀ d, SetTok R OP d → ∀ y, opnd d = some y → y ∉ R := by
    intro d hd y hy; cases d <;> simp_all [SetTok, opnd]
  refine wp_mkIf hfb (fun hb => ?_) (fun hb => ?_)
  · -- the cold path
    simp only [reuseSlowF, impureWp_unfold, LetValue.wp, hev', hmk, Option.bind_eq_bind,
      Option.bind_some]
    refine ⟨hty0, ?_⟩
    have hselfS : ∀ d ∈ (partitionF L p sets).1.toList, d ∈ sets.toList := fun d hd => by
      rw [hselfL] at hd; exact (List.mem_filter.1 hd).1
    have hdsa : ∀ d ∈ (remapSetsF a (partitionF L p sets).1).toList, IsUS d ∧ SetOn a d := by
      intro d hd
      rw [remapSetsF_toList'] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
      have := retarget_props (a := a) (hus d₀ (hselfS d₀ hd₀))
      exact ⟨this.1, this.2.1⟩
    have hopself : ∀ d ∈ (partitionF L p sets).1.toList, ∀ y, opnd d = some y → ∃ w, ρ y = some w :=
      fun d hd y hy =>
        Option.isSome_iff_exists.1 (applySets_defined _ _ _ happ d (hselfS d hd) y hy)
    have hnea
        : ∀ d ∈ (remapSetsF a (partitionF L p sets).1).toList, ∀ y, opnd d = some y → y ≠ a := by
      intro d hd y hy
      rw [remapSetsF_toList'] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd
      rw [(retarget_props (hus d₀ (hselfS d₀ hd₀))).2.2] at hy
      obtain ⟨w, hw⟩ := hopself d₀ hd₀ y hy
      exact fun he => hi.ofresh y (by rw [hw]; rfl) (he ▸ hbo a (.inr (.inr (.inr haX))))
    rw [attachCodeDecls_eq_foldr]
    refine (impureWp_attach_sets _ ρ' _ hdsa hnea).2 ⟨vc, ?_, ?_⟩
    · rw [remapSetsF_toList', applySets_retarget _ _ (fun d hd => hus d (hselfS d hd)),
        applySets_congr (ρ₂ := ρ) _ _ (fun d hd y hy => ?_), hselfL]
      · exact hself
      · obtain ⟨w, hw⟩ := hopself d hd y hy
        rw [hw, hi.r1_eq (setsAfterW_let_reuse hv y) (hstR d (hstok d (hselfS d hd)) y hy) hw]
    · simp only [impureWp_unfold, ValEnv.evalArgs, List.mapM_cons, List.mapM_nil, ValEnv.evalArg,
        ValEnv.set_same, JEnv.set, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      obtain ⟨us', sc', hvc, hl', hs'⟩ := applySets_shape _ hself
      exact hclose vc vc (by rw [hvc]; exact Impure.Val.hasTy_ctor hty0 rfl hl'.symm hs'.symm) hnec
        (.refl _ _)
  · -- the hot path
    have hρ't : ρ' t = some (.ctor ⟨tag, objs, us, sc⟩) := by rw [hb0 hb]; simp [tokenObj, htc]
    have hxt : ∀ x, Arg.fvar x ∈ xs → x ≠ t := fun x hx he => hxsR x hx (he ▸ (hi.tdom t p f hT).1)
    have hxsl : xs.size = xvs.length := (ValEnv.evalArgs_length hev).symm
    have hupd : updObjs (fun idx => ! isSelfOsetF L p idx xs[idx]!) xvs xs.size objs = xvs := by
      apply List.ext_getElem?
      intro i
      by_cases hi' : i < xvs.length
      · rw [updObjs_get _ _ _ _ i (by omega) hi']
        split
        · rfl
        · rename_i hc
          have hsel : isSelfOsetF L p i xs[i]! = true := by
            simp only [not_and, Bool.not_eq_true'] at hc; simpa using hc (by omega)
          unfold isSelfOsetF at hsel
          split at hsel
          · rename_i y hxy
            split at hsel
            · rename_i i' p' hL
              simp only [Bool.and_eq_true, beq_iff_eq] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              have hy : ρ y = xvs[i]? := by rw [← evalArgs_get hev i (by omega), hxy]; rfl
              obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 (show xvs[i]?.isSome by simp [hi'])
              obtain ⟨qv, hq, hg⟩ := hi.piO y w i p _ (by rw [hy, hw']) hL
              rw [hρp] at hq
              cases hq
              simp only [Val.getObj?] at hg
              rw [hg, hw']
            · cases hsel
          · cases hsel
      · rw [List.getElem?_eq_none (by rw [updObjs_length]; omega), List.getElem?_eq_none (by omega)]
    have hselfnop
        : ∀ d ∈ sets.toList.filter (isSelfSetF L p), ∀ v'',
          setStep ρ (.ctor ⟨info.cidx, xvs, us, sc⟩) d = some v''
            → v'' = .ctor ⟨info.cidx, xvs, us, sc⟩ := by
      intro d hd v'' hs
      obtain ⟨hdm, hdsel⟩ := List.mem_filter.1 hd
      cases d with
      | uset x i y _ =>
        obtain ⟨yv, hy, -⟩ := setStep_uset.1 hs
        simp only [isSelfSetF, isSelfUsetF] at hdsel
        split at hdsel
        · rename_i i' p' hL
          simp only [Bool.and_eq_true, beq_iff_eq] at hdsel
          obtain ⟨rfl, rfl⟩ := hdsel
          obtain ⟨qv, hq, hg⟩ := hi.piU y yv i p _ hy hL
          rw [hρp] at hq
          cases hq
          simp only [Val.getUSize?] at hg
          split at hg
          · split at hg
            · rename_i u hu
              cases hg
              exact setStep_uset_self hy (by rw [hxl, ← hol]; exact hu) v'' hs
            · cases hg
          · cases hg
        · cases hdsel
      | sset x n off y ty _ =>
        obtain ⟨yv, t', hy, -, -⟩ := setStep_sset.1 hs
        simp only [isSelfSetF, isSelfSsetF] at hdsel
        split at hdsel
        · rename_i n' off' p' hL
          simp only [Bool.and_eq_true, beq_iff_eq] at hdsel
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdsel
          obtain ⟨qv, t'', hq, hg⟩ := hi.piS y yv n off p _ hy hL
          rw [hρp] at hq
          cases hq
          simp only [Val.getScalar?] at hg
          split at hg
          · simp only [Option.map_eq_some_iff] at hg
            obtain ⟨bits, hb, rfl⟩ := hg
            have hm : sc.entries off = some ⟨t'', bits⟩ := by
              simp only [ScalarArea.read?] at hb
              split at hb
              · rename_i t₀ v₀ heq
                split at hb
                · rename_i he; subst he; cases hb; exact heq
                · cases hb
              · cases hb
            exact setStep_sset_self hy hm hscwf v'' hs
          · cases hg
        · cases hdsel
      | _ => exact absurd (hus _ hdm) (by simp [IsUS])
    have hselfU : ∀ d ∈ sets.toList.filter (isSelfSetF L p), IsUS d := fun d hd =>
      hus d (List.mem_filter.1 hd).1
    have hnecU : ∀ d ∈ sets.toList.filter (fun d => ! isSelfSetF L p d), IsUS d := fun d hd =>
      hus d (List.mem_filter.1 hd).1
    have hsplit
        : ∀ {β : Type} (g : CodeDecl .impure → Option β) (b : β),
          b ∈ sets.toList.filterMap g
            → b
              ∈ (sets.toList.filter (isSelfSetF L p)).filterMap g
                ++ (sets.toList.filter (fun d => ! isSelfSetF L p d)).filterMap g := by
      intro β g b hb
      obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hb
      cases hp : isSelfSetF L p d
      · exact List.mem_append_right _
          (List.mem_filterMap.2 ⟨d, List.mem_filter.2 ⟨hd, by simp [hp]⟩, he⟩)
      · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨d, List.mem_filter.2 ⟨hd, hp⟩, he⟩)
    have hstart :=
      PendRel.start
        (S := (
          (sets.toList.filter (isSelfSetF L p)).filterMap uslot
            ++ ((sets.toList.filter (fun d => ! isSelfSetF L p d)).filterMap uslot
              ++ (Code.setsAfterW decl.fvarId k₀).1),
          (sets.toList.filter (isSelfSetF L p)).filterMap srange
            ++ ((sets.toList.filter (fun d => ! isSelfSetF L p d)).filterMap srange
              ++ (Code.setsAfterW decl.fvarId k₀).2)
        ))
        (c := ⟨info.cidx, xvs, us, sc⟩) hscwf
        (fun j (hj : j < us.length) => ?_)
        (fun b (hb : b < sc.size) => ?_)
    rotate_left
    · have hm3 : ∀ {β : Type} {x : β} {l₁ l₂ l₃ : List β}, x ∈ l₁ ++ l₂ → x ∈ l₁ ++ (l₂ ++ l₃) := by
        intro β x l₁ l₂ l₃ h; rcases List.mem_append.1 h with h | h <;> simp [h]
      rw [hxl]
      rcases List.mem_append.1 (hcu j (by omega)) with h | h
      · exact hm3 (hsplit _ _ h)
      · exact List.mem_append_right _ (List.mem_append_right _ h)
    · have hm3 : ∀ {β : Type} {x : β} {l₁ l₂ l₃ : List β}, x ∈ l₁ ++ l₂ → x ∈ l₁ ++ (l₂ ++ l₃) := by
        intro β x l₁ l₂ l₃ h; rcases List.mem_append.1 h with h | h <;> simp [h]
      obtain ⟨a, ha, h₁, h₂⟩ := hcb b (hss ▸ hb)
      refine ⟨a, ?_, h₁, h₂⟩
      rcases List.mem_append.1 ha with h | h
      · exact hm3 (hsplit _ _ h)
      · exact List.mem_append_right _ (List.mem_append_right _ h)
    simp only at hstart
    rw [hul, hss] at hstart
    obtain ⟨w', hw', hp'⟩ :=
      PendRel.sets
        (S := (
          (sets.toList.filter (fun d => ! isSelfSetF L p d)).filterMap uslot
            ++ (Code.setsAfterW decl.fvarId k₀).1,
          (sets.toList.filter (fun d => ! isSelfSetF L p d)).filterMap srange
            ++ (Code.setsAfterW decl.fvarId k₀).2
        ))
        _ hselfU hstart hself
    rw [applySets_id _ w' hselfnop hw'] at hp'
    have hJhot : (J'.set rjp Jj') rjp tr [.ctor ⟨info.cidx, xvs, us, sc⟩] := by
      simp only [JEnv.set, ite_true]
      refine hclose vc _ (Impure.Val.hasTy_ctor hty0 rfl (by simp [hul]) (by simp [hss])) hnec ?_
      rw [attachCodeDecls_eq_foldr, setsAfterW_attach (fun d hd => (hdsn d hd).2), hnecL,
        filterMap_ouslot hnecU]
      exact hp'
    have hρ'eq : ρ' = ρ'.set t (.ctor ⟨tag, objs, us, sc⟩) :=
      funext fun z => by
        by_cases hz : z = t
        · subst hz; simp [hρ't]
        · simp [hz]
    simp only [reuseFastF]
    cases u
    · have htg' : tag = info.cidx := htag rfl
      subst htg'
      simp only [Bool.false_eq_true, ite_false]
      rw [hρ'eq]
      exact wp_fastFold hxt hev' xs.size (Nat.le_refl _) objs (by omega) (by rw [hupd]; exact hJhot)
    · simp only [ite_true, impureWp_unfold, hρ't, Option.bind_eq_bind, Option.bind_some, Val.setTag?]
      exact wp_fastFold hxt hev' xs.size (Nat.le_refl _) objs (by omega) (by rw [hupd]; exact hJhot)

end

end Lean.Compiler.LCNF.ERSpec
