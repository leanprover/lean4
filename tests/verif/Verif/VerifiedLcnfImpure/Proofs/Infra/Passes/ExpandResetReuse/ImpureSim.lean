module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureInv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureInv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSets
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Semantics.Impure.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
import all Lean.Compiler.LCNF.Semantics.Impure.Base
import all Lean.Compiler.LCNF.Semantics.Impure.Value
import all Lean.Compiler.LCNF.Basic

/-!
The cases of the Impure-level refinement proof of `expandResetReuse` for the rules of `Code.ERT` that
do not expand a `reset` or a `reuse`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem
open Sem.Impure

section
variable {sig : Sigs} {Δ : Env} {L : LetVals} {R OP : List FVarId}

variable (sig Δ L R OP) in
/-- The refinement of the output `c'` of input code `c₀` with pending tokens `T`. -/
def SimGoal (T : TMap) (c₀ c' : Code .impure) : Prop :=
  ∀ K ps J J' ρ ρ' tr Q,
    ImpureInv L R OP T K ps J J' ρ ρ' c₀ c' → Code.Wp sig Δ J ρ tr Q c₀ → Code.Wp sig Δ J' ρ' tr Q c'

theorem sim_inc
    {T : TMap} {x : FVarId} {n : Nat} {c p : Bool} {h : Purity.impure = Purity.impure}
    {k k' : Code .impure} (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.inc x n c p k h) (.inc x n c p k' h) := fun _ _ _ _ _ _ _ _ hi (.inc hw) =>
  .inc <| ih _ _ _ _ _ _ _ _
    (hi.cont hi.tok hi.kdom (fun _ _ h => h) hi.sets hi.lets.2 hi.cov (WinSub.inc _ _ _ _ _ _)) hw

theorem sim_del
    {T : TMap} {x : FVarId} {h : Purity.impure = Purity.impure} {k k' : Code .impure}
    (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.del x k h) (.del x k' h) := fun _ _ _ _ _ _ _ _ hi (.del hw) =>
  .del <| ih _ _ _ _ _ _ _ _
    (hi.cont hi.tok hi.kdom (fun _ _ h => h) hi.sets hi.lets.2 hi.cov
      (WinSub.of_nil fun _ => by simp [Code.setsAfterW]))
    hw

theorem sim_dec
    {T : TMap} {y : FVarId} {n : Nat} {c p : Bool} {o : Option Nat}
    {h : Purity.impure = Purity.impure} {k k' : Code .impure} (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.dec y n c p o k h) (.dec y n c p o k' h) := fun _ _ _ _ _ _ _ _ hi (.dec hw) =>
  .dec <| ih _ _ _ _ _ _ _ _
    (hi.cont (K₁ := _ ) hi.tok (fun t ht => hi.kdom t (List.mem_filter.1 ht).1)
      (fun _ _ h => h) hi.sets hi.lets.2 hi.cov (WinSub.dec _ _ _ _ _ _ _))
    hw

theorem sim_decT
    {T : TMap} {t : FVarId} {n : Nat} {c pe : Bool} {o : Option Nat}
    {h h' : Purity.impure = Purity.impure} {k k' : Code .impure}
    (ih : SimGoal sig Δ L R OP (T.set t none) k k')
    : SimGoal sig Δ L R OP T (.dec t n c pe o k h) (.del t k' h') := by
  intro K ps J J' ρ ρ' tr Q hi (.dec hw)
  refine .del <| ih _ ps J J' ρ ρ' tr Q
    (hi.cont (K₁ := K.filter (· != t)) hi.tok
      (fun t' ht => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
        have : t' ≠ t := by simpa using h2
        simp only [TMap.set, this, ite_false]
        exact hi.kdom t' h1)
      (fun _ _ h => by grind [TMap.set])
      hi.sets hi.lets.2 hi.cov (WinSub.dec _ _ _ _ _ _ _))
    hw

theorem sim_uset
    {T : TMap} {x : FVarId} {i : Nat} {y : FVarId} {h : Purity.impure = Purity.impure}
    {k k' : Code .impure} (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.uset x i y k h) (.uset x i y k' h) := by
  intro K ps J J' ρ ρ' tr Q hi (.uset hx hy hs hw)
  obtain ⟨hxR, hyR, hxO, htk⟩ := hi.tok
  obtain ⟨hxps, hsk⟩ := hi.sets
  obtain ⟨c, u, rfl, rfl, -, -, rfl⟩ := setUSize?_eq_some.1 hs
  have hyx : y ≠ x := by rintro rfl; rw [hx] at hy; cases hy
  obtain ⟨xw, hxw, hpx⟩ := hi.r1 x _ hxR hx
  rw [show Code.setsAfterW x (.uset x i y k h)
        = (i :: (Code.setsAfterW x k).1, (Code.setsAfterW x k).2) by simp [Code.setsAfterW]] at hpx
  obtain ⟨xw', hs', hp'⟩ := hpx.uset hs
  refine .uset hxw (hi.r1_eq (by simp [Code.setsAfterW, Ne.symm hyx]) hyR hy) hs' <|
    ih K ps J J' _ _ tr Q
      (hi.setVar hx hxR hxO hxps hp' (fun z hz => by simp [Code.setsAfterW, Ne.symm hz])
        htk hsk hi.lets.2 hi.cov)
      hw

theorem sim_sset
    {T : TMap} {x : FVarId} {n off : Nat} {y : FVarId} {ty : Expr}
    {h : Purity.impure = Purity.impure} {k k' : Code .impure} (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.sset x n off y ty k h) (.sset x n off y ty k' h) := by
  intro K ps J J' ρ ρ' tr Q hi (.sset (st := st) hx hy ht hs hw)
  obtain ⟨hxR, hyR, hxO, htk⟩ := hi.tok
  obtain ⟨hxps, hsk⟩ := hi.sets
  obtain ⟨c, sv, rfl, rfl, -, -, -, rfl⟩ := setScalar?_eq_some.1 hs
  have hyx : y ≠ x := by rintro rfl; rw [hx] at hy; cases hy
  obtain ⟨xw, hxw, hpx⟩ := hi.r1 x _ hxR hx
  rw [show Code.setsAfterW x (.sset x n off y ty k h)
        = ((Code.setsAfterW x k).1, (off, st.bytes) :: (Code.setsAfterW x k).2) by
      simp [Code.setsAfterW, ht]] at hpx
  obtain ⟨xw', hs', hp'⟩ := hpx.sset hs
  refine .sset hxw (hi.r1_eq (by simp [Code.setsAfterW, Ne.symm hyx]) hyR hy) ht hs' <|
    ih K ps J J' _ _ tr Q
      (hi.setVar hx hxR hxO hxps hp' (fun z hz => by simp [Code.setsAfterW, Ne.symm hz])
        htk hsk hi.lets.2 hi.cov)
      hw

theorem sim_oset
    {T : TMap} {x : FVarId} {i : Nat} {y : Arg .impure} {h : Purity.impure = Purity.impure}
    {k k' : Code .impure}
    : SimGoal sig Δ L R OP T (.oset x i y k h) (.oset x i y k' h) := fun _ _ _ _ _ _ _ _ hi _ => by
  have := hi.tok; simp [Code.TokOk] at this

theorem sim_setTag
    {T : TMap} {x : FVarId} {cidx : Nat} {h : Purity.impure = Purity.impure} {k k' : Code .impure}
    : SimGoal sig Δ L R OP T (.setTag x cidx k h)
      (.setTag x cidx k' h) := fun _ _ _ _ _ _ _ _ hi _ => by
  have := hi.tok; simp [Code.TokOk] at this

theorem sim_jmp {T : TMap} {j : FVarId} {as : Array (Arg .impure)}
    : SimGoal sig Δ L R OP T (.jmp j as) (.jmp j as) := by
  intro K ps J J' ρ ρ' tr Q hi hw
  have htok := hi.tok
  simp only [Code.TokOk] at htok
  let .jmp he hw := hw
  exact .jmp
    (evalArgs_transfer (fun x hx w hw => hi.r1_eq (by simp [Code.setsAfterW]) (htok x hx) hw) he)
    (hi.rJ j _ _ (by simp [Code.LJ]) hw)

theorem sim_ret {T : TMap} {x : FVarId} : SimGoal sig Δ L R OP T (.return x) (.return x) := by
  intro K ps J J' ρ ρ' tr Q hi hw
  have htok := hi.tok
  simp only [Code.TokOk] at htok
  let .ret hx hq := hw
  exact .ret (hi.r1_eq (by simp [Code.setsAfterW]) htok hx) hq

theorem sim_returnValues {T : TMap} {as : Array (Arg .impure)} {h : Purity.impure = Purity.impure}
    : SimGoal sig Δ L R OP T (.returnValues as h) (.returnValues as h) := by
  intro K ps J J' ρ ρ' tr Q hi hw
  have htok := hi.tok
  simp only [Code.TokOk] at htok
  let .returnValues he hmk hq := hw
  exact .returnValues
    (evalArgs_transfer (fun x hx w hw => hi.r1_eq (by simp [Code.setsAfterW]) (htok x hx) hw) he)
    hmk hq

theorem sim_letValues
    {T : TMap} {qs : Array (Param .impure)} {f : Name} {as : Array (Arg .impure)}
    {k k' : Code .impure} {h : Purity.impure = Purity.impure}
    (hbk : ∀ z ∈ Code.binders k, z ∈ Code.binders k') (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.letValues qs f as k h) (.letValues qs f as k' h) := by
  intro K ps J J' ρ ρ' tr Q hi hw
  have htok := hi.tok
  simp only [Code.TokOk] at htok
  have hsets := hi.sets
  simp only [Code.SetsUnprojected] at hsets
  have hlets := hi.lets
  simp only [Code.all_letValues, Head.lift_letValues, Head.LetsIn] at hlets
  have hcov := hi.cov
  simp only [Code.ReuseCoveredW] at hcov
  have hnd := hi.ndi
  simp only [Code.binders, List.nodup_append] at hnd
  have hnd' := hi.nd
  simp only [Code.binders, List.nodup_append] at hnd'
  let .letValues Kpost has hcall hk := hw
  refine .letValues Kpost
    (evalArgs_transfer (fun x hx w hw => hi.r1_eq (by simp [Code.setsAfterW]) (htok.1 x hx) hw) has)
    hcall fun t' rvs hrvs => ?_
  have hi_k :=
    hi.sub htok.2 hi.kdom (fun _ _ h => h) hsets (fun _ h => h)
      hlets.2 hcov hnd.2.1 hnd'.2.1
      (fun z hz => by simp [Code.binders, hz])
      (fun z hz => by simp [Code.binders, hz])
      hbk
      (fun z hz => by simp [Code.resetVars, hz])
      (fun z hz => by simp [Code.oprojVars, hz])
      (fun j hj => by simpa [Code.LJ] using hj)
      (WinSub.of_nil fun _ => by simp [Code.setsAfterW])
  refine ih K ps J J' _ _ t' Q
    (hi_k.bindAll qs.toList rvs hnd.1 fun q hq => ?_)
    (hk t' rvs hrvs)
  have hqm : q.fvarId ∈ qs.toList.map (·.fvarId) := List.mem_map_of_mem hq
  exact ⟨
    hi.bfresh _ (by simp [Code.binders, hqm]),
    hi.fx (by simp [Code.binders, hqm]),
    fun h => hnd.2.2 _ hqm _ h rfl,
    fun h => hnd'.2.2 _ hqm _ h rfl,
    hlets.1 q hq
  ⟩

theorem sim_unreach {T : TMap} {ty : Expr} : SimGoal sig Δ L R OP T (.unreach ty) (.unreach ty) :=
  fun _ _ _ _ _ _ _ _ _ hw => nomatch hw

theorem sim_let
    {T : TMap} {decl : LetDecl .impure} {k k' : Code .impure}
    (hnr : ∀ n p h, decl.value ≠ .reset n p h)
    (hre : ∀ t info u xs h, decl.value = .reuse t info u xs h → T t = none)
    (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.let decl k) (.let decl k') := by
  intro K ps J J' ρ ρ' tr Q hi hw
  have htok := hi.tok
  simp only [Code.TokOk] at htok
  obtain ⟨hrd, htarg, htk⟩ := htok
  have hnu : ∀ t info u xs h, decl.value ≠ .reuse t info u xs h := fun t info u xs h he => by
    rw [he] at htarg; have := hi.kdom t htarg; rw [hre t info u xs h he] at this; cases this
  have hK : nextK decl.fvarId decl.value K = K := by simp_all [nextK]
  have hrdfv : ∀ x, LetValue.fv decl.value x → x ∉ R := fun x hx =>
    hrd x (by
      unfold LetValue.rd
      split
      · exact absurd ‹_› (hnu _ _ _ _ _)
      · exact hx)
  have hlets := Code.letsIn_let.1 hi.lets
  have hcov := hi.cov
  simp only [Code.ReuseCoveredW] at hcov
  have hsets := hi.sets
  simp only [Code.SetsUnprojected] at hsets
  have hnd := hi.ndi
  simp only [Code.binders, List.nodup_cons] at hnd
  have hnd' := hi.nd
  simp only [Code.binders, List.nodup_cons] at hnd'
  have hx₀ : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
  have hxc' : decl.fvarId ∈ Code.binders (.let decl k') := by simp [Code.binders]
  simp only [impureWp_unfold] at hw ⊢
  have hw' :=
    Impure.LetValue.wp_transfer (ρ' := ρ')
      (fun x hx w h => hi.r1_eq (setsAfterW_let_fv hx) (hrdfv x hx) h)
      (Impure.LetValue.wp_proj hw)
  refine LetValue.wp_mono' (fun _ r ⟨⟨hty, hk⟩, hp⟩ => ⟨hty, ?_⟩) hw'
  have hbs : ∀ z ∈ Code.binders k, z ∈ Code.binders k' := fun z hz => by
    have := hi.bsub z (by simp [Code.binders, hz])
    simp only [Code.binders, List.mem_cons] at this
    rcases this with rfl | h
    · exact absurd hz hnd.1
    · exact h
  have hi_k :=
    hi.sub (hK ▸ htk) (hK ▸ hi.kdom) (fun _ _ h => h) hsets
      (fun q hq => List.mem_append_right _ hq)
      hlets.2 hcov.2 hnd.2 hnd'.2
      (fun z hz => by simp [Code.binders, hz])
      (fun z hz => by simp [Code.binders, hz])
      hbs
      (fun z hz => by simp [Code.resetVars, hz])
      (fun z hz => by simp [Code.oprojVars, hz])
      (fun j hj => by simpa [Code.LJ] using hj)
      (WinSub.let_ _ _)
  refine ih K _ J J' _ _ _ Q
    (hi_k.bind (x := decl.fvarId) (r := r) (.refl _ _)
      (fun q hq => by rw [hlets.1] at hq; simp only [Option.bind_some] at hq; simp [hq])
      (hi.bfresh _ hx₀) (hi.fx hxc') hnd.1 hnd'.1
      (fun i q h hL => by rw [hlets.1, Option.some.injEq] at hL; rw [hL] at hp; simpa [ProjOk] using hp)
      (fun i q h hL => by rw [hlets.1, Option.some.injEq] at hL; rw [hL] at hp; simpa [ProjOk] using hp)
      (fun n off q h hL => by rw [hlets.1, Option.some.injEq] at hL; rw [hL] at hp; simpa [ProjOk] using hp)
      (fun i q h hL => by rw [hlets.1, Option.some.injEq] at hL; exact hi.osub _ (by simp [Code.oprojVars, hL])))
    hk

theorem nodup3 {α : Type} {a : α} {l₁ l₂ l₃ : List α} (h : (a :: (l₁ ++ (l₂ ++ l₃))).Nodup)
    : a ∉ l₁ ∧ a ∉ l₂ ∧ a ∉ l₃ ∧ l₁.Nodup ∧ l₂.Nodup ∧ l₃.Nodup ∧ (∀ x ∈ l₁, x ∉ l₂)
      ∧ (∀ x ∈ l₁, x ∉ l₃) ∧ (∀ x ∈ l₂, x ∉ l₃) := by
  grind

theorem sim_jp
    {T : TMap} {j : FVarId} {bn : Name} {qs : Array (Param .impure)} {ty : Expr}
    {b b' k k' : Code .impure} (hbb : ∀ z ∈ Code.binders b, z ∈ Code.binders b')
    (hbk : ∀ z ∈ Code.binders k, z ∈ Code.binders k') (ihb : SimGoal sig Δ L R OP T b b')
    (ihk : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.jp ⟨j, bn, qs, ty, b⟩ k) (.jp ⟨j, bn, qs, ty, b'⟩ k') := by
  intro K ps J J' ρ ρ' tr Q hi hw
  have htok := hi.tok
  simp only [Code.TokOk] at htok
  have hsets := hi.sets
  simp only [Code.SetsUnprojected] at hsets
  have hlets := Code.letsIn_jp.1 hi.lets
  have hcov := hi.cov
  simp only [Code.ReuseCoveredW] at hcov
  have hnd :=
    nodup3 (by
      have h := hi.ndi; simp only [Code.binders, List.cons_append, List.append_assoc] at h; exact h)
  have hnd' :=
    nodup3 (by
      have h := hi.nd; simp only [Code.binders, List.cons_append, List.append_assoc] at h; exact h)
  have hinQ : ∀ z ∈ qs.toList.map (·.fvarId), z ∈ Code.binders (.jp ⟨j, bn, qs, ty, b⟩ k) := by
    intro z hz
    simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inl (.inl hz))
  have hinB : ∀ z ∈ Code.binders b, z ∈ Code.binders (.jp ⟨j, bn, qs, ty, b⟩ k) := by
    intro z hz
    simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inl (.inr hz))
  have hinK : ∀ z ∈ Code.binders k, z ∈ Code.binders (.jp ⟨j, bn, qs, ty, b⟩ k) := by
    intro z hz
    simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inr hz)
  have houtJ : j ∈ Code.binders (.jp ⟨j, bn, qs, ty, b'⟩ k') := by simp [Code.binders]
  have houtQ : ∀ z ∈ qs.toList.map (·.fvarId), z ∈ Code.binders (.jp ⟨j, bn, qs, ty, b'⟩ k') := by
    intro z hz
    simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inl (.inl hz))
  have houtB : ∀ z ∈ Code.binders b', z ∈ Code.binders (.jp ⟨j, bn, qs, ty, b'⟩ k') := by
    intro z hz
    simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inl (.inr hz))
  have houtK : ∀ z ∈ Code.binders k', z ∈ Code.binders (.jp ⟨j, bn, qs, ty, b'⟩ k') := by
    intro z hz
    simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inr hz)
  simp only [impureWp_unfold] at hw ⊢
  intro Jj' hJj'
  have hrJk
      : ∀ (Jj : Impure.Trace → List Val → Prop),
        (Code.LJ k j → ∀ tr vs, Jj tr vs → Jj' tr vs)
          → ∀ j' tr vs, Code.LJ k j' → J.set j Jj j' tr vs → J'.set j Jj' j' tr vs := by
    intro Jj hJ j' tr vs hl' h'
    by_cases hjj : j' = j
    · subst hjj; simp only [JEnv.set, ite_true] at h' ⊢; exact hJ hl' tr vs h'
    · simp only [JEnv.set, hjj, ite_false] at h' ⊢
      exact hi.rJ j' tr vs (by simp only [Code.LJ]; exact .inr ⟨hjj, hl'⟩) h'
  have hjfk
      : ∀ (Jj : Impure.Trace → List Val → Prop) j' tr vs,
        J.set j Jj j' tr vs → j' ∉ Code.binders k' := by
    intro Jj j' tr vs h'
    by_cases hjj : j' = j
    · subst hjj; exact hnd'.2.2.1
    · simp only [JEnv.set, hjj, ite_false] at h'
      exact fun h => hi.jfresh j' tr vs h' (houtK j' h)
  have hik
      : ∀ (Jj : Impure.Trace → List Val → Prop),
        (Code.LJ k j → ∀ tr vs, Jj tr vs → Jj' tr vs)
          → ImpureInv L R OP T K ps (J.set j Jj) (J'.set j Jj') ρ ρ' k k' := fun Jj hJ =>
    hi.subJ (hrJk Jj hJ) (hjfk Jj) htok.2 hi.kdom hsets.2
      (fun _ h => h)
      hlets.2.2 hcov.2 hnd.2.2.2.2.2.1 hnd'.2.2.2.2.2.1 hinK houtK hbk
      (fun z hz => by simp [Code.resetVars, hz])
      (fun z hz => by simp [Code.oprojVars, hz])
      (WinSub.of_nil fun _ => by simp [Code.setsAfterW])
  by_cases hl : Code.LJ k j
  · refine ihk K ps _ _ ρ ρ' tr Q (hik Jj' fun _ _ _ h => h)
      (hw Jj' fun tr' vs hlen hty hb => hJj' tr' vs hlen hty ?_)
    have hib : ImpureInv L R OP T K ps (J.set j Jj') (J'.set j Jj') ρ ρ' b b' :=
      hi.subJ
        (fun j' tr vs hl' h' => by
          by_cases hjj : j' = j
          · subst hjj; simp only [JEnv.set, ite_true] at h' ⊢; exact h'
          · simp only [JEnv.set, hjj, ite_false] at h' ⊢
            exact hi.rJ j' tr vs (by simp only [Code.LJ]; exact .inl ⟨hl, hl'⟩) h')
        (fun j' tr vs h' => by
          by_cases hjj : j' = j
          · subst hjj; exact hnd'.2.1
          · simp only [JEnv.set, hjj, ite_false] at h'
            exact fun h => hi.jfresh j' tr vs h' (houtB j' h))
        (htok.1 hl) hi.kdom hsets.1
        (fun _ h => h)
        hlets.2.1 hcov.1 hnd.2.2.2.2.1 hnd'.2.2.2.2.1 hinB houtB hbb
        (fun z hz => by simp [Code.resetVars, hz])
        (fun z hz => by simp [Code.oprojVars, hz])
        (WinSub.of_nil fun _ => by simp [Code.setsAfterW])
    refine ihb K ps _ _ _ _ _ Q (hib.bindAll qs.toList vs hnd.2.2.2.1 fun q hq => ?_) hb
    have hqm : q.fvarId ∈ qs.toList.map (·.fvarId) := List.mem_map_of_mem hq
    exact ⟨
      hi.bfresh _ (hinQ _ hqm),
      hi.fx (houtQ _ hqm),
      hnd.2.2.2.2.2.2.1 _ hqm,
      hnd'.2.2.2.2.2.2.1 _ hqm,
      hlets.1 q hq
    ⟩
  · exact ihk K ps _ _ ρ ρ' tr Q (hik (fun _ _ => True) fun h => absurd h hl)
      (hw _ fun _ _ _ _ _ => trivial)

variable (sig Δ L R OP) in
/-- The refinement of the alternatives of a `cases`. -/
def ImpureAltsGoal (T : TMap) (as as' : List (Alt .impure)) : Prop :=
  ∀ tn crt d K ps J J' ρ ρ' tr Q,
    ImpureInv L R OP T K ps J J' ρ ρ' (.cases ⟨tn, crt, d, ⟨as⟩⟩) (.cases ⟨tn, crt, d, ⟨as'⟩⟩)
      → AltsRel (fun _ k k' => Code.Wp sig Δ J ρ tr Q k → Code.Wp sig Δ J' ρ' tr Q k') as as'

theorem sim_alts_nil {T : TMap} : ImpureAltsGoal sig Δ L R OP T [] [] := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
  trivial

theorem ImpureInv.alts
    {T : TMap} {K ps : List FVarId} {J J' : JEnv} {ρ ρ' : ValEnv} {tn : Name} {crt : Expr}
    {d : FVarId} {a a' : Alt .impure} {k k' : Code .impure} {as as' : List (Alt .impure)}
    (ha : a.getCode = k) (ha' : a'.getCode = k') (hnalt : ∀ x y z h, a ≠ .alt x y z h)
    (hnalt' : ∀ x y z h, a' ≠ .alt x y z h) (hbk : ∀ z ∈ Code.binders k, z ∈ Code.binders k')
    (hba : ∀ z ∈ Alts.binders as, z ∈ Alts.binders as')
    (hi : ImpureInv L R OP T K ps J J' ρ ρ' (.cases ⟨tn, crt, d, ⟨a :: as⟩⟩)
      (.cases ⟨tn, crt, d, ⟨a' :: as'⟩⟩))
    : ImpureInv L R OP T K ps J J' ρ ρ' k k' ∧ ImpureInv L R OP T K ps J J' ρ ρ'
      (.cases ⟨tn, crt, d, ⟨as⟩⟩) (.cases ⟨tn, crt, d, ⟨as'⟩⟩) := by
  have e
      : ∀ {x : Alt .impure} {as : List (Alt .impure)},
        (∀ x₁ y z h, x ≠ .alt x₁ y z h)
          → ((Alts.TokOk R OP K (x :: as) ↔ Code.TokOk R OP K x.getCode ∧ Alts.TokOk R OP K as)
            ∧ (Alts.SetsUnprojected ps (x :: as)
              ↔ Code.SetsUnprojected ps x.getCode ∧ Alts.SetsUnprojected ps as)
            ∧ (Alts.LetsIn L (x :: as) ↔ Code.LetsIn L x.getCode ∧ Alts.LetsIn L as)
            ∧ (Alts.ReuseCoveredW (x :: as) ↔ Code.ReuseCoveredW x.getCode ∧ Alts.ReuseCoveredW as)
            ∧ Alts.binders (x :: as) = Code.binders x.getCode ++ Alts.binders as
            ∧ Alts.resetVars (x :: as) = Code.resetVars x.getCode ++ Alts.resetVars as
            ∧ Alts.oprojVars (x :: as) = Code.oprojVars x.getCode ++ Alts.oprojVars as
            ∧ (∀ j, Alts.LJ (x :: as) j ↔ Code.LJ x.getCode j ∨ Alts.LJ as j)) := by
    intro x as hx
    rcases x with ⟨_, _, _, h⟩ | ⟨_, _, _⟩ | ⟨_⟩
    · exact absurd rfl (hx _ _ _ h)
    all_goals
      simp [Alts.TokOk, Alts.SetsUnprojected, Alts.ReuseCoveredW, Alts.binders, Alts.resetVars,
        Alts.oprojVars, Alts.LJ, Alt.getCode]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e (as := as) hnalt
  have e5' : Alts.binders (a' :: as') = Code.binders a'.getCode ++ Alts.binders as' :=
    (e (as := as') hnalt').2.2.2.2.1
  subst ha ha'
  have htok := hi.tok
  simp only [Code.TokOk, e1] at htok
  have hsets := hi.sets
  simp only [Code.SetsUnprojected, e2] at hsets
  have hlets := e3.1 hi.lets.2
  have hcov := hi.cov
  simp only [Code.ReuseCoveredW, e4] at hcov
  have hnd := hi.ndi
  simp only [Code.binders, e5, List.nodup_append] at hnd
  have hnd' := hi.nd
  simp only [Code.binders, e5', List.nodup_append] at hnd'
  refine ⟨
    hi.sub htok.2.1 hi.kdom
      (fun _ _ h => h)
      hsets.1
      (fun _ h => h)
      hlets.1 hcov.1 hnd.1 hnd'.1
      (fun z hz => by simp [Code.binders, e5, hz])
      (fun z hz => by simp [Code.binders, e5', hz])
      hbk
      (fun z hz => by simp [Code.resetVars, e6, hz])
      (fun z hz => by simp [Code.oprojVars, e7, hz])
      (fun j hj => by simp only [Code.LJ, e8]; exact .inl hj)
      (WinSub.of_nil fun _ => by simp [Code.setsAfterW]),
    hi.sub (by simpa [Code.TokOk] using ⟨htok.1, htok.2.2⟩) hi.kdom
      (fun _ _ h => h)
      (by simpa [Code.SetsUnprojected] using hsets.2)
      (fun _ h => h)
      ⟨trivial, hlets.2⟩ (by simpa [Code.ReuseCoveredW] using hcov.2)
      (by simpa [Code.binders] using hnd.2.1) (by simpa [Code.binders] using hnd'.2.1)
      (fun z hz => by simp [Code.binders, e5] at hz ⊢; exact .inr hz)
      (fun z hz => by simp [Code.binders, e5'] at hz ⊢; exact .inr hz)
      (fun z hz => by simp only [Code.binders] at hz ⊢; exact hba z hz)
      (fun z hz => by simp [Code.resetVars, e6] at hz ⊢; exact .inr hz)
      (fun z hz => by simp [Code.oprojVars, e7] at hz ⊢; exact .inr hz)
      (fun j hj => by simp only [Code.LJ, e8] at hj ⊢; exact .inr hj)
      (WinSub.of_nil fun _ => by simp [Code.setsAfterW])
  ⟩

theorem sim_alts_ctor
    {T : TMap} {info : CtorInfo} {k k' : Code .impure} {h : Purity.impure = Purity.impure}
    {as as' : List (Alt .impure)} (hbk : ∀ z ∈ Code.binders k, z ∈ Code.binders k')
    (hba : ∀ z ∈ Alts.binders as, z ∈ Alts.binders as') (ihk : SimGoal sig Δ L R OP T k k')
    (iha : ImpureAltsGoal sig Δ L R OP T as as')
    : ImpureAltsGoal sig Δ L R OP T (.ctorAlt info k h :: as) (.ctorAlt info k' h :: as') := by
  intro tn crt d K ps J J' ρ ρ' tr Q hi
  obtain ⟨hik, hia⟩ :=
    ImpureInv.alts (a := .ctorAlt info k h) (a' := .ctorAlt info k' h) rfl rfl
      (fun _ _ _ _ h => nomatch h)
      (fun _ _ _ _ h => nomatch h)
      hbk hba hi
  exact ⟨⟨rfl, ihk K ps J J' ρ ρ' tr Q hik⟩, iha tn crt d K ps J J' ρ ρ' tr Q hia⟩

theorem sim_alts_default
    {T : TMap} {k k' : Code .impure} {as as' : List (Alt .impure)}
    (hbk : ∀ z ∈ Code.binders k, z ∈ Code.binders k')
    (hba : ∀ z ∈ Alts.binders as, z ∈ Alts.binders as') (ihk : SimGoal sig Δ L R OP T k k')
    (iha : ImpureAltsGoal sig Δ L R OP T as as')
    : ImpureAltsGoal sig Δ L R OP T (.default k :: as) (.default k' :: as') := by
  intro tn crt d K ps J J' ρ ρ' tr Q hi
  obtain ⟨hik, hia⟩ :=
    ImpureInv.alts (a := .default k) (a' := .default k') rfl rfl
      (fun _ _ _ _ h => nomatch h)
      (fun _ _ _ _ h => nomatch h)
      hbk hba hi
  exact ⟨ihk K ps J J' ρ ρ' tr Q hik, iha tn crt d K ps J J' ρ ρ' tr Q hia⟩

theorem sim_cases
    {T : TMap} {tn : Name} {crt : Expr} {d : FVarId} {as as' : List (Alt .impure)}
    (iha : ImpureAltsGoal sig Δ L R OP T as as')
    : SimGoal sig Δ L R OP T (.cases ⟨tn, crt, d, ⟨as⟩⟩) (.cases ⟨tn, crt, d, ⟨as'⟩⟩) := by
  intro K ps J J' ρ ρ' tr Q hi hw
  have htok := hi.tok
  simp only [Code.TokOk] at htok
  cases hd : ρ d with
  | none =>
    cases hw with
    | cases hd' => simp [hd] at hd'
  | some dv =>
    exact Code.Wp.cases_of_altsRel (c := ⟨tn, crt, d, ⟨as⟩⟩) rfl
      ((hi.r1_eq (by simp [Code.setsAfterW]) htok.1 hd).trans hd.symm)
      (iha tn crt d K ps J J' ρ ρ' tr Q hi)
      (fun _ _ _ _ hr => hr)
      hw

end

end Lean.Compiler.LCNF.ERSpec
