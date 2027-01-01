module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv

/-!
The output of `explicitRc` is its input with `inc` and `dec` instructions inserted and some array
accesses replaced by their borrowing variants (`Code.RcIns`). The Impure-level semantics ignores `inc`
and `dec`, so the output satisfies the contracts of the input when the borrowing variants have the
contracts of the originals.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem
open Sem.Impure

/-- `v'` is `v`, or a call of the borrowing variant of the array access `v`. -/
def RenameOk (v v' : LetValue .impure) : Prop :=
  v' = v ∨ ∃ f fB as h h', (f, fB) ∈ borrowedVariants ∧ v = .fap f as h ∧ v' = .fap fB as h'

mutual

inductive Code.RcIns : Code .impure → Code .impure → Prop
  | inc {c c' x n chk p h} : Code.RcIns c c' → Code.RcIns c (.inc x n chk p c' h)
  | dec {c c' x n chk p o h} : Code.RcIns c c' → Code.RcIns c (.dec x n chk p o c' h)
  | let_ {x bn ty v v' k k'}
    : RenameOk v v' → Code.RcIns k k' → Code.RcIns (.let ⟨x, bn, ty, v⟩ k) (.let ⟨x, bn, ty, v'⟩ k')
  | letValues {ps f as k k' h}
    : Code.RcIns k k' → Code.RcIns (.letValues ps f as k h) (.letValues ps f as k' h)
  | jp {j bn ps ps' ty b b' k k'}
    : ps'.toList.map (·.fvarId) = ps.toList.map (·.fvarId)
      → ps'.toList.map (·.type) = ps.toList.map (·.type)
      → Code.RcIns b b' → Code.RcIns k k'
      → Code.RcIns (.jp ⟨j, bn, ps, ty, b⟩ k) (.jp ⟨j, bn, ps', ty, b'⟩ k')
  | cases {tn rt d alts alts'}
    : Alts.RcIns alts alts' → Code.RcIns (.cases ⟨tn, rt, d, ⟨alts⟩⟩) (.cases ⟨tn, rt, d, ⟨alts'⟩⟩)
  | jmp {j as} : Code.RcIns (.jmp j as) (.jmp j as)
  | ret {x} : Code.RcIns (.return x) (.return x)
  | returnValues {as h} : Code.RcIns (.returnValues as h) (.returnValues as h)
  | unreach {ty} : Code.RcIns (.unreach ty) (.unreach ty)
  | uset {x i y k k' h} : Code.RcIns k k' → Code.RcIns (.uset x i y k h) (.uset x i y k' h)
  | sset {x i off y ty k k' h}
    : Code.RcIns k k' → Code.RcIns (.sset x i off y ty k h) (.sset x i off y ty k' h)

inductive Alts.RcIns : List (Alt .impure) → List (Alt .impure) → Prop
  | nil : Alts.RcIns [] []
  | ctor {info k k' h as as'}
    : Code.RcIns k k' → Alts.RcIns as as'
      → Alts.RcIns (.ctorAlt info k h :: as) (.ctorAlt info k' h :: as')
  | default {k k' as as'}
    : Code.RcIns k k' → Alts.RcIns as as' → Alts.RcIns (.default k :: as) (.default k' :: as')

end

/-! ## Conditions on all instructions -/

theorem Alts.RcIns.infos {as as' : List (Alt .impure)} (h : Alts.RcIns as as')
    : as'.map Alt.info? = as.map Alt.info? := by
  induction h using Alts.RcIns.rec (motive_1 := fun _ _ _ => True) <;> simp_all [Alt.info?]

/-- `Code.RcIns` preserves `Code.All P` if each of its rules preserves `P`. -/
theorem Code.RcIns.all
    {P : Code .impure → Prop} (hP : ∀ {c c'}, Code.RcIns c c' → P c → P c')
    {c c' : Code .impure} (h : Code.RcIns c c')
    : Code.All P c → Code.All P c' := by
  induction h using Code.RcIns.rec (motive_2 := fun as as' _ => Alts.All P as → Alts.All P as') with
  | inc h ih => exact fun hc => ⟨hP (.inc h) hc.root, ih hc⟩
  | dec h ih => exact fun hc => ⟨hP (.dec h) hc.root, ih hc⟩
  | let_ hr h ih => exact fun hc => ⟨hP (.let_ hr h) hc.1, ih hc.2⟩
  | letValues h ih => exact fun hc => ⟨hP (.letValues h) hc.1, ih hc.2⟩
  | jp hids htys hb hk ihb ihk => exact fun hc => ⟨hP (.jp hids htys hb hk) hc.1, ihb hc.2.1, ihk hc.2.2⟩
  | cases h ih => exact fun hc => ⟨hP (.cases h) hc.1, ih hc.2⟩
  | uset h ih => exact fun hc => ⟨hP (.uset h) hc.1, ih hc.2⟩
  | sset h ih => exact fun hc => ⟨hP (.sset h) hc.1, ih hc.2⟩
  | ctor _ _ ihk iha hc | default _ _ ihk iha hc => exact ⟨ihk hc.1, iha hc.2⟩
  | nil => trivial
  | _ => exact id

/--
`Code.RcIns` preserves a condition on the instructions that holds of `inc` and `dec` and that the
renaming of an array access preserves.
-/
theorem Code.RcIns.allH
    {H : Head → Prop}
    (hinc : ∀ x n chk p, H (.inc x n chk p)) (hdec : ∀ x n chk p o, H (.dec x n chk p o))
    (hlet : ∀ x bn ty v v', RenameOk v v' → H (.let ⟨x, bn, ty, v⟩) → H (.let ⟨x, bn, ty, v'⟩))
    (hjp : ∀ j bn ps ps' ty,
      ps'.toList.map (·.fvarId) = ps.toList.map (·.fvarId)
        → ps'.toList.map (·.type) = ps.toList.map (·.type)
        → H (.jp j bn ps ty) → H (.jp j bn ps' ty))
    {c c' : Code .impure} (h : Code.RcIns c c')
    : Code.AllH H c → Code.AllH H c' := by
  refine h.all fun h => ?_
  cases h with
  | inc => exact fun _ => hinc ..
  | dec => exact fun _ => hdec ..
  | let_ hr => exact hlet _ _ _ _ _ hr
  | jp hids htys => exact hjp _ _ _ _ _ hids htys
  | cases h => simp only [Head.lift_cases, Cases.alts, h.infos]; exact id
  | _ => exact id

/-! ## Semantics -/

/--
The borrowing variants of the array accesses have the result types of the originals and take
arguments of their types.
-/
def SigAgree (sig : Sigs) : Prop :=
  ∀ f fB,
    (f, fB) ∈ borrowedVariants
      → sig.ret fB = sig.ret f ∧ sig.resultLayout fB = sig.resultLayout f
        ∧ ∀ psB,
          sig.params fB = some psB
            → ∃ ps, sig.params f = some ps ∧ ps.toList.map (·.type) = psB.toList.map (·.type)

theorem Impure.Val.hasTys_of_types
    : ∀ {ps ps' : List (Param .impure)} {vs : List Val},
      ps.map (·.type) = ps'.map (·.type) → Val.HasTys ps vs → Val.HasTys ps' vs
  | [], [], [], _, h => h
  | p :: ps, p' :: ps', v :: vs, he, ⟨hv, h⟩ => by
    simp only [List.map_cons, List.cons.injEq] at he
    exact ⟨he.1 ▸ hv, Impure.Val.hasTys_of_types he.2 h⟩
  | [], _ :: _, _, he, _
  | _ :: _, [], _, he, _ => by
    simp at he
  | [], [], _ :: _, _, h
  | _ :: _, _ :: _, [], _, h =>
    h.elim

theorem RenameOk.impureWp
    {sig : Sigs} {Δ : Env} (hsig : SigAgree sig) (hΔ : BorrowedContractsAgree Δ)
    {v v' : LetValue .impure} (h : RenameOk v v')
    {ρ : ValEnv} {ty : Expr} {t : Impure.Trace} {K : Impure.Post}
    : LetValue.wp sig Δ ρ ty v t K → LetValue.wp sig Δ ρ ty v' t K := by
  rcases h with rfl | ⟨f, fB, as, h, h', hm, rfl, rfl⟩
  · exact id
  · simp only [LetValue.wp, Impure.Call, hΔ f fB hm, (hsig f fB hm).1, (hsig f fB hm).2.1]
    refine Option.Holds.mono_bind fun vs ⟨h1, h2⟩ => ⟨fun psB hpsB => ?_, h2⟩
    obtain ⟨ps, hps, he⟩ := (hsig f fB hm).2.2 psB hpsB
    exact Impure.Val.hasTys_of_types he (h1 ps hps)

theorem ValEnv.bindAll_of_fvarIds {ρ : ValEnv}
    : ∀ {ps ps' : List (Param .impure)} {vs : List Val},
      ps'.map (·.fvarId) = ps.map (·.fvarId) → ρ.bindAll ps' vs = ρ.bindAll ps vs
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | _ :: ps, _ :: ps', v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [ValEnv.bindAll, h.1]
    exact ValEnv.bindAll_of_fvarIds h.2
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

mutual

theorem Code.RcIns.impureWp
    {sig : Sigs} {Δ : Env} (hsig : SigAgree sig) (hΔ : BorrowedContractsAgree Δ)
    {c c' : Code .impure} (h : Code.RcIns c c')
    : ∀ {J ρ t Q}, Code.Wp sig Δ J ρ t Q c → Code.Wp sig Δ J ρ t Q c' := by
  intro J ρ t Q hc
  match h with
  | .inc h => exact .inc (Code.RcIns.impureWp hsig hΔ h hc)
  | .dec h => exact .dec (Code.RcIns.impureWp hsig hΔ h hc)
  | .let_ hv hk =>
    simp only [impureWp_unfold] at hc ⊢
    exact RenameOk.impureWp hsig hΔ hv
      (LetValue.wp_mono' (fun _ r hr => ⟨hr.1, Code.RcIns.impureWp hsig hΔ hk hr.2⟩) hc)
  | .letValues hk =>
    cases hc with
    | letValues K hev hvc hcont =>
      exact .letValues K hev hvc fun t' rvs hrvs => Code.RcIns.impureWp hsig hΔ hk (hcont t' rvs hrvs)
  | .jp hids htys hb hk =>
    have hsz : _ = _ := congrArg List.length hids
    simp only [List.length_map, Array.length_toList] at hsz
    simp only [Code.Wp.jp_iff] at hc ⊢
    intro Jj hJj
    refine Code.RcIns.impureWp hsig hΔ hk (hc Jj fun t' vs hlen hty hb₁ => ?_)
    have hb₂ := Code.RcIns.impureWp hsig hΔ hb hb₁
    rw [← ValEnv.bindAll_of_fvarIds hids] at hb₂
    exact hJj t' vs (hlen.trans hsz.symm) (Impure.Val.hasTys_of_types htys.symm hty) hb₂
  | @Code.RcIns.cases tn rt d as as' ha =>
    exact Code.Wp.cases_of_altsRel (c := ⟨tn, rt, d, ⟨as⟩⟩) (c' := ⟨tn, rt, d, ⟨as'⟩⟩) rfl rfl
      (Alts.RcIns.altsRel hsig hΔ ha)
      (fun _ _ _ _ hr => hr)
      hc
  | .jmp | .ret | .returnValues | .unreach =>
    exact hc
  | .uset hk | .sset hk =>
    cases hc <;> constructor <;> first | assumption | exact Code.RcIns.impureWp hsig hΔ hk ‹_›

theorem Alts.RcIns.altsRel
    {sig : Sigs} {Δ : Env} (hsig : SigAgree sig) (hΔ : BorrowedContractsAgree Δ)
    {alts alts' : List (Alt .impure)} (h : Alts.RcIns alts alts')
    : AltsRel
      (fun _ k k' => ∀ {J ρ t Q}, Code.Wp sig Δ J ρ t Q k → Code.Wp sig Δ J ρ t Q k')
      alts alts' :=
  match h with
  | .nil => trivial
  | .ctor hk ha => ⟨⟨rfl, Code.RcIns.impureWp hsig hΔ hk⟩, Alts.RcIns.altsRel hsig hΔ ha⟩
  | .default hk ha => ⟨Code.RcIns.impureWp hsig hΔ hk, Alts.RcIns.altsRel hsig hΔ ha⟩

end

/-! ## The model inserts instructions -/

theorem RenameOk.fv_iff {v v' : LetValue .impure} (h : RenameOk v v') (y : FVarId)
    : LetValue.fv v' y ↔ LetValue.fv v y := by
  rcases h with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> exact Iff.rfl

theorem Code.RcPrefix.rcIns {ctx PI PD c k k'} (h : Code.RcPrefix ctx PI PD k k')
    (hc : Code.RcIns c k) : Code.RcIns c k' := by
  induction h with
  | refl => exact hc
  | inc _ _ _ ih => exact .inc ih
  | decAnnot _ _ _ ih | decPlain _ _ ih => exact .dec ih

theorem borrowedValue_fap (L : LiveVars) (x : FVarId) (f : Name) (args : Array (Arg .impure)) (h)
    : (¬(DerivableName f ∧ L.borrows.contains x = true)
        ∧ borrowedValue L x (.fap f args h) = .fap f args h)
      ∨ (DerivableName f ∧ L.borrows.contains x = true
        ∧ ∃ fB,
          (f, fB) ∈ borrowedVariants ∧ borrowedValue L x (.fap f args h) = .fap fB args h) := by
  simp [borrowedValue, DerivableName, borrowedVariants, builtins]
  grind

theorem renameOk_borrowedValue (L : LiveVars) (x : FVarId) (v : LetValue .impure)
    : RenameOk v (borrowedValue L x v) := by
  cases v with
  | fap f args h =>
    rcases borrowedValue_fap L x f args h with ⟨-, he⟩ | ⟨-, -, fB, hmem, he⟩
    · exact .inl he
    · exact .inr ⟨f, fB, args, h, h, hmem, rfl, he⟩
  | _ => exact .inl rfl

theorem rcIns_letCodeF
    {decl : LetDecl .impure} {k k' : Code .impure} (h : Code.RcIns k k')
    (sp : Name → Array (Param .impure)) (ctx : Context) (L : LiveVars)
    : Code.RcIns (.let decl k) (letCodeF sp ctx L decl k') := by
  obtain ⟨k'', h₁, h₂⟩ := rcPrefix_letCodeF sp ctx L decl k'
  exact h₂.rcIns (.let_ (renameOk_borrowedValue L decl.fvarId decl.value) (h₁.rcIns h))

def AltRel : Alt .impure → Alt .impure → Prop
  | .ctorAlt i k _, .ctorAlt i' k' _ => i' = i ∧ Code.RcIns k k'
  | .default k, .default k' => Code.RcIns k k'
  | _, _ => False

theorem alts_rcIns_map
    (l : List (Alt .impure)) (f : Alt .impure → Alt .impure) (hf : ∀ a ∈ l, AltRel a (f a))
    : Alts.RcIns l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have ha := hf a (by simp)
    have hl := ih fun b hb => hf b (by simp [hb])
    rw [List.map_cons]
    revert ha
    cases a <;> cases f _ <;> simp only [AltRel] <;> intro ha
    all_goals first | exact ha.elim | skip
    · obtain ⟨rfl, hk⟩ := ha; exact .ctor hk hl
    · exact .default ha hl

theorem arr_map_mk {α β : Type} (f : α → β) (l : List α) : Array.map f ⟨l⟩ = ⟨l.map f⟩ :=
  Array.ext' (Array.toList_map (f := f) (xs := ⟨l⟩))

theorem codeF_rcIns
    (sp : Name → Array (Param .impure)) (jp : FVarId → Array (Param .impure)) (ctx : Context)
    (c : Code .impure) (hsup : Code.RcSupported c)
    : Code.RcIns c (codeF sp jp ctx c).1 := by
  match c with
  | .let decl k =>
    rw [codeF]
    exact rcIns_letCodeF (codeF_rcIns sp jp _ k hsup.2) sp _ _
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    rw [codeF]
    exact .jp (jpParamsF_fvarIds ps _) (jpParamsF_types ps _)
      ((rcPrefix_addDecForDeadParamsF ..).rcIns (codeF_rcIns sp jp _ b hsup.1))
      (codeF_rcIns sp _ _ k hsup.2)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    rw [codeF]
    simp only [Cases.alts, arr_map_mk, List.map_map]
    refine .cases (alts_rcIns_map _ _ fun a ha => ?_)
    have hsa := Alts.rcSupported_mem hsup ha
    have hlt :=
      Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (by simpa using ha)
    match a, hsa, hlt with
    | .ctorAlt i k h, hsa, hlt =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      simp only [Function.comp_apply, Alt.updateCode, AltRel]
      exact ⟨trivial, (rcPrefix_addPrologF ..).rcIns (codeF_rcIns sp jp _ k hsa)⟩
    | .default k, hsa, hlt =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      simp only [Function.comp_apply, Alt.updateCode, AltRel]
      exact (rcPrefix_addPrologF ..).rcIns (codeF_rcIns sp jp _ k hsa)
  | .jmp j args =>
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).rcIns .jmp
  | .letValues results f args k h =>
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).rcIns (.letValues
      ((rcPrefix_addDecAfterFullAppF ..).rcIns
        ((rcPrefix_addDecForDeadParamsF ..).rcIns (codeF_rcIns sp jp _ k hsup))))
  | .returnValues args h =>
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).rcIns .returnValues
  | .return x =>
    rw [codeF]
    dsimp only
    split
    · exact (rcPrefix_addIncF (PI := fun _ => True) (PD := fun _ => False) trivial _ _).rcIns .ret
    · exact .ret
  | .uset x i y k h =>
    rw [codeF]
    exact .uset (codeF_rcIns sp jp _ k hsup)
  | .sset x i off y ty k h =>
    rw [codeF]
    exact .sset (codeF_rcIns sp jp _ k hsup)
  | .unreach ty => rw [codeF]; exact .unreach
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. => exact hsup.elim
termination_by sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

end Lean.Compiler.LCNF.ExplicitRcModel
