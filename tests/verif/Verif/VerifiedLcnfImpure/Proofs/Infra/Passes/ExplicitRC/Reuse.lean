module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap
import all Lean.Compiler.LCNF.Basic

/-!
The output of `explicitRc` satisfies `Decl.ReuseUnannotated`: an annotated `dec` targets a variable
bound by `reuse` only in the constructor alternatives of a `cases` on it. The pass also keeps
`Decl.SetsUnprojected`.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

mutual

def Code.ctorVars : Code .impure → List FVarId
  | .let decl k =>
    (match decl.value with
        | .ctor .. => [decl.fvarId]
        | _ => [])
      ++ Code.ctorVars k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ctorVars b ++ Code.ctorVars k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ctorVars alts
  | .letValues _ _ _ k _
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.ctorVars k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.ctorVars : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ctorVars k ++ Alts.ctorVars alts

end

mutual

theorem Code.count_ctorVars_reuseVars
    : ∀ (c : Code .impure) (x : FVarId),
      (Code.ctorVars c).count x + (Code.reuseVars c).count x ≤ (Code.binders c).count x
  | .let decl k, x => by
    have := Code.count_ctorVars_reuseVars k x
    simp only [Code.ctorVars, Code.reuseVars, Code.binders, List.count_append, List.count_cons]
    cases decl.value <;> simp only [List.count_nil, List.count_cons] <;> split <;> omega
  | .jp ⟨j, _, ps, _, b⟩ k, x => by
    have := Code.count_ctorVars_reuseVars b x
    have := Code.count_ctorVars_reuseVars k x
    simp only [Code.ctorVars, Code.reuseVars, Code.binders, List.count_append, List.count_cons]
    omega
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x => by
    simp only [Code.ctorVars, Code.reuseVars, Code.binders]
    exact Alts.count_ctorVars_reuseVars alts x
  | .letValues ps _ _ k _, x => by
    have := Code.count_ctorVars_reuseVars k x
    simp only [Code.ctorVars, Code.reuseVars, Code.binders, List.count_append]
    omega
  | .oset _ _ _ k _, x
  | .uset _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .setTag _ _ k _, x
  | .inc _ _ _ _ k _, x
  | .dec _ _ _ _ _ k _, x
  | .del _ k _, x => by
    simp only [Code.ctorVars, Code.reuseVars, Code.binders]
    exact Code.count_ctorVars_reuseVars k x
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ => by
    simp [Code.ctorVars, Code.reuseVars]

theorem Alts.count_ctorVars_reuseVars
    : ∀ (alts : List (Alt .impure)) (x : FVarId),
      (Alts.ctorVars alts).count x + (Alts.reuseVars alts).count x ≤ (Alts.binders alts).count x
  | [], _ => by simp [Alts.ctorVars, Alts.reuseVars, Alts.binders]
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x => by
    have := Code.count_ctorVars_reuseVars k x
    have := Alts.count_ctorVars_reuseVars alts x
    simp only [Alts.ctorVars, Alts.reuseVars, Alts.binders, List.count_append]
    omega

end

variable {c k : Code .impure} {x : FVarId} {rs ns : List FVarId} {ctx : Context}

theorem Code.ctorVars_not_reuse (h : (Code.binders c).Nodup) (hx : x ∈ Code.ctorVars c)
    : x ∉ Code.reuseVars c := fun hr => by
  have := Code.count_ctorVars_reuseVars c x
  have h1 := List.count_pos_iff.2 hx
  have h2 := List.count_pos_iff.2 hr
  have h3 := List.nodup_iff_count.1 h x
  omega

mutual

def Code.otherBinders : Code .impure → List FVarId
  | .let decl k =>
    (match decl.value with
        | .reuse .. => if decl.type.isDefiniteRef then [decl.fvarId] else []
        | _ => [decl.fvarId])
      ++ Code.otherBinders k
  | .jp ⟨j, _, ps, _, body⟩ k =>
    j :: ps.toList.map (·.fvarId) ++ Code.otherBinders body ++ Code.otherBinders k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.otherBinders alts
  | .letValues ps _ _ k _ =>
    ps.toList.map (·.fvarId) ++ Code.otherBinders k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.otherBinders k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.otherBinders : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.otherBinders k ++ Alts.otherBinders alts

end

mutual

theorem Code.count_reuseVarsNonObj
    : ∀ (c : Code .impure) (x : FVarId),
      (Code.reuseVarsNonObj c).count x + (Code.otherBinders c).count x = (Code.binders c).count x
  | .let ⟨fv, _, ty, v⟩ k, x => by
    have := Code.count_reuseVarsNonObj k x
    simp only [Code.reuseVarsNonObj, Code.otherBinders, Code.binders, List.count_append]
    cases v <;> (try by_cases h : ty.isDefiniteRef = true) <;> simp [h, List.count_cons] <;> omega
  | .jp ⟨j, _, ps, _, b⟩ k, x => by
    have := Code.count_reuseVarsNonObj b x
    have := Code.count_reuseVarsNonObj k x
    simp only [Code.reuseVarsNonObj, Code.otherBinders, Code.binders, List.count_append,
      List.count_cons, List.cons_append]
    omega
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x => by
    simp only [Code.reuseVarsNonObj, Code.otherBinders, Code.binders]
    exact Alts.count_reuseVarsNonObj alts x
  | .letValues ps _ _ k _, x => by
    have := Code.count_reuseVarsNonObj k x
    simp only [Code.reuseVarsNonObj, Code.otherBinders, Code.binders, List.count_append]
    omega
  | .oset _ _ _ k _, x
  | .uset _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .setTag _ _ k _, x
  | .inc _ _ _ _ k _, x
  | .dec _ _ _ _ _ k _, x
  | .del _ k _, x => by
    simp only [Code.reuseVarsNonObj, Code.otherBinders, Code.binders]
    exact Code.count_reuseVarsNonObj k x
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ => by
    simp [Code.reuseVarsNonObj, Code.otherBinders, Code.binders]

theorem Alts.count_reuseVarsNonObj
    : ∀ (alts : List (Alt .impure)) (x : FVarId),
      (Alts.reuseVarsNonObj alts).count x + (Alts.otherBinders alts).count x
        = (Alts.binders alts).count x
  | [], _ => by simp [Alts.reuseVarsNonObj, Alts.otherBinders, Alts.binders]
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x => by
    have := Code.count_reuseVarsNonObj k x
    have := Alts.count_reuseVarsNonObj alts x
    simp only [Alts.reuseVarsNonObj, Alts.otherBinders, Alts.binders, List.count_append]
    omega

end

theorem Code.otherBinders_not_nonObj (h : (Code.binders c).Nodup) (hx : x ∈ Code.otherBinders c)
    : x ∉ Code.reuseVarsNonObj c := fun hr => by
  have := Code.count_reuseVarsNonObj c x
  have h1 := List.count_pos_iff.2 hx
  have h2 := List.count_pos_iff.2 hr
  have h3 := List.nodup_iff_count.1 h x
  omega

theorem Code.reuseVarsNonObj_binders (hx : x ∈ Code.reuseVarsNonObj c) : x ∈ Code.binders c := by
  have := Code.count_reuseVarsNonObj c x
  have h1 := List.count_pos_iff.2 hx
  exact List.count_pos_iff.1 (by omega)

theorem Code.RcIns.reuseVars {c' : Code .impure} (h : Code.RcIns c c')
    : Code.reuseVars c' = Code.reuseVars c := by
  induction h using
    Code.RcIns.rec (motive_2 := fun as as' _ => Alts.reuseVars as' = Alts.reuseVars as)
  case let_ hr _ ih =>
    simp only [Code.reuseVars, ih]
    rcases hr with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> rfl
  all_goals grind [Code.reuseVars, Alts.reuseVars]

theorem Code.RcIns.reuseVarsNonObj {c' : Code .impure} (h : Code.RcIns c c')
    : Code.reuseVarsNonObj c' = Code.reuseVarsNonObj c := by
  induction h using
    Code.RcIns.rec (motive_2 := fun as as' _ => Alts.reuseVarsNonObj as' = Alts.reuseVarsNonObj as)
  case let_ hr _ ih =>
    simp only [Code.reuseVarsNonObj, ih]
    rcases hr with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> rfl
  all_goals grind [Code.reuseVarsNonObj, Alts.reuseVarsNonObj]

/--
Every variable with a constructor annotation in the variable map avoids `rs`, and every variable of
`rs` known to be a reference avoids `ns`.
-/
def AnnotAvoids (rs ns : List FVarId) (ctx : Context) : Prop :=
  ∀ x vi,
    Std.TreeMap.get? ctx.varMap x = some vi
      → (vi.ctorInfo.isSome → x ∉ rs) ∧ (vi.isDefiniteRef = true → x ∈ rs → x ∉ ns)

theorem AnnotAvoids.filter (h : AnnotAvoids rs ns ctx) (d : FVarId)
    : AnnotAvoids (rs.filter (· ≠ d)) ns ctx := fun x vi hx => ⟨
  fun hc hm => (h x vi hx).1 hc (List.mem_filter.1 hm).1,
  fun hd hm => (h x vi hx).2 hd (List.mem_filter.1 hm).1
⟩

theorem AnnotAvoids.get_some {P : VarInfo → Prop} (hP : ¬ P default) (hx : P (ctx.varMap.get! x))
    : ∃ vi, Std.TreeMap.get? ctx.varMap x = some vi ∧ P vi := by
  have key
      : ∀ t : Std.TreeMap FVarId VarInfo (fun a b => Name.quickCmp a.name b.name),
        P (t.get! x) → ∃ vi, t.get? x = some vi ∧ P vi := by
    intro t ht
    rw [Std.TreeMap.get!_eq_getElem!, Std.TreeMap.getElem!_eq_get!_getElem?,
        ← Std.TreeMap.get?_eq_getElem?]
      at ht
    revert ht
    cases t.get? x with
    | none => intro ht; exact (hP ht).elim
    | some vi => exact fun ht => ⟨vi, rfl, ht⟩
  exact key ctx.varMap hx

theorem AnnotAvoids.get! (h : AnnotAvoids rs ns ctx) (hx : (ctx.varMap.get! x).ctorInfo.isSome)
    : x ∉ rs := by
  obtain ⟨vi, h1, h2⟩ := AnnotAvoids.get_some (P := fun vi => vi.ctorInfo.isSome) (by decide) hx
  exact (h x vi h1).1 h2

theorem AnnotAvoids.getDef!
    (h : AnnotAvoids rs ns ctx) (hx : (ctx.varMap.get! x).isDefiniteRef = true)
    : x ∈ rs → x ∉ ns := by
  obtain ⟨vi, h1, h2⟩ :=
    AnnotAvoids.get_some (P := fun vi => vi.isDefiniteRef = true) (by decide) hx
  exact (h x vi h1).2 h2

local notation "NRA" => Code.NoReuseAnnot

theorem Code.RcPrefix.nra {PI PD k k'} (hc : AnnotAvoids rs ns ctx)
    (h : Code.RcPrefix ctx PI PD k k') (hk : NRA rs ns k) : NRA rs ns k' := by
  induction h with
  | refl => exact hk
  | inc _ _ _ ih =>
    simp only [Code.NoReuseAnnot, Bool.not_eq_false']
    exact ⟨fun hd => hc.getDef! hd, ih⟩
  | decAnnot _ _ hci ih =>
    simp only [Code.NoReuseAnnot]
    have hx := hc.get! (by rw [hci]; rfl)
    exact ⟨fun _ => hx, fun _ hr => absurd hr hx, ih⟩
  | decPlain _ _ ih =>
    simp only [Code.NoReuseAnnot, Bool.not_eq_false']
    exact ⟨by simp, fun hd => hc.getDef! hd, ih⟩

theorem nra_letCodeF
    (hc : AnnotAvoids rs ns ctx)
    {decl : LetDecl .impure}
    (h : NRA rs ns k) (sp : Name → Array (Param .impure)) (L : LiveVars)
    : NRA rs ns (letCodeF sp ctx L decl k) := by
  obtain ⟨k', h₁, h₂⟩ := rcPrefix_letCodeF sp ctx L decl k
  exact h₂.nra hc (by simp only [Code.NoReuseAnnot]; exact h₁.nra hc h)

theorem AnnotAvoids.letCtx
    (hc : AnnotAvoids rs ns ctx)
    {decl : LetDecl .impure}
    (hd : decl.fvarId ∈ (match decl.value with
        | .ctor .. => [decl.fvarId]
        | _ => [])
      → decl.fvarId ∉ rs)
    (hdn : decl.type.isDefiniteRef = true → decl.fvarId ∉ ns)
    : AnnotAvoids rs ns (letCtx ctx decl) := by
  intro x vi hx
  simp only [ExplicitRcModel.letCtx, Context.addDerivedLetDecl_varMap, FVarIdMap.get?_insert] at hx
  split at hx
  · subst x
    cases hx
    refine ⟨fun hs => ?_, fun hdr _ => hdn hdr⟩
    apply hd
    revert hs
    split <;> rename_i heq <;> simp [heq]
  · exact hc x vi hx

theorem AnnotAvoids.paramCtx (hc : AnnotAvoids rs ns ctx) (p : Param .impure) (hp : p.fvarId ∉ ns)
    : AnnotAvoids rs ns (paramCtx ctx p) := by
  have hm
      : (ExplicitRcModel.paramCtx ctx p).varMap
        = ctx.varMap.insert p.fvarId {
          isPossibleRef := p.type.isPossibleRef
          isDefiniteRef := p.type.isDefiniteRef
          persistent := false
          idx := ctx.idx
          ctorInfo := none
        } := by
    unfold ExplicitRcModel.paramCtx; split <;> rfl
  intro x vi hx
  rw [hm, FVarIdMap.get?_insert] at hx
  split at hx
  · rename_i he
    cases hx
    have : x = p.fvarId := by simpa using he
    subst this
    exact ⟨by simp, fun _ _ => hp⟩
  · exact hc x vi hx

theorem AnnotAvoids.paramsCtx
    (hc : AnnotAvoids rs ns ctx) (ps : Array (Param .impure)) (hps : ∀ p ∈ ps.toList, p.fvarId ∉ ns)
    : AnnotAvoids rs ns (paramsCtx ctx ps) := by
  unfold ExplicitRcModel.paramsCtx
  rw [← Array.foldl_toList]
  generalize ps.toList = l at hps
  induction l generalizing ctx with
  | nil => exact hc
  | cons p l ih => exact ih (hc.paramCtx p (hps p (.head _))) fun q hq => hps q (.tail _ hq)

theorem AnnotAvoids.ctorAltCtx
    (hc : AnnotAvoids rs ns ctx) {d : FVarId} (hd : d ∉ rs) (c : CtorInfo)
    : AnnotAvoids rs ns (ctorAltCtx ctx d c) := by
  intro x vi hx
  simp only [ExplicitRcModel.ctorAltCtx] at hx
  split at hx
  · rw [FVarIdMap.get?_insert] at hx
    split at hx
    · rename_i he
      have : x = d := by simpa using he
      subst this
      exact ⟨fun _ => hd, fun _ hr => absurd hr hd⟩
    · exact hc x vi hx
  · exact hc x vi hx

/-- The forget set of the alternative `a` of a `cases` on `d`. -/
def altRs (rs : List FVarId) (d : FVarId) : Alt .impure → List FVarId
  | .ctorAlt .. => rs.filter (· ≠ d)
  | _ => rs

theorem Alts.nra_of_mem {d : FVarId}
    : ∀ (alts : List (Alt .impure)),
      (∀ a ∈ alts, NRA (altRs rs d a) ns a.getCode) → Alts.NoReuseAnnot rs ns d alts
  | [], _ => by simp [Alts.NoReuseAnnot]
  | a :: alts, h => by
    have ha := h a (.head _)
    have hl := Alts.nra_of_mem alts fun b hb => h b (.tail _ hb)
    cases a <;> simp only [Alts.NoReuseAnnot, Alt.getCode, altRs] at ha ⊢ <;> exact ⟨ha, hl⟩

theorem Alts.ctorVars_mem
    : ∀ {alts : List (Alt .impure)} {a : Alt .impure},
      a ∈ alts → ∀ x ∈ Code.ctorVars a.getCode, x ∈ Alts.ctorVars alts
  | [], _, ha, _, _ => by cases ha
  | b :: alts, a, ha, x, hx => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> simp only [Alts.ctorVars, Alt.getCode, List.mem_append] at hx ⊢ <;> exact .inl hx
    · cases b <;> simp only [Alts.ctorVars, List.mem_append]
        <;> exact .inr (Alts.ctorVars_mem ha' x hx)

theorem Alts.otherBinders_mem
    : ∀ {alts : List (Alt .impure)} {a : Alt .impure},
      a ∈ alts → ∀ x ∈ Code.otherBinders a.getCode, x ∈ Alts.otherBinders alts
  | [], _, ha, _, _ => by cases ha
  | b :: alts, a, ha, x, hx => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> simp only [Alts.otherBinders, Alt.getCode, List.mem_append] at hx ⊢
        <;> exact .inl hx
    · cases b <;> simp only [Alts.otherBinders, List.mem_append]
        <;> exact .inr (Alts.otherBinders_mem ha' x hx)

theorem codeF_nra
    (sp : Name → Array (Param .impure)) (jp : FVarId → Array (Param .impure))
    (rs ns : List FVarId) (ctx : Context)
    (c : Code .impure) (hsup : Code.RcSupported c)
    (hc : AnnotAvoids rs ns ctx) (hct : ∀ x ∈ Code.ctorVars c, x ∉ rs)
    (hob : ∀ x ∈ Code.otherBinders c, x ∉ ns)
    : NRA rs ns (codeF sp jp ctx c).1 := by
  match c with
  | .let decl k =>
    rw [codeF]
    simp only [Code.ctorVars, List.mem_append] at hct
    simp only [Code.otherBinders, List.mem_append] at hob
    have hdn : decl.type.isDefiniteRef = true → decl.fvarId ∉ ns := by
      intro hty
      apply hob _ (.inl _)
      cases decl.value <;> simp [hty]
    have hc' := hc.letCtx (fun h => hct _ (.inl h)) hdn
    exact nra_letCodeF hc'
      (codeF_nra sp jp rs ns _ k hsup.2 hc'
        (fun x hx => hct x (.inr hx))
        fun x hx => hob x (.inr hx))
      sp _
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    rw [codeF]
    simp only [Code.NoReuseAnnot]
    simp only [Code.ctorVars, List.mem_append] at hct
    simp only [Code.otherBinders, List.cons_append, List.mem_cons, List.mem_append] at hob
    have hcb := hc.paramsCtx ps fun p hp => hob _ (.inr (.inl (.inl (List.mem_map_of_mem hp))))
    have hcb' : AnnotAvoids rs ns (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) := by
      intro x vi hx
      rw [(jpBodyCtx_fields ctx ⟨j, bn, ps, ty, b⟩ k).1] at hx
      exact hcb x vi hx
    exact ⟨
      (rcPrefix_addDecForDeadParamsF ..).nra hcb'
        (codeF_nra sp jp rs ns _ b hsup.1 hcb'
          (fun x hx => hct x (.inl hx))
          fun x hx => hob x (.inr (.inl (.inr hx)))),
      codeF_nra sp _ rs ns _ k hsup.2 hc
        (fun x hx => hct x (.inr hx))
        fun x hx => hob x (.inr (.inr hx))
    ⟩
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    rw [codeF]
    simp only [Cases.alts, arr_map_mk, List.map_map]
    simp only [Code.NoReuseAnnot]
    simp only [Code.ctorVars] at hct
    simp only [Code.otherBinders] at hob
    refine Alts.nra_of_mem _ fun a' ha' => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    have hsa := Alts.rcSupported_mem hsup ha
    have hca := fun x hx => hct x (Alts.ctorVars_mem ha x hx)
    have hoa := fun x hx => hob x (Alts.otherBinders_mem ha x hx)
    have hlt :=
      Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (by simpa using ha)
    match a, hsa, hlt, hca, hoa with
    | .ctorAlt i k h, hsa, hlt, hca, hoa =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      simp only [Function.comp_apply, Alt.updateCode, Alt.getCode, altRs]
        at hca hoa ⊢
      have hdr : d ∉ rs.filter (· ≠ d) := by simp
      have hci := (hc.filter d).ctorAltCtx hdr i
      exact (rcPrefix_addPrologF ..).nra hci
        (codeF_nra sp jp _ ns _ k hsa hci (fun x hx hm => hca x hx (List.mem_filter.1 hm).1) hoa)
    | .default k, hsa, hlt, hca, hoa =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      simp only [Function.comp_apply, Alt.updateCode, Alt.getCode, altRs]
        at hca hoa ⊢
      exact (rcPrefix_addPrologF ..).nra hc (codeF_nra sp jp rs ns _ k hsa hc hca hoa)
  | .jmp j args =>
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).nra hc (by simp [Code.NoReuseAnnot])
  | .letValues results f args k hh =>
    rw [codeF]
    simp only [Code.ctorVars] at hct
    simp only [Code.otherBinders, List.mem_append] at hob
    have hc' := hc.paramsCtx results fun p hp => hob _ (.inl (List.mem_map_of_mem hp))
    exact (rcPrefix_addIncBeforeF ..).nra hc'
      (by
        simp only [Code.NoReuseAnnot]
        exact (rcPrefix_addDecAfterFullAppF ..).nra hc'
          ((rcPrefix_addDecForDeadParamsF ..).nra hc'
            (codeF_nra sp jp rs ns _ k hsup hc' hct fun x hx => hob x (.inr hx))))
  | .returnValues args hh =>
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).nra hc (by simp [Code.NoReuseAnnot])
  | .return x =>
    rw [codeF]
    dsimp only
    split
    · exact (rcPrefix_addIncF (PI := fun _ => True) (PD := fun _ => False) trivial _ _).nra hc
        (by simp [Code.NoReuseAnnot])
    · simp [Code.NoReuseAnnot]
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ =>
    rw [codeF]
    simp only [Code.NoReuseAnnot, Code.otherBinders] at hob ⊢
    exact codeF_nra sp jp rs ns _ k hsup hc hct hob
  | .unreach ty => rw [codeF]; simp [Code.NoReuseAnnot]
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. => exact hsup.elim
termination_by sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

/-- The output of `explicitRc` satisfies `Decl.ReuseUnannotated`. -/
public theorem explicitRc_reuseUnannotated
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s') (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (_hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    : ∀ decl ∈ decls', Decl.ReuseUnannotated decl := by
  have hsup := rcSupported_of_rcPre hpre
  obtain ⟨s'', hrun', -⟩ := explicitRc_run decls ctx s hsup (jumpsIn_of_rcPre hpre)
  unfold ExplicitRcSpec.Runs at hrun
  rw [hrun'] at hrun
  cases hrun
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
  have hu := (hwf.decls d hd).1
  unfold Decl.UniqueBinders at hu
  unfold Decl.ReuseUnannotated
  cases hv : d.value with
  | extern e => simp [declF, hv, DeclValue.mapCode]
  | code c =>
    rw [hv] at hu
    simp only [declF, hv, DeclValue.mapCode]
    generalize hctx : paramsCtx { resetTargets := collectResetTargets c } d.params = ctx₀
    have hins :=
      (rcPrefix_addDecForDeadParamsF ctx₀ d.params
        (codeF (sigP s.impureSigs) (jpP s.lctx) ctx₀ c).1
        (codeF (sigP s.impureSigs) (jpP s.lctx) ctx₀ c).2).rcIns
        (codeF_rcIns (sigP s.impureSigs) (jpP s.lctx) ctx₀ c (hsup d hd c hv))
    rw [Code.RcIns.reuseVars hins, Code.RcIns.reuseVarsNonObj hins]
    have hnd := List.nodup_append.1 hu
    have hc₀ : AnnotAvoids (Code.reuseVars c) (Code.reuseVarsNonObj c) ctx₀ := by
      subst hctx
      refine AnnotAvoids.paramsCtx (fun x vi hx => ?_) _ fun p hp hpn => ?_
      · rw [FVarIdMap.get?_empty] at hx
        cases hx
      · exact hnd.2.2 _ (List.mem_map_of_mem hp) _ (Code.reuseVarsNonObj_binders hpn) rfl
    exact (rcPrefix_addDecForDeadParamsF ..).nra hc₀
      (codeF_nra _ _ _ _ ctx₀ c (hsup d hd c hv) hc₀
        (fun x hx => Code.ctorVars_not_reuse hnd.2.1 hx)
        fun x hx => Code.otherBinders_not_nonObj hnd.2.1 hx)

theorem Code.RcIns.setsUnprojected {c' : Code .impure} (h : Code.RcIns c c')
    : ∀ {ps}, Code.SetsUnprojected ps c → Code.SetsUnprojected ps c' := by
  induction h using
      Code.RcIns.rec
        (motive_2 := fun as as' _ =>
          ∀ {ps}, Alts.SetsUnprojected ps as → Alts.SetsUnprojected ps as')
    <;> grind [Code.SetsUnprojected, Alts.SetsUnprojected, RenameOk, LetValue.fieldsOf?]

/-- `explicitRc` keeps `Decl.SetsUnprojected`. -/
public theorem explicitRc_setsUnprojected
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    (hin : ∀ decl ∈ decls, Decl.SetsUnprojected decl)
    : ∀ decl ∈ decls', Decl.SetsUnprojected decl := by
  intro d' hd'
  obtain ⟨d, hd, f, rfl, hf⟩ := (explicitRc_run_rcIns hrun hpre hjps).2 d' hd'
  have hi := hin d hd
  unfold Decl.SetsUnprojected at hi ⊢
  cases hv : d.value with
  | extern e => simp [DeclValue.mapCode]
  | code c =>
    rw [hv] at hi
    simp only [DeclValue.mapCode]
    exact (hf c hv).setsUnprojected hi

end Lean.Compiler.LCNF.ExplicitRcModel
