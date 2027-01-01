module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Candidates
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Replace
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.LCtxOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx

/-!
Monadic execution specification of `unboxResults`: proves that running `UnboxResults.transform`
produces code related by `Code.UR` (after `replaceFVars`), maintains `StoreEq`, `NGLe`, `LCtxFrame`,
`LetsFresh`, `Code.InLCtx`, and lifts across a declaration array via `perDecl_list_lctx_gen`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem InternalizeSpec ImpureType Std.WP Lean.Order

/-! ## Helper lemmas on `Code.UR`, `zeroCtorSizes`, and `CallsBindOk` -/

theorem substAlts_zeroCtorSizes (σ : FVarId → FVarId)
    : ∀ alts : List (Alt .impure),
      substAlts σ (zeroCtorSizes alts) = zeroCtorSizes (substAlts σ alts)
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, substAlts, substAlts_zeroCtorSizes σ alts]
  | .default _ :: alts => by simp [zeroCtorSizes, substAlts, substAlts_zeroCtorSizes σ alts]
  | .alt _ _ _ h :: _ => nomatch h

theorem zeroCtorSizes_eq_map (alts : List (Alt .impure))
    : zeroCtorSizes alts = alts.map (fun
        | .ctorAlt i k => .ctorAlt { i with size := 0 } k
        | .default k => .default k) := by
  induction alts with
  | nil => rfl
  | cons a alts ih =>
    cases a with
    | ctorAlt _ _ _ | default _ => simp [zeroCtorSizes, ih]
    | alt _ _ _ h => nomatch h

theorem binders_zeroCtorSizes : ∀ alts : List (Alt .impure),
    Alts.binders (zeroCtorSizes alts) = Alts.binders alts
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => by simp [zeroCtorSizes, Alts.binders_cons, Alt.getCode, binders_zeroCtorSizes alts]
  | .default _ :: alts => by simp [zeroCtorSizes, Alts.binders_cons, Alt.getCode, binders_zeroCtorSizes alts]
  | .alt _ _ _ h :: _ => nomatch h

theorem inLCtx_zeroCtorSizes {l : LCtx} : ∀ {alts : List (Alt .impure)},
    Alts.InLCtx l (zeroCtorSizes alts) ↔ Alts.InLCtx l alts
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by
    simp only [zeroCtorSizes, Alts.all_cons, Alt.getCode, inLCtx_zeroCtorSizes]
  | .default _ :: alts => by
    simp only [zeroCtorSizes, Alts.all_cons, Alt.getCode, inLCtx_zeroCtorSizes]
  | .alt _ _ _ h :: _ => nomatch h

theorem typesClosed_zeroCtorSizes : ∀ {alts : List (Alt .impure)},
    Alts.TypesClosed (zeroCtorSizes alts) ↔ Alts.TypesClosed alts
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by
    simp only [zeroCtorSizes, Alts.typesClosed_cons, Alt.getCode, typesClosed_zeroCtorSizes]
  | .default _ :: alts => by
    simp only [zeroCtorSizes, Alts.typesClosed_cons, Alt.getCode, typesClosed_zeroCtorSizes]
  | .alt _ _ _ h :: _ => nomatch h

theorem ssetTypesClosed_zeroCtorSizes : ∀ {alts : List (Alt .impure)},
    Alts.AllH Head.SsetTypesClosed (zeroCtorSizes alts) ↔ Alts.AllH Head.SsetTypesClosed alts
  | [] => Iff.rfl
  | .ctorAlt _ _ _ :: alts => by
    simp only [zeroCtorSizes, Alts.all_cons, Alt.getCode, ssetTypesClosed_zeroCtorSizes]
  | .default _ :: alts => by
    simp only [zeroCtorSizes, Alts.all_cons, Alt.getCode, ssetTypesClosed_zeroCtorSizes]
  | .alt _ _ _ h :: _ => nomatch h

theorem tobject_hasFVar : ImpureType.tobject.hasFVar = false :=
  Expr.hasFVar_const _ _

theorem uint8_hasFVar : ImpureType.uint8.hasFVar = false :=
  Expr.hasFVar_const _ _

theorem resultLayout_types_size (rl : ResultLayout) : rl.types.size = rl.numObjs + 1 := by
  simp [ResultLayout.types]

theorem resultLayout_types_hasFVar (rl : ResultLayout) : ∀ ty ∈ rl.types.toList, ty.hasFVar = false := by
  intro ty hty
  simp only [ResultLayout.types, Array.toList_push, Array.toList_replicate,
    List.mem_append, List.mem_replicate, List.mem_singleton] at hty
  rcases hty with ⟨_, rfl⟩ | rfl
  · exact tobject_hasFVar
  · exact uint8_hasFVar

mutual

/-- Congruence of `Code.UR` in `res` and `σ` on variables free or bound in `c`. -/
theorem Code.UR.congr
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates}
    {res₁ res₂ : ResMap} {σ₁ σ₂ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res₁ σ₁ g g' c c')
    (hres : ∀ x, Code.fv c x ∨ x ∈ Code.binders c → res₁ x = res₂ x)
    (hσ : ∀ x, Code.fv c x ∨ x ∈ Code.binders c → σ₁ x = σ₂ x)
    : Code.UR rls result? calls res₂ σ₂ g g' c c' := by
  cases h with
  | @ctorRet _ _ _ _ decl i args k layout tag hh hv hres' hret hctor htag_ty htag_val hfresh hno =>
    have hargs : args.map (substArg σ₁) = args.map (substArg σ₂) :=
      map_substArg_congr fun x hx => hσ x (.inl (.inl (by rw [hv]; exact hx)))
    rw [hargs]
    exact .ctorRet hv hres' hret hctor htag_ty htag_val hfresh fun x hx => by
      rw [← hres x (.inl (.inl (by rw [hv]; exact hx)))]; exact hno x hx
  | @fapUnbox _ _ _ _ _ decl f args k layout ps k' hh hv hcall hrl hne hobj hps_ty hps_bor hfresh hno hk =>
    have hargs : args.map (substArg σ₁) = args.map (substArg σ₂) :=
      map_substArg_congr fun x hx => hσ x (.inl (.inl (by rw [hv]; exact hx)))
    rw [hargs]
    refine .fapUnbox hv hcall hrl hne hobj hps_ty hps_bor hfresh (fun x hx => by
      rw [← hres x (.inl (.inl (by rw [hv]; exact hx)))]; exact hno x hx) ?_
    refine hk.congr (fun x hx => ?_) (fun x hx => ?_)
    · by_cases he : x = decl.fvarId
      · simp [he]
      · simp only [he, ↓reduceIte]
        rcases hx with hx | hx
        · exact hres x (.inl (.inr ⟨he, hx⟩))
        · exact hres x (.inr (List.mem_cons_of_mem _ hx))
    · rcases hx with hx | hx
      · by_cases he : x = decl.fvarId
        · exact hσ x (.inr (he ▸ List.mem_cons_self))
        · exact hσ x (.inl (.inr ⟨he, hx⟩))
      · exact hσ x (.inr (List.mem_cons_of_mem _ hx))
  | @oprojDrop _ _ _ _ decl i x k layout ps k' hh hv hres_x hi hsize hk =>
    refine .oprojDrop hv (by rw [← hres x (.inl (.inl (by rw [hv]; exact rfl)))]; exact hres_x)
      hi hsize ?_
    refine hk.congr (fun z hz => ?_) (fun z hz => ?_)
    · rcases hz with hz | hz
      · by_cases he : z = decl.fvarId
        · exact hres z (.inr (he ▸ List.mem_cons_self))
        · exact hres z (.inl (.inr ⟨he, hz⟩))
      · exact hres z (.inr (List.mem_cons_of_mem _ hz))
    · by_cases he : z = decl.fvarId
      · simp [he]
      · simp only [he, ↓reduceIte]
        rcases hz with hz | hz
        · exact hσ z (.inl (.inr ⟨he, hz⟩))
        · exact hσ z (.inr (List.mem_cons_of_mem _ hz))
  | @letKeep _ _ _ _ decl k k' hnc hno hk =>
    have hval : substLetValue σ₁ decl.value = substLetValue σ₂ decl.value :=
      substLetValue_congr fun x hx => hσ x (.inl (.inl hx))
    rw [hval]
    refine .letKeep hnc (fun x hx => by rw [← hres x (.inl (.inl hx))]; exact hno x hx) ?_
    refine hk.congr (fun z hz => ?_) (fun z hz => ?_)
    · rcases hz with hz | hz
      · by_cases he : z = decl.fvarId
        · exact hres z (.inr (he ▸ List.mem_cons_self))
        · exact hres z (.inl (.inr ⟨he, hz⟩))
      · exact hres z (.inr (List.mem_cons_of_mem _ hz))
    · rcases hz with hz | hz
      · by_cases he : z = decl.fvarId
        · exact hσ z (.inr (he ▸ List.mem_cons_self))
        · exact hσ z (.inl (.inr ⟨he, hz⟩))
      · exact hσ z (.inr (List.mem_cons_of_mem _ hz))
  | @retUnbox _ _ _ x layout ps hres_x hret =>
    exact .retUnbox (by rw [← hres x (.inl rfl)]; exact hres_x) hret
  | @retKeep _ _ _ x hno =>
    rw [hσ x (.inl rfl)]
    exact .retKeep (by rw [← hres x (.inl rfl)]; exact hno)
  | @casesUnbox _ _ _ _ tn rt d alts alts' layout ps hres_d hctors halts =>
    exact .casesUnbox (by rw [← hres d (.inl (.inl rfl))]; exact hres_d) hctors
      (halts.congr
        (fun x hx => hres x (hx.imp (fun h => .inr h) (fun h => h)))
        (fun x hx => hσ x (hx.imp (fun h => .inr h) (fun h => h))))
  | @casesKeep _ _ _ _ tn rt d alts alts' hno halts =>
    rw [hσ d (.inl (.inl rfl))]
    exact .casesKeep (by rw [← hres d (.inl (.inl rfl))]; exact hno)
      (halts.congr
        (fun x hx => hres x (hx.imp (fun h => .inr h) (fun h => h)))
        (fun x hx => hσ x (hx.imp (fun h => .inr h) (fun h => h))))
  | @jp _ _ _ g₁ _ j bn ps ty b b' k k' hb hk =>
    refine .jp (g₁ := g₁) ?_ ?_
    · refine hb.congr (fun x hx => ?_) (fun x hx => ?_)
      · rcases hx with hx | hx
        · by_cases hp : x ∈ ps.toList.map (·.fvarId)
          · exact hres x (.inr (by simp [Code.binders, hp]))
          · exact hres x (.inl (.inl ⟨hp, hx⟩))
        · exact hres x (.inr (by simp [Code.binders, hx]))
      · rcases hx with hx | hx
        · by_cases hp : x ∈ ps.toList.map (·.fvarId)
          · exact hσ x (.inr (by simp [Code.binders, hp]))
          · exact hσ x (.inl (.inl ⟨hp, hx⟩))
        · exact hσ x (.inr (by simp [Code.binders, hx]))
    · refine hk.congr (fun x hx => ?_) (fun x hx => ?_)
      · rcases hx with hx | hx
        · exact hres x (.inl (.inr hx))
        · exact hres x (.inr (by simp [Code.binders, hx]))
      · rcases hx with hx | hx
        · exact hσ x (.inl (.inr hx))
        · exact hσ x (.inr (by simp [Code.binders, hx]))
  | @uset _ _ _ _ x i y k k' hh hx hy hk =>
    rw [hσ x (.inl (.inl rfl)), hσ y (.inl (.inr (.inl rfl)))]
    exact .uset (by rw [← hres x (.inl (.inl rfl))]; exact hx)
      (by rw [← hres y (.inl (.inr (.inl rfl)))]; exact hy)
      (hk.congr (fun z hz => hres z (hz.imp (fun h => .inr (.inr h)) id))
        (fun z hz => hσ z (hz.imp (fun h => .inr (.inr h)) id)))
  | @sset _ _ _ _ x i o y ty k k' hh hx hy hk =>
    rw [hσ x (.inl (.inl rfl)), hσ y (.inl (.inr (.inl rfl)))]
    exact .sset (by rw [← hres x (.inl (.inl rfl))]; exact hx)
      (by rw [← hres y (.inl (.inr (.inl rfl)))]; exact hy)
      (hk.congr (fun z hz => hres z (hz.imp (fun h => .inr (.inr h)) id))
        (fun z hz => hσ z (hz.imp (fun h => .inr (.inr h)) id)))
  | @jmp _ _ _ j args hno =>
    have hargs : args.map (substArg σ₁) = args.map (substArg σ₂) :=
      map_substArg_congr fun x hx => hσ x (.inl hx)
    rw [hargs]
    exact .jmp fun x hx => by rw [← hres x (.inl hx)]; exact hno x hx
  | unreach => exact .unreach

theorem Alts.UR.congr
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates}
    {res₁ res₂ : ResMap} {σ₁ σ₂ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (h : Alts.UR rls result? calls res₁ σ₁ g g' as as')
    (hres : ∀ x, Alts.fv as x ∨ x ∈ Alts.binders as → res₁ x = res₂ x)
    (hσ : ∀ x, Alts.fv as x ∨ x ∈ Alts.binders as → σ₁ x = σ₂ x)
    : Alts.UR rls result? calls res₂ σ₂ g g' as as' := by
  cases h with
  | nil => exact .nil
  | ctor hk has =>
    exact .ctor
      (hk.congr
        (fun x hx => hres x (hx.imp (fun h => .inl h) (fun h => by simp [Alts.binders_cons, Alt.getCode, h])))
        (fun x hx => hσ x (hx.imp (fun h => .inl h) (fun h => by simp [Alts.binders_cons, Alt.getCode, h]))))
      (has.congr
        (fun x hx => hres x (hx.imp (fun h => .inr h) (fun h => by simp [Alts.binders_cons, Alt.getCode, h])))
        (fun x hx => hσ x (hx.imp (fun h => .inr h) (fun h => by simp [Alts.binders_cons, Alt.getCode, h]))))
  | default hk has =>
    exact .default
      (hk.congr
        (fun x hx => hres x (hx.imp (fun h => .inl h) (fun h => by simp [Alts.binders_cons, Alt.getCode, h])))
        (fun x hx => hσ x (hx.imp (fun h => .inl h) (fun h => by simp [Alts.binders_cons, Alt.getCode, h]))))
      (has.congr
        (fun x hx => hres x (hx.imp (fun h => .inr h) (fun h => by simp [Alts.binders_cons, Alt.getCode, h])))
        (fun x hx => hσ x (hx.imp (fun h => .inr h) (fun h => by simp [Alts.binders_cons, Alt.getCode, h]))))

end

mutual

/-- Hereditary binder characterization of `calls`: every let-binder in `calls` is an eligible `fap`. -/
def Code.CallsBindOk (rls : Std.HashMap Name ResultLayout) (calls : UnboxResults.Candidates)
    : Code .impure → Prop
  | .let decl k =>
    (∀ rl, calls[decl.fvarId]? = some rl →
      ∃ f args h, decl.value = .fap f args h ∧ args ≠ #[] ∧ decl.type.isObj = true ∧ rls[f]? = some rl)
    ∧ Code.CallsBindOk rls calls k
  | .jp ⟨_, _, _, _, b⟩ k => Code.CallsBindOk rls calls b ∧ Code.CallsBindOk rls calls k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.CallsBindOk rls calls alts
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => Code.CallsBindOk rls calls k
  | .jmp .. | .return .. | .unreach .. => True
  | _ => False

def Alts.CallsBindOk (rls : Std.HashMap Name ResultLayout) (calls : UnboxResults.Candidates)
    : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts =>
    Code.CallsBindOk rls calls k ∧ Alts.CallsBindOk rls calls alts
  | .alt _ _ _ h :: _ => nomatch h

end

mutual

theorem callsBindOk_of_hasFapBind
    {rls : Std.HashMap Name ResultLayout} {calls : UnboxResults.Candidates}
    : ∀ (c : Code .impure), Code.PreUnbox c → (Code.binders c).Nodup →
      (∀ x rl, calls[x]? = some rl → x ∈ Code.binders c → Code.HasFapBind rls x rl c) →
      Code.CallsBindOk rls calls c
  | .let decl k, ⟨_, hk⟩, hnd, hdefs => by
    simp only [Code.binders, List.nodup_cons] at hnd
    refine ⟨fun rl hcall => ?_, callsBindOk_of_hasFapBind k hk hnd.2 fun x rl hcall hx => ?_⟩
    · rcases hdefs decl.fvarId rl hcall List.mem_cons_self with ⟨_, hex⟩ | hfk
      · exact hex
      · exact absurd hfk.mem_binders hnd.1
    · rcases hdefs x rl hcall (List.mem_cons_of_mem _ hx) with ⟨heq, _⟩ | hfk
      · exact absurd (heq ▸ hx) hnd.1
      · exact hfk
  | .jp ⟨j, _, ps, _, b⟩ k, ⟨hb, hk⟩, hnd, hdefs => by
    simp only [Code.binders, List.nodup_append, List.nodup_cons] at hnd
    obtain ⟨⟨⟨_, _⟩, hnd_b, _⟩, hnd_k, hdisj⟩ := hnd
    refine ⟨callsBindOk_of_hasFapBind b hb hnd_b fun x rl hcall hx => ?_,
            callsBindOk_of_hasFapBind k hk hnd_k fun x rl hcall hx => ?_⟩
    · rcases hdefs x rl hcall (by simp [Code.binders, hx]) with hfb | hfk
      · exact hfb
      · exact absurd rfl (hdisj x (by simp [hx]) x hfk.mem_binders)
    · rcases hdefs x rl hcall (by simp [Code.binders, hx]) with hfb | hfk
      · exact absurd rfl (hdisj x (by simp [hfb.mem_binders]) x hx)
      · exact hfk
  | .cases ⟨_, _, _, ⟨alts⟩⟩, halts, hnd, hdefs =>
    alts_callsBindOk_of_hasFapBind alts halts hnd hdefs
  | .uset _ _ _ k _, hk, hnd, hdefs =>
    callsBindOk_of_hasFapBind k hk hnd hdefs
  | .sset _ _ _ _ _ k _, hk, hnd, hdefs =>
    callsBindOk_of_hasFapBind k hk hnd hdefs
  | .jmp .., _, _, _ | .return .., _, _, _ | .unreach .., _, _, _ => trivial
  | .letValues .., h, _, _ | .returnValues .., h, _, _ | .oset .., h, _, _
  | .setTag .., h, _, _ | .inc .., h, _, _ | .dec .., h, _, _ | .del .., h, _, _ => nomatch h
  | .fun _ _ hh, _, _, _ => nomatch hh

theorem alts_callsBindOk_of_hasFapBind
    {rls : Std.HashMap Name ResultLayout} {calls : UnboxResults.Candidates}
    : ∀ (alts : List (Alt .impure)), Alts.PreUnbox alts → (Alts.binders alts).Nodup →
      (∀ x rl, calls[x]? = some rl → x ∈ Alts.binders alts → Alts.HasFapBind rls x rl alts) →
      Alts.CallsBindOk rls calls alts
  | [], _, _, _ => trivial
  | .ctorAlt _ k _ :: alts, ⟨hk, ha⟩, hnd, hdefs => by
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hnd
    refine ⟨callsBindOk_of_hasFapBind k hk hnd.1 fun x rl hcall hx => ?_,
            alts_callsBindOk_of_hasFapBind alts ha hnd.2.1 fun x rl hcall hx => ?_⟩
    · rcases hdefs x rl hcall (by simp [Alts.binders_cons, Alt.getCode, hx]) with hfk | hfa
      · exact hfk
      · exact absurd rfl (hnd.2.2 x hx x hfa.mem_binders)
    · rcases hdefs x rl hcall (by simp [Alts.binders_cons, Alt.getCode, hx]) with hfk | hfa
      · exact absurd rfl (hnd.2.2 x hfk.mem_binders x hx)
      · exact hfa
  | .default k :: alts, ⟨hk, ha⟩, hnd, hdefs => by
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hnd
    refine ⟨callsBindOk_of_hasFapBind k hk hnd.1 fun x rl hcall hx => ?_,
            alts_callsBindOk_of_hasFapBind alts ha hnd.2.1 fun x rl hcall hx => ?_⟩
    · rcases hdefs x rl hcall (by simp [Alts.binders_cons, Alt.getCode, hx]) with hfk | hfa
      · exact hfk
      · exact absurd rfl (hnd.2.2 x hx x hfa.mem_binders)
    · rcases hdefs x rl hcall (by simp [Alts.binders_cons, Alt.getCode, hx]) with hfk | hfa
      · exact absurd rfl (hnd.2.2 x hfk.mem_binders x hx)
      · exact hfa
  | .alt _ _ _ hh :: _, _, _, _ => nomatch hh

end

/-! ## `Code.Hygienic` decomposition helpers -/

theorem Code.Hygienic.let_k {decl : LetDecl .impure} {k : Code .impure}
    (h : Code.Hygienic (.let decl k)) : Code.Hygienic k :=
  h.let_cont

theorem Code.Hygienic.jp_b {j : FVarId} {bn : Name} {ps : Array (Param .impure)}
    {ty : Expr} {b k : Code .impure} (h : Code.Hygienic (.jp ⟨j, bn, ps, ty, b⟩ k))
    : Code.Hygienic b :=
  h.jp_value

theorem Code.Hygienic.jp_k {j : FVarId} {bn : Name} {ps : Array (Param .impure)}
    {ty : Expr} {b k : Code .impure} (h : Code.Hygienic (.jp ⟨j, bn, ps, ty, b⟩ k))
    : Code.Hygienic k :=
  h.jp_cont

theorem Code.Hygienic.uset_k {x y : FVarId} {i : Nat} {k : Code .impure} {hh}
    (h : Code.Hygienic (.uset x i y k hh)) : Code.Hygienic k :=
  ⟨h.1, fun z hz => h.2 z (hz.imp (fun hz => .inr (.inr hz)) id)⟩

theorem Code.Hygienic.sset_k {x y : FVarId} {i o : Nat} {ty : Expr} {k : Code .impure} {hh}
    (h : Code.Hygienic (.sset x i o y ty k hh)) : Code.Hygienic k :=
  ⟨h.1, fun z hz => h.2 z (hz.imp (fun hz => .inr (.inr hz)) id)⟩

def Alts.Hygienic (alts : List (Alt .impure)) : Prop :=
  (Alts.binders alts).Nodup ∧ ∀ x, Alts.fv alts x ∨ Alts.jfv alts x → x ∉ Alts.binders alts

theorem Code.Hygienic.cases_alts {tn : Name} {rt : Expr} {d : FVarId} {alts : List (Alt .impure)}
    (h : Code.Hygienic (.cases ⟨tn, rt, d, ⟨alts⟩⟩)) : Alts.Hygienic alts :=
  ⟨h.1, fun x hx => h.2 x (hx.imp (fun hx => .inr hx) id)⟩

theorem Alts.Hygienic.head {a : Alt .impure} {alts : List (Alt .impure)}
    (h : Alts.Hygienic (a :: alts)) : Code.Hygienic a.getCode := by
  have hnd := h.1
  rw [Alts.binders_cons, List.nodup_append] at hnd
  refine ⟨hnd.1, fun x hx hmem => h.2 x ?_ (by simp [Alts.binders_cons, hmem])⟩
  cases a with
  | ctorAlt _ _ _ | default _ =>
    dsimp only [Alt.getCode] at hx
    rcases hx with hx | hx
    · exact .inl (.inl hx)
    · exact .inr (.inl hx)
  | alt _ _ _ hh => nomatch hh

theorem Alts.Hygienic.tail {a : Alt .impure} {alts : List (Alt .impure)}
    (h : Alts.Hygienic (a :: alts)) : Alts.Hygienic alts := by
  have hnd := h.1
  rw [Alts.binders_cons, List.nodup_append] at hnd
  refine ⟨hnd.2.1, fun x hx hmem => h.2 x ?_ (by simp [Alts.binders_cons, hmem])⟩
  cases a with
  | ctorAlt _ _ _ | default _ =>
    rcases hx with hx | hx
    · exact .inl (.inr hx)
    · exact .inr (.inr hx)
  | alt _ _ _ hh => nomatch hh

/-! ## Allocation of fresh auxiliary parameters (`layout.types.mapM mkAuxParam`) -/

set_option experimental.vcgen true in
theorem mkAuxParam_run (ty : Expr) (ctx : CompilerM.Context) (st : CompilerM.State)
    : ∃ (p : Param .impure) (st' : CompilerM.State),
      (mkAuxParam (pu := .impure) ty) ctx st = .ok (p, st')
      ∧ p.fvarId = ⟨st.ngen.curr⟩
      ∧ p.type = ty
      ∧ p.borrow = false
      ∧ StoreEq st st'
      ∧ st'.ngen = st.ngen.next
      ∧ st'.lctx = st.lctx.addParam p := by
  have htr : ⦃fun _ s => s = st⦄
      (mkAuxParam (pu := .impure) ty)
      ⦃fun p _ st' =>
        p.fvarId = ⟨st.ngen.curr⟩
        ∧ p.type = ty
        ∧ p.borrow = false
        ∧ StoreEq st st'
        ∧ st'.ngen = st.ngen.next
        ∧ st'.lctx = st.lctx.addParam p⦄ := by
    unfold mkAuxParam
    vcgen
    all_goals simp_all [StoreEq]
  exact CompilerM.run_of_triple htr rfl

theorem mapM_mkAuxParam_list_spec (tys : List Expr) (htys : ∀ ty ∈ tys, ty.hasFVar = false)
    : ∀ (ctx : CompilerM.Context) (st : CompilerM.State),
      ∃ (ps : List (Param .impure)) (st' : CompilerM.State),
        tys.mapM (fun ty => mkAuxParam (pu := .impure) ty) ctx st = .ok (ps, st')
        ∧ ps.map (·.type) = tys
        ∧ (∀ p ∈ ps, p.borrow = false)
        ∧ Fresh st.ngen st'.ngen (ps.map (·.fvarId))
        ∧ StoreEq st st'
        ∧ LCtxFrame (GenRange st.ngen st'.ngen) st.lctx st'.lctx
        ∧ (∀ p ∈ ps, (st'.lctx.params .impure)[p.fvarId]? = some p)
        ∧ st'.lctx.letDecls .impure = st.lctx.letDecls .impure := by
  induction tys with
  | nil =>
    intro ctx st
    refine ⟨[], st, rfl, rfl, nofun, Fresh.nil (NGLe.refl _), StoreEq.refl _, LCtxFrame.refl _ _, nofun, rfl⟩
  | cons ty tys ih =>
    intro ctx st
    have hty_cl : ty.hasFVar = false := htys ty List.mem_cons_self
    have htys_cl : ∀ t ∈ tys, t.hasFVar = false := fun t ht => htys t (List.mem_cons_of_mem _ ht)
    obtain ⟨p, st₁, hp_run, hp_id, hp_ty, hp_bor, hst₁, hng₁, hl₁⟩ := mkAuxParam_run ty ctx st
    obtain ⟨ps, st₂, hps_run, hps_ty, hps_bor, hfr₂, hst₂, hlc₂, hpar₂, hlet₂⟩ := ih htys_cl ctx st₁
    refine ⟨p :: ps, st₂, ?_, by simp [hp_ty, hps_ty], ?_, ?_, hst₁.trans hst₂, ?_, ?_, ?_⟩
    · rw [List.mapM_cons]
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hp_run, hps_run,
        pure, ReaderT.pure, StateT.pure, Except.pure]
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hp_bor
      · exact hps_bor q hq
    · have hfr₁ : Fresh st.ngen st₁.ngen [p.fvarId] := by
        rw [hng₁, hp_id]; exact Fresh.next st.ngen
      simpa using hfr₁.trans hfr₂
    · have hlc₁ : LCtxFrame (GenRange st.ngen st₁.ngen) st.lctx st₁.lctx := by
        rw [hl₁]
        exact (LCtxFrame.addParam st.lctx p fun _ => hp_ty ▸ hty_cl).mono fun x hx =>
          hx ▸ hp_id ▸ hng₁ ▸ GenRange.curr st.ngen
      exact hlc₁.trans' hlc₂
        (fun x hx => hx.of_le (NGLe.refl _) hfr₂.ngle.2)
        (fun x hx => hx.of_le (hng₁ ▸ NGLe.next st.ngen) (Nat.le_refl _))
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · have hnot : ¬ GenRange st₁.ngen st₂.ngen q.fvarId := by
          have : GenRange st.ngen st₁.ngen q.fvarId := by
            rw [hp_id, hng₁]; exact GenRange.curr st.ngen
          exact this.not_gen
        rw [hlc₂.params q.fvarId hnot, hl₁]
        simp [LCtx.params_addParam]
      · exact hpar₂ q hq
    · rw [hlet₂, hl₁]; rfl

theorem mapM_mkAuxParam_array_spec (tys : Array Expr) (htys : ∀ ty ∈ tys.toList, ty.hasFVar = false)
    (ctx : CompilerM.Context) (st : CompilerM.State)
    : ∃ (ps : Array (Param .impure)) (st' : CompilerM.State),
      tys.mapM (fun ty => mkAuxParam (pu := .impure) ty) ctx st = .ok (ps, st')
      ∧ ps.toList.map (·.type) = tys.toList
      ∧ (∀ p ∈ ps.toList, p.borrow = false)
      ∧ Fresh st.ngen st'.ngen (ps.toList.map (·.fvarId))
      ∧ StoreEq st st'
      ∧ LCtxFrame (GenRange st.ngen st'.ngen) st.lctx st'.lctx
      ∧ (∀ p ∈ ps.toList, (st'.lctx.params .impure)[p.fvarId]? = some p)
      ∧ st'.lctx.letDecls .impure = st.lctx.letDecls .impure := by
  obtain ⟨ps, st', hrun, hty, hbor, hfr, hst, hlc, hpar, hlet⟩ :=
    mapM_mkAuxParam_list_spec tys.toList htys ctx st
  refine ⟨ps.toArray, st', ?_, hty, hbor, hfr, hst, hlc, hpar, hlet⟩
  rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hrun,
    pure, ReaderT.pure, StateT.pure, Except.pure]

/-! ## Execution of `UnboxResults.transform.go` -/

/-- Scoped `ResMap` view of `UnboxResults.State.results` paired with `calls`. -/
def resOf (calls : UnboxResults.Candidates)
    (results : Std.HashMap FVarId (Array (Param .impure))) (x : FVarId)
    : Option (ResultLayout × Array (Param .impure)) :=
  match calls[x]?, results[x]? with
  | some rl, some ps => some (rl, ps)
  | _, _ => none

/-- Invariant on `UnboxResults.State` threaded through `go`. -/
structure GoInv (calls : UnboxResults.Candidates) (u : UnboxResults.State) (g : NameGenerator) : Prop where
  resInv : ∀ (x : FVarId) (ps : Array (Param .impure)), u.results[x]? = some ps → ∃ (rl : ResultLayout), calls[x]? = some rl ∧ ps.size = rl.numObjs + 1
  substFVar : SubstIsFVar u.subst
  resGen : ∀ (x : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u.results[x]? = some ps → p ∈ ps.toList → ¬ GenFrom g p.fvarId
  substGen : ∀ (x : FVarId), u.subst[x]?.isSome → ¬ GenFrom g x
  resNotSubst : ∀ (x : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u.results[x]? = some ps → p ∈ ps.toList → u.subst[p.fvarId]? = none

theorem GoInv.empty (calls : UnboxResults.Candidates) (g : NameGenerator)
    : GoInv calls {} g where
  resInv := by simp
  substFVar := by intro x a h; simp at h
  resGen := by simp
  substGen := by simp
  resNotSubst := by simp

theorem GoInv.mono_ng {calls : UnboxResults.Candidates} {u : UnboxResults.State}
    {g g' : NameGenerator} (h : GoInv calls u g) (hle : NGLe g g') : GoInv calls u g' where
  resInv := h.resInv
  substFVar := h.substFVar
  resGen x ps p hr hp hg := h.resGen x ps p hr hp (hg.mono hle)
  substGen x hs hg := h.substGen x hs (hg.mono hle)
  resNotSubst := h.resNotSubst

theorem resOf_none_of_results_none {calls : UnboxResults.Candidates}
    {results : Std.HashMap FVarId (Array (Param .impure))} {x : FVarId}
    (h : results[x]? = none) : resOf calls results x = none := by
  simp [resOf, h]

theorem resOf_none_of_calls_none {calls : UnboxResults.Candidates}
    {results : Std.HashMap FVarId (Array (Param .impure))} {x : FVarId}
    (h : calls[x]? = none) : resOf calls results x = none := by
  simp [resOf, h]

theorem resOf_some_of_results_some {calls : UnboxResults.Candidates}
    {u : UnboxResults.State} {g : NameGenerator} (hi : GoInv calls u g)
    {x : FVarId} {ps : Array (Param .impure)} (h : u.results[x]? = some ps)
    : ∃ rl, calls[x]? = some rl ∧ ps.size = rl.numObjs + 1 ∧ resOf calls u.results x = some (rl, ps) := by
  obtain ⟨rl, hcall, hsz⟩ := hi.resInv x ps h
  exact ⟨rl, hcall, hsz, by simp [resOf, hcall, h]⟩

private theorem stateM_bind_apply {α β : Type}
    (m : UnboxResults.M α) (f : α → UnboxResults.M β)
    (u : UnboxResults.State) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (m >>= f) u ctx st = match m u ctx st with
        | .ok ((a, u₁), st₁) => f a u₁ ctx st₁
        | .error e => .error e := by
  simp only [bind, StateT.bind, ReaderT.bind, Except.bind]
  cases m u ctx st <;> rfl

private theorem liftM_compilerM_apply {α : Type}
    (m : CompilerM α) (u : UnboxResults.State) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (liftM m : UnboxResults.M α) u ctx st = match m ctx st with
        | .ok (a, st₁) => .ok ((a, u), st₁)
        | .error e => .error e := by
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift,
    bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases m ctx st <;> rfl

private theorem modify_stateM_apply (f : UnboxResults.State → UnboxResults.State)
    (u : UnboxResults.State) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (modify f : UnboxResults.M Unit) u ctx st = .ok (((), f u), st) := rfl

private theorem get_stateM_apply (u : UnboxResults.State) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (get : UnboxResults.M UnboxResults.State) u ctx st = .ok ((u, u), st) := rfl

set_option experimental.vcgen true in
private theorem mkLetDecl_tag_run (i : CtorInfo) (ctx : CompilerM.Context) (st : CompilerM.State)
    : ∃ (tag : LetDecl .impure) (st' : CompilerM.State),
      (do mkLetDecl (pu := .impure) (← mkFreshBinderName `tag) ImpureType.uint8 (.lit (.uint8 i.cidx.toUInt8))) ctx st
        = .ok (tag, st')
      ∧ tag.fvarId = ⟨st.ngen.curr⟩
      ∧ tag.type = ImpureType.uint8
      ∧ tag.value = .lit (.uint8 i.cidx.toUInt8)
      ∧ StoreEq st st'
      ∧ st'.ngen = st.ngen.next
      ∧ st'.lctx = st.lctx.addLetDecl tag := by
  have htr : ⦃fun _ s => s = st⦄
      (do mkLetDecl (pu := .impure) (← mkFreshBinderName `tag) ImpureType.uint8 (.lit (.uint8 i.cidx.toUInt8)))
      ⦃fun tag _ st' =>
        tag.fvarId = ⟨st.ngen.curr⟩
        ∧ tag.type = ImpureType.uint8
        ∧ tag.value = .lit (.uint8 i.cidx.toUInt8)
        ∧ StoreEq st st'
        ∧ st'.ngen = st.ngen.next
        ∧ st'.lctx = st.lctx.addLetDecl tag⦄ := by
    vcgen
    all_goals simp_all [StoreEq]
  exact CompilerM.run_of_triple htr rfl

private theorem liftM_bind_compilerM {α β : Type}
    (m : CompilerM α) (f : α → CompilerM β)
    (u : UnboxResults.State) (ctx : CompilerM.Context) (st : CompilerM.State)
    : ((liftM m : UnboxResults.M α) >>= fun a => (liftM (f a) : UnboxResults.M β)) u ctx st
      = (liftM (m >>= f) : UnboxResults.M β) u ctx st := by
  rw [stateM_bind_apply, liftM_compilerM_apply, liftM_compilerM_apply]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
  cases m ctx st with
  | error e => rfl
  | ok p => dsimp only; rw [liftM_compilerM_apply]

private theorem list_mapM_liftM {α β : Type} (f : α → CompilerM β)
    : ∀ (xs : List α) (u : UnboxResults.State) (ctx : CompilerM.Context) (st : CompilerM.State),
      xs.mapM (fun a => (liftM (f a) : UnboxResults.M β)) u ctx st
        = match xs.mapM f ctx st with
          | .ok (r, st₁) => .ok ((r, u), st₁)
          | .error e => .error e
  | [], _, _, _ => rfl
  | a :: xs, u, ctx, st => by
    rw [List.mapM_cons, List.mapM_cons, stateM_bind_apply, liftM_compilerM_apply]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    cases f a ctx st with
    | error e => rfl
    | ok p =>
      dsimp only
      rw [list_mapM_liftM f xs]
      cases xs.mapM f ctx p.2 with
      | error e => rfl
      | ok q => rfl

private theorem array_mapM_liftM {α β : Type} (f : α → CompilerM β)
    (xs : Array α) (u : UnboxResults.State) (ctx : CompilerM.Context) (st : CompilerM.State)
    : xs.mapM (fun a => (liftM (f a) : UnboxResults.M β)) u ctx st
      = match xs.mapM f ctx st with
        | .ok (r, st₁) => .ok ((r, u), st₁)
        | .error e => .error e := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, map_eq_pure_bind, map_eq_pure_bind,
    stateM_bind_apply, list_mapM_liftM]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
  cases xs.toList.mapM f ctx st with
  | error e => rfl
  | ok p => rfl

private theorem eraseLetDecl_run (decl : LetDecl .impure)
    (ctx : CompilerM.Context) (st : CompilerM.State)
    : eraseLetDecl decl ctx st = .ok ((), { st with lctx := st.lctx.eraseLetDecl decl }) :=
  rfl

private theorem getResultLayout?_run (n : Name)
    (ctx : CompilerM.Context) (st : CompilerM.State)
    : getResultLayout? n ctx st = .ok (st.resultLayouts[n]?, st) :=
  rfl

private theorem funDecl_updateValue_run (decl : FunDecl .impure) (b' : Code .impure)
    (ctx : CompilerM.Context) (st : CompilerM.State)
    : decl.updateValue b' ctx st =
        .ok (⟨decl.fvarId, decl.binderName, decl.params, decl.type, b'⟩,
          { st with lctx := st.lctx.addFunDecl ⟨decl.fvarId, decl.binderName, decl.params, decl.type, b'⟩ }) :=
  rfl

/-- Combined postcondition for `UnboxResults.transform.go` on code `c`. -/
structure GoOut
    (result? : Option ResultLayout) (calls : UnboxResults.Candidates)
    (c c_go : Code .impure) (u₀ u₁ : UnboxResults.State) (st₀ st₁ : CompilerM.State) : Prop where
  store : StoreEq st₀ st₁
  ngle : NGLe st₀.ngen st₁.ngen
  inv : GoInv calls u₁ st₁.ngen
  letsFresh : LetsFresh st₁.ngen st₁.lctx
  lctxFr : LCtxFrame (fun x => x ∈ Code.binders c ∨ GenRange st₀.ngen st₁.ngen x) st₀.lctx st₁.lctx
  inLCtx : Code.InLCtx st₁.lctx c_go
  typesClosed : Code.TypesClosed c_go
  ssetClosed : Code.SsetTypesClosed c_go
  bindersSub : ∀ x ∈ Code.binders c_go, x ∈ Code.binders c ∨ GenRange st₀.ngen st₁.ngen x
  bindersNodup : (Code.binders c_go).Nodup
  resFrame : ∀ (x : FVarId), x ∉ Code.binders c → u₁.results[x]? = u₀.results[x]?
  resNew : ∀ (x : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u₁.results[x]? = some ps → p ∈ ps.toList →
    (∃ (x' : FVarId) (ps' : Array (Param .impure)), u₀.results[x']? = some ps' ∧ p ∈ ps'.toList) ∨ GenRange st₀.ngen st₁.ngen p.fvarId
  substFrame : ∀ (x : FVarId), x ∉ Code.binders c → u₁.subst[x]? = u₀.subst[x]?
  ur : ∀ σ_fin : FVarId → FVarId,
    (∀ (x y : FVarId), u₁.subst[x]? = some (.fvar y) → σ_fin x = y) →
    (∀ (x : FVarId), (Code.fv c x ∨ Code.jfv c x ∨ x ∈ Code.binders c ∨ GenRange st₀.ngen st₁.ngen x
          ∨ (∃ (r : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u₀.results[r]? = some ps ∧ p ∈ ps.toList ∧ p.fvarId = x)) →
      u₁.subst[x]? = none → σ_fin x = x) →
    Code.UR st₀.resultLayouts result? calls (resOf calls u₀.results) (substVar u₀.subst)
      st₀.ngen st₁.ngen c (substCode σ_fin c_go)

/-- Precondition for `UnboxResults.transform.go` on code `c`. -/
structure GoPre
    (result? : Option ResultLayout) (calls : UnboxResults.Candidates)
    (c : Code .impure) (u : UnboxResults.State) (st : CompilerM.State) : Prop where
  pre : Code.PreUnbox c
  hyg : Code.Hygienic c
  useOk : Code.CallsUseOk result? calls c
  bindOk : Code.CallsBindOk st.resultLayouts calls c
  inLCtx : Code.InLCtx st.lctx c
  typesClosed : Code.TypesClosed c
  ssetClosed : Code.SsetTypesClosed c
  ngFresh : NGFresh st.ngen (Code.binders c)
  letsFresh : LetsFresh st.ngen st.lctx
  inv : GoInv calls u st.ngen
  resDisj : ∀ (x : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u.results[x]? = some ps → p ∈ ps.toList → p.fvarId ∉ Code.binders c
  substDisj : ∀ (x : FVarId), u.subst[x]?.isSome → x ∉ Code.binders c
  substNotJfv : ∀ (j : FVarId), Code.jfv c j → u.subst[j]? = none

private theorem sigma_eq_substVar {u₀ u₁ : UnboxResults.State} {g : NameGenerator}
    {calls : UnboxResults.Candidates} {σ_fin : FVarId → FVarId}
    (hinv : GoInv calls u₀ g)
    {x : FVarId} (heq : u₁.subst[x]? = u₀.subst[x]?)
    (h1 : ∀ z y, u₁.subst[z]? = some (.fvar y) → σ_fin z = y)
    (h2 : u₁.subst[x]? = none → σ_fin x = x)
    : σ_fin x = substVar u₀.subst x := by
  unfold substVar
  cases hu : u₀.subst[x]? with
  | none =>
    rw [hu] at heq
    exact h2 heq
  | some a =>
    obtain ⟨y, rfl⟩ := hinv.substFVar x a hu
    rw [hu] at heq
    exact h1 x y heq

private theorem isReturnOf_iff (k : Code .impure) (x : FVarId)
    : k.isReturnOf x = true ↔ k = .return x := by
  cases k with
  | «return» y => simp [Code.isReturnOf]
  | _ => simp [Code.isReturnOf]

private theorem map_substArg_id_of_eq {σ : FVarId → FVarId} {ps : Array (Param .impure)}
    (h : ∀ p ∈ ps.toList, σ p.fvarId = p.fvarId)
    : (ps.map Param.toArg).map (substArg σ) = ps.map Param.toArg := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [Array.getElem_map, Param.toArg, substArg_fvar]
    have hi : i < ps.size := by simpa using h₂
    have hmem : ps[i]'hi ∈ ps.toList := Array.getElem_mem_toList hi
    exact congrArg Arg.fvar (h (ps[i]'hi) hmem)

/-- Main specification of `UnboxResults.transform.go`. -/
theorem go_spec
    (result? : Option ResultLayout) (calls : UnboxResults.Candidates)
    (c : Code .impure) (u₀ : UnboxResults.State) (ctx : CompilerM.Context) (st₀ : CompilerM.State)
    (hp : GoPre result? calls c u₀ st₀)
    : ∃ c_go u₁ st₁,
      UnboxResults.transform.go result? calls c u₀ ctx st₀ = .ok ((c_go, u₁), st₁)
      ∧ GoOut result? calls c c_go u₀ u₁ st₀ st₁ := by
  match c with
  | .let decl k =>
    have hnd := hp.hyg.1
    simp only [Code.binders, List.nodup_cons] at hnd
    have hng_decl : ¬ GenFrom st₀.ngen decl.fvarId :=
      hp.ngFresh.not_genFrom List.mem_cons_self
    have hng_k : NGFresh st₀.ngen (Code.binders k) :=
      hp.ngFresh.sub fun _ hx => List.mem_cons_of_mem _ hx
    have hres_disj_k : ∀ (x : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u₀.results[x]? = some ps → p ∈ ps.toList → p.fvarId ∉ Code.binders k :=
      fun x ps p hr hmem hk => hp.resDisj x ps p hr hmem (List.mem_cons_of_mem _ hk)
    have hsubst_disj_k : ∀ (x : FVarId), u₀.subst[x]?.isSome → x ∉ Code.binders k :=
      fun x hs hk => hp.substDisj x hs (List.mem_cons_of_mem _ hk)
    -- Helper for the fallthrough `letKeep` case
    have hletKeep :
        (∀ rl, calls[decl.fvarId]? = some rl → False) →
        (∀ x, LetValue.fv decl.value x → resOf calls u₀.results x = none) →
        ∃ c_go u₁ st₁,
          (do return (Code.let decl k).updateCont! (← UnboxResults.transform.go result? calls k)) u₀ ctx st₀
            = .ok ((c_go, u₁), st₁)
          ∧ GoOut result? calls (.let decl k) c_go u₀ u₁ st₀ st₁ := by
      intro hnot_call hno
      have hpk : GoPre result? calls k u₀ st₀ :=
        ⟨hp.pre.2, Code.Hygienic.let_k hp.hyg, hp.useOk.2, hp.bindOk.2, hp.inLCtx.2, hp.typesClosed.2,
          hp.ssetClosed.2, hng_k, hp.letsFresh, hp.inv, hres_disj_k, hsubst_disj_k, hp.substNotJfv⟩
      obtain ⟨k_go, u₁, st₁, hk_run, hk_out⟩ := go_spec result? calls k u₀ ctx st₀ hpk
      refine ⟨.let decl k_go, u₁, st₁, ?_, ?_⟩
      · rw [stateM_bind_apply, hk_run]
        simp [pure, StateT.pure, ReaderT.pure, Except.pure, Code.updateCont!]
      · refine ⟨hk_out.store, hk_out.ngle, hk_out.inv, hk_out.letsFresh, ?_, ?_,
          ⟨hp.typesClosed.1, hk_out.typesClosed⟩, ⟨hp.ssetClosed.1, hk_out.ssetClosed⟩, ?_, ?_,
          ?_, hk_out.resNew, ?_, ?_⟩
        · exact hk_out.lctxFr.mono fun x hx => hx.imp (List.mem_cons_of_mem _) id
        · refine ⟨?_, hk_out.inLCtx⟩
          dsimp only [Code.HeadInLCtx]
          have hnot : ¬ (decl.fvarId ∈ Code.binders k ∨ GenRange st₀.ngen st₁.ngen decl.fvarId) :=
            fun h => h.elim hnd.1 (fun hg => hng_decl hg.genFrom)
          rw [hk_out.lctxFr.lets decl.fvarId hnot]
          exact hp.inLCtx.1
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact .inl List.mem_cons_self
          · exact (hk_out.bindersSub x hx).imp (List.mem_cons_of_mem _) id
        · rw [Code.binders, List.nodup_cons]
          refine ⟨fun hmem => ?_, hk_out.bindersNodup⟩
          rcases hk_out.bindersSub decl.fvarId hmem with hk' | hgr
          · exact hnd.1 hk'
          · exact hng_decl hgr.genFrom
        · intro x hx
          exact hk_out.resFrame x fun hk' => hx (List.mem_cons_of_mem _ hk')
        · intro x hx
          exact hk_out.substFrame x fun hk' => hx (List.mem_cons_of_mem _ hk')
        · intro σ_fin hσ1 hσ2
          have hnc : calls[decl.fvarId]? = none := by
            cases hc : calls[decl.fvarId]? with
            | none => rfl
            | some rl => exact (hnot_call rl hc).elim
          have hval : substLetValue σ_fin decl.value = substLetValue (substVar u₀.subst) decl.value :=
            substLetValue_congr fun x hx => by
              have hnk : x ∉ Code.binders k := fun hmem =>
                hp.hyg.2 x (.inl (.inl hx)) (List.mem_cons_of_mem _ hmem)
              exact sigma_eq_substVar hp.inv (hk_out.substFrame x hnk) hσ1
                (hσ2 x (.inl (.inl hx)))
          simp only [substCode, hval]
          refine .letKeep hnc hno (hk_out.ur σ_fin hσ1 fun x hx hu => hσ2 x ?_ hu)
          rcases hx with hx | hx | hx | hx | hx
          · by_cases he : x = decl.fvarId
            · exact .inr (.inr (.inl (he ▸ List.mem_cons_self)))
            · exact .inl (.inr ⟨he, hx⟩)
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl (List.mem_cons_of_mem _ hx)))
          · exact .inr (.inr (.inr (.inl hx)))
          · exact .inr (.inr (.inr (.inr hx)))
    -- Dispatch on `decl.value`
    cases hval : decl.value with
    | ctor i args hh =>
      have hnc_ctor : ∀ rl, calls[decl.fvarId]? = some rl → False := fun rl hcall => by
        obtain ⟨_, _, _, hfeq, _⟩ := hp.bindOk.1 rl hcall
        rw [hval] at hfeq; cases hfeq
      have hno_ctor : ∀ x, LetValue.fv decl.value x → resOf calls u₀.results x = none := fun x hx => by
        have huse := hp.useOk.1
        rw [hval] at huse hx
        exact resOf_none_of_calls_none (huse x hx)
      cases hres? : result? with
      | none =>
        obtain ⟨c_go, u₁, st₁, hrun, hout⟩ := hletKeep hnc_ctor hno_ctor
        refine ⟨c_go, u₁, st₁, ?_, hres? ▸ hout⟩
        rw [UnboxResults.transform.go.eq_def]
        simpa [hval, hres?] using hrun
      | some layout =>
        by_cases hcond : (k.isReturnOf decl.fvarId && (layout.ctors[i.cidx]? == some i.name)) = true
        · simp only [Bool.and_eq_true, beq_iff_eq, isReturnOf_iff] at hcond
          obtain ⟨hret, hctor⟩ := hcond
          obtain ⟨tag, st₁, htag_run, htag_id, htag_ty, htag_val, hst₁, hng₁, hl₁⟩ :=
            mkLetDecl_tag_run i ctx st₀
          let st₂ : CompilerM.State := { st₁ with lctx := st₁.lctx.eraseLetDecl decl }
          refine ⟨.let tag (.returnValues (args.push (.fvar tag.fvarId))), u₀, st₂, ?_, ?_⟩
          · rw [UnboxResults.transform.go.eq_def]
            dsimp only
            simp only [hval, hret, hctor, Code.isReturnOf, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            have htag_m :
                ((liftM (mkFreshBinderName `tag) : UnboxResults.M Name) >>= fun n =>
                  (liftM (mkLetDecl (pu := .impure) n ImpureType.uint8 (.lit (.uint8 i.cidx.toUInt8))) : UnboxResults.M (LetDecl .impure))) u₀ ctx st₀
                = .ok ((tag, u₀), st₁) := by
              rw [liftM_bind_compilerM, liftM_compilerM_apply, htag_run]
            rw [← bind_assoc, stateM_bind_apply, htag_m]
            dsimp only
            rw [stateM_bind_apply, liftM_compilerM_apply, eraseLetDecl_run]
            rfl
          · have hfr_tag : Fresh st₀.ngen st₂.ngen [tag.fvarId] := by
              show Fresh st₀.ngen st₁.ngen [tag.fvarId]
              rw [hng₁, htag_id]; exact Fresh.next st₀.ngen
            have hne_td : tag.fvarId ≠ decl.fvarId := fun he =>
              hng_decl (he ▸ htag_id ▸ (GenRange.curr st₀.ngen).genFrom)
            refine ⟨hst₁, hfr_tag.ngle, hp.inv.mono_ng hfr_tag.ngle, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              fun _ _ => rfl, fun x ps p hr hmem => .inl ⟨x, ps, hr, hmem⟩, fun _ _ => rfl, ?_⟩
            · intro y hy
              have hnot_eq : y ≠ tag.fvarId := fun he => by
                rw [htag_id] at he
                exact (hng₁ ▸ GenRange.curr st₀.ngen).not_genFrom (he ▸ hy) (Nat.le_refl _)
              simp only [st₂, LCtx.letDecls_eraseLetDecl, Std.HashMap.getElem?_erase, beq_iff_eq]
              split
              · rfl
              · simp only [hl₁, LCtx.letDecls_addLetDecl, Std.HashMap.getElem?_insert, beq_iff_eq]
                split
                · rename_i hcontra; exact absurd hcontra.symm hnot_eq
                · exact hp.letsFresh y (hy.mono hfr_tag.ngle)
            · have hlc₁ : LCtxFrame (GenRange st₀.ngen st₂.ngen) st₀.lctx st₁.lctx := by
                rw [hl₁]
                exact (LCtxFrame.addLetDecl st₀.lctx tag (htag_ty ▸ uint8_hasFVar)).mono fun x hx =>
                  hx ▸ htag_id ▸ hng₁ ▸ GenRange.curr st₀.ngen
              have hlc₂ : LCtxFrame (fun x => x = decl.fvarId) st₁.lctx st₂.lctx :=
                LCtxFrame.eraseLetDecl _ _ decl rfl
              exact hlc₁.trans' hlc₂ (fun _ h => .inr h) (fun _ h => .inl (h ▸ List.mem_cons_self))
            · refine ⟨?_, trivial⟩
              simp only [Code.HeadInLCtx, st₂, LCtx.letDecls_eraseLetDecl, Std.HashMap.getElem?_erase, beq_iff_eq,
                hl₁, LCtx.letDecls_addLetDecl, Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte,
                hne_td.symm]
            · simp [Code.TypesClosed, Head.TypesClosed, htag_ty, uint8_hasFVar]
            · simp [Code.SsetTypesClosed, Head.SsetTypesClosed]
            · intro x hx
              simp only [Code.binders, List.mem_singleton] at hx
              exact .inr (hx ▸ hfr_tag.genRange List.mem_cons_self)
            · simp [Code.binders]
            · intro σ_fin hσ1 hσ2
              have htag_subst : u₀.subst[tag.fvarId]? = none := by
                cases hsu : u₀.subst[tag.fvarId]? with
                | none => rfl
                | some _ =>
                  exact absurd (htag_id ▸ (GenRange.curr st₀.ngen).genFrom)
                    (hp.inv.substGen tag.fvarId (by simp [hsu]))
              have hσ_tag : σ_fin tag.fvarId = tag.fvarId :=
                hσ2 tag.fvarId (.inr (.inr (.inr (.inl (hfr_tag.genRange List.mem_cons_self))))) htag_subst
              have hargs : args.map (substArg σ_fin) = args.map (substArg (substVar u₀.subst)) :=
                map_substArg_congr fun x hx =>
                  sigma_eq_substVar hp.inv rfl hσ1 (hσ2 x (.inl (.inl (by rw [hval]; exact hx))))
              have htag_eq : { tag with value := substLetValue σ_fin tag.value } = tag := by
                cases tag; simp only at htag_val; subst htag_val; rfl
              simp only [substCode, htag_eq, Array.map_push, substArg_fvar, hσ_tag, hargs]
              exact .ctorRet hval rfl hret hctor htag_ty htag_val hfr_tag fun x hx =>
                hno_ctor x (by rw [hval]; exact hx)
        · obtain ⟨c_go, u₁, st₁, hrun, hout⟩ := hletKeep hnc_ctor hno_ctor
          refine ⟨c_go, u₁, st₁, ?_, hres? ▸ hout⟩
          rw [UnboxResults.transform.go.eq_def]
          simpa [hval, hres?, hcond] using hrun
    | fap f args hh =>
      have hno_fap : ∀ x, LetValue.fv decl.value x → resOf calls u₀.results x = none := fun x hx => by
        have huse := hp.useOk.1
        rw [hval] at huse hx
        exact resOf_none_of_calls_none (huse x hx)
      cases hcall : calls[decl.fvarId]? with
      | none =>
        obtain ⟨c_go, u₁, st₁, hrun, hout⟩ := hletKeep (fun _ h => by rw [hcall] at h; cases h) hno_fap
        refine ⟨c_go, u₁, st₁, ?_, hout⟩
        rw [UnboxResults.transform.go.eq_def]
        simpa [hval, hcall] using hrun
      | some layout =>
        obtain ⟨f', args', hh', hfeq, hne, hobj, hrl⟩ := hp.bindOk.1 layout hcall
        rw [hval] at hfeq
        cases hfeq
        obtain ⟨ps, st₁, hps_run, hps_ty, hps_bor, hfr₁, hst₁, hlc₁, hpar₁, hlet₁⟩ :=
          mapM_mkAuxParam_array_spec layout.types (resultLayout_types_hasFVar layout) ctx st₀
        have hps_sz : ps.size = layout.numObjs + 1 := by
          have := congrArg List.length hps_ty
          simp only [List.length_map, Array.length_toList] at this
          rw [this, resultLayout_types_size]
        let u_mid : UnboxResults.State := { u₀ with results := u₀.results.insert decl.fvarId ps }
        let st₂ : CompilerM.State := { st₁ with lctx := st₁.lctx.eraseLetDecl decl }
        have hst₂ : StoreEq st₀ st₂ := hst₁
        have hng₂ : st₂.ngen = st₁.ngen := rfl
        have hlets₂ : LetsFresh st₂.ngen st₂.lctx := fun y hy => by
          simp only [st₂, LCtx.letDecls_eraseLetDecl, Std.HashMap.getElem?_erase, beq_iff_eq]
          split
          · rfl
          · rw [hlet₁]; exact hp.letsFresh y (hy.mono hfr₁.ngle)
        have hinv_mid : GoInv calls u_mid st₂.ngen := by
          have hi₁ := hp.inv.mono_ng hfr₁.ngle
          refine ⟨fun x ps' hx => ?_, hi₁.substFVar, fun x ps' p hx hp' => ?_, hi₁.substGen, fun x ps' p hx hp' => ?_⟩
          · simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hx
            split at hx
            · cases hx; rename_i heq; exact ⟨layout, heq ▸ hcall, hps_sz⟩
            · exact hi₁.resInv x ps' hx
          · simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hx
            split at hx
            · cases hx
              intro hg
              exact (hfr₁.genRange (List.mem_map_of_mem hp')).not_genFrom hg (Nat.le_refl _)
            · exact hi₁.resGen x ps' p hx hp'
          · simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hx
            split at hx
            · cases hx
              cases hsu : u₀.subst[p.fvarId]? with
              | none => rfl
              | some _ =>
                exact absurd (hfr₁.genRange (List.mem_map_of_mem hp')).genFrom
                  (hp.inv.substGen p.fvarId (by simp [hsu]))
            · exact hi₁.resNotSubst x ps' p hx hp'
        have hlc_mid : LCtxFrame (fun x => x = decl.fvarId ∨ GenRange st₀.ngen st₂.ngen x) st₀.lctx st₂.lctx :=
          hlc₁.trans' (LCtxFrame.eraseLetDecl (fun x => x = decl.fvarId) st₁.lctx decl rfl)
            (fun _ h => .inr h) (fun _ h => .inl h)
        have hin_k : Code.InLCtx st₂.lctx k :=
          Code.InLCtx.frame hlc_mid (fun x hx hmem => hmem.elim (fun he => hnd.1 (he ▸ hx))
            (fun hg => (hng_k.not_genFrom hx) hg.genFrom)) hp.inLCtx.2
        have hres_disj_mid : ∀ (x : FVarId) (ps' : Array (Param .impure)) (p : Param .impure), u_mid.results[x]? = some ps' → p ∈ ps'.toList → p.fvarId ∉ Code.binders k := by
          intro x ps' p hx hp' hmem
          simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hx
          split at hx
          · cases hx
            exact hng_k.not_genFrom hmem (hfr₁.genRange (List.mem_map_of_mem hp')).genFrom
          · exact hres_disj_k x ps' p hx hp' hmem
        have hpk : GoPre result? calls k u_mid st₂ :=
          ⟨hp.pre.2, Code.Hygienic.let_k hp.hyg, hp.useOk.2, by rw [hst₂.2.2.2.2]; exact hp.bindOk.2, hin_k,
            hp.typesClosed.2, hp.ssetClosed.2, hng_k.mono hfr₁.ngle, hlets₂, hinv_mid,
            hres_disj_mid, hsubst_disj_k, hp.substNotJfv⟩
        obtain ⟨k_go, u₁, st₃, hk_run, hk_out⟩ := go_spec result? calls k u_mid ctx st₂ hpk
        refine ⟨.letValues ps f args k_go, u₁, st₃, ?_, ?_⟩
        · rw [UnboxResults.transform.go.eq_def]
          dsimp only
          simp only [hval, hcall]
          rw [stateM_bind_apply, array_mapM_liftM, hps_run]
          dsimp only
          rw [stateM_bind_apply, modify_stateM_apply]
          dsimp only
          rw [stateM_bind_apply, liftM_compilerM_apply, eraseLetDecl_run]
          dsimp only
          rw [stateM_bind_apply, hk_run]
          rfl
        · have hng_tot : NGLe st₀.ngen st₃.ngen := hfr₁.ngle.trans hk_out.ngle
          refine ⟨hst₂.trans hk_out.store, hng_tot, hk_out.inv, hk_out.letsFresh, ?_, ?_,
            ⟨fun p hp' => resultLayout_types_hasFVar layout p.type (hps_ty ▸ List.mem_map_of_mem hp'),
              hk_out.typesClosed⟩,
            ⟨trivial, hk_out.ssetClosed⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact hlc_mid.trans' hk_out.lctxFr
              (fun x hx => by
                rcases hx with rfl | hg
                · exact .inl List.mem_cons_self
                · exact .inr (hg.of_le (NGLe.refl _) hk_out.ngle.2))
              (fun x hx => hx.imp (List.mem_cons_of_mem _) (fun hg => hg.of_le hfr₁.ngle (Nat.le_refl _)))
          · refine ⟨fun p hp' => ?_, hk_out.inLCtx⟩
            have hgr_p : GenRange st₀.ngen st₂.ngen p.fvarId := hfr₁.genRange (List.mem_map_of_mem hp')
            have hnot_k : ¬ (p.fvarId ∈ Code.binders k ∨ GenRange st₂.ngen st₃.ngen p.fvarId) :=
              fun h => h.elim (fun hm => hng_k.not_genFrom hm hgr_p.genFrom) hgr_p.not_gen
            rw [hk_out.lctxFr.params p.fvarId hnot_k, hk_out.lctxFr.lets p.fvarId hnot_k]
            refine ⟨?_, ?_⟩
            · simp only [st₂, LCtx.params_eraseLetDecl]; exact hpar₁ p hp'
            · simp only [st₂, LCtx.letDecls_eraseLetDecl, Std.HashMap.getElem?_erase, beq_iff_eq]
              split
              · rfl
              · rw [hlet₁]; exact hp.letsFresh p.fvarId hgr_p.genFrom
          · intro x hx
            simp only [Code.binders, List.mem_append] at hx
            rcases hx with hx | hx
            · exact .inr ((hfr₁.genRange hx).of_le (NGLe.refl _) hk_out.ngle.2)
            · exact (hk_out.bindersSub x hx).imp (List.mem_cons_of_mem _) (fun hg => hg.of_le hfr₁.ngle (Nat.le_refl _))
          · rw [Code.binders, List.nodup_append]
            refine ⟨hfr₁.2.2.1, hk_out.bindersNodup, fun a ha b hb he => ?_⟩
            subst he
            have hgr_a := hfr₁.genRange ha
            rcases hk_out.bindersSub a hb with hk' | hgr'
            · exact hng_k.not_genFrom hk' hgr_a.genFrom
            · exact hgr_a.not_gen hgr'
          · intro x hx
            have hnk : x ∉ Code.binders k := fun hk' => hx (List.mem_cons_of_mem _ hk')
            have hne_d : x ≠ decl.fvarId := fun he => hx (he ▸ List.mem_cons_self)
            rw [hk_out.resFrame x hnk]
            simp [u_mid, Std.HashMap.getElem?_insert, Ne.symm hne_d]
          · intro x ps' p hr hp'
            rcases hk_out.resNew x ps' p hr hp' with ⟨x', ps'', hmid, hp''⟩ | hgr
            · simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hmid
              split at hmid
              · cases hmid
                exact .inr ((hfr₁.genRange (List.mem_map_of_mem hp'')).of_le (NGLe.refl _) hk_out.ngle.2)
              · exact .inl ⟨x', ps'', hmid, hp''⟩
            · exact .inr (hgr.of_le hfr₁.ngle (Nat.le_refl _))
          · intro x hx
            exact hk_out.substFrame x fun hk' => hx (List.mem_cons_of_mem _ hk')
          · intro σ_fin hσ1 hσ2
            have hargs : args.map (substArg σ_fin) = args.map (substArg (substVar u₀.subst)) :=
              map_substArg_congr fun x hx => by
                have hnk : x ∉ Code.binders k := fun hmem =>
                  hp.hyg.2 x (.inl (.inl (by rw [hval]; exact hx))) (List.mem_cons_of_mem _ hmem)
                exact sigma_eq_substVar hp.inv (hk_out.substFrame x hnk) hσ1
                  (hσ2 x (.inl (.inl (by rw [hval]; exact hx))))
            simp only [substCode, hargs]
            have hur_k := hk_out.ur σ_fin hσ1 fun x hx hu => by
              refine hσ2 x ?_ hu
              rcases hx with hx | hx | hx | hx | ⟨r, ps', p, hmid, hp', rfl⟩
              · by_cases he : x = decl.fvarId
                · exact .inr (.inr (.inl (he ▸ List.mem_cons_self)))
                · exact .inl (.inr ⟨he, hx⟩)
              · exact .inr (.inl hx)
              · exact .inr (.inr (.inl (List.mem_cons_of_mem _ hx)))
              · exact .inr (.inr (.inr (.inl (hx.of_le hfr₁.ngle (Nat.le_refl _)))))
              · simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hmid
                split at hmid
                · cases hmid
                  exact .inr (.inr (.inr (.inl ((hfr₁.genRange (List.mem_map_of_mem hp')).of_le (NGLe.refl _) hk_out.ngle.2))))
                · exact .inr (.inr (.inr (.inr ⟨r, ps', p, hmid, hp', rfl⟩)))
            have hres_eq : resOf calls u_mid.results =
                (fun z => if z = decl.fvarId then some (layout, ps) else resOf calls u₀.results z) := by
              funext z
              by_cases hz : z = decl.fvarId
              · subst hz; simp [resOf, u_mid, hcall]
              · simp [resOf, u_mid, Std.HashMap.getElem?_insert, Ne.symm hz, hz]
            rw [hst₂.2.2.2.2, hres_eq] at hur_k
            exact .fapUnbox hval hcall hrl hne hobj hps_ty hps_bor hfr₁
              (fun x hx => hno_fap x (by rw [hval]; exact hx)) hur_k
    | oproj i x hh =>
      have hnc_op : ∀ rl, calls[decl.fvarId]? = some rl → False := fun rl hcall => by
        obtain ⟨_, _, _, hfeq, _⟩ := hp.bindOk.1 rl hcall
        rw [hval] at hfeq; cases hfeq
      cases hres_x : u₀.results[x]? with
      | none =>
        have hno_op : ∀ z, LetValue.fv decl.value z → resOf calls u₀.results z = none := fun z hz => by
          rw [hval] at hz; cases hz; exact resOf_none_of_results_none hres_x
        obtain ⟨c_go, u₁, st₁, hrun, hout⟩ := hletKeep hnc_op hno_op
        refine ⟨c_go, u₁, st₁, ?_, hout⟩
        rw [UnboxResults.transform.go.eq_def]
        dsimp only
        simp only [hval]
        rw [stateM_bind_apply, get_stateM_apply]
        dsimp only
        simp only [hres_x]
        exact hrun
      | some ps =>
        obtain ⟨layout, hcall_x, hps_sz, hresOf_x⟩ := resOf_some_of_results_some hp.inv hres_x
        have hi_lt : i < layout.numObjs := by
          have huse := hp.useOk.1; rw [hval] at huse; exact huse layout hcall_x
        have hpi_mem : ps[i]! ∈ ps.toList := by
          have hi' : i < ps.size := by omega
          rw [getElem!_pos ps i hi']
          exact Array.getElem_mem_toList hi'
        let u_mid : UnboxResults.State := { u₀ with subst := u₀.subst.insert decl.fvarId ps[i]!.toArg }
        let st₁ : CompilerM.State := { st₀ with lctx := st₀.lctx.eraseLetDecl decl }
        have hinv_mid : GoInv calls u_mid st₁.ngen := by
          refine ⟨hp.inv.resInv, fun z a hz => ?_, hp.inv.resGen, fun z hz => ?_, fun r ps' p hr hp' => ?_⟩
          · simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hz
            split at hz
            · cases hz; exact ⟨ps[i]!.fvarId, rfl⟩
            · exact hp.inv.substFVar z a hz
          · simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hz
            split at hz
            · rename_i heq; exact heq ▸ hng_decl
            · exact hp.inv.substGen z hz
          · simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq]
            have hne : decl.fvarId ≠ p.fvarId := fun he =>
              hp.resDisj r ps' p hr hp' (he ▸ List.mem_cons_self)
            simp only [hne, ↓reduceIte]
            exact hp.inv.resNotSubst r ps' p hr hp'
        have hlets₁ : LetsFresh st₁.ngen st₁.lctx := fun y hy => by
          simp only [st₁, LCtx.letDecls_eraseLetDecl, Std.HashMap.getElem?_erase, beq_iff_eq]
          split
          · rfl
          · exact hp.letsFresh y hy
        have hlc_mid : LCtxFrame (fun z => z = decl.fvarId) st₀.lctx st₁.lctx :=
          LCtxFrame.eraseLetDecl _ _ decl rfl
        have hin_k : Code.InLCtx st₁.lctx k :=
          Code.InLCtx.frame hlc_mid (fun z hz he => hnd.1 (he ▸ hz)) hp.inLCtx.2
        have hsubst_disj_mid : ∀ z, u_mid.subst[z]?.isSome → z ∉ Code.binders k := by
          intro z hz hmem
          simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq] at hz
          split at hz
          · rename_i heq; exact hnd.1 (heq ▸ hmem)
          · exact hsubst_disj_k z hz hmem
        have hsubst_not_jfv_mid : ∀ j, Code.jfv k j → u_mid.subst[j]? = none := by
          intro j hj
          have hne : decl.fvarId ≠ j := fun he =>
            hp.hyg.2 j (.inr hj) (he ▸ List.mem_cons_self)
          simp only [u_mid, Std.HashMap.getElem?_insert, beq_iff_eq, hne, ↓reduceIte]
          exact hp.substNotJfv j hj
        have hpk : GoPre result? calls k u_mid st₁ :=
          ⟨hp.pre.2, Code.Hygienic.let_k hp.hyg, hp.useOk.2, hp.bindOk.2, hin_k, hp.typesClosed.2,
            hp.ssetClosed.2, hng_k, hlets₁, hinv_mid, hres_disj_k, hsubst_disj_mid, hsubst_not_jfv_mid⟩
        obtain ⟨k_go, u₁, st₂, hk_run, hk_out⟩ := go_spec result? calls k u_mid ctx st₁ hpk
        refine ⟨k_go, u₁, st₂, ?_, ?_⟩
        · rw [UnboxResults.transform.go.eq_def]
          dsimp only
          simp only [hval]
          rw [stateM_bind_apply, get_stateM_apply]
          dsimp only
          simp only [hres_x]
          rw [stateM_bind_apply, modify_stateM_apply]
          dsimp only
          rw [stateM_bind_apply, liftM_compilerM_apply]
          simp only [eraseLetDecl, modifyLCtx, modify, modifyGet, MonadStateOf.modifyGet]
          exact hk_run
        · refine ⟨hk_out.store, hk_out.ngle, hk_out.inv, hk_out.letsFresh, ?_, hk_out.inLCtx,
            hk_out.typesClosed, hk_out.ssetClosed, ?_, hk_out.bindersNodup, ?_, hk_out.resNew, ?_, ?_⟩
          · exact hlc_mid.trans' hk_out.lctxFr
              (fun _ h => .inl (h ▸ List.mem_cons_self))
              (fun _ h => h.imp (List.mem_cons_of_mem _) id)
          · intro z hz
            exact (hk_out.bindersSub z hz).imp (List.mem_cons_of_mem _) id
          · intro z hz
            exact hk_out.resFrame z fun hk' => hz (List.mem_cons_of_mem _ hk')
          · intro z hz
            have hnk : z ∉ Code.binders k := fun hk' => hz (List.mem_cons_of_mem _ hk')
            have hne : z ≠ decl.fvarId := fun he => hz (he ▸ List.mem_cons_self)
            rw [hk_out.substFrame z hnk]
            simp [u_mid, Std.HashMap.getElem?_insert, Ne.symm hne]
          · intro σ_fin hσ1 hσ2
            have hur_k := hk_out.ur σ_fin hσ1 fun z hz hu => by
              refine hσ2 z ?_ hu
              rcases hz with hz | hz | hz | hz | hz
              · by_cases he : z = decl.fvarId
                · exact .inr (.inr (.inl (he ▸ List.mem_cons_self)))
                · exact .inl (.inr ⟨he, hz⟩)
              · exact .inr (.inl hz)
              · exact .inr (.inr (.inl (List.mem_cons_of_mem _ hz)))
              · exact .inr (.inr (.inr (.inl hz)))
              · exact .inr (.inr (.inr (.inr hz)))
            have hσ_mid : substVar u_mid.subst =
                (fun z => if z = decl.fvarId then ps[i]!.fvarId else substVar u₀.subst z) := by
              funext z
              by_cases hz : z = decl.fvarId
              · subst hz; simp [substVar, u_mid, Param.toArg]
              · simp [substVar, u_mid, Std.HashMap.getElem?_insert, Ne.symm hz, hz]
            rw [hσ_mid] at hur_k
            exact .oprojDrop hval hresOf_x hi_lt hps_sz hur_k
    | lit _ | erased | uproj _ _ _ | sproj _ _ _ _ | pap _ _ _ | fvar _ _ =>
      have hnc_o : ∀ rl, calls[decl.fvarId]? = some rl → False := fun rl hcall => by
        obtain ⟨_, _, _, hfeq, _⟩ := hp.bindOk.1 rl hcall
        rw [hval] at hfeq; cases hfeq
      have hno_o : ∀ x, LetValue.fv decl.value x → resOf calls u₀.results x = none := fun x hx => by
        have huse := hp.useOk.1; rw [hval] at huse hx
        exact resOf_none_of_calls_none (huse x hx)
      obtain ⟨c_go, u₁, st₁, hrun, hout⟩ := hletKeep hnc_o hno_o
      refine ⟨c_go, u₁, st₁, ?_, hout⟩
      rw [UnboxResults.transform.go.eq_def]
      simpa [hval] using hrun
    | reset _ _ _ | reuse _ _ _ _ _ | box _ _ _ | unbox _ _ | isShared _ _ =>
      have := hp.pre.1; rw [hval] at this; nomatch this
    | proj _ _ _ hh | const _ _ _ hh => nomatch hh
  | .return x =>
    cases hres_x : u₀.results[x]? with
    | none =>
      refine ⟨.return x, u₀, st₀, ?_, ?_⟩
      · rw [UnboxResults.transform.go.eq_def]
        simp [get_stateM_apply, stateM_bind_apply, hres_x, pure, StateT.pure, ReaderT.pure, Except.pure]
      · refine ⟨StoreEq.refl _, NGLe.refl _, hp.inv, hp.letsFresh, LCtxFrame.refl _ _,
          trivial, trivial, trivial, (fun _ h => nomatch h), List.nodup_nil,
          fun _ _ => rfl, fun z ps p hr hp' => .inl ⟨z, ps, hr, hp'⟩, fun _ _ => rfl, ?_⟩
        intro σ_fin hσ1 hσ2
        simp only [substCode]
        rw [sigma_eq_substVar hp.inv rfl hσ1 (hσ2 x (.inl rfl))]
        exact .retKeep (resOf_none_of_results_none hres_x)
    | some ps =>
      obtain ⟨layout, hcall_x, hps_sz, hresOf_x⟩ := resOf_some_of_results_some hp.inv hres_x
      have hret : result? = some layout := hp.useOk layout hcall_x
      refine ⟨.returnValues (ps.map Param.toArg), u₀, st₀, ?_, ?_⟩
      · rw [UnboxResults.transform.go.eq_def]
        simp [get_stateM_apply, stateM_bind_apply, hres_x, pure, StateT.pure, ReaderT.pure, Except.pure]
      · refine ⟨StoreEq.refl _, NGLe.refl _, hp.inv, hp.letsFresh, LCtxFrame.refl _ _,
          trivial, trivial, trivial, (fun _ h => nomatch h), List.nodup_nil,
          fun _ _ => rfl, fun z ps' p hr hp' => .inl ⟨z, ps', hr, hp'⟩, fun _ _ => rfl, ?_⟩
        intro σ_fin _ hσ2
        simp only [substCode]
        rw [map_substArg_id_of_eq fun p hp' =>
          hσ2 p.fvarId (.inr (.inr (.inr (.inr ⟨x, ps, p, hres_x, hp', rfl⟩))))
            (hp.inv.resNotSubst x ps p hres_x hp')]
        exact .retUnbox hresOf_x hret
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    -- Prove list induction over `alts`
    have halts_go : ∀ (as : List (Alt .impure)),
        (∀ a ∈ as, ∀ u st, GoPre result? calls a.getCode u st →
          ∃ c_go u' st', UnboxResults.transform.go result? calls a.getCode u ctx st = .ok ((c_go, u'), st')
            ∧ GoOut result? calls a.getCode c_go u u' st st') →
        Alts.PreUnbox as → Alts.Hygienic as → Alts.CallsUseOk result? calls as →
        Alts.CallsBindOk st₀.resultLayouts calls as →
        ∀ (u : UnboxResults.State) (st : CompilerM.State),
        st.resultLayouts = st₀.resultLayouts →
        Alts.InLCtx st.lctx as → Alts.TypesClosed as → Alts.AllH Head.SsetTypesClosed as →
        NGFresh st.ngen (Alts.binders as) → LetsFresh st.ngen st.lctx →
        GoInv calls u st.ngen →
        (∀ (x : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u.results[x]? = some ps → p ∈ ps.toList → p.fvarId ∉ Alts.binders as) →
        (∀ (x : FVarId), u.subst[x]?.isSome → x ∉ Alts.binders as) →
        (∀ (j : FVarId), Alts.jfv as j → u.subst[j]? = none) →
        ∃ (as_go : List (Alt .impure)) (u' : UnboxResults.State) (st' : CompilerM.State),
          as.mapM (·.mapCodeM (UnboxResults.transform.go result? calls)) u ctx st = .ok ((as_go, u'), st')
          ∧ StoreEq st st'
          ∧ NGLe st.ngen st'.ngen
          ∧ GoInv calls u' st'.ngen
          ∧ LetsFresh st'.ngen st'.lctx
          ∧ LCtxFrame (fun x => x ∈ Alts.binders as ∨ GenRange st.ngen st'.ngen x) st.lctx st'.lctx
          ∧ Alts.InLCtx st'.lctx as_go
          ∧ Alts.TypesClosed as_go
          ∧ Alts.AllH Head.SsetTypesClosed as_go
          ∧ (∀ x ∈ Alts.binders as_go, x ∈ Alts.binders as ∨ GenRange st.ngen st'.ngen x)
          ∧ (Alts.binders as_go).Nodup
          ∧ (∀ (x : FVarId), x ∉ Alts.binders as → u'.results[x]? = u.results[x]?)
          ∧ (∀ (x : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u'.results[x]? = some ps → p ∈ ps.toList →
              (∃ (x' : FVarId) (ps' : Array (Param .impure)), u.results[x']? = some ps' ∧ p ∈ ps'.toList) ∨ GenRange st.ngen st'.ngen p.fvarId)
          ∧ (∀ (x : FVarId), x ∉ Alts.binders as → u'.subst[x]? = u.subst[x]?)
          ∧ (∀ σ_fin : FVarId → FVarId,
              (∀ (x y : FVarId), u'.subst[x]? = some (.fvar y) → σ_fin x = y) →
              (∀ (x : FVarId), (Alts.fv as x ∨ Alts.jfv as x ∨ x ∈ Alts.binders as ∨ GenRange st.ngen st'.ngen x
                    ∨ (∃ (r : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u.results[r]? = some ps ∧ p ∈ ps.toList ∧ p.fvarId = x)) →
                u'.subst[x]? = none → σ_fin x = x) →
              Alts.UR st₀.resultLayouts result? calls (resOf calls u.results) (substVar u.subst)
                st.ngen st'.ngen as (substAlts σ_fin as_go)) := by
      intro as
      induction as with
      | nil =>
        intro _ _ _ _ _ u st _ _ _ _ _ hlf hi _ _ _
        refine ⟨[], u, st, rfl, StoreEq.refl _, NGLe.refl _, hi, hlf, LCtxFrame.refl _ _,
          trivial, trivial, trivial, (fun _ h => nomatch h), List.nodup_nil,
          fun _ _ => rfl, fun x ps p hr hp' => .inl ⟨x, ps, hr, hp'⟩, fun _ _ => rfl,
          fun _ _ _ => .nil⟩
      | cons a as ihA =>
        intro haih hpreA hhygA huseA hbindA u st hrls hinA htcA hscA hngA hlfA hiA hresD hsubD hsubJ
        have hndA := hhygA.1
        rw [Alts.binders_cons, List.nodup_append] at hndA
        have hpre_a : Code.PreUnbox a.getCode ∧ Alts.PreUnbox as := by
          cases a with | ctorAlt _ _ _ | default _ => exact hpreA | alt _ _ _ hh => nomatch hh
        have huse_a : Code.CallsUseOk result? calls a.getCode ∧ Alts.CallsUseOk result? calls as := by
          cases a with | ctorAlt _ _ _ | default _ => exact huseA | alt _ _ _ hh => nomatch hh
        have hbind_a : Code.CallsBindOk st₀.resultLayouts calls a.getCode ∧ Alts.CallsBindOk st₀.resultLayouts calls as := by
          cases a with | ctorAlt _ _ _ | default _ => exact hbindA | alt _ _ _ hh => nomatch hh
        have hpa : GoPre result? calls a.getCode u st :=
          ⟨hpre_a.1, hhygA.head, huse_a.1, by rw [hrls]; exact hbind_a.1,
            ((Alts.all_cons ..).1 hinA).1, ((Alts.typesClosed_cons ..).1 htcA).1,
            ((Alts.all_cons ..).1 hscA).1,
            hngA.sub fun _ hx => by simp [Alts.binders_cons, hx], hlfA, hiA,
            fun x ps p hr hp' hm => hresD x ps p hr hp' (by simp [Alts.binders_cons, hm]),
            fun x hs hm => hsubD x hs (by simp [Alts.binders_cons, hm]),
            fun j hj => hsubJ j (by cases a with | ctorAlt _ _ _ | default _ => exact .inl hj | alt _ _ _ hh => nomatch hh)⟩
        obtain ⟨k_go, u₁, st₁, hk_run, hk_out⟩ := haih a List.mem_cons_self u st hpa
        have hng_as : NGFresh st.ngen (Alts.binders as) :=
          hngA.sub fun _ hx => by simp [Alts.binders_cons, hx]
        have hin_as : Alts.InLCtx st₁.lctx as :=
          Alts.InLCtx.frame hk_out.lctxFr (fun x hx hm => hm.elim
            (fun hm' => hndA.2.2 x hm' x hx rfl) (fun hg => hng_as.not_genFrom hx hg.genFrom))
            ((Alts.all_cons ..).1 hinA).2
        have hresD₁ : ∀ (x : FVarId) (ps : Array (Param .impure)) (p : Param .impure), u₁.results[x]? = some ps → p ∈ ps.toList → p.fvarId ∉ Alts.binders as := by
          intro x ps p hr hp' hm
          rcases hk_out.resNew x ps p hr hp' with ⟨x', ps', hr', hp''⟩ | hgr
          · exact hresD x' ps' p hr' hp'' (by simp [Alts.binders_cons, hm])
          · exact hng_as.not_genFrom hm hgr.genFrom
        have hsubD₁ : ∀ (x : FVarId), u₁.subst[x]?.isSome → x ∉ Alts.binders as := by
          intro x hs hm
          have hna : x ∉ Code.binders a.getCode := fun ha' => hndA.2.2 x ha' x hm rfl
          rw [hk_out.substFrame x hna] at hs
          exact hsubD x hs (by simp [Alts.binders_cons, hm])
        have hsubJ₁ : ∀ j, Alts.jfv as j → u₁.subst[j]? = none := by
          intro j hj
          have hna : j ∉ Code.binders a.getCode := fun ha' =>
            hhygA.2 j (.inr (by cases a with | ctorAlt _ _ _ | default _ => exact .inr hj | alt _ _ _ hh => nomatch hh))
              (by simp [Alts.binders_cons, ha'])
          rw [hk_out.substFrame j hna]
          exact hsubJ j (by cases a with | ctorAlt _ _ _ | default _ => exact .inr hj | alt _ _ _ hh => nomatch hh)
        obtain ⟨as_go, u₂, st₂, has_run, hst₂, hng₂, hi₂, hlf₂, hlc₂, hin₂, htc₂, hsc₂, hsub₂, hnd₂,
            hrfr₂, hrnew₂, hsfr₂, hur₂⟩ :=
          ihA (fun b hb => haih b (List.mem_cons_of_mem _ hb)) hpre_a.2 hhygA.tail huse_a.2 hbind_a.2
            u₁ st₁ (hk_out.store.2.2.2.2.trans hrls) hin_as
            ((Alts.typesClosed_cons ..).1 htcA).2 ((Alts.all_cons ..).1 hscA).2
            (hng_as.mono hk_out.ngle) hk_out.letsFresh hk_out.inv hresD₁ hsubD₁ hsubJ₁
        let a_go := a.updateCode k_go
        have ha_get : a_go.getCode = k_go := by
          cases a with
          | ctorAlt _ _ _ | default _ => simp [a_go, Alt.updateCode, Alt.getCode]
          | alt _ _ _ hh => nomatch hh
        refine ⟨a_go :: as_go, u₂, st₂, ?_, hk_out.store.trans hst₂, hk_out.ngle.trans hng₂,
          hi₂, hlf₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.mapM_cons, stateM_bind_apply]
          have hstep : a.mapCodeM (UnboxResults.transform.go result? calls) u ctx st = .ok ((a_go, u₁), st₁) := by
            rw [Alt.mapCodeM_eq, stateM_bind_apply, hk_run]; rfl
          rw [hstep]
          dsimp only
          rw [stateM_bind_apply, has_run]; rfl
        · exact hk_out.lctxFr.trans' hlc₂
            (fun x hx => hx.imp (fun h => by simp [Alts.binders_cons, h]) (fun hg => hg.of_le (NGLe.refl _) hng₂.2))
            (fun x hx => hx.imp (fun h => by simp [Alts.binders_cons, h]) (fun hg => hg.of_le hk_out.ngle (Nat.le_refl _)))
        · refine (Alts.all_cons ..).2 ⟨?_, hin₂⟩
          rw [ha_get]
          refine Code.InLCtx.frame hlc₂ (fun x hx hm => ?_) hk_out.inLCtx
          rcases hk_out.bindersSub x hx with ha' | hgr
          · rcases hm with has' | hgr'
            · exact hndA.2.2 x ha' x has' rfl
            · exact hngA.not_genRange hk_out.ngle (by simp [Alts.binders_cons, ha']) hgr'
          · rcases hm with has' | hgr'
            · exact hng_as.not_genFrom has' hgr.genFrom
            · exact hgr.not_gen hgr'
        · exact (Alts.typesClosed_cons ..).2 ⟨by rw [ha_get]; exact hk_out.typesClosed, htc₂⟩
        · exact (Alts.all_cons ..).2 ⟨by rw [ha_get]; exact hk_out.ssetClosed, hsc₂⟩
        · intro x hx
          rw [Alts.binders_cons, ha_get, List.mem_append] at hx
          rcases hx with hx | hx
          · exact (hk_out.bindersSub x hx).imp (fun h => by simp [Alts.binders_cons, h])
              (fun hg => hg.of_le (NGLe.refl _) hng₂.2)
          · exact (hsub₂ x hx).imp (fun h => by simp [Alts.binders_cons, h])
              (fun hg => hg.of_le hk_out.ngle (Nat.le_refl _))
        · rw [Alts.binders_cons, ha_get, List.nodup_append]
          refine ⟨hk_out.bindersNodup, hnd₂, fun x hx y hy he => ?_⟩
          subst he
          rcases hk_out.bindersSub x hx with ha' | hgr₁ <;> rcases hsub₂ x hy with has' | hgr₂
          · exact hndA.2.2 x ha' x has' rfl
          · exact hngA.not_genRange hk_out.ngle (by simp [Alts.binders_cons, ha']) hgr₂
          · exact hng_as.not_genFrom has' hgr₁.genFrom
          · exact hgr₁.not_gen hgr₂
        · intro x hx
          rw [Alts.binders_cons, List.mem_append, not_or] at hx
          rw [hrfr₂ x hx.2, hk_out.resFrame x hx.1]
        · intro x ps p hr hp'
          rcases hrnew₂ x ps p hr hp' with ⟨x', ps', hr₁, hp''⟩ | hgr
          · rcases hk_out.resNew x' ps' p hr₁ hp'' with ⟨x'', ps'', hr₀, hp'''⟩ | hgr₁
            · exact .inl ⟨x'', ps'', hr₀, hp'''⟩
            · exact .inr (hgr₁.of_le (NGLe.refl _) hng₂.2)
          · exact .inr (hgr.of_le hk_out.ngle (Nat.le_refl _))
        · intro x hx
          rw [Alts.binders_cons, List.mem_append, not_or] at hx
          rw [hsfr₂ x hx.2, hk_out.substFrame x hx.1]
        · intro σ_fin hσ1 hσ2
          have hur_a := hk_out.ur σ_fin (fun x y hxy => by
              have hnas : x ∉ Alts.binders as := hsubD₁ x (by simp [hxy])
              exact hσ1 x y (by rw [hsfr₂ x hnas]; exact hxy))
            (fun x hx hu₁ => by
              have hnas : x ∉ Alts.binders as := by
                rcases hx with hx | hx | hx | hx | ⟨r, ps, p, hr, hp', rfl⟩
                · intro hm; exact hhygA.2 x (.inl (by cases a with | ctorAlt _ _ _ | default _ => exact .inl hx | alt _ _ _ hh => nomatch hh)) (by simp [Alts.binders_cons, hm])
                · intro hm; exact hhygA.2 x (.inr (by cases a with | ctorAlt _ _ _ | default _ => exact .inl hx | alt _ _ _ hh => nomatch hh)) (by simp [Alts.binders_cons, hm])
                · intro hm; exact hndA.2.2 x hx x hm rfl
                · intro hm; exact hng_as.not_genFrom hm hx.genFrom
                · intro hm; exact hresD r ps p hr hp' (by simp [Alts.binders_cons, hm])
              have hu₂ : u₂.subst[x]? = none := by rw [hsfr₂ x hnas]; exact hu₁
              refine hσ2 x ?_ hu₂
              rcases hx with hx | hx | hx | hx | hx
              · exact .inl (by cases a with | ctorAlt _ _ _ | default _ => exact .inl hx | alt _ _ _ hh => nomatch hh)
              · exact .inr (.inl (by cases a with | ctorAlt _ _ _ | default _ => exact .inl hx | alt _ _ _ hh => nomatch hh))
              · exact .inr (.inr (.inl (by simp [Alts.binders_cons, hx])))
              · exact .inr (.inr (.inr (.inl (hx.of_le (NGLe.refl _) hng₂.2))))
              · exact .inr (.inr (.inr (.inr hx))))
          rw [hrls] at hur_a
          have hur_as := hur₂ σ_fin hσ1 fun x hx hu₂ => by
            refine hσ2 x ?_ hu₂
            rcases hx with hx | hx | hx | hx | ⟨r, ps, p, hr₁, hp', rfl⟩
            · exact .inl (by cases a with | ctorAlt _ _ _ | default _ => exact .inr hx | alt _ _ _ hh => nomatch hh)
            · exact .inr (.inl (by cases a with | ctorAlt _ _ _ | default _ => exact .inr hx | alt _ _ _ hh => nomatch hh))
            · exact .inr (.inr (.inl (by simp [Alts.binders_cons, hx])))
            · exact .inr (.inr (.inr (.inl (hx.of_le hk_out.ngle (Nat.le_refl _)))))
            · rcases hk_out.resNew r ps p hr₁ hp' with ⟨r', ps', hr₀, hp''⟩ | hgr
              · exact .inr (.inr (.inr (.inr ⟨r', ps', p, hr₀, hp'', rfl⟩)))
              · exact .inr (.inr (.inr (.inl (hgr.of_le (NGLe.refl _) hng₂.2))))
          have hur_as' : Alts.UR st₀.resultLayouts result? calls (resOf calls u.results) (substVar u.subst)
              st₁.ngen st₂.ngen as (substAlts σ_fin as_go) := by
            refine hur_as.congr (fun x hx => ?_) (fun x hx => ?_)
            · have hna : x ∉ Code.binders a.getCode := by
                rcases hx with hx | hx
                · intro hm; exact hhygA.2 x (.inl (by cases a with | ctorAlt _ _ _ | default _ => exact .inr hx | alt _ _ _ hh => nomatch hh)) (by simp [Alts.binders_cons, hm])
                · intro hm; exact hndA.2.2 x hm x hx rfl
              simp [resOf, hk_out.resFrame x hna]
            · have hna : x ∉ Code.binders a.getCode := by
                rcases hx with hx | hx
                · intro hm; exact hhygA.2 x (.inl (by cases a with | ctorAlt _ _ _ | default _ => exact .inr hx | alt _ _ _ hh => nomatch hh)) (by simp [Alts.binders_cons, hm])
                · intro hm; exact hndA.2.2 x hm x hx rfl
              simp [substVar, hk_out.substFrame x hna]
          cases a with
          | ctorAlt info k hh =>
            simp only [Alt.getCode] at hur_a
            have hupd : a_go = .ctorAlt info k_go hh := by simp [a_go, Alt.updateCode]
            rw [hupd]; exact .ctor hur_a hur_as'
          | default k =>
            simp only [Alt.getCode] at hur_a
            have hupd : a_go = .default k_go := by simp [a_go, Alt.updateCode]
            rw [hupd]; exact .default hur_a hur_as'
          | alt _ _ _ hh => nomatch hh
    have haih : ∀ a ∈ alts, ∀ u st, GoPre result? calls a.getCode u st →
        ∃ c_go u' st', UnboxResults.transform.go result? calls a.getCode u ctx st = .ok ((c_go, u'), st')
          ∧ GoOut result? calls a.getCode c_go u u' st st' := fun a ha => by
      have hsz : sizeOf a.getCode < 1 + (1 + sizeOf tn + sizeOf rt + sizeOf d + (1 + sizeOf alts)) := by
        have h1 : sizeOf a.getCode < sizeOf a := by cases a <;> simp [Alt.getCode] <;> omega
        have h2 : sizeOf a < sizeOf alts := List.sizeOf_lt_of_mem ha
        omega
      exact fun u st hpa => go_spec result? calls a.getCode u ctx st hpa
    obtain ⟨as_go, u₁, st₁, has_run, hst₁, hng₁, hi₁, hlf₁, hlc₁, hin₁, htc₁, hsc₁, hsub₁, hnd₁,
        hrfr₁, hrnew₁, hsfr₁, hur₁⟩ :=
      halts_go alts haih hp.pre (Code.Hygienic.cases_alts hp.hyg) hp.useOk.2 hp.bindOk u₀ st₀ rfl
        ((Code.inLCtx_cases _).1 hp.inLCtx) hp.typesClosed.2 hp.ssetClosed.2 hp.ngFresh
        hp.letsFresh hp.inv hp.resDisj hp.substDisj hp.substNotJfv
    have hd_not_in : d ∉ Alts.binders alts := hp.hyg.2 d (.inl (.inl rfl))
    have hd_res_eq : u₁.results[d]? = u₀.results[d]? := hrfr₁ d hd_not_in
    have hrun_arr : ((⟨alts⟩ : Array (Alt .impure)).mapMonoM (·.mapCodeM (UnboxResults.transform.go result? calls))) u₀ ctx st₀
        = .ok ((as_go.toArray, u₁), st₁) := by
      rw [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList, map_eq_pure_bind, stateM_bind_apply]
      dsimp only [Array.toList]
      rw [has_run]
      rfl
    cases hres_d : u₀.results[d]? with
    | none =>
      refine ⟨.cases ⟨tn, rt, d, as_go.toArray⟩, u₁, st₁, ?_, ?_⟩
      · rw [UnboxResults.transform.go.eq_def]
        dsimp only [Cases.alts, Cases.discr, Cases.resultType]
        rw [stateM_bind_apply, hrun_arr]
        dsimp only
        rw [stateM_bind_apply, get_stateM_apply]
        simp [hd_res_eq, hres_d, pure, StateT.pure, ReaderT.pure, Except.pure, Code.updateAlts!]
        rfl
      · refine ⟨hst₁, hng₁, hi₁, hlf₁, hlc₁, (Code.inLCtx_cases _).2 hin₁,
          ⟨hp.typesClosed.1, htc₁⟩, ⟨trivial, hsc₁⟩, hsub₁, hnd₁, hrfr₁, hrnew₁, hsfr₁, ?_⟩
        intro σ_fin hσ1 hσ2
        simp only [substCode]
        rw [sigma_eq_substVar hp.inv (hsfr₁ d hd_not_in) hσ1 (hσ2 d (.inl (.inl rfl)))]
        exact .casesKeep (resOf_none_of_results_none hres_d)
          (hur₁ σ_fin hσ1 fun x hx hu => hσ2 x (by
            rcases hx with hx | hx | hx | hx | hx
            · exact .inl (.inr hx)
            · exact .inr (.inl hx)
            · exact .inr (.inr (.inl hx))
            · exact .inr (.inr (.inr (.inl hx)))
            · exact .inr (.inr (.inr (.inr hx)))) hu)
    | some ps =>
      obtain ⟨layout, hcall_d, hps_sz, hresOf_d⟩ := resOf_some_of_results_some hp.inv hres_d
      have hctors : ∀ info k hh, Alt.ctorAlt info k hh ∈ alts → layout.ctors[info.cidx]? = some info.name :=
        hp.useOk.1 layout hcall_d
      have hback_mem : ps.back! ∈ ps.toList := by
        have hpos : 0 < ps.size := by omega
        have hbt : ps.back! = ps[ps.size - 1]'(by omega) := by
          simp [Array.back!, getElem!_pos ps (ps.size - 1) (by omega)]
        rw [hbt]; exact Array.getElem_mem_toList (by omega)
      refine ⟨.cases ⟨``UInt8, rt, ps.back!.fvarId, (zeroCtorSizes as_go).toArray⟩, u₁, st₁, ?_, ?_⟩
      · rw [UnboxResults.transform.go.eq_def]
        dsimp only [Cases.alts, Cases.discr, Cases.resultType]
        rw [stateM_bind_apply, hrun_arr]
        dsimp only
        rw [stateM_bind_apply, get_stateM_apply]
        dsimp only
        simp only [hd_res_eq, hres_d]
        have hmap_eq : ∀ (f : Alt .impure → Alt .impure),
            (∀ i k hh, f (.ctorAlt i k hh) = .ctorAlt { i with size := 0 } k hh) →
            (∀ k, f (.default k) = .default k) →
            as_go.toArray.map f = (zeroCtorSizes as_go).toArray := fun f h1 h2 => by
          rw [zeroCtorSizes_eq_map]
          apply Array.ext'
          simp only [Array.toList_map]
          congr 1; funext a
          cases a with
          | ctorAlt i k hh => exact h1 i k hh
          | default k => exact h2 k
          | alt _ _ _ hh => nomatch hh
        rw [hmap_eq]
        · rfl
        · intro _ _ _; rfl
        · intro _; rfl
      · refine ⟨hst₁, hng₁, hi₁, hlf₁, hlc₁,
          (Code.inLCtx_cases _).2 (inLCtx_zeroCtorSizes.2 hin₁),
          ⟨hp.typesClosed.1, typesClosed_zeroCtorSizes.2 htc₁⟩,
          ⟨trivial, ssetTypesClosed_zeroCtorSizes.2 hsc₁⟩,
          fun x hx => hsub₁ x (by simpa [Code.binders, binders_zeroCtorSizes] using hx),
          by simpa [Code.binders, binders_zeroCtorSizes] using hnd₁,
          hrfr₁, hrnew₁, hsfr₁, ?_⟩
        intro σ_fin hσ1 hσ2
        have hback_not_in : ps.back!.fvarId ∉ Alts.binders alts :=
          hp.resDisj d ps ps.back! hres_d hback_mem
        have hback_subst : u₁.subst[ps.back!.fvarId]? = none := by
          rw [hsfr₁ ps.back!.fvarId hback_not_in]
          exact hp.inv.resNotSubst d ps ps.back! hres_d hback_mem
        have hσ_back : σ_fin ps.back!.fvarId = ps.back!.fvarId :=
          hσ2 ps.back!.fvarId (.inr (.inr (.inr (.inr ⟨d, ps, ps.back!, hres_d, hback_mem, rfl⟩)))) hback_subst
        simp only [substCode, hσ_back, substAlts_zeroCtorSizes]
        exact .casesUnbox hresOf_d hctors
          (hur₁ σ_fin hσ1 fun x hx hu => hσ2 x (by
            rcases hx with hx | hx | hx | hx | hx
            · exact .inl (.inr hx)
            · exact .inr (.inl hx)
            · exact .inr (.inr (.inl hx))
            · exact .inr (.inr (.inr (.inl hx)))
            · exact .inr (.inr (.inr (.inr hx)))) hu)
  | .jp ⟨j, bn, ps, ty, b⟩ k =>
    have hnd := hp.hyg.1
    simp only [Code.binders, List.nodup_append, List.nodup_cons] at hnd
    obtain ⟨⟨⟨hjP, hndP⟩, hndB, hPB⟩, hndK, hBK⟩ := hnd
    have hng_b : NGFresh st₀.ngen (Code.binders b) :=
      hp.ngFresh.sub fun _ hx => by simp [Code.binders, hx]
    have hng_k : NGFresh st₀.ngen (Code.binders k) :=
      hp.ngFresh.sub fun _ hx => by simp [Code.binders, hx]
    have hpb : GoPre result? calls b u₀ st₀ :=
      ⟨hp.pre.1, Code.Hygienic.jp_b hp.hyg, hp.useOk.1, hp.bindOk.1, Code.InLCtx.jpBody hp.inLCtx,
        hp.typesClosed.2.1, hp.ssetClosed.2.1, hng_b, hp.letsFresh, hp.inv,
        fun x ps' p hr hp' hm => hp.resDisj x ps' p hr hp' (by simp [Code.binders, hm]),
        fun x hs hm => hp.substDisj x hs (by simp [Code.binders, hm]),
        fun j' hj' => hp.substNotJfv j' (.inl hj')⟩
    obtain ⟨b_go, u₁, st₁, hb_run, hb_out⟩ := go_spec result? calls b u₀ ctx st₀ hpb
    let decl' : FunDecl .impure := ⟨j, bn, ps, ty, b_go⟩
    let st₂ : CompilerM.State := { st₁ with lctx := st₁.lctx.addFunDecl decl' }
    have hst₂ : StoreEq st₀ st₂ := hb_out.store
    have hlc_upd : LCtxFrame (fun x => x = j) st₁.lctx st₂.lctx :=
      LCtxFrame.addFunDecl _ st₁.lctx decl' rfl (fun _ => hp.typesClosed.1.2)
    have hlc_mid : LCtxFrame (fun x => x = j ∨ x ∈ Code.binders b ∨ GenRange st₀.ngen st₁.ngen x) st₀.lctx st₂.lctx :=
      hb_out.lctxFr.trans' hlc_upd (fun _ h => .inr h) (fun _ h => .inl h)
    have hin_k : Code.InLCtx st₂.lctx k :=
      Code.InLCtx.frame hlc_mid (fun x hx hm => by
        rcases hm with rfl | hm | hgr
        · exact hBK x (List.mem_append_left _ List.mem_cons_self) x hx rfl
        · exact hBK x (List.mem_append_right _ hm) x hx rfl
        · exact hng_k.not_genFrom hx hgr.genFrom) (Code.InLCtx.jpCont hp.inLCtx)
    have hresD₁ : ∀ (x : FVarId) (ps' : Array (Param .impure)) (p : Param .impure), u₁.results[x]? = some ps' → p ∈ ps'.toList → p.fvarId ∉ Code.binders k := by
      intro x ps' p hr hp' hm
      rcases hb_out.resNew x ps' p hr hp' with ⟨x', ps'', hr', hp''⟩ | hgr
      · exact hp.resDisj x' ps'' p hr' hp'' (by simp [Code.binders, hm])
      · exact hng_k.not_genFrom hm hgr.genFrom
    have hsubD₁ : ∀ (x : FVarId), u₁.subst[x]?.isSome → x ∉ Code.binders k := by
      intro x hs hm
      have hnb : x ∉ Code.binders b := fun hb' => hBK x (List.mem_append_right _ hb') x hm rfl
      rw [hb_out.substFrame x hnb] at hs
      exact hp.substDisj x hs (by simp [Code.binders, hm])
    have hsubJ₁ : ∀ j', Code.jfv k j' → u₁.subst[j']? = none := by
      intro j' hj'
      by_cases he : j' = j
      · subst he
        have hnb : j' ∉ Code.binders b := fun hb' => hPB j' List.mem_cons_self j' hb' rfl
        rw [hb_out.substFrame j' hnb]
        cases hsu : u₀.subst[j']? with
        | none => rfl
        | some _ => exact absurd (by simp [Code.binders]) (hp.substDisj j' (by simp [hsu]))
      · have hnb : j' ∉ Code.binders b := fun hb' =>
          hp.hyg.2 j' (.inr (.inr ⟨he, hj'⟩)) (by simp [Code.binders, hb'])
        rw [hb_out.substFrame j' hnb]
        exact hp.substNotJfv j' (.inr ⟨he, hj'⟩)
    have hpk : GoPre result? calls k u₁ st₂ :=
      ⟨hp.pre.2, Code.Hygienic.jp_k hp.hyg, hp.useOk.2, by rw [hst₂.2.2.2.2]; exact hp.bindOk.2, hin_k,
        hp.typesClosed.2.2, hp.ssetClosed.2.2, hng_k.mono hb_out.ngle, hb_out.letsFresh, hb_out.inv,
        hresD₁, hsubD₁, hsubJ₁⟩
    obtain ⟨k_go, u₂, st₃, hk_run, hk_out⟩ := go_spec result? calls k u₁ ctx st₂ hpk
    refine ⟨.jp decl' k_go, u₂, st₃, ?_, ?_⟩
    · rw [UnboxResults.transform.go.eq_def]
      dsimp only [FunDecl.value]
      rw [stateM_bind_apply, hb_run]
      dsimp only
      rw [stateM_bind_apply, liftM_compilerM_apply, funDecl_updateValue_run]
      dsimp only [FunDecl.fvarId, FunDecl.binderName, FunDecl.params, FunDecl.type]
      rw [stateM_bind_apply, hk_run]
      simp [pure, StateT.pure, ReaderT.pure, Except.pure, Code.updateFun!, decl']
    · refine ⟨hst₂.trans hk_out.store, hb_out.ngle.trans hk_out.ngle, hk_out.inv, hk_out.letsFresh,
        ?_, ?_, ⟨hp.typesClosed.1, hb_out.typesClosed, hk_out.typesClosed⟩,
        ⟨trivial, hb_out.ssetClosed, hk_out.ssetClosed⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hlc_mid.trans' hk_out.lctxFr
          (fun x hx => by
            rcases hx with rfl | hx | hgr
            · exact .inl (by simp [Code.binders])
            · exact .inl (by simp [Code.binders, hx])
            · exact .inr (hgr.of_le (NGLe.refl _) hk_out.ngle.2))
          (fun x hx => hx.imp (fun h => by simp [Code.binders, h])
            (fun hgr => hgr.of_le hb_out.ngle (Nat.le_refl _)))
      · refine Code.inLCtx_jp.2 ⟨?_, fun p hp' => ?_, ?_, hk_out.inLCtx⟩
        · dsimp only [decl', FunDecl.fvarId]
          have hnj : ¬ (j ∈ Code.binders k ∨ GenRange st₁.ngen st₃.ngen j) := fun h => h.elim
            (fun hm => hBK j (List.mem_append_left _ List.mem_cons_self) j hm rfl)
            (fun hgr => hp.ngFresh.not_genRange hb_out.ngle (by simp [Code.binders]) hgr)
          rw [hk_out.lctxFr.funs j hnj]
          exact LCtx.funDecls_addFunDecl_self
        · have hpmem : p.fvarId ∈ ps.toList.map (·.fvarId) := List.mem_map_of_mem hp'
          have hnp1 : ¬ (p.fvarId = j ∨ p.fvarId ∈ Code.binders b ∨ GenRange st₀.ngen st₁.ngen p.fvarId) := by
            rintro (rfl | hb' | hgr)
            · exact hjP hpmem
            · exact hPB p.fvarId (List.mem_cons_of_mem _ hpmem) p.fvarId hb' rfl
            · exact hp.ngFresh.not_genFrom (by simp [Code.binders, hpmem]) hgr.genFrom
          have hnp2 : ¬ (p.fvarId ∈ Code.binders k ∨ GenRange st₁.ngen st₃.ngen p.fvarId) := by
            rintro (hk' | hgr)
            · exact hBK p.fvarId (List.mem_append_left _ (List.mem_cons_of_mem _ hpmem)) p.fvarId hk' rfl
            · exact hp.ngFresh.not_genRange hb_out.ngle (by simp [Code.binders, hpmem]) hgr
          rw [hk_out.lctxFr.params _ hnp2, hk_out.lctxFr.lets _ hnp2,
            hlc_mid.params _ hnp1, hlc_mid.lets _ hnp1]
          exact Code.InLCtx.jpParam hp.inLCtx p hp'
        · refine Code.InLCtx.frame (hlc_upd.trans' hk_out.lctxFr (fun _ h => Or.inl h) (fun _ h => Or.inr h))
            (fun x hx hm => ?_) hb_out.inLCtx
          rcases hb_out.bindersSub x hx with hb' | hgr
          · rcases hm with rfl | hk' | hgr'
            · exact hPB x List.mem_cons_self x hb' rfl
            · exact hBK x (List.mem_append_right _ hb') x hk' rfl
            · exact hp.ngFresh.not_genRange hb_out.ngle (by simp [Code.binders, hb']) hgr'
          · rcases hm with rfl | hk' | hgr'
            · exact hp.ngFresh.not_genFrom (by simp [Code.binders]) hgr.genFrom
            · exact hng_k.not_genFrom hk' hgr.genFrom
            · exact hgr.not_gen hgr'
      · intro x hx
        simp only [decl', Code.binders, List.mem_append, List.mem_cons] at hx
        rcases hx with ((rfl | hp') | hb') | hk'
        · exact .inl (by simp [Code.binders])
        · exact .inl (by simp [Code.binders, hp'])
        · exact (hb_out.bindersSub x hb').imp (fun h => by simp [Code.binders, h])
            (fun hgr => hgr.of_le (NGLe.refl _) hk_out.ngle.2)
        · exact (hk_out.bindersSub x hk').imp (fun h => by simp [Code.binders, h])
            (fun hgr => hgr.of_le hb_out.ngle (Nat.le_refl _))
      · simp only [decl', Code.binders, List.nodup_append, List.nodup_cons]
        refine ⟨⟨⟨hjP, hndP⟩, hb_out.bindersNodup, fun a ha b' hb' he => ?_⟩, hk_out.bindersNodup,
          fun a ha c hc he => ?_⟩
        · subst he
          rcases hb_out.bindersSub a hb' with hb'' | hgr
          · exact hPB a ha a hb'' rfl
          · exact hp.ngFresh.not_genFrom (by rw [Code.binders, List.mem_append, List.mem_append]; exact .inl (.inl ha)) hgr.genFrom
        · subst he
          rcases List.mem_append.1 ha with hjp | hb'
          · rcases hk_out.bindersSub a hc with hk' | hgr
            · exact hBK a (List.mem_append_left _ hjp) a hk' rfl
            · exact hp.ngFresh.not_genRange hb_out.ngle (by rw [Code.binders, List.mem_append, List.mem_append]; exact .inl (.inl hjp)) hgr
          · rcases hb_out.bindersSub a hb' with hb'' | hgr₁ <;> rcases hk_out.bindersSub a hc with hk' | hgr₂
            · exact hBK a (List.mem_append_right _ hb'') a hk' rfl
            · exact hp.ngFresh.not_genRange hb_out.ngle (by simp [Code.binders, hb'']) hgr₂
            · exact hng_k.not_genFrom hk' hgr₁.genFrom
            · exact hgr₁.not_gen hgr₂
      · intro x hx
        have hnb : x ∉ Code.binders b := fun hb' => hx (by simp [Code.binders, hb'])
        have hnk : x ∉ Code.binders k := fun hk' => hx (by simp [Code.binders, hk'])
        rw [hk_out.resFrame x hnk, hb_out.resFrame x hnb]
      · intro x ps' p hr hp'
        rcases hk_out.resNew x ps' p hr hp' with ⟨x', ps'', hr₁, hp''⟩ | hgr
        · rcases hb_out.resNew x' ps'' p hr₁ hp'' with ⟨x'', ps''', hr₀, hp'''⟩ | hgr₁
          · exact .inl ⟨x'', ps''', hr₀, hp'''⟩
          · exact .inr (hgr₁.of_le (NGLe.refl _) hk_out.ngle.2)
        · exact .inr (hgr.of_le hb_out.ngle (Nat.le_refl _))
      · intro x hx
        have hnb : x ∉ Code.binders b := fun hb' => hx (by simp [Code.binders, hb'])
        have hnk : x ∉ Code.binders k := fun hk' => hx (by simp [Code.binders, hk'])
        rw [hk_out.substFrame x hnk, hb_out.substFrame x hnb]
      · intro σ_fin hσ1 hσ2
        have hur_b := hb_out.ur σ_fin (fun x y hxy => by
            have hnk : x ∉ Code.binders k := hsubD₁ x (by simp [hxy])
            exact hσ1 x y (by rw [hk_out.substFrame x hnk]; exact hxy))
          (fun x hx hu₁ => by
            have hnk : x ∉ Code.binders k := by
              rcases hx with hx | hx | hx | hx | ⟨r, ps', p, hr, hp', rfl⟩
              · intro hm
                by_cases hpm : x ∈ ps.toList.map (·.fvarId)
                · exact hBK x (List.mem_append_left _ (List.mem_cons_of_mem _ hpm)) x hm rfl
                · exact hp.hyg.2 x (.inl (.inl ⟨hpm, hx⟩)) (by simp [Code.binders, hm])
              · intro hm; exact hp.hyg.2 x (.inr (.inl hx)) (by simp [Code.binders, hm])
              · intro hm; exact hBK x (List.mem_append_right _ hx) x hm rfl
              · intro hm; exact hng_k.not_genFrom hm hx.genFrom
              · intro hm; exact hp.resDisj r ps' p hr hp' (by simp [Code.binders, hm])
            have hu₂ : u₂.subst[x]? = none := by rw [hk_out.substFrame x hnk]; exact hu₁
            refine hσ2 x ?_ hu₂
            rcases hx with hx | hx | hx | hx | hx
            · by_cases hpm : x ∈ ps.toList.map (·.fvarId)
              · exact .inr (.inr (.inl (by simp [Code.binders, hpm])))
              · exact .inl (.inl ⟨hpm, hx⟩)
            · exact .inr (.inl (.inl hx))
            · exact .inr (.inr (.inl (by simp [Code.binders, hx])))
            · exact .inr (.inr (.inr (.inl (hx.of_le (NGLe.refl _) hk_out.ngle.2))))
            · exact .inr (.inr (.inr (.inr hx))))
        have hur_k := hk_out.ur σ_fin hσ1 fun x hx hu₂ => by
          refine hσ2 x ?_ hu₂
          rcases hx with hx | hx | hx | hx | ⟨r, ps', p, hr₁, hp', rfl⟩
          · exact .inl (.inr hx)
          · by_cases hj : x = j
            · exact .inr (.inr (.inl (by simp [Code.binders, hj])))
            · exact .inr (.inl (.inr ⟨hj, hx⟩))
          · exact .inr (.inr (.inl (by simp [Code.binders, hx])))
          · exact .inr (.inr (.inr (.inl (hx.of_le hb_out.ngle (Nat.le_refl _)))))
          · rcases hb_out.resNew r ps' p hr₁ hp' with ⟨r', ps'', hr₀, hp''⟩ | hgr
            · exact .inr (.inr (.inr (.inr ⟨r', ps'', p, hr₀, hp'', rfl⟩)))
            · exact .inr (.inr (.inr (.inl (hgr.of_le (NGLe.refl _) hk_out.ngle.2))))
        rw [hst₂.2.2.2.2] at hur_k
        have hur_k' : Code.UR st₀.resultLayouts result? calls (resOf calls u₀.results) (substVar u₀.subst)
            st₁.ngen st₃.ngen k (substCode σ_fin k_go) := by
          refine hur_k.congr (fun x hx => ?_) (fun x hx => ?_)
          · have hnb : x ∉ Code.binders b := by
              rcases hx with hx | hx
              · intro hm; exact hp.hyg.2 x (.inl (.inr hx)) (by simp [Code.binders, hm])
              · intro hm; exact hBK x (List.mem_append_right _ hm) x hx rfl
            simp [resOf, hb_out.resFrame x hnb]
          · have hnb : x ∉ Code.binders b := by
              rcases hx with hx | hx
              · intro hm; exact hp.hyg.2 x (.inl (.inr hx)) (by simp [Code.binders, hm])
              · intro hm; exact hBK x (List.mem_append_right _ hm) x hx rfl
            simp [substVar, hb_out.substFrame x hnb]
        exact .jp hur_b hur_k'
  | .uset x i y k hh =>
    have hpk : GoPre result? calls k u₀ st₀ :=
      ⟨hp.pre, Code.Hygienic.uset_k hp.hyg, hp.useOk.2.2, hp.bindOk, hp.inLCtx.2, hp.typesClosed.2,
        hp.ssetClosed.2, hp.ngFresh, hp.letsFresh, hp.inv, hp.resDisj, hp.substDisj, hp.substNotJfv⟩
    obtain ⟨k_go, u₁, st₁, hk_run, hk_out⟩ := go_spec result? calls k u₀ ctx st₀ hpk
    refine ⟨.uset x i y k_go hh, u₁, st₁, ?_, ?_⟩
    · rw [UnboxResults.transform.go.eq_def]
      dsimp only
      rw [stateM_bind_apply, hk_run]
      simp [pure, StateT.pure, ReaderT.pure, Except.pure, Code.updateCont!]
    · refine ⟨hk_out.store, hk_out.ngle, hk_out.inv, hk_out.letsFresh, hk_out.lctxFr,
        ⟨trivial, hk_out.inLCtx⟩, ⟨trivial, hk_out.typesClosed⟩, ⟨trivial, hk_out.ssetClosed⟩,
        hk_out.bindersSub, hk_out.bindersNodup, hk_out.resFrame, hk_out.resNew, hk_out.substFrame, ?_⟩
      intro σ_fin hσ1 hσ2
      simp only [substCode]
      have hnx : x ∉ Code.binders k := hp.hyg.2 x (.inl (.inl rfl))
      have hny : y ∉ Code.binders k := hp.hyg.2 y (.inl (.inr (.inl rfl)))
      rw [sigma_eq_substVar hp.inv (hk_out.substFrame x hnx) hσ1 (hσ2 x (.inl (.inl rfl))),
          sigma_eq_substVar hp.inv (hk_out.substFrame y hny) hσ1 (hσ2 y (.inl (.inr (.inl rfl))))]
      exact .uset (resOf_none_of_calls_none hp.useOk.1) (resOf_none_of_calls_none hp.useOk.2.1)
        (hk_out.ur σ_fin hσ1 fun z hz hu => hσ2 z (by
          rcases hz with hz | hz | hz | hz | hz
          · exact .inl (.inr (.inr hz))
          · exact .inr (.inl hz)
          · exact .inr (.inr (.inl hz))
          · exact .inr (.inr (.inr (.inl hz)))
          · exact .inr (.inr (.inr (.inr hz)))) hu)
  | .sset x i o y ty k hh =>
    have hpk : GoPre result? calls k u₀ st₀ :=
      ⟨hp.pre, Code.Hygienic.sset_k hp.hyg, hp.useOk.2.2, hp.bindOk, hp.inLCtx.2, hp.typesClosed.2,
        hp.ssetClosed.2, hp.ngFresh, hp.letsFresh, hp.inv, hp.resDisj, hp.substDisj, hp.substNotJfv⟩
    obtain ⟨k_go, u₁, st₁, hk_run, hk_out⟩ := go_spec result? calls k u₀ ctx st₀ hpk
    refine ⟨.sset x i o y ty k_go hh, u₁, st₁, ?_, ?_⟩
    · rw [UnboxResults.transform.go.eq_def]
      dsimp only
      rw [stateM_bind_apply, hk_run]
      simp [pure, StateT.pure, ReaderT.pure, Except.pure, Code.updateCont!]
    · refine ⟨hk_out.store, hk_out.ngle, hk_out.inv, hk_out.letsFresh, hk_out.lctxFr,
        ⟨trivial, hk_out.inLCtx⟩, ⟨trivial, hk_out.typesClosed⟩, ⟨hp.ssetClosed.1, hk_out.ssetClosed⟩,
        hk_out.bindersSub, hk_out.bindersNodup, hk_out.resFrame, hk_out.resNew, hk_out.substFrame, ?_⟩
      intro σ_fin hσ1 hσ2
      simp only [substCode]
      have hnx : x ∉ Code.binders k := hp.hyg.2 x (.inl (.inl rfl))
      have hny : y ∉ Code.binders k := hp.hyg.2 y (.inl (.inr (.inl rfl)))
      rw [sigma_eq_substVar hp.inv (hk_out.substFrame x hnx) hσ1 (hσ2 x (.inl (.inl rfl))),
          sigma_eq_substVar hp.inv (hk_out.substFrame y hny) hσ1 (hσ2 y (.inl (.inr (.inl rfl))))]
      exact .sset (resOf_none_of_calls_none hp.useOk.1) (resOf_none_of_calls_none hp.useOk.2.1)
        (hk_out.ur σ_fin hσ1 fun z hz hu => hσ2 z (by
          rcases hz with hz | hz | hz | hz | hz
          · exact .inl (.inr (.inr hz))
          · exact .inr (.inl hz)
          · exact .inr (.inr (.inl hz))
          · exact .inr (.inr (.inr (.inl hz)))
          · exact .inr (.inr (.inr (.inr hz)))) hu)
  | .jmp j args =>
    refine ⟨.jmp j args, u₀, st₀, ?_, ?_⟩
    · rw [UnboxResults.transform.go.eq_def]
      rfl
    · refine ⟨StoreEq.refl _, NGLe.refl _, hp.inv, hp.letsFresh, LCtxFrame.refl _ _,
        trivial, trivial, trivial, (fun _ h => nomatch h), List.nodup_nil,
        fun _ _ => rfl, fun z ps p hr hp' => .inl ⟨z, ps, hr, hp'⟩, fun _ _ => rfl, ?_⟩
      intro σ_fin hσ1 hσ2
      simp only [substCode]
      have hσ_j : σ_fin j = j := hσ2 j (.inr (.inl rfl)) (hp.substNotJfv j rfl)
      have hargs : args.map (substArg σ_fin) = args.map (substArg (substVar u₀.subst)) :=
        map_substArg_congr fun x hx =>
          sigma_eq_substVar hp.inv rfl hσ1 (hσ2 x (.inl hx))
      rw [hσ_j, hargs]
      exact .jmp fun x hx => resOf_none_of_calls_none (hp.useOk x hx)
  | .unreach ty =>
    refine ⟨.unreach ty, u₀, st₀, ?_, ?_⟩
    · rw [UnboxResults.transform.go.eq_def]
      rfl
    · refine ⟨StoreEq.refl _, NGLe.refl _, hp.inv, hp.letsFresh, LCtxFrame.refl _ _,
        trivial, hp.typesClosed, trivial, (fun _ h => nomatch h), List.nodup_nil,
        fun _ _ => rfl, fun z ps p hr hp' => .inl ⟨z, ps, hr, hp'⟩, fun _ _ => rfl, ?_⟩
      intro _ _ _
      exact .unreach
  | .letValues .. | .returnValues .. | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. =>
    exact hp.pre.elim
  | .fun _ _ hh => nomatch hh
termination_by sizeOf c

/-! ## Execution of `UnboxResults.transform` and `unboxResults` -/

theorem transform_spec
    (c : Code .impure) (result? : Option ResultLayout)
    (ctx : CompilerM.Context) (st₀ : CompilerM.State)
    (hpre : Code.PreUnbox c) (hhyg : Code.Hygienic c)
    (hin : Code.InLCtx st₀.lctx c) (htc : Code.TypesClosed c) (hsc : Code.SsetTypesClosed c)
    (hng : NGFresh st₀.ngen (Code.binders c)) (hlf : LetsFresh st₀.ngen st₀.lctx)
    : ∃ c' st' calls,
      UnboxResults.transform c result? ctx st₀ = .ok (c', st')
      ∧ StoreEq st₀ st'
      ∧ NGLe st₀.ngen st'.ngen
      ∧ LetsFresh st'.ngen st'.lctx
      ∧ LCtxFrame (fun x => x ∈ Code.binders c ∨ GenRange st₀.ngen st'.ngen x) st₀.lctx st'.lctx
      ∧ Code.InLCtx st'.lctx c'
      ∧ (∀ x ∈ Code.binders c', x ∈ Code.binders c ∨ GenRange st₀.ngen st'.ngen x)
      ∧ (Code.UR st₀.resultLayouts result? calls (fun _ => none) id st₀.ngen st'.ngen c c'
        ∨ Code.UR st₀.resultLayouts none {} (fun _ => none) id st₀.ngen st'.ngen c c') := by
  obtain ⟨calls, st_c, hcand_run, hst_c, hcand_ok⟩ :=
    CompilerM.run_of_triple (candidates_spec c result? hpre hhyg st₀) (ctx := ctx) rfl
  subst st_c
  by_cases hskip : (calls.isEmpty && result?.isNone) = true
  · refine ⟨c, st₀, {}, ?_, StoreEq.refl _, NGLe.refl _, hlf, LCtxFrame.refl _ _, hin,
      fun _ hx => .inl hx, .inr (Code.UR.refl _ _ hpre)⟩
    unfold UnboxResults.transform
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hcand_run, hskip, ↓reduceIte,
      pure, ReaderT.pure, StateT.pure, Except.pure]
  · have hbind : Code.CallsBindOk st₀.resultLayouts calls c :=
      callsBindOk_of_hasFapBind c hpre hhyg.1 fun x rl hcall _ => hcand_ok.defs x rl hcall
    have hgp : GoPre result? calls c {} st₀ :=
      ⟨hpre, hhyg, hcand_ok.uses, hbind, hin, htc, hsc, hng, hlf, GoInv.empty calls st₀.ngen,
        by simp, by simp, by simp⟩
    obtain ⟨c_go, u₁, st₁, hgo_run, hgo_out⟩ := go_spec result? calls c {} ctx st₀ hgp
    have hres_empty : resOf calls ({} : UnboxResults.State).results = fun _ => none := by
      funext x; simp [resOf]
    have hsub_empty : substVar ({} : UnboxResults.State).subst = id := substVar_empty
    by_cases hemp : u₁.subst.isEmpty = true
    · have hsub_none : ∀ (x : FVarId), u₁.subst[x]? = none := fun x => by
        cases hget : u₁.subst[x]? with
        | none => rfl
        | some a =>
          have hmem : x ∈ u₁.subst := (Std.HashMap.getElem?_eq_some_iff.1 hget).1
          have hne : u₁.subst.isEmpty = false :=
            Std.HashMap.isEmpty_eq_false_iff_exists_mem.2 ⟨x, hmem⟩
          rw [hemp] at hne; cases hne
      have hur := hgo_out.ur id (fun x y h => by rw [hsub_none x] at h; cases h) (fun _ _ _ => rfl)
      rw [substCode_id, hres_empty, hsub_empty] at hur
      refine ⟨c_go, st₁, calls, ?_, hgo_out.store, hgo_out.ngle, hgo_out.letsFresh,
        hgo_out.lctxFr, hgo_out.inLCtx, hgo_out.bindersSub, .inl hur⟩
      unfold UnboxResults.transform
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hcand_run, hskip, Bool.false_eq_true, ↓reduceIte,
        StateT.run, hgo_run, hemp, pure, ReaderT.pure, StateT.pure]
      rfl
    · obtain ⟨l₂, hrep_run, hrep_fr, hrep_in⟩ :=
        replaceFVars_spec c_go u₁.subst hgo_out.inv.substFVar hgo_out.typesClosed
          hgo_out.ssetClosed hgo_out.bindersNodup ctx st₁ hgo_out.inLCtx
      let st₂ : CompilerM.State := { st₁ with lctx := l₂ }
      have hlf₂ : LetsFresh st₂.ngen st₂.lctx := fun y hy => by
        have hnot : y ∉ Code.binders c_go := fun hm => by
          rcases hgo_out.bindersSub y hm with hc | hgr
          · exact hng.not_genFrom hc (hy.mono hgo_out.ngle)
          · exact hgr.not_genFrom hy (Nat.le_refl _)
        rw [hrep_fr.lets y hnot]
        exact hgo_out.letsFresh y hy
      have hlc₂ : LCtxFrame (fun x => x ∈ Code.binders c ∨ GenRange st₀.ngen st₂.ngen x) st₀.lctx st₂.lctx :=
        hgo_out.lctxFr.trans' hrep_fr (fun _ h => h) (fun x hx => hgo_out.bindersSub x hx)
      have hur := hgo_out.ur (substVar u₁.subst)
        (fun x y hxy => by simp [substVar, hxy])
        (fun x _ hnone => by simp [substVar, hnone])
      rw [hres_empty, hsub_empty] at hur
      refine ⟨substCode (substVar u₁.subst) c_go, st₂, calls, ?_, hgo_out.store, hgo_out.ngle,
        hlf₂, hlc₂, hrep_in, fun x hx => by rw [binders_substCode] at hx; exact hgo_out.bindersSub x hx, .inl hur⟩
      unfold UnboxResults.transform
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hcand_run, hskip, Bool.false_eq_true, ↓reduceIte,
        StateT.run]
      rw [hgo_run]
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      exact hrep_run

theorem Code.UR.binders_sub
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    : ∀ x ∈ Code.binders c', x ∈ Code.binders c ∨ GenRange g g' x := by
  induction h using Code.UR.rec
      (motive_2 := fun _ _ g g' as as' _ =>
        ∀ x ∈ Alts.binders as', x ∈ Alts.binders as ∨ GenRange g g' x) with
  | ctorRet _ _ _ _ _ _ hfr =>
    intro x hx
    simp only [Code.binders, List.mem_singleton] at hx
    exact .inr (hx ▸ hfr.genRange List.mem_cons_self)
  | fapUnbox _ _ _ _ _ _ _ hfr _ hk ih =>
    intro x hx
    simp only [Code.binders, List.mem_append] at hx
    rcases hx with hx | hx
    · exact .inr ((hfr.genRange hx).of_le (NGLe.refl _) hk.ngle.2)
    · exact (ih x hx).imp (List.mem_cons_of_mem _) (fun hgr => hgr.of_le hfr.ngle (Nat.le_refl _))
  | oprojDrop _ _ _ _ _ ih =>
    intro x hx
    exact (ih x hx).imp (List.mem_cons_of_mem _) id
  | letKeep _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl List.mem_cons_self
    · exact (ih x hx).imp (List.mem_cons_of_mem _) id
  | retUnbox | retKeep | jmp | unreach =>
    intro x hx; simp [Code.binders] at hx
  | nil =>
    rename_i x hx; simp [Alts.binders] at hx
  | casesUnbox _ _ _ ih =>
    intro x hx
    exact ih x (by simpa [Code.binders, binders_zeroCtorSizes] using hx)
  | casesKeep _ _ ih => exact ih
  | jp hb hk ihb ihk =>
    intro x hx
    simp only [Code.binders, List.mem_append, List.mem_cons] at hx
    rcases hx with ((rfl | hp') | hb') | hk'
    · exact .inl (by simp [Code.binders])
    · exact .inl (by simp [Code.binders, hp'])
    · exact (ihb x hb').imp (fun h => by simp [Code.binders, h])
        (fun hgr => hgr.of_le (NGLe.refl _) hk.ngle.2)
    · exact (ihk x hk').imp (fun h => by simp [Code.binders, h])
        (fun hgr => hgr.of_le hb.ngle (Nat.le_refl _))
  | uset _ _ _ ih | sset _ _ _ ih => exact ih
  | ctor hk has ihk iha | default hk has ihk iha =>
    rename_i x hx
    rw [Alts.binders_cons, Alt.getCode, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (ihk x hx).imp (fun h => by simp [Alts.binders_cons, Alt.getCode, h])
        (fun hgr => hgr.of_le (NGLe.refl _) has.ngle.2)
    · exact (iha x hx).imp (fun h => by simp [Alts.binders_cons, Alt.getCode, h])
        (fun hgr => hgr.of_le hk.ngle (Nat.le_refl _))

theorem Decl.UR.vars_sub
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d')
    : ∀ x ∈ Decl.vars d', x ∈ Decl.vars d ∨ GenRange g g' x := by
  intro x hx
  unfold Decl.vars Decl.paramIds at hx ⊢
  rw [h.params_eq, List.mem_append] at hx
  rcases hx with hp | hb
  · exact .inl (List.mem_append_left _ hp)
  · rcases hd' : d'.value with c' | e'
    · rw [hd'] at hb
      obtain ⟨c, calls, g₁, g₂, hd, hle₁, hle₂, hur⟩ := h.code_right hd'
      rw [hd]
      have hsub : x ∈ Code.binders c ∨ GenRange g₁ g₂ x :=
        hur.elim (fun h => h.binders_sub x hb) (fun h => h.binders_sub x hb)
      exact hsub.imp (List.mem_append_right _) (fun hgr => hgr.of_le hle₁ hle₂.2)
    · rw [hd'] at hb; simp at hb

theorem unboxResults_decl_spec
    (d : Decl .impure) (ctx : CompilerM.Context) (st₀ : CompilerM.State)
    (hwf : Decl.WF d)
    (hpre : ∀ c, d.value = .code c → Code.PreUnbox c)
    (hin : Decl.InLCtx st₀.lctx d)
    (htc : ∀ c, d.value = .code c → Code.TypesClosed c)
    (hsc : ∀ c, d.value = .code c → Code.SsetTypesClosed c)
    (hng : NGenFresh st₀.ngen d)
    (hlf : LetsFresh st₀.ngen st₀.lctx)
    : ∃ d' st',
      (do
        unless (← getConfig).unboxResults do return d
        let layout? ← getResultLayout? d.name
        let value ← d.value.mapCodeM (UnboxResults.transform · layout?)
        return { d with value }) ctx st₀ = .ok (d', st')
      ∧ StoreEq st₀ st'
      ∧ NGLe st₀.ngen st'.ngen
      ∧ LetsFresh st'.ngen st'.lctx
      ∧ LCtxFrame (fun x => x ∈ Decl.vars d ∨ GenRange st₀.ngen st'.ngen x) st₀.lctx st'.lctx
      ∧ Decl.UR st₀.resultLayouts st₀.ngen st'.ngen d d'
      ∧ Decl.InLCtx st'.lctx d' := by
  by_cases hcfg : ctx.config.unboxResults = true
  · cases hv : d.value with
    | extern e =>
      refine ⟨d, st₀, ?_, StoreEq.refl _, NGLe.refl _, hlf, LCtxFrame.refl _ _, ?_, hin⟩
      · rcases d with ⟨sig, val, rec, inl⟩
        simp only at hv; subst hv
        simp only [getConfig, getResultLayout?, DeclValue.mapCodeM_extern,
          bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure,
          read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read,
          get, getThe, MonadState.get, MonadStateOf.get]
        simp [hcfg]
        rfl
      · exact ⟨rfl, NGLe.refl _, (fun _ hc => by rw [hv] at hc; cases hc), (fun _ he => by rw [hv] at he; cases he; exact hv)⟩
    | code c =>
      have hng_c : NGFresh st₀.ngen (Code.binders c) :=
        NGFresh.sub (L := Decl.vars d) hng fun x hx => by simp [Decl.vars, hv, hx]
      have hin_c : Code.InLCtx st₀.lctx c := by
        have h2 := hin.2; unfold Decl.All at h2; rw [hv] at h2; exact h2
      obtain ⟨c', st', calls, htr_run, hst', hng', hlf', hlc', hin_c', hsub', hur⟩ :=
        transform_spec c st₀.resultLayouts[d.name]? ctx st₀ (hpre c hv) (hwf.hygienic hv)
          hin_c (htc c hv) (hsc c hv) hng_c hlf
      let d' : Decl .impure := { d with value := .code c' }
      have hlc_d : LCtxFrame (fun x => x ∈ Decl.vars d ∨ GenRange st₀.ngen st'.ngen x) st₀.lctx st'.lctx :=
        hlc'.mono fun x hx => hx.imp (fun h => by simp [Decl.vars, hv, h]) id
      have hnd_vars := hwf.uniqueBinders
      unfold Decl.UniqueBinders Decl.paramIds at hnd_vars
      rw [hv] at hnd_vars
      dsimp only at hnd_vars
      rw [List.nodup_append] at hnd_vars
      have hin_d' : Decl.InLCtx st'.lctx d' := by
        refine ⟨fun p hp => ?_, hin_c'⟩
        have hnot : ¬ (p.fvarId ∈ Code.binders c ∨ GenRange st₀.ngen st'.ngen p.fvarId) := by
          rintro (hc | hgr)
          · exact hnd_vars.2.2 p.fvarId (List.mem_map_of_mem hp) p.fvarId hc rfl
          · exact NGFresh.not_genFrom (L := Decl.vars d) hng
              (by simp [Decl.vars, Decl.paramIds]; exact .inl ⟨p, by simpa [d'] using hp, rfl⟩)
              hgr.genFrom
        rw [hlc'.params p.fvarId hnot, hlc'.lets p.fvarId hnot]
        exact hin.1 p hp
      refine ⟨d', st', ?_, hst', hng', hlf', hlc_d, ?_, hin_d'⟩
      · have hbind : ∀ {α β : Type} (m : CompilerM α) (g : α → CompilerM β) (s₁ : CompilerM.State),
            (m >>= g) ctx s₁ = match m ctx s₁ with | .ok (a, s₂) => g a ctx s₂ | .error e => .error e := by
          intro α β m g s₁; simp only [bind, ReaderT.bind, StateT.bind, Except.bind]; cases m ctx s₁ <;> rfl
        have hcfg_run : getConfig ctx st₀ = .ok (ctx.config, st₀) := rfl
        rw [hbind, hcfg_run]
        simp only [hcfg, ↓reduceIte]
        rw [hbind, getResultLayout?_run]
        dsimp only
        rw [hbind, DeclValue.mapCodeM_code, hbind, htr_run]
        rfl
      · refine ⟨rfl, hng', (fun c₀ hc₀ => ?_), (fun _ he => by rw [hv] at he; cases he)⟩
        rw [hv] at hc₀; cases hc₀
        exact ⟨c', calls, st₀.ngen, st'.ngen, rfl, NGLe.refl _, NGLe.refl _, hur⟩
  · refine ⟨d, st₀, ?_, StoreEq.refl _, NGLe.refl _, hlf, LCtxFrame.refl _ _, ?_, hin⟩
    · simp only [getConfig,
        bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure,
        read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read]
      simp [hcfg]
      rfl
    · exact ⟨rfl, NGLe.refl _, (fun c hc => ⟨c, {}, st₀.ngen, st₀.ngen, hc, NGLe.refl _, NGLe.refl _,
        .inr (Code.UR.refl _ _ (hpre c hc))⟩), (fun _ he => he)⟩

/-- Full execution specification of `unboxResults.run` across a declaration array. -/
theorem unboxResults_run_spec
    (ds : Array (Decl .impure)) (ctx : CompilerM.Context) (s : CompilerM.State)
    (hwf : ∀ d ∈ ds, Decl.WF d)
    (hpre : ∀ d ∈ ds, ∀ c, d.value = .code c → Code.PreUnbox c)
    (hin : ∀ d ∈ ds, Decl.InLCtx s.lctx d)
    (htc : ∀ d ∈ ds, ∀ c, d.value = .code c → Code.TypesClosed c)
    (hsc : ∀ d ∈ ds, ∀ c, d.value = .code c → Code.SsetTypesClosed c)
    (hng : ∀ d ∈ ds, NGenFresh s.ngen d)
    (hlf : LetsFresh s.ngen s.lctx)
    (hdisj : (ds.toList.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys)
    : ∃ ds' s',
      unboxResults.run ds ctx s = .ok (ds', s')
      ∧ PerDeclOut StoreEq (fun d d' g₁ g₂ => Decl.UR s.resultLayouts g₁ g₂ d d') ds.toList ds'.toList s s'
      ∧ LetsFresh s'.ngen s'.lctx := by
  let f : Decl .impure → CompilerM (Decl .impure) := fun decl => do
    unless (← getConfig).unboxResults do return decl
    let layout? ← getResultLayout? decl.name
    let value ← decl.value.mapCodeM (UnboxResults.transform · layout?)
    return { decl with value }
  let SPre (st : CompilerM.State) : Prop :=
    LetsFresh st.ngen st.lctx ∧ st.resultLayouts = s.resultLayouts
  let DPre (d : Decl .impure) (st : CompilerM.State) : Prop :=
    Decl.WF d
    ∧ (∀ c, d.value = .code c → Code.PreUnbox c)
    ∧ Decl.InLCtx st.lctx d
    ∧ (∀ c, d.value = .code c → Code.TypesClosed c)
    ∧ (∀ c, d.value = .code c → Code.SsetTypesClosed c)
    ∧ NGenFresh st.ngen d
  let PDisj (d₁ d₂ : Decl .impure) : Prop := ∀ x ∈ Decl.vars d₁, x ∉ Decl.vars d₂
  let Rel (d d' : Decl .impure) (g₁ g₂ : NameGenerator) : Prop :=
    Decl.UR s.resultLayouts g₁ g₂ d d'
  have hrun_list := CompilerM.run_of_triple
    (perDecl_list_lctx_gen f ⊥ SPre DPre StoreEq Rel PDisj
      StoreEq.refl (fun _ _ _ h₁ h₂ => h₁.trans h₂)
      (fun _ _ _ _ _ _ h h₁ h₂ => h.mono_ng h₁ h₂)
      (fun d _ d₂ st st₁ hd hpre₂ _ hng₁ hfr₁ _ =>
        ⟨hpre₂.1, hpre₂.2.1,
          Decl.InLCtx.frame hfr₁ (fun x hx hm => hm.elim (fun h1 => hd x h1 hx)
            (fun hgr => NGFresh.not_genFrom (L := Decl.vars d₂) hpre₂.2.2.2.2.2 hx hgr.genFrom)) hpre₂.2.2.1,
          hpre₂.2.2.2.1, hpre₂.2.2.2.2.1, NGenFresh.mono hpre₂.2.2.2.2.2 hng₁⟩)
      (fun d d' ds_rest st st₁ st₂ hd hpre_d hpre_rest _ _ hng₁ hng₂ hr x hx hm => by
        rcases hr.vars_sub x hx with hd' | hgr
        · rcases hm with ⟨d₂, hd₂, hx₂⟩ | hgr'
          · exact hd d₂ hd₂ x hd' hx₂
          · exact NGenFresh.not_genRange hpre_d.2.2.2.2.2 hng₁ hd' hgr'
        · rcases hm with ⟨d₂, hd₂, hx₂⟩ | hgr'
          · exact NGFresh.not_genFrom (L := Decl.vars d₂) (hpre_rest d₂ hd₂).2.2.2.2.2 hx₂ hgr.genFrom
          · exact hgr.not_gen hgr')
      (fun d d' d₂ d₂' st st₁ st₂ hd hpre_d hpre_d₂ hng₁ _ hr₁ hr₂ x hx hy => by
        rcases hr₁.vars_sub x hx with hd' | hgr₁ <;> rcases hr₂.vars_sub x hy with hd₂' | hgr₂
        · exact hd x hd' hd₂'
        · exact NGenFresh.not_genRange hpre_d.2.2.2.2.2 hng₁ hd' hgr₂
        · exact NGFresh.not_genFrom (L := Decl.vars d₂) hpre_d₂.2.2.2.2.2 hd₂' hgr₁.genFrom
        · exact hgr₁.not_gen hgr₂)
      ds.toList
      (fun d _ post => by
        rw [CompilerM.triple_iff]
        intro c st ⟨⟨hlf_st, hrls_st⟩, ⟨hwf_d, hpre_d, hin_d, htc_d, hsc_d, hng_d⟩, hpost⟩
        obtain ⟨d', st', hrun, hst', hng', hlf', hlc', hur', hin'⟩ :=
          unboxResults_decl_spec d c st hwf_d hpre_d hin_d htc_d hsc_d hng_d hlf_st
        dsimp only [f]
        rw [hrun]
        have hur'' : Rel d d' st.ngen st'.ngen := by
          show Decl.UR s.resultLayouts st.ngen st'.ngen d d'
          rw [← hrls_st]; exact hur'
        exact hpost d' st' ⟨hlf', hst'.2.2.2.2.trans hrls_st⟩ hst' hng' hlc' hur'' hin')
      (List.pairwise_map.1 hdisj)
      (fun ds' _ s' => PerDeclOut StoreEq Rel ds.toList ds' s s'))
    (ctx := ctx) (s := s)
    ⟨⟨hlf, rfl⟩, fun d hd => by
        have hd' : d ∈ ds := Array.mem_toList_iff.1 hd
        exact ⟨hwf d hd', hpre d hd', hin d hd', htc d hd', hsc d hd', hng d hd'⟩,
      fun _ _ ho => ho⟩
  obtain ⟨ds', s', hrun_ds', ho⟩ := hrun_list
  have hlf' : LetsFresh s'.ngen s'.lctx := fun y hy => by
    have hnot : ¬ ((∃ d ∈ ds.toList, y ∈ Decl.vars d) ∨ GenRange s.ngen s'.ngen y) := by
      rintro (⟨d, hd, hmem⟩ | hgr)
      · exact NGFresh.not_genFrom (L := Decl.vars d) (hng d (Array.mem_toList_iff.1 hd)) hmem (hy.mono ho.ngle)
      · exact hgr.not_genFrom hy (Nat.le_refl _)
    rw [ho.fr.lets y hnot]
    exact hlf y (hy.mono ho.ngle)
  refine ⟨ds'.toArray, s', ?_, ho, hlf'⟩
  show (ds.mapM (fun decl => do checkSystem "LCNF compiler"; f decl)) ctx s = .ok (ds'.toArray, s')
  rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind]
  have hbind : ∀ {α β : Type} (m : CompilerM α) (g : α → CompilerM β),
      (m >>= g) ctx s = match m ctx s with | .ok (a, s₁) => g a ctx s₁ | .error e => .error e := by
    intro α β m g
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    cases m ctx s <;> rfl
  rw [hbind, hrun_ds']
  rfl

end Lean.Compiler.LCNF.UnboxResultsSpec

