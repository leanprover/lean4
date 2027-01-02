module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedInv
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CoverWeak
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic

/-!
The instructions that `explicitRc` inserts (`Code.RcInsLive`): an `inc` adds at least one reference,
a `dec` drops exactly one reference of a variable that is dead in the rest of the input, and both
act on variables in scope. These are syntactic facts about the output of every alternative, dead or
not, which the typing of the output does not provide for alternatives it excludes.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem

/-- The live variables of the join points in scope after `jp j ps := b`, as in `Code.LiveIn`. -/
def jpLive
    (JL : FVarId → FVarId → Prop) (j : FVarId) (ps : Array (Param .impure)) (b : Code .impure)
    : FVarId → FVarId → Prop := fun j' y =>
  if j' = j then Code.LiveIn JL b y ∧ y ∉ ps.toList.map (·.fvarId) else JL j' y

mutual

/--
`c'` is `c` with `inc` and `dec` instructions of variables in scope `B` inserted. An `inc` adds at
least one reference, and a `dec` drops one reference of a variable that is not live in the rest of
`c`, where `JL` holds the live variables of the join points.
-/
inductive Code.RcInsLive
  : (FVarId → FVarId → Prop) → (FVarId → Prop) → Code .impure → Code .impure → Prop
  | inc {JL B c c' x n chk p h}
    : 0 < n → B x → Code.RcInsLive JL B c c' → Code.RcInsLive JL B c (.inc x n chk p c' h)
  | dec {JL B c c' x chk p o h}
    : B x → ¬ Code.LiveIn JL c x → Code.RcInsLive JL B c c'
      → Code.RcInsLive JL B c (.dec x 1 chk p o c' h)
  | let_ {JL B x bn ty v v' k k'}
    : RenameOk v v' → Code.RcInsLive JL (fun y => y = x ∨ B y) k k'
      → Code.RcInsLive JL B (.let ⟨x, bn, ty, v⟩ k) (.let ⟨x, bn, ty, v'⟩ k')
  | letValues {JL B ps f as k k' h}
    : Code.RcInsLive JL (fun y => y ∈ ps.toList.map (·.fvarId) ∨ B y) k k'
      → Code.RcInsLive JL B (.letValues ps f as k h) (.letValues ps f as k' h)
  | jp {JL B j bn ps ps' ty b b' k k'}
    : ps'.toList.map (·.fvarId) = ps.toList.map (·.fvarId)
      → Code.RcInsLive JL (fun y => y ∈ ps.toList.map (·.fvarId) ∨ B y) b b'
      → Code.RcInsLive (jpLive JL j ps b) B k k'
      → Code.RcInsLive JL B (.jp ⟨j, bn, ps, ty, b⟩ k) (.jp ⟨j, bn, ps', ty, b'⟩ k')
  | cases {JL B tn rt d alts alts'}
    : Alts.RcInsLive JL B alts alts'
      → Code.RcInsLive JL B (.cases ⟨tn, rt, d, ⟨alts⟩⟩) (.cases ⟨tn, rt, d, ⟨alts'⟩⟩)
  | jmp {JL B j as} : Code.RcInsLive JL B (.jmp j as) (.jmp j as)
  | ret {JL B x} : Code.RcInsLive JL B (.return x) (.return x)
  | returnValues {JL B as h} : Code.RcInsLive JL B (.returnValues as h) (.returnValues as h)
  | unreach {JL B ty} : Code.RcInsLive JL B (.unreach ty) (.unreach ty)
  | uset {JL B x i y k k' h}
    : Code.RcInsLive JL B k k' → Code.RcInsLive JL B (.uset x i y k h) (.uset x i y k' h)
  | sset {JL B x i off y ty k k' h}
    : Code.RcInsLive JL B k k'
      → Code.RcInsLive JL B (.sset x i off y ty k h) (.sset x i off y ty k' h)

inductive Alts.RcInsLive
  : (FVarId → FVarId → Prop) → (FVarId → Prop) → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {JL B} : Alts.RcInsLive JL B [] []
  | ctor {JL B info k k' h as as'}
    : Code.RcInsLive JL B k k' → Alts.RcInsLive JL B as as'
      → Alts.RcInsLive JL B (.ctorAlt info k h :: as) (.ctorAlt info k' h :: as')
  | default {JL B k k' as as'}
    : Code.RcInsLive JL B k k' → Alts.RcInsLive JL B as as'
      → Alts.RcInsLive JL B (.default k :: as) (.default k' :: as')

end

/-! ## Live variables of the model -/

/-- The live variables of the join points, as the pass records them. -/
def jlOf (ctx : Context) (j y : FVarId) : Prop := (ctx.jpLiveVarMap.get! j).vars.contains y = true

theorem addDerivedLetValue_jp (ctx : Context) (ps : Array FVarId) (decl : LetDecl .impure)
    : (ctx.addDerivedLetValue ps decl).jpLiveVarMap = ctx.jpLiveVarMap := by
  unfold Context.addDerivedLetValue; split <;> rfl

theorem letCtx_jp (ctx : Context) (decl : LetDecl .impure)
    : (letCtx ctx decl).jpLiveVarMap = ctx.jpLiveVarMap := by
  rw [letCtx_eq]
  rcases decl with ⟨x, bn, ty, v⟩
  cases v with
  | fap f args h =>
    rw [Context.addDerivedLetDecl_fap]
    repeat' split
    all_goals simp only [addDerivedLetValue_jp, Context.addUnconditionalBorrow, ctx₁Of]
  | oproj _ _ _ | ctor _ _ _ | reuse _ _ _ _ _ =>
    dsimp only [Context.addDerivedLetDecl]
    simp only [addDerivedLetValue_jp, ctx₁Of]
  | _ => rfl

theorem paramsCtx_jp (ctx : Context) (ps : Array (Param .impure))
    : (paramsCtx ctx ps).jpLiveVarMap = ctx.jpLiveVarMap := by
  unfold paramsCtx
  rw [← Array.foldl_toList]
  induction ps.toList generalizing ctx with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    unfold paramCtx
    dsimp only
    split <;> rfl

theorem jpBodyCtx_jp (ctx : Context) (decl : FunDecl .impure) (k : Code .impure)
    : (jpBodyCtx ctx decl k).jpLiveVarMap = ctx.jpLiveVarMap :=
  (jpBodyCtx_fields ctx decl k).2.2.1.trans (paramsCtx_jp ctx decl.params)

theorem jpParamsF_fvarIds_eq (ps : Array (Param .impure)) (L : LiveVars)
    : (jpParamsF ps L).toList.map (·.fvarId) = ps.toList.map (·.fvarId) := by
  unfold jpParamsF
  cases ps with
  | mk l =>
    cases l with
    | nil => rfl
    | cons p l =>
      cases l with
      | nil => dsimp only; split <;> rfl
      | cons _ _ => rfl

theorem jpPre_live (JK : JPreCtx) (j : FVarId) (ps : Array (Param .impure)) (b : Code .impure)
    : (JK.set j (jpPre JK ps b)).live = jpLive JK.live j ps b := by
  funext j' y
  simp only [JPreCtx.live, JPreCtx.set, jpPre, jpLive]
  by_cases hj : j' = j <;> simp [hj]

variable {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}

/-- The variables that are live in RcPre-typed code are in scope. -/
theorem Code.liveIn_dom
    : ∀ {c : Code .impure} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop},
      Code.RcPre S R retTy rl? JK K E c → (∀ j y, JK.live j y → (K y).isSome)
        → ∀ y, Code.LiveIn JK.live c y → (K y).isSome
  | .let decl k, JK, K, E, hpre, hJ, y, hy => by
    rcases hy with hy | ⟨hne, hy⟩
    · exact fv_dom hpre.2.1 y hy
    · have := Code.liveIn_dom hpre.2.2.2.2 (fun j z hz => KCtx.bind_isSome (hJ j z hz)) y hy
      rwa [KCtx.bind_ne _ _ _ _ _ hne] at this
  | .letValues ps _ args k _, JK, K, E, hpre, hJ, y, hy => by
    obtain ⟨-, -, -, -, -, ⟨_, -, -, -, hlive⟩, hk⟩ := hpre
    rcases hy with hy | ⟨hnp, hy⟩
    · obtain ⟨i, hi, -⟩ := toRc_live (hlive _ (Array.mem_toList_iff.2 hy)); simp [hi]
    · have := Code.liveIn_dom hk (fun j z hz => KCtx.bindParams_isSome (hJ j z hz)) y hy
      rwa [KCtx.bindParams_not_mem hnp] at this
  | .jp ⟨j, bn, ps, ty, b⟩ k, JK, K, E, hpre, hJ, y, hy => by
    obtain ⟨-, -, -, -, hpb, hpk⟩ := hpre
    have hpk' : Code.RcPre S R retTy rl? (JK.set j (jpPre JK ps b)) K (fun _ => False) k := hpk
    refine Code.liveIn_dom hpk' (fun j' z hz => ?_) y (by rw [jpPre_live]; exact hy)
    obtain ⟨jp, hjp, hz⟩ := hz
    simp only [JPreCtx.set] at hjp
    split at hjp
    · cases hjp
      have := Code.liveIn_dom hpb (fun j z hz => KCtx.bindParams_isSome (hJ j z hz)) z hz.1
      rwa [KCtx.bindParams_not_mem hz.2] at this
    · exact hJ j' z ⟨jp, hjp, hz⟩
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, JK, K, E, hpre, hJ, y, hy => by
    obtain ⟨-, i, hd, -, -, halts, -⟩ := hpre
    rcases hy with rfl | hy
    · simp [hd]
    obtain ⟨a, ha, hy⟩ := Alts.liveIn_iff.1 hy
    have hap := alts_rcPre_mem halts a ha
    have hlt :=
      Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (a := a)
        (Array.mem_toList_iff.1 ha)
    match a, hap, hlt, hy with
    | .ctorAlt info k h, hap, hlt, hy =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      have := Code.liveIn_dom hap (fun j z hz => KCtx.refine_isSome (hJ j z hz)) y hy
      rwa [Option.isSome_iff_ne_none, ne_eq, KCtx.refine_none, ← ne_eq, ← Option.isSome_iff_ne_none]
        at this
    | .default k, hap, hlt, hy =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      exact Code.liveIn_dom hap hJ y hy
  | .jmp j as, JK, K, E, hpre, hJ, y, hy => by
    obtain ⟨jp, hjp, -, -, hl, -⟩ := hpre
    rcases hy with hy | hy
    · exact hJ j y hy
    · obtain ⟨i, hi, -⟩ := toRc_live (hl _ (Array.mem_toList_iff.2 hy)); simp [hi]
  | .return x, JK, K, E, hpre, hJ, y, hy => by
    obtain ⟨i, hi, -⟩ := hpre; cases hy; simp [hi]
  | .returnValues as _, JK, K, E, hpre, hJ, y, hy => by
    obtain ⟨_, objs, t, -, -, has, -, hobjs, it, ht, -⟩ := hpre
    have hy' : Arg.fvar y ∈ objs ++ [.fvar t] := by rw [← has]; exact Array.mem_toList_iff.2 hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · obtain ⟨i, hi, -⟩ := toRc_live (hobjs _ hy').2; simp [hi]
    · simp only [List.mem_singleton, Arg.fvar.injEq] at hy'; subst hy'; simp [ht]
  | .uset x _ z k _, JK, K, E, hpre, hJ, y, hy => by
    rcases hy with rfl | hy
    · obtain ⟨i, hi, -⟩ := hpre.2.1; simp [hi]
    · exact Code.liveIn_dom hpre.2.2.2.2 hJ y hy
  | .sset x _ _ z _ k _, JK, K, E, hpre, hJ, y, hy => by
    rcases hy with rfl | hy
    · obtain ⟨i, hi, -⟩ := hpre.2.1; simp [hi]
    · exact Code.liveIn_dom hpre.2.2.2.2.2 hJ y hy
  | .unreach _, _, _, _, _, _, _, hy =>
    hy.elim
  | .oset .., _, _, _, hpre, _, _, _
  | .setTag .., _, _, _, hpre, _, _, _
  | .inc .., _, _, _, hpre, _, _, _
  | .dec .., _, _, _, hpre, _, _, _
  | .del .., _, _, _, hpre, _, _, _
  | .fun .., _, _, _, hpre, _, _, _ =>
    hpre.elim
termination_by c => sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

theorem jlOf_eq {ctx ctx' : Context} (h : ctx'.jpLiveVarMap = ctx.jpLiveVarMap)
    : jlOf ctx' = jlOf ctx := by
  unfold jlOf; rw [h]

theorem jpMap_get!_insert (m : JPLiveVarMap) (j j' : FVarId) (L : LiveVars)
    : Std.TreeMap.get! (m.insert j L) j' = if j' = j then L else Std.TreeMap.get! m j' := by
  have key
      : ∀ t t' : FVarIdMap.Tree LiveVars,
        Std.TreeMap.get? t' j' = Std.TreeMap.get? t j'
          → Std.TreeMap.get! t' j' = Std.TreeMap.get! t j' := by
    intro t t' h
    simp only [Std.TreeMap.get!_eq_getElem!, Std.TreeMap.getElem!_eq_get!_getElem?,
      ← Std.TreeMap.get?_eq_getElem?, h]
  have h := FVarIdMap.get?_insert m j j' L
  split
  · rename_i hj; subst hj; simp only [ite_true] at h; exact treeMap_get!_of_get? h
  · rename_i hj; simp only [hj, ite_false] at h; exact key m (m.insert j L) h

variable (sp : Name → Array (Param .impure))

/-- The live variables of the jump points of the pass match those of `JK`. -/
def JLOf (ctx : Context) (JK : JPreCtx) : Prop := ∀ j y, jlOf ctx j y ↔ JK.live j y

theorem JLOf.jp
    {ctx : Context} {JK : JPreCtx} (h : JLOf ctx JK)
    (j : FVarId) (ps : Array (Param .impure))
    (b : Code .impure)
    {Lb : LiveVars} (hb : ∀ y, Lb.vars.contains y = true ↔ Code.LiveIn JK.live b y)
    : JLOf { ctx with jpLiveVarMap := ctx.jpLiveVarMap.insert j (eraseAll Lb ps.toList) }
      (JK.set j (jpPre JK ps b)) := by
  intro j' y
  rw [jpPre_live]
  simp only [jlOf, jpLive]
  rw [jpMap_get!_insert]
  by_cases hj : j' = j
  · simp only [hj, ite_true, eraseAll_vars, hb]
  · simp only [hj, ite_false]; exact h j' y

theorem codeF_live
    : ∀ (jpp : FVarId → Array (Param .impure)) (c : Code .impure) (ctx : Context)
        {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop},
      Code.RcPre S R retTy rl? JK K E c → JLOf ctx JK
        → ∀ y, (codeF sp jpp ctx c).2.vars.contains y = true ↔ Code.LiveIn JK.live c y
  | jpp, .let decl k, ctx, JK, K, E, hpre, hJ, y => by
    have hx : K decl.fvarId = none := hpre.1
    have hfvx : LetValue.fv decl.value y → y ≠ decl.fvarId := fun hy hyx => by
      have := fv_dom hpre.2.1 y hy; rw [hyx, hx] at this; cases this
    have ih :=
      codeF_live jpp k (letCtx ctx decl) hpre.2.2.2.2
        (by rw [JLOf, jlOf_eq (letCtx_jp ctx decl)]; exact hJ)
    rw [codeF]
    simp only [letLiveF, erase_vars, useLetValueF_vars hpre.2.1, ih, Code.LiveIn]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact .inl h
      · exact .inr ⟨hne, h⟩
    · rintro (h | ⟨hne, h⟩)
      · exact ⟨hfvx h, .inl h⟩
      · exact ⟨hne, .inr h⟩
  | jpp, .letValues results f args k _, ctx, JK, K, E, hpre, hJ, y => by
    obtain ⟨-, -, -, -, -, -, hk⟩ := hpre
    have ih :=
      codeF_live jpp k (paramsCtx ctx results) hk
        (by rw [JLOf, jlOf_eq (paramsCtx_jp ctx results)]; exact hJ)
    rw [codeF]
    dsimp only
    rw [addDecForDeadParamsF_eq, deadSteps_snd]
    simp only [useArgsF_vars, eraseAll_vars, ih, Code.LiveIn]
    exact or_congr Iff.rfl and_comm
  | jpp, .jp ⟨j, bn, ps, ty, b⟩ k, ctx, JK, K, E, hpre, hJ, y => by
    obtain ⟨-, -, -, -, hpb, hpk⟩ := hpre
    have hpk' : Code.RcPre S R retTy rl? (JK.set j (jpPre JK ps b)) K (fun _ => False) k := hpk
    have ihb :=
      codeF_live jpp b (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) hpb
        (by rw [JLOf, jlOf_eq (jpBodyCtx_jp ctx ⟨j, bn, ps, ty, b⟩ k)]; exact hJ)
    rw [codeF]
    dsimp only
    rw [addDecForDeadParamsF_jpParamsF, addDecForDeadParamsF_eq, deadSteps_snd]
    exact (codeF_live _ k _ hpk' (hJ.jp j ps b ihb) y).trans (by rw [jpPre_live]; exact Iff.rfl)
  | jpp, .cases ⟨tn, rt, d, ⟨alts⟩⟩, ctx, JK, K, E, hpre, hJ, y => by
    obtain ⟨-, i, hd, -, -, halts, -⟩ := hpre
    rw [codeF]
    simp only [Cases.alts, arr_map_mk, ← Array.foldl_toList, useVarF_vars, Bool.or_eq_true,
      beq_iff_eq, Code.LiveIn, Alts.liveIn_iff]
    rw [(foldl_union _ y _ _).1]
    simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or, List.mem_map]
    refine or_congr eq_comm ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hy⟩
      refine ⟨a, ha, ?_⟩
      have hap := alts_rcPre_mem halts a ha
      have hlt :=
        Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (a := a)
          (Array.mem_toList_iff.1 ha)
      match a, hap, hlt, hy with
      | .ctorAlt info k h, hap, hlt, hy =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        exact (codeF_live jpp k (ctorAltCtx ctx d info) hap hJ y).1 hy
      | .default k, hap, hlt, hy =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        exact (codeF_live jpp k _ hap hJ y).1 hy
    · rintro ⟨a, ha, hy⟩
      refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      have hap := alts_rcPre_mem halts a ha
      have hlt :=
        Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (a := a)
          (Array.mem_toList_iff.1 ha)
      match a, hap, hlt, hy with
      | .ctorAlt info k h, hap, hlt, hy =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        exact (codeF_live jpp k (ctorAltCtx ctx d info) hap hJ y).2 hy
      | .default k, hap, hlt, hy =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        exact (codeF_live jpp k _ hap hJ y).2 hy
  | jpp, .jmp j as, ctx, JK, K, E, _, hJ, y => by
    rw [codeF]
    simp only [useArgsF_vars, addBorrowsF_vars, Code.LiveIn]
    exact (or_congr Iff.rfl (hJ j y)).trans or_comm
  | jpp, .return x, ctx, JK, K, E, _, _, y => by
    rw [codeF]
    simp only [useVarF_vars, addBorrowsF_vars, Code.LiveIn, Bool.or_eq_true, beq_iff_eq]
    simp [eq_comm (a := x)]
  | jpp, .returnValues args _, ctx, JK, K, E, _, _, y => by
    rw [codeF]
    simp only [useArgsF_vars, addBorrowsF_vars, Code.LiveIn]
    simp
  | jpp, .uset x _ z k _, ctx, JK, K, E, hpre, hJ, y => by
    rw [codeF]
    simp only [useVarF_vars, Bool.or_eq_true, beq_iff_eq, codeF_live jpp k ctx hpre.2.2.2.2 hJ y,
      Code.LiveIn]
    exact or_congr eq_comm Iff.rfl
  | jpp, .sset x _ _ z _ k _, ctx, JK, K, E, hpre, hJ, y => by
    rw [codeF]
    simp only [useVarF_vars, Bool.or_eq_true, beq_iff_eq, codeF_live jpp k ctx hpre.2.2.2.2.2 hJ y,
      Code.LiveIn]
    exact or_congr eq_comm Iff.rfl
  | jpp, .unreach _, ctx, _, _, _, _, _, y => by
    rw [codeF]; simp [addBorrowsF_vars, Code.LiveIn]
  | _, .oset .., _, _, _, _, hpre, _, _
  | _, .setTag .., _, _, _, _, hpre, _, _
  | _, .inc .., _, _, _, _, hpre, _, _
  | _, .dec .., _, _, _, _, hpre, _, _
  | _, .del .., _, _, _, _, hpre, _, _
  | _, .fun .., _, _, _, _, hpre, _, _ =>
    hpre.elim
termination_by _ c => sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

/-! ## The model inserts live instructions -/

section Ins

variable {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c : Code .impure}

theorem Code.RcPrefix.rcInsLive {ctx PI PD k k'}
    (h : Code.RcPrefix ctx PI PD k k') (hc : Code.RcInsLive JL B c k)
    (hI : ∀ x, PI x → B x) (hD : ∀ x, PD x → B x ∧ ¬ Code.LiveIn JL c x)
    : Code.RcInsLive JL B c k' := by
  induction h with
  | refl => exact hc
  | inc _ hn hx ih => exact .inc hn (hI _ hx) ih
  | decAnnot _ hx _ ih | decPlain _ hx ih => exact .dec (hD _ hx).1 (hD _ hx).2 ih

theorem ins_deadSteps
    {k : Code .impure} (h : Code.RcInsLive JL B c k)
    (ctx : Context) (ps : List (Param .impure))
    {L : LiveVars} (hL : ∀ y, L.vars.contains y = true ↔ Code.LiveIn JL c y)
    (hB : ∀ p ∈ ps, B p.fvarId) (hnd : (ps.map (·.fvarId)).Nodup)
    : Code.RcInsLive JL B c (ps.foldl (deadStep ctx) (k, L)).1 :=
  (rcPrefix_deadFold_nodup ctx ps hnd k L).rcInsLive h (fun _ h => h.elim) fun x ⟨hmem, hlf⟩ => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
    exact ⟨hB p hp, fun hl => by have := (hL p.fvarId).2 hl; simp_all⟩

theorem ins_letCodeF
    {x : FVarId} {bn : Name} {ty : Expr} {v : LetValue .impure} {k k' : Code .impure} {L : LiveVars}
    (h : Code.RcInsLive JL (fun y => y = x ∨ B y) k k')
    (hL : ∀ y, L.vars.contains y = true ↔ Code.LiveIn JL k y) (hfv : ∀ y, LetValue.fv v y → B y)
    (sp : Name → Array (Param .impure)) (ctx : Context)
    : Code.RcInsLive JL B (.let ⟨x, bn, ty, v⟩ k) (letCodeF sp ctx L ⟨x, bn, ty, v⟩ k') := by
  obtain ⟨k'', h₁, h₂⟩ := rcPrefix_letCodeF sp ctx L ⟨x, bn, ty, v⟩ k'
  refine h₂.rcInsLive (.let_ (renameOk_borrowedValue L x v) ?_) (fun y hy => hfv y hy)
    (fun _ h => h.elim)
  exact h₁.rcInsLive h (fun _ hx => .inl hx) fun y ⟨hxy, hlf⟩ =>
    ⟨hxy.imp id (hfv y), fun hl => by have := (hL y).2 hl; simp_all⟩

end Ins

/-- `AltRel` with `Code.RcInsLive` for the code. -/
def AltInsRel (JL : FVarId → FVarId → Prop) (B : FVarId → Prop) : Alt .impure → Alt .impure → Prop
  | .ctorAlt i k _, .ctorAlt i' k' _ => i' = i ∧ Code.RcInsLive JL B k k'
  | .default k, .default k' => Code.RcInsLive JL B k k'
  | _, _ => False

theorem alts_ins_map
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop}
    (l : List (Alt .impure)) (f : Alt .impure → Alt .impure) (hf : ∀ a ∈ l, AltInsRel JL B a (f a))
    : Alts.RcInsLive JL B l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have ha := hf a (by simp)
    have hl := ih fun b hb => hf b (by simp [hb])
    rw [List.map_cons]
    revert ha
    cases a <;> cases f _ <;> simp only [AltInsRel] <;> intro ha
    all_goals first | exact ha.elim | skip
    · obtain ⟨rfl, hk⟩ := ha; exact .ctor hk hl
    · exact .default ha hl

theorem bind_scope
    {K : KCtx} {B : FVarId → Prop} (hB : ∀ y, (K y).isSome → B y)
    {x : FVarId} {ty : Expr} {kd : RcKind} {c : Option CtorInfo} {u : Prop}
    : ∀ y, ((K.bind x ty kd c u) y).isSome → y = x ∨ B y := fun y hy => by
  by_cases hyx : y = x
  · exact .inl hyx
  · rw [KCtx.bind_ne _ _ _ _ _ hyx] at hy; exact .inr (hB y hy)

theorem bindParams_scope
    {K : KCtx} {B : FVarId → Prop} (hB : ∀ y, (K y).isSome → B y) {ps : List (Param .impure)}
    : ∀ y, ((K.bindParams ps) y).isSome → y ∈ ps.map (·.fvarId) ∨ B y := fun y hy => by
  by_cases hyp : y ∈ ps.map (·.fvarId)
  · exact .inl hyp
  · rw [KCtx.bindParams_not_mem hyp] at hy; exact .inr (hB y hy)

theorem refine_scope
    {K : KCtx} {B : FVarId → Prop} (hB : ∀ y, (K y).isSome → B y) {d : FVarId} {info : CtorInfo}
    : ∀ y, ((K.refine d info) y).isSome → B y := fun y hy => by
  refine hB y ?_
  rwa [Option.isSome_iff_ne_none, ne_eq, KCtx.refine_none, ← ne_eq, ← Option.isSome_iff_ne_none] at
    hy

theorem jpPre_dom
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {j : FVarId} {ps : Array (Param .impure)}
    {b : Code .impure} (hpb : Code.RcPre S R retTy rl? JK (K.bindParams ps.toList) E b)
    (hJK : ∀ j y, JK.live j y → (K y).isSome)
    : ∀ j' y, (JK.set j (jpPre JK ps b)).live j' y → (K y).isSome := fun j' y hy => by
  obtain ⟨jp, hjp, hy⟩ := hy
  simp only [JPreCtx.set] at hjp
  split at hjp
  · cases hjp
    have := Code.liveIn_dom hpb (fun j z hz => KCtx.bindParams_isSome (hJK j z hz)) y hy.1
    rwa [KCtx.bindParams_not_mem hy.2] at this
  · exact hJK j' y ⟨jp, hjp, hy⟩

theorem codeF_rcInsLive
    : ∀ (jpp : FVarId → Array (Param .impure)) (c : Code .impure) (ctx : Context)
        {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {B : FVarId → Prop},
      Code.RcPre S R retTy rl? JK K E c → JLOf ctx JK → (∀ j y, JK.live j y → (K y).isSome)
        → (∀ y, (K y).isSome → B y)
        → Code.RcInsLive JK.live B c (codeF sp jpp ctx c).1
  | jpp, .let ⟨x, bn, ty, v⟩ k, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    have hJ' : JLOf (letCtx ctx ⟨x, bn, ty, v⟩) JK := by
      rw [JLOf, jlOf_eq (letCtx_jp ctx _)]; exact hJ
    have ih :=
      codeF_rcInsLive jpp k _ hpre.2.2.2.2 hJ'
        (fun j y hy => KCtx.bind_isSome (hJK j y hy))
        (bind_scope hB)
    rw [codeF]
    exact ins_letCodeF ih (codeF_live sp jpp k _ hpre.2.2.2.2 hJ')
      (fun y hy => hB y (fv_dom hpre.2.1 y hy))
      sp _
  | jpp, .letValues results f args k _, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    obtain ⟨hfr, hnd, -, -, -, ⟨_, -, -, -, hlive⟩, hk⟩ := hpre
    have hJ' : JLOf (paramsCtx ctx results) JK := by
      rw [JLOf, jlOf_eq (paramsCtx_jp ctx results)]; exact hJ
    have ih :=
      codeF_rcInsLive jpp k (paramsCtx ctx results) hk hJ'
        (fun j y hy => KCtx.bindParams_isSome (hJK j y hy))
        (bindParams_scope hB)
    have hLk := codeF_live sp jpp k (paramsCtx ctx results) hk hJ'
    have hargs : ∀ y, Arg.fvar y ∈ args → B y := fun y hy =>
      hB y (by obtain ⟨i, hi, -⟩ := toRc_live (hlive _ (Array.mem_toList_iff.2 hy)); simp [hi])
    rw [codeF]
    dsimp only
    rw [addDecForDeadParamsF_eq, deadSteps_snd]
    refine (rcPrefix_addIncBeforeF ..).rcInsLive (.letValues ?_) hargs (fun _ h => h.elim)
    refine (rcPrefix_addDecAfterFullAppF ..).rcInsLive
      (ins_deadSteps ih _ results.toList hLk (fun p hp => .inl (List.mem_map_of_mem hp)) hnd)
      (fun _ h => h.elim)
      fun y ⟨hy, hlf⟩ => ?_
    refine ⟨.inr (hargs y hy), fun hl => ?_⟩
    have hyK : (K y).isSome := by
      obtain ⟨i, hi, -⟩ := toRc_live (hlive _ (Array.mem_toList_iff.2 hy)); simp [hi]
    have hny : y ∉ results.toList.map (·.fvarId) := fun hm => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm; rw [(hfr r hr).1] at hyK; cases hyK
    have hv := (eraseAll_vars _ _ y).2 ⟨(hLk y).2 hl, hny⟩
    simp_all
  | jpp, .jp ⟨j, bn, ps, ty, b⟩ k, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    obtain ⟨-, -, hnd, -, hpb, hpk⟩ := hpre
    have hpk' : Code.RcPre S R retTy rl? (JK.set j (jpPre JK ps b)) K (fun _ => False) k := hpk
    have hJb : JLOf (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) JK := by
      rw [JLOf, jlOf_eq (jpBodyCtx_jp ctx ⟨j, bn, ps, ty, b⟩ k)]; exact hJ
    have ihb :=
      codeF_rcInsLive jpp b (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) hpb hJb
        (fun j y hy => KCtx.bindParams_isSome (hJK j y hy))
        (bindParams_scope hB)
    have hLb := codeF_live sp jpp b (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) hpb hJb
    have ihk := codeF_rcInsLive
      (fun x => if x == j then jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2 else jpp x)
      k _ hpk' (hJ.jp j ps b hLb) (jpPre_dom hpb hJK) hB
    rw [jpPre_live] at ihk
    rw [codeF]
    dsimp only
    rw [addDecForDeadParamsF_jpParamsF, addDecForDeadParamsF_eq, deadSteps_snd]
    exact .jp (jpParamsF_fvarIds_eq ps _)
      (ins_deadSteps ihb _ ps.toList hLb (fun p hp => .inl (List.mem_map_of_mem hp)) hnd)
      ihk
  | jpp, .cases ⟨tn, rt, d, ⟨alts⟩⟩, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    have hLc
        : ∀ y, (codeF sp jpp ctx (.cases ⟨tn, rt, d, ⟨alts⟩⟩)).2.vars.contains y = true → B y :=
      fun y hy => hB y (Code.liveIn_dom hpre hJK y ((codeF_live sp jpp _ ctx hpre hJ y).1 hy))
    obtain ⟨-, i, hd, -, -, halts, -⟩ := hpre
    rw [codeF] at hLc ⊢
    simp only [Cases.alts, arr_map_mk, List.map_map] at hLc ⊢
    refine .cases (alts_ins_map _ _ fun a ha => ?_)
    have hap := alts_rcPre_mem halts a ha
    have hlt :=
      Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (by simpa using ha)
    match a, hap, hlt with
    | .ctorAlt info k h, hap, hlt =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      simp only [Function.comp_apply, Alt.updateCode, AltInsRel]
      exact ⟨
        trivial,
        (rcPrefix_addPrologF ..).rcInsLive
          (codeF_rcInsLive jpp k (ctorAltCtx ctx d info) hap hJ
            (fun j y hy => KCtx.refine_isSome (hJK j y hy))
            (refine_scope hB))
          hLc fun y ⟨hy, hlf⟩ =>
            ⟨hLc y hy, fun hl => by
              have := (codeF_live sp jpp k (ctorAltCtx ctx d info) hap hJ y).2 hl
              simp_all [Cases.discr]⟩
      ⟩
    | .default k, hap, hlt =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      simp only [Function.comp_apply, Alt.updateCode, AltInsRel]
      exact (rcPrefix_addPrologF ..).rcInsLive (codeF_rcInsLive jpp k ctx hap hJ hJK hB)
        hLc fun y ⟨hy, hlf⟩ =>
          ⟨hLc y hy, fun hl => by have := (codeF_live sp jpp k _ hap hJ y).2 hl; simp_all⟩
  | jpp, .jmp j as, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    obtain ⟨jp, hjp, -, -, hl, -⟩ := hpre
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).rcInsLive .jmp
      (fun y hy =>
        hB y (by obtain ⟨i, hi, -⟩ := toRc_live (hl _ (Array.mem_toList_iff.2 hy)); simp [hi]))
      (fun _ h => h.elim)
  | jpp, .return x, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    obtain ⟨i, hi, -⟩ := hpre
    rw [codeF]
    dsimp only
    split
    · exact (rcPrefix_addIncF (PI := B) (PD := fun _ => False) (hB x (by simp [hi])) _ _).rcInsLive
        .ret (fun _ h => h) (fun _ h => h.elim)
    · exact .ret
  | jpp, .returnValues args _, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    obtain ⟨_, objs, t, -, -, has, -, hobjs, it, ht, -⟩ := hpre
    rw [codeF]
    refine (rcPrefix_addIncBeforeF ..).rcInsLive .returnValues (fun y hy => ?_) (fun _ h => h.elim)
    have hy' : Arg.fvar y ∈ objs ++ [.fvar t] := by rw [← has]; exact Array.mem_toList_iff.2 hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · obtain ⟨i, hi, -⟩ := toRc_live (hobjs _ hy').2; exact hB y (by simp [hi])
    · simp only [List.mem_singleton, Arg.fvar.injEq] at hy'; subst hy'; exact hB y (by simp [ht])
  | jpp, .uset x _ z k _, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    rw [codeF]
    exact .uset (codeF_rcInsLive jpp k ctx hpre.2.2.2.2 hJ hJK hB)
  | jpp, .sset x _ _ z _ k _, ctx, JK, K, E, B, hpre, hJ, hJK, hB => by
    rw [codeF]
    exact .sset (codeF_rcInsLive jpp k ctx hpre.2.2.2.2.2 hJ hJK hB)
  | jpp, .unreach _, ctx, _, _, _, _, _, _, _, _ => by
    rw [codeF]; exact .unreach
  | _, .oset .., _, _, _, _, _, hpre, _, _, _
  | _, .setTag .., _, _, _, _, _, hpre, _, _, _
  | _, .inc .., _, _, _, _, _, hpre, _, _, _
  | _, .dec .., _, _, _, _, _, hpre, _, _, _
  | _, .del .., _, _, _, _, _, hpre, _, _, _
  | _, .fun .., _, _, _, _, _, hpre, _, _, _ =>
    hpre.elim
termination_by _ c => sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

end Lean.Compiler.LCNF.ExplicitRcModel
