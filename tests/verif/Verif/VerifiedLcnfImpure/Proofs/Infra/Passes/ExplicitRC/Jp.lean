module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The `jp` case of the typing proof of `explicitRc`. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

section

variable {R : FVarId → Prop} {ctx : Context} {K : KCtx} {ps : Array (Param .impure)}

/--
The live variables of a join point body, as the pass records them, are those of the body without
its parameters.
-/
structure BodyFacts (ctx : Context) (K : KCtx) (Lj : LiveVars) : Prop where
  jl : JLOk K Lj ctx.derivedValMap
  borrowable
    : ∀ x,
      Lj.borrows.contains x = true
        → x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p
  uc : ∀ x, (K x).isSome → x ∈ ctx.unconditionalBorrows → Lj.borrows.contains x = true

theorem bodyFacts
    (h : CtxInv R ctx K) (hnd : (ps.toList.map (·.fvarId)).Nodup)
    (hfr : ∀ p ∈ ps.toList, K p.fvarId = none)
    {Lb : LiveVars} (hLb : LOk (paramsCtx ctx ps) (K.bindParams ps.toList) Lb)
    (hK : KOk K)
    : BodyFacts ctx K (eraseAll Lb ps.toList) := by
  have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
    unfold paramsCtx; rw [← Array.foldl_toList]
  obtain ⟨hb', hpf, -⟩ := CtxInv.bindParams ps.toList ctx K hnd hfr h hK
  rw [← hpc] at hb' hpf
  have hmem
      : ∀ z, (eraseAll Lb ps.toList).Mem z ↔ Lb.Mem z ∧ z ∉ ps.toList.map (·.fvarId) := fun z => by
    grind [LiveVars.Mem, eraseAll_vars, eraseAll_borrows]
  have hKb : ∀ z, z ∉ ps.toList.map (·.fvarId) → K.bindParams ps.toList z = K z := fun z hz =>
    KCtx.bindParams_not_mem hz
  have hnp : ∀ z, (K z).isSome → z ∉ ps.toList.map (·.fvarId) := fun z hz hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; rw [hfr p hp] at hz; cases hz
  refine ⟨
    ⟨
      fun z hz => ?_,
      fun z hz q hq => ?_,
      fun z i hz hu hp => ?_,
      fun z i hz hkz => ?_,
      fun z hz q hq => ?_
    ⟩,
    fun z hz => ?_,
    fun z hz hu => ?_
  ⟩
  · obtain ⟨hz, hnz⟩ := (hmem z).1 hz
    rw [← hKb z hnz]
    exact hLb.scope z hz
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    have hq' : q ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hq
    obtain ⟨iq, hiq, -⟩ := h.key_of_parent hq'
    exact (hmem q).2
      ⟨hLb.closed z hz q (by rw [hpf.parents z hnz]; exact hq'), hnp q (by simp [hiq])⟩
  · have hnz := hnp z (by simp [hz])
    exact (eraseAll_borrows _ _ _).2 ⟨hLb.unowned z i (by rw [hKb z hnz]; exact hz) hu hp, hnz⟩
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    exact hLb.noToken z i hz (by rw [hKb z hnz]; exact hkz)
  · have hq' : q ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hq
    exact h.key_of_parent hq'
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    rcases hLb.borrowable z hz with hu | ⟨p, hp⟩
    · rcases hpf.uc z hu with hu | ⟨q, hq, rfl, -⟩
      · exact .inl hu
      · exact absurd (List.mem_map_of_mem hq) hnz
    · exact .inr ⟨p, (hpf.children p z).1 hp⟩
  · exact (eraseAll_borrows _ _ _).2 ⟨hLb.uc z (hpf.uc_mono z hu), hnp z hz⟩

theorem bodyFacts_parent
    (h : CtxInv R ctx K) (hK : KOk K)
    {p : Param .impure} (hp : K p.fvarId = none) (hpb : p.borrow = false)
    (hpr : p.type.isPossibleRef = true) (hR : ¬ R p.fvarId)
    {parent : FVarId} (hparK : ∃ ip, K parent = some ip ∧ ¬ IsIgnoredTy ip.ty ∧ ip.kind ≠ .token)
    (hparD : parent ∈ ctx.derivedValMap)
    {Lb : LiveVars}
    (hLb : LOk ((paramCtx ctx p).addDerivedValue #[parent] p.fvarId) (K.bindParams [p]) Lb)
    : BodyFacts ctx K (eraseAll Lb [p]) := by
  let ctxb := (paramCtx ctx p).addDerivedValue #[parent] p.fvarId
  obtain ⟨-, -, -, hpz, -, hcz, huc, -, -⟩ :=
    CtxInv.jpBodyCtx_parent h hK hp hpb hpr hR hparK hparD
  have hmem : ∀ z, (eraseAll Lb [p]).Mem z ↔ Lb.Mem z ∧ z ≠ p.fvarId := fun z => by
    grind [LiveVars.Mem, eraseAll_vars, eraseAll_borrows]
  have hKb : ∀ z, z ≠ p.fvarId → K.bindParams [p] z = K z := fun z hz =>
    KCtx.bindParams_not_mem (by simpa using hz)
  have hnp : ∀ z, (K z).isSome → z ≠ p.fvarId := fun z hz e => by
    subst e; rw [hp] at hz; cases hz
  refine ⟨
    ⟨
      fun z hz => ?_,
      fun z hz q hq => ?_,
      fun z i hz hu hpr' => ?_,
      fun z i hz hkz => ?_,
      fun z hz q hq => ?_
    ⟩,
    fun z hz => ?_,
    fun z hz hu => ?_
  ⟩
  · obtain ⟨hz, hnz⟩ := (hmem z).1 hz
    rw [← hKb z hnz]
    exact hLb.scope z hz
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    have hnz' : z ≠ p.fvarId := by simpa using hnz
    have hq' : q ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hq
    obtain ⟨iq, hiq, -⟩ := h.key_of_parent hq'
    exact (hmem q).2
      ⟨hLb.closed z hz q (by rw [hpz z hnz']; exact hq'), hnp q (by simp [hiq])⟩
  · have hnz := hnp z (by simp [hz])
    exact (eraseAll_borrows _ _ _).2
      ⟨hLb.unowned z i (by rw [hKb z hnz]; exact hz) hu hpr', by simpa using hnz⟩
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    have hnz' : z ≠ p.fvarId := by simpa using hnz
    exact hLb.noToken z i hz (by rw [hKb z hnz']; exact hkz)
  · have hq' : q ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hq
    exact h.key_of_parent hq'
  · obtain ⟨hz, hnz⟩ := (eraseAll_borrows _ _ _).1 hz
    have hnz' : z ≠ p.fvarId := by simpa using hnz
    rcases hLb.borrowable z hz with hu | ⟨q, hq⟩
    · exact .inl (by rwa [huc] at hu)
    · rcases (hcz q z).1 hq with hq | ⟨rfl, -⟩
      · exact .inr ⟨q, hq⟩
      · exact absurd rfl hnz'
  · exact (eraseAll_borrows _ _ _).2 ⟨hLb.uc z (by rw [huc]; exact hu), by simpa using hnp z hz⟩

theorem JInv.params_parent
    {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx} {jpp : FVarId → Array (Param .impure)}
    (hJ : JInv ctx K E JK J jpp)
    (h : CtxInv R ctx K) (hK : KOk K)
    {p : Param .impure} (hp : K p.fvarId = none) (hpb : p.borrow = false)
    (hpr : p.type.isPossibleRef = true) (hR : ¬ R p.fvarId)
    {parent : FVarId} (hparK : ∃ ip, K parent = some ip ∧ ¬ IsIgnoredTy ip.ty ∧ ip.kind ≠ .token)
    (hparD : parent ∈ ctx.derivedValMap)
    : JInv ((paramCtx ctx p).addDerivedValue #[parent] p.fvarId) (K.bindParams [p])
        (fun _ => False) JK J jpp := by
  obtain ⟨-, -, -, hpz, -, hcz, huc, hjp, -⟩ :=
    CtxInv.jpBodyCtx_parent h hK hp hpb hpr hR hparK hparD
  have hnp : ∀ z, (K z).isSome → z ≠ p.fvarId := fun z hz e => by
    subst e; rw [hp] at hz; cases hz
  intro j
  have := hJ j
  split
  · rename_i hj; simp only [hj] at this; exact this
  · rename_i jp hj
    simp only [hj] at this
    obtain ⟨Kj, Lj, Dj, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11⟩ := this
    have hKjK : ∀ z, (Kj z).isSome → (K z).isSome := fun z hz => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hz
      obtain ⟨i', hi', -⟩ := h6 z i hi
      simp [hi']
    refine ⟨
      Kj,
      Lj,
      Dj,
      by rw [hjp]; exact h1,
      h2,
      h3,
      h4,
      h5,
      fun z i hz => ?_,
      h7,
      fun z hz => ?_,
      fun _ h => h.elim,
      fun z hz => ?_,
      fun z hz hu => ?_
    ⟩
    · obtain ⟨i', hi', hrest⟩ := h6 z i hz
      exact ⟨i', by rw [KCtx.bindParams_not_mem (by simpa using hnp z (by simp [hi']))]; exact hi', hrest⟩
    · rw [h8 z hz]; simp only [paOf, hpz z (hnp z (hKjK z hz))]
    · rcases h10 z hz with hu | ⟨q, hq⟩
      · exact .inl (by rw [huc]; exact hu)
      · exact .inr ⟨q, (hcz q z).2 (.inl hq)⟩
    · exact h11 z hz (by rwa [huc] at hu)

theorem JInv.params
    {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx} {jpp : FVarId → Array (Param .impure)}
    (hJ : JInv ctx K E JK J jpp)
    (h : CtxInv R ctx K) (hK : KOk K) (hnd : (ps.toList.map (·.fvarId)).Nodup)
    (hfr : ∀ p ∈ ps.toList, K p.fvarId = none)
    : JInv (paramsCtx ctx ps) (K.bindParams ps.toList) (fun _ => False) JK J jpp := by
  have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
    unfold paramsCtx; rw [← Array.foldl_toList]
  obtain ⟨hb', hpf, -⟩ := CtxInv.bindParams ps.toList ctx K hnd hfr h hK
  rw [← hpc] at hb' hpf
  have hnp : ∀ z, (K z).isSome → z ∉ ps.toList.map (·.fvarId) := fun z hz hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; rw [hfr p hp] at hz; cases hz
  intro j
  have := hJ j
  split
  · rename_i hj; simp only [hj] at this; exact this
  · rename_i jp hj
    simp only [hj] at this
    obtain ⟨Kj, Lj, Dj, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11⟩ := this
    have hKjK : ∀ z, (Kj z).isSome → (K z).isSome := fun z hz => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hz
      obtain ⟨i', hi', -⟩ := h6 z i hi
      simp [hi']
    refine ⟨
      Kj,
      Lj,
      Dj,
      by rw [hpf.jp]; exact h1,
      h2,
      h3,
      h4,
      h5,
      fun z i hz => ?_,
      h7,
      fun z hz => ?_,
      fun _ h => h.elim,
      fun z hz => ?_,
      fun z hz hu => ?_
    ⟩
    · obtain ⟨i', hi', hrest⟩ := h6 z i hz
      exact ⟨i', by rw [KCtx.bindParams_not_mem (hnp z (by simp [hi']))]; exact hi', hrest⟩
    · rw [h8 z hz]; simp only [paOf, hpf.parents z (hnp z (hKjK z hz))]
    · rcases h10 z hz with hu | ⟨p, hp⟩
      · exact .inl (hpf.uc_mono z hu)
      · exact .inr ⟨p, (hpf.children p z).2 hp⟩
    · rcases hpf.uc z hu with hu | ⟨q, hq, rfl, -⟩
      · exact h11 z hz hu
      · exact absurd (List.mem_map_of_mem hq) (hnp _ (hKjK _ hz))

def jpPre (JK : JPreCtx) (ps : Array (Param .impure)) (b : Code .impure) : JPre :=
  ⟨ps, fun x => Code.LiveIn JK.live b x ∧ x ∉ ps.toList.map (·.fvarId)⟩

noncomputable def jpInfo (K : KCtx) (ps : Array (Param .impure)) (Lj : LiveVars) (D : DerivedValMap)
    : JInfo :=
  ⟨ps, canon K (fun _ => False) Lj D, fun _ => []⟩

theorem JInv.insertJp
    {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx} {jpp : FVarId → Array (Param .impure)}
    (hJ : JInv ctx K E JK J jpp)
    (hK : KOk K)
    {j : FVarId} {b : Code .impure} {Lj : LiveVars}
    (hbf : BodyFacts ctx K Lj) (hlive : ∀ x, Lj.vars.contains x = true ↔ (jpPre JK ps b).live x)
    : JInv { ctx with jpLiveVarMap := ctx.jpLiveVarMap.insert j Lj } K
      (fun _ => False)
      (JK.set j (jpPre JK ps b))
      (fun i => if i = j then some (jpInfo K ps Lj ctx.derivedValMap) else J i)
      (fun i => if i == j then ps else jpp i) := by
  intro i
  by_cases hij : i = j
  · subst hij
    simp only [JPreCtx.set, ite_true]
    refine ⟨
      K,
      Lj,
      ctx.derivedValMap,
      by simp [FVarIdMap.get?_insert],
      rfl,
      by simp [jpPre],
      hlive,
      hK,
      fun z i hz => ⟨i, hz, rfl, Iff.rfl, .inl rfl, .inr rfl⟩,
      hbf.jl,
      fun _ _ => rfl,
      fun _ h => h.elim,
      hbf.borrowable,
      hbf.uc
    ⟩
  · have := hJ i
    simp only [JPreCtx.set, hij, ite_false]
    split
    · rename_i hi; simp only [hi] at this; exact this
    · rename_i jp hi
      simp only [hi] at this
      obtain ⟨Kj, Lj', Dj, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11⟩ := this
      exact ⟨
        Kj,
        Lj',
        Dj,
        by simp [FVarIdMap.get?_insert, hij, h1],
        h2,
        by simpa [beq_iff_eq, hij] using h3,
        h4,
        h5,
        h6,
        h7,
        h8,
        fun _ h => h.elim,
        h10,
        h11
      ⟩

end

/-! ## Clearing a parameter's backing list in `RcTyped` -/

section ClearBack

private def clearMode : Mode → Mode
  | .obj n e (some _) => .obj n e (some [])
  | m => m

private def clearInfo (i : Sem.VarInfo) : Sem.VarInfo :=
  { i with mode := clearMode i.mode }

def clearBackCtx (pId : FVarId) (Γ : RcCtx) : RcCtx := fun x =>
  if x = pId then (Γ x).map clearInfo else Γ x

def clearBackJInfo (pId : FVarId) (ji : JInfo) : JInfo :=
  { ji with ctx := clearBackCtx pId ji.ctx }

def clearBackJCtx (pId : FVarId) (J : RcJCtx) : RcJCtx := fun j =>
  (J j).map (clearBackJInfo pId)

theorem clearBackJCtx_eq_self {pId : FVarId} {J : RcJCtx}
    (h : ∀ j ji, J j = some ji → ji.ctx pId = none) : clearBackJCtx pId J = J := by
  funext j
  unfold clearBackJCtx
  cases hj : J j with
  | none => rfl
  | some ji =>
    simp only [Option.map_some, Option.some.injEq]
    cases ji with
    | mk params ctx backs =>
      simp only [clearBackJInfo, JInfo.mk.injEq, true_and, and_true]
      funext x
      unfold clearBackCtx
      by_cases hx : x = pId
      · subst hx
        have hnone : ctx x = none := h j ⟨params, ctx, backs⟩ hj
        simp [hnone]
      · simp [hx]

private theorem clearInfo_isLive {i : Sem.VarInfo} : (clearInfo i).IsLive ↔ i.IsLive := by
  rcases i with ⟨m, ty, c⟩
  cases m with
  | obj n e b => cases b <;> simp [clearInfo, clearMode, Sem.VarInfo.IsLive]
  | _ => simp [clearInfo, clearMode, Sem.VarInfo.IsLive]

private theorem clearInfo_isRef {i : Sem.VarInfo} : (clearInfo i).IsRef ↔ i.IsRef := by
  rcases i with ⟨m, ty, c⟩
  cases m with
  | obj n e b => cases b <;> simp [clearInfo, clearMode, Sem.VarInfo.IsRef]
  | _ => simp [clearInfo, clearMode, Sem.VarInfo.IsRef]

private theorem clearInfo_isExcl {i : Sem.VarInfo} : (clearInfo i).IsExcl ↔ i.IsExcl := by
  rcases i with ⟨m, ty, c⟩
  cases m with
  | obj n e b =>
    cases b <;> simp [clearInfo, clearMode, Sem.VarInfo.IsExcl]
  | _ => simp [clearInfo, clearMode, Sem.VarInfo.IsExcl]

private theorem clearInfo_nonPtr {i : Sem.VarInfo} : (clearInfo i).NonPtr ↔ i.NonPtr := by
  rcases i with ⟨m, ty, c⟩
  cases m with
  | obj n e b => cases b <;> simp [clearInfo, clearMode, Sem.VarInfo.NonPtr]
  | _ => simp [clearInfo, clearMode, Sem.VarInfo.NonPtr]

private theorem clearInfo_isObj {i : Sem.VarInfo} : (clearInfo i).IsObj ↔ i.IsObj := by
  simp [clearInfo, Sem.VarInfo.IsObj]

private theorem clearInfo_isPtr {i : Sem.VarInfo} : (clearInfo i).IsPtr ↔ i.IsPtr := by
  simp [clearInfo, Sem.VarInfo.IsPtr]

private theorem clearInfo_excludes {i : Sem.VarInfo} {info : CtorInfo}
    : (clearInfo i).Excludes info ↔ i.Excludes info := by
  rcases i with ⟨m, ty, c⟩
  cases m with
  | obj n e b => cases b <;> simp [clearInfo, clearMode, Sem.VarInfo.Excludes]
  | _ => simp [clearInfo, clearMode, Sem.VarInfo.Excludes]

private theorem clearBack_set_ne {pId y : FVarId} (hne : y ≠ pId) (Γ : RcCtx)
    (v : Option Sem.VarInfo)
    : clearBackCtx pId (Γ.set y v) = (clearBackCtx pId Γ).set y v := by
  funext x
  unfold clearBackCtx RcCtx.set
  by_cases hxy : x = y
  · subst hxy; simp [hne]
  · simp [hxy]

private theorem clearBack_set_none (pId y : FVarId) (Γ : RcCtx)
    : clearBackCtx pId (Γ.set y none) = (clearBackCtx pId Γ).set y none := by
  funext x
  unfold clearBackCtx RcCtx.set
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

private theorem clearBack_bind_ne {pId x : FVarId} (hne : x ≠ pId) (Γ : RcCtx) (ty : Expr)
    (m : Mode) (c : Option CtorInfo)
    : clearBackCtx pId (Γ.bind x ty m c) = (clearBackCtx pId Γ).bind x ty m c :=
  clearBack_set_ne hne Γ _

private theorem clearBack_unexcl (pId : FVarId) (Γ : RcCtx)
    : clearBackCtx pId Γ.unexcl = (clearBackCtx pId Γ).unexcl := by
  funext x
  unfold clearBackCtx RcCtx.unexcl
  by_cases hx : x = pId
  · subst hx
    simp only [ite_true]
    cases Γ x with
    | none => rfl
    | some i =>
      rcases i with ⟨m, ty, c⟩
      cases m with
      | obj n e b => cases b <;> rfl
      | _ => rfl
  · simp [hx]

private theorem clearBack_refine (pId d : FVarId) (info : CtorInfo) (Γ : RcCtx)
    : clearBackCtx pId (Γ.refine d info) = (clearBackCtx pId Γ).refine d info := by
  unfold RcCtx.refine
  by_cases hdp : d = pId
  · subst hdp
    cases hd : Γ d with
    | none => simp [clearBackCtx, hd]
    | some i =>
      rcases i with ⟨m, ty, c⟩
      have hd' : clearBackCtx d Γ d = some (clearInfo ⟨m, ty, c⟩) := by
        simp [clearBackCtx, hd]
      rw [hd']
      cases m with
      | nonref => rfl
      | obj n e b =>
        funext x
        cases b <;> cases info.isRef <;>
          (unfold clearBackCtx RcCtx.set; by_cases hx : x = d <;> simp [hx, clearInfo, clearMode])
      | persistent =>
        funext x
        cases info.isRef <;>
          (unfold clearBackCtx RcCtx.set; by_cases hx : x = d <;> simp [hx, clearInfo, clearMode])
      | token =>
        funext x
        cases info.isRef <;>
          (unfold clearBackCtx RcCtx.set; by_cases hx : x = d <;> simp [hx, clearInfo, clearMode])
  · have hd' : clearBackCtx pId Γ d = Γ d := by simp [clearBackCtx, hdp]
    rw [hd']
    cases hd : Γ d with
    | none => rfl
    | some i =>
      rcases i with ⟨m, ty, c⟩
      cases m with
      | nonref => rfl
      | _ => exact clearBack_set_ne hdp Γ _

private theorem clearBack_consumeN {pId y : FVarId} {k : Nat} {Γ Γ₁ : RcCtx}
    (h : Γ.consumeN y k = some Γ₁)
    : (clearBackCtx pId Γ).consumeN y k = some (clearBackCtx pId Γ₁) := by
  unfold RcCtx.consumeN at h ⊢
  by_cases hyp : y = pId
  · subst hyp
    cases hy : Γ y with
    | none => simp [hy] at h
    | some i =>
      have hy' : clearBackCtx y Γ y = some (clearInfo i) := by simp [clearBackCtx, hy]
      rw [hy] at h; rw [hy']
      rcases i with ⟨m, ty, c⟩
      cases m with
      | nonref | persistent => cases h; rfl
      | token => simp at h
      | obj n e b =>
        cases b with
        | none =>
          simp only [clearInfo, clearMode] at *
          split at h
          · rename_i hle
            cases h
            simp only [hle, ↓reduceIte, Option.some.injEq]
            funext x
            unfold clearBackCtx RcCtx.set
            by_cases hx : x = y
            · subst hx
              simp only [ite_true]
              unfold Mode.obj?
              split <;> rfl
            · simp [hx]
          · cases h
        | some ps =>
          simp only [clearInfo, clearMode] at *
          split at h
          · rename_i hle
            cases h
            simp only [hle, ↓reduceIte, Option.some.injEq]
            funext x
            unfold clearBackCtx RcCtx.set
            by_cases hx : x = y
            · subst hx
              simp only [Mode.obj?, reduceCtorEq, and_false, ↓reduceIte, Option.map_some]
              rfl
            · simp [hx]
          · cases h
  · have hy' : clearBackCtx pId Γ y = Γ y := by simp [clearBackCtx, hyp]
    rw [hy']
    cases hy : Γ y with
    | none => simp [hy] at h
    | some i =>
      rw [hy] at h
      rcases i with ⟨m, ty, c⟩
      cases m with
      | nonref | persistent => cases h; rfl
      | token => simp at h
      | obj n e b =>
        dsimp only at h ⊢
        split at h
        · rename_i hle
          cases h
          simp [hle, clearBack_set_ne hyp]
        · cases h

private theorem clearBack_consume {pId y : FVarId} {Γ Γ₁ : RcCtx}
    (h : Γ.consume y = some Γ₁) : (clearBackCtx pId Γ).consume y = some (clearBackCtx pId Γ₁) :=
  clearBack_consumeN h

private theorem clearBack_consumeArg {pId : FVarId} {a : Arg .impure} {Γ Γ₁ : RcCtx}
    (h : Γ.consumeArg a = some Γ₁) : (clearBackCtx pId Γ).consumeArg a = some (clearBackCtx pId Γ₁) := by
  cases a with
  | fvar y => exact clearBack_consume h
  | _ => cases h; rfl

private theorem clearBack_consumeArgs {pId : FVarId}
    : ∀ {as : List (Arg .impure)} {Γ Γ₁ : RcCtx},
      Γ.consumeArgs as = some Γ₁ → (clearBackCtx pId Γ).consumeArgs as = some (clearBackCtx pId Γ₁)
  | [], _, _, h => by cases h; rfl
  | a :: as, Γ, Γ₁, h => by
    simp only [RcCtx.consumeArgs] at h ⊢
    cases h1 : Γ.consumeArg a with
    | none => simp [h1] at h
    | some Γ₀ =>
      simp only [h1] at h
      rw [clearBack_consumeArg h1]
      exact clearBack_consumeArgs h

private theorem clearBack_consumeArgsWith {pId : FVarId}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {Γ Γ₁ : RcCtx},
      Γ.consumeArgsWith ps as = some Γ₁
        → (clearBackCtx pId Γ).consumeArgsWith ps as = some (clearBackCtx pId Γ₁)
  | [], _, _, _, h => by cases h; rfl
  | _ :: _, [], _, _, h => by cases h; rfl
  | p :: ps, a :: as, Γ, Γ₁, h => by
    simp only [RcCtx.consumeArgsWith] at h ⊢
    by_cases hpb : p.borrow = true
    · simp only [hpb, ↓reduceIte] at h ⊢
      exact clearBack_consumeArgsWith h
    · simp only [hpb] at h ⊢
      cases h1 : Γ.consumeArg a with
      | none => simp [h1] at h
      | some Γ₀ =>
        simp only [h1] at h
        rw [clearBack_consumeArg h1]
        exact clearBack_consumeArgsWith h

private theorem clearBack_dropsTo {pId : FVarId} {Γ Γ' : RcCtx} (h : Γ.DropsTo Γ')
    : (clearBackCtx pId Γ).DropsTo (clearBackCtx pId Γ') := by
  intro x
  have hx := h x
  unfold clearBackCtx
  by_cases hxp : x = pId
  · subst hxp
    simp only [ite_true]
    cases h1 : Γ x with
    | none =>
      rw [h1] at hx
      cases h2 : Γ' x <;> simp_all
    | some i =>
      rw [h1] at hx
      cases h2 : Γ' x with
      | none =>
        rw [h2] at hx
        rcases i with ⟨m, ty, c⟩
        cases m with
        | obj n e b => cases b <;> simpa [clearInfo, clearMode] using hx
        | _ => simp [clearInfo, clearMode] at hx ⊢
      | some i' =>
        rw [h2] at hx
        rcases i with ⟨m, ty, c⟩
        rcases i' with ⟨m', ty', c'⟩
        obtain ⟨hty, hc, hm⟩ := hx
        refine ⟨hty, hc, ?_⟩
        cases m <;> cases m'
        all_goals first
          | exact hm.elim
          | exact trivial
          | (rename_i n e b n' e' b'; cases b <;> cases b' <;>
              simp only [clearInfo, clearMode] at hm ⊢ <;> grind)
          | (rename_i n' e' b'; cases b' <;> simp only [clearInfo, clearMode] at hm ⊢ <;> grind)
          | exact hm
  · simp [hxp, hx]

private theorem clearBack_wf {pId : FVarId} {Γ : RcCtx} (h : Γ.WF) : (clearBackCtx pId Γ).WF := by
  intro x i n e ps hx hm q hq
  unfold clearBackCtx at hx
  by_cases hxp : x = pId
  · subst hxp
    simp only [ite_true, Option.map_eq_some_iff] at hx
    obtain ⟨i₀, hi₀, rfl⟩ := hx
    rcases i₀ with ⟨m₀, ty₀, c₀⟩
    cases m₀ with
    | obj n₀ e₀ b₀ =>
      cases b₀ with
      | none => simp [clearInfo, clearMode] at hm
      | some ps₀ =>
        simp only [clearInfo, clearMode, Mode.obj.injEq, Option.some.injEq] at hm
        rw [← hm.2.2] at hq
        cases hq
    | _ => simp [clearInfo, clearMode] at hm
  · simp only [hxp, ite_false] at hx
    obtain ⟨j, hj, hjl, hni⟩ := h x i n e ps hx hm q hq
    by_cases hqp : q = pId
    · subst hqp
      exact ⟨clearInfo j, by simp [clearBackCtx, hj], clearInfo_isLive.2 hjl, hni⟩
    · exact ⟨j, by simp [clearBackCtx, hqp, hj], hjl, hni⟩

private theorem clearBack_noOwned {pId : FVarId} {Γ : RcCtx} (h : Γ.NoOwned)
    : (clearBackCtx pId Γ).NoOwned := by
  intro x i hx
  unfold clearBackCtx at hx
  by_cases hxp : x = pId
  · subst hxp
    simp only [ite_true, Option.map_eq_some_iff] at hx
    obtain ⟨i₀, hi₀, rfl⟩ := hx
    have h0 := h x i₀ hi₀
    rcases i₀ with ⟨m₀, ty₀, c₀⟩
    cases m₀ with
    | obj n₀ e₀ b₀ => cases b₀ <;> simpa [clearInfo, clearMode] using h0
    | _ => simp [clearInfo, clearMode] at h0 ⊢
  · simp only [hxp, ite_false] at hx
    exact h x i hx

private theorem clearBack_backedBy {pId : FVarId} {Γ : RcCtx} {ps : List FVarId} {x : FVarId}
    (h : Γ.BackedBy ps x) : (clearBackCtx pId Γ).BackedBy ps x := by
  induction h with
  | mem hm => exact .mem hm
  | @nonref y i hx hm =>
    by_cases hxp : y = pId
    · subst hxp
      exact .nonref (i := clearInfo i) (by simp [clearBackCtx, hx]) (by simp [clearInfo, hm, clearMode])
    · exact .nonref (by simp [clearBackCtx, hxp, hx]) hm
  | @persistent y i hx hm =>
    by_cases hxp : y = pId
    · subst hxp
      exact .persistent (i := clearInfo i) (by simp [clearBackCtx, hx]) (by simp [clearInfo, hm, clearMode])
    · exact .persistent (by simp [clearBackCtx, hxp, hx]) hm
  | @obj y i n e _ hx hm _ ih =>
    by_cases hxp : y = pId
    · subst hxp
      exact .obj (i := clearInfo i) (n := n) (e := e) (qs := []) (by simp [clearBackCtx, hx])
        (by simp [clearInfo, hm, clearMode]) (fun q hq => by cases hq)
    · exact .obj (by simp [clearBackCtx, hxp, hx]) hm ih

private theorem clearBack_live {pId x : FVarId} {Γ : RcCtx} (h : Γ.Live x)
    : (clearBackCtx pId Γ).Live x := by
  obtain ⟨i, hi, hl⟩ := h
  by_cases hxp : x = pId
  · subst hxp; exact ⟨clearInfo i, by simp [clearBackCtx, hi], clearInfo_isLive.2 hl⟩
  · exact ⟨i, by simp [clearBackCtx, hxp, hi], hl⟩

private theorem clearBack_argLive {pId : FVarId} {a : Arg .impure} {Γ : RcCtx} (h : Γ.ArgLive a)
    : (clearBackCtx pId Γ).ArgLive a := by
  cases a with
  | fvar y => exact clearBack_live h
  | _ => trivial

private theorem clearBack_argObj {pId : FVarId} {a : Arg .impure} {Γ : RcCtx} (h : Γ.ArgObj a)
    : (clearBackCtx pId Γ).ArgObj a := by
  cases a with
  | fvar y =>
    obtain ⟨i, hi, ho⟩ := h
    by_cases hyp : y = pId
    · subst hyp; exact ⟨clearInfo i, by simp [clearBackCtx, hi], clearInfo_isObj.2 ho⟩
    · exact ⟨i, by simp [clearBackCtx, hyp, hi], ho⟩
  | _ => trivial

private theorem clearBack_argsFit {pId : FVarId} {Γ : RcCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      ArgsFit Γ ps as → ArgsFit (clearBackCtx pId Γ) ps as
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | p :: ps, a :: as, ⟨h1, h2⟩ => by
    refine ⟨?_, clearBack_argsFit h2⟩
    cases a with
    | fvar y =>
      obtain ⟨i, hi, ho, hg⟩ := h1
      by_cases hyp : y = pId
      · subst hyp; exact ⟨clearInfo i, by simp [clearBackCtx, hi], ho, hg⟩
      · exact ⟨i, by simp [clearBackCtx, hyp, hi], ho, hg⟩
    | _ => exact h1

private theorem clearBack_borrowArgsLive {pId : FVarId} {Γ : RcCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsLive Γ ps as → BorrowArgsLive (clearBackCtx pId Γ) ps as
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ =>
    ⟨fun hb => clearBack_argLive (h1 hb), clearBack_borrowArgsLive h2⟩

private theorem clearBack_borrowArgsBacked {pId : FVarId} {Γ : RcCtx} {backs : FVarId → List FVarId}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsBacked Γ backs ps as → BorrowArgsBacked (clearBackCtx pId Γ) backs ps as
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | p :: ps, a :: as, ⟨h1, h2⟩ => by
    refine ⟨fun hb => ?_, clearBack_borrowArgsBacked h2⟩
    have := h1 hb
    cases a with
    | fvar y => exact clearBack_backedBy this
    | _ => trivial

private theorem clearBack_nonPtr {pId y : FVarId} {Γ : RcCtx} (h : Γ.NonPtr y)
    : (clearBackCtx pId Γ).NonPtr y := by
  obtain ⟨j, hj, hnp⟩ := h
  by_cases hyp : y = pId
  · subst hyp; exact ⟨clearInfo j, by simp [clearBackCtx, hj], clearInfo_nonPtr.2 hnp⟩
  · exact ⟨j, by simp [clearBackCtx, hyp, hj], hnp⟩

private theorem clearBack_bindParams {pId : FVarId} {backs : FVarId → List FVarId}
    : ∀ {ps : List (Param .impure)} {Γ : RcCtx},
      pId ∉ ps.map (·.fvarId)
        → clearBackCtx pId (Γ.bindParams backs ps) = (clearBackCtx pId Γ).bindParams backs ps
  | [], _, _ => rfl
  | p :: ps, Γ, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [RcCtx.bindParams, RcCtx.bindParams, clearBack_bindParams h.2,
      clearBack_bind_ne (Ne.symm h.1)]

private theorem clearBack_some {pId y : FVarId} {Γ : RcCtx} {j : Sem.VarInfo} (h : Γ y = some j)
    : ∃ j', clearBackCtx pId Γ y = some j'
      ∧ j'.ty = j.ty ∧ j'.ctor? = j.ctor?
      ∧ (j'.IsLive ↔ j.IsLive) ∧ (j'.IsRef ↔ j.IsRef) ∧ (j'.IsExcl ↔ j.IsExcl)
      ∧ (j'.NonPtr ↔ j.NonPtr) ∧ (j'.IsObj ↔ j.IsObj) ∧ (j'.IsPtr ↔ j.IsPtr)
      ∧ (j'.mode = .nonref ↔ j.mode = .nonref)
      ∧ (j'.mode = .persistent ↔ j.mode = .persistent)
      ∧ (j'.mode = .token ↔ j.mode = .token) := by
  by_cases hyp : y = pId
  · subst hyp
    refine ⟨clearInfo j, by simp [clearBackCtx, h], rfl, rfl, clearInfo_isLive, clearInfo_isRef,
      clearInfo_isExcl, clearInfo_nonPtr, clearInfo_isObj, clearInfo_isPtr, ?_, ?_, ?_⟩
    all_goals rcases j with ⟨m, ty, c⟩; cases m with
      | obj n e b => cases b <;> simp [clearInfo, clearMode]
      | _ => simp [clearInfo, clearMode]
  · exact ⟨j, by simp [clearBackCtx, hyp, h], rfl, rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl,
      Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

private theorem letTyped_clearBack {S : Sigs} {pId x : FVarId} {ty : Expr}
    {v : LetValue .impure} {Γ Γ' : RcCtx}
    (hne : x ≠ pId) (h : LetTyped S Γ x ty v Γ')
    : LetTyped S (clearBackCtx pId Γ) x ty v (clearBackCtx pId Γ') := by
  cases h with
  | lit hs => rw [clearBack_bind_ne hne]; exact .lit hs
  | erased ho => rw [clearBack_bind_ne hne]; exact .erased ho
  | ctor ho ha hc hsz hcon =>
    rw [clearBack_bind_ne hne]
    exact .ctor ho (fun a ha' => clearBack_argObj (ha a ha')) hc hsz (clearBack_consumeArgs hcon)
  | oproj ho hy hr =>
    obtain ⟨j', hj', -, -, -, hrf, -⟩ := clearBack_some (pId := pId) hy
    rw [clearBack_bind_ne hne]
    exact .oproj ho hj' (hrf.2 hr)
  | uproj hs hy hr =>
    obtain ⟨j', hj', -, -, -, hrf, -, hnp, -⟩ := clearBack_some (pId := pId) hy
    rw [clearBack_bind_ne hne]
    exact .uproj hs hj' (hr.imp hrf.2 hnp.2)
  | sproj hs hy hr =>
    obtain ⟨j', hj', -, -, -, hrf, -, hnp, -⟩ := clearBack_some (pId := pId) hy
    rw [clearBack_bind_ne hne]
    exact .sproj hs hj' (hr.imp hrf.2 hnp.2)
  | unbox hs hy hl ho =>
    obtain ⟨j', hj', -, -, hlv, -, -, -, hob, -⟩ := clearBack_some (pId := pId) hy
    rw [clearBack_bind_ne hne]
    exact .unbox hs hj' (hlv.2 hl) (hob.2 ho)
  | box ho hno hy hl hty =>
    obtain ⟨j', hj', hty', -, hlv, -⟩ := clearBack_some (pId := pId) hy
    rw [clearBack_bind_ne hne]
    exact .box ho hno hj' (hlv.2 hl) (hty'.trans hty)
  | const hr ho hg =>
    rw [clearBack_bind_ne hne, clearBack_unexcl]
    exact .const hr ho hg
  | fap hne' hbd hps hrt ho hg hsz hfit hcon hwf hbal =>
    rw [clearBack_bind_ne hne, clearBack_unexcl]
    exact .fap hne' hbd hps hrt ho hg hsz (clearBack_argsFit hfit)
      (clearBack_consumeArgsWith hcon) (clearBack_wf hwf) (clearBack_borrowArgsLive hbal)
  | fapDerived hne' hbd hps hrt ho hg hsz hfit hcon hwf hbal hq1 hq2 =>
    rw [clearBack_bind_ne hne, clearBack_unexcl]
    refine .fapDerived hne' hbd hps hrt ho hg hsz (clearBack_argsFit hfit)
      (clearBack_consumeArgsWith hcon) (clearBack_wf hwf) (clearBack_borrowArgsLive hbal)
      (fun q hq => ?_) (fun i hi q ha => ?_)
    · obtain ⟨i, hi, ha, j, hj, hrf⟩ := hq1 q hq
      obtain ⟨j', hj', -, -, -, hrf', -⟩ := clearBack_some (pId := pId) hj
      exact ⟨i, hi, ha, j', hj', hrf'.2 hrf⟩
    · rcases hq2 i hi q ha with hq | ⟨j, hj, hnr⟩
      · exact .inl hq
      · obtain ⟨j', hj', -, -, -, -, -, -, -, -, hnr', -⟩ := clearBack_some (pId := pId) hj
        exact .inr ⟨j', hj', hnr'.2 hnr⟩
  | pap ho hbc ha hcon =>
    rw [clearBack_bind_ne hne]
    exact .pap ho hbc (fun a ha' => clearBack_argObj (ha a ha')) (clearBack_consumeArgs hcon)
  | ap ho hf ha hcf hca hwf =>
    obtain ⟨i, hi, hio⟩ := hf
    obtain ⟨i', hi', -, -, -, -, -, -, hio', -⟩ := clearBack_some (pId := pId) hi
    rw [clearBack_bind_ne hne, clearBack_unexcl]
    exact .ap ho ⟨i', hi', hio'.2 hio⟩ (fun a ha' => clearBack_argObj (ha a ha'))
      (clearBack_consume hcf) (clearBack_consumeArgs hca) (clearBack_wf hwf)
  | @reset _ y _ i m e b _ hpr hy hm hcon =>
    rw [clearBack_bind_ne hne]
    by_cases hyp : y = pId
    · subst hyp
      refine .reset (i := clearInfo i) (m := m) (e := e) (b := b.map fun _ => [])
        hpr (by simp [clearBackCtx, hy]) ?_ (clearBack_consume hcon)
      simp only [clearInfo, hm, clearMode]
      cases b <;> rfl
    · exact .reset hpr (by simp [clearBackCtx, hyp, hy]) hm (clearBack_consume hcon)
  | reuse ho hy hm hr hc hsz ha hcon =>
    obtain ⟨i', hi', -, -, -, -, -, -, -, -, -, -, htok⟩ := clearBack_some (pId := pId) hy
    rw [clearBack_bind_ne hne]
    refine .reuse ho hi' (htok.2 hm) hr hc hsz (fun a ha' => clearBack_argObj (ha a ha')) ?_
    rw [← clearBack_set_none]
    exact clearBack_consumeArgs hcon

mutual

def Code.NotValBinder (pId : FVarId) : Code .impure → Prop
  | .let decl k => decl.fvarId ≠ pId ∧ Code.NotValBinder pId k
  | .letValues ps _ _ k _ => pId ∉ ps.toList.map (·.fvarId) ∧ Code.NotValBinder pId k
  | .jp ⟨_, _, ps, _, b⟩ k =>
      pId ∉ ps.toList.map (·.fvarId) ∧ Code.NotValBinder pId b ∧ Code.NotValBinder pId k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.NotValBinder pId alts
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => Code.NotValBinder pId k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.NotValBinder (pId : FVarId) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
      Code.NotValBinder pId k ∧ Alts.NotValBinder pId alts

end

private theorem Alts.notValBinder_mem {pId : FVarId}
    : ∀ {alts : List (Alt .impure)} {a : Alt .impure},
      Alts.NotValBinder pId alts → a ∈ alts → Code.NotValBinder pId a.getCode
  | [], _, _, ha => by cases ha
  | b :: alts, a, h, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> exact h.1
    · cases b <;> exact Alts.notValBinder_mem h.2 ha'

theorem Code.RcPre.notValBinder {S : Sigs} {R : FVarId → Prop} {retTy : Expr}
    {rl? : Option ResultLayout} {pId : FVarId}
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure},
      (K pId).isSome → Code.RcPre S R retTy rl? JK K E c → Code.NotValBinder pId c
  | JK, K, E, .let decl k, hp, hpre => by
    have hne : decl.fvarId ≠ pId := fun e => by subst e; simp [hpre.1] at hp
    have hp' : (K.bind decl.fvarId decl.type (LetValue.rcKind decl.value) (LetValue.ctor? decl.value)
        (LetValue.Unowned R K decl.fvarId decl.value) pId).isSome := by
      rw [KCtx.bind_ne _ _ _ _ _ (Ne.symm hne)]; exact hp
    exact ⟨hne, Code.RcPre.notValBinder hp' hpre.2.2.2.2⟩
  | JK, K, E, .letValues ps _ _ k _, hp, hpre => by
    obtain ⟨hfr, -, -, -, -, -, hk⟩ := hpre
    have hnp : pId ∉ ps.toList.map (·.fvarId) := fun hm => by
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
      rw [← hqe, (hfr q hq).1] at hp; cases hp
    have hp' : (K.bindParams ps.toList pId).isSome := by
      rw [KCtx.bindParams_not_mem hnp]; exact hp
    exact ⟨hnp, Code.RcPre.notValBinder hp' hk⟩
  | JK, K, E, .jp ⟨j, bn, ps, ty, b⟩ k, hp, hpre => by
    obtain ⟨-, hfr, -, -, hpb, hpk⟩ := hpre
    have hnp : pId ∉ ps.toList.map (·.fvarId) := fun hm => by
      obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
      rw [← hqe, hfr q hq] at hp; cases hp
    have hp' : (K.bindParams ps.toList pId).isSome := by
      rw [KCtx.bindParams_not_mem hnp]; exact hp
    exact ⟨hnp, Code.RcPre.notValBinder hp' hpb, Code.RcPre.notValBinder hp hpk⟩
  | JK, K, E, .cases ⟨tn, rt, d, ⟨alts⟩⟩, hp, hpre => by
    obtain ⟨-, i, hd, -, -, halts, -⟩ := hpre
    have key : ∀ l : List (Alt .impure),
        (∀ a ∈ l, sizeOf a.getCode < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩)) →
        Alts.RcPre S R retTy rl? JK K E d i l → Alts.NotValBinder pId l := by
      intro l hlt hl
      induction l with
      | nil => trivial
      | cons a l ih =>
        have hlt_a := hlt a (.head _)
        have ih' := ih (fun b hb => hlt b (.tail _ hb)) (by cases a <;> first | exact hl.2 | exact hl.elim)
        match a, hl, hlt_a with
        | .ctorAlt info body h, hl, hlt_a =>
          have : sizeOf body < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt_a
          have hp' : (K.refine d info pId).isSome := by
            rwa [Option.isSome_iff_ne_none, ne_eq, KCtx.refine_none, ← ne_eq, ← Option.isSome_iff_ne_none]
          exact ⟨Code.RcPre.notValBinder hp' hl.1, ih'⟩
        | .default body, hl, hlt_a =>
          have : sizeOf body < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt_a
          exact ⟨Code.RcPre.notValBinder hp hl.1, ih'⟩
        | .alt .., hl, _ => exact hl.elim
    exact key alts (fun a ha => Sem.sizeOf_lt_cases (Array.mem_toList_iff.1 ha)) halts
  | _, _, _, .uset _ _ _ k _, hp, hpre =>
    show Code.NotValBinder pId k from Code.RcPre.notValBinder hp hpre.2.2.2.2
  | _, _, _, .sset _ _ _ _ _ k _, hp, hpre =>
    show Code.NotValBinder pId k from Code.RcPre.notValBinder hp hpre.2.2.2.2.2
  | _, _, _, .jmp .., _, _ | _, _, _, .return .., _, _ | _, _, _, .returnValues .., _, _
  | _, _, _, .unreach .., _, _ => trivial
  | _, _, _, .oset .., _, hpre | _, _, _, .setTag .., _, hpre | _, _, _, .inc .., _, hpre
  | _, _, _, .dec .., _, hpre | _, _, _, .del .., _, hpre | _, _, _, .fun .., _, hpre => hpre.elim
termination_by _ _ _ c _ _ => sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

theorem Code.RcIns.notValBinder {pId : FVarId} {c c' : Code .impure} (h : Code.RcIns c c')
    : Code.NotValBinder pId c → Code.NotValBinder pId c' := by
  induction h using
    Code.RcIns.rec (motive_2 := fun as as' _ => Alts.NotValBinder pId as → Alts.NotValBinder pId as')
  case jp hids _ _ _ ihb ihk =>
    rintro ⟨hnp, hb, hk⟩
    exact ⟨by rwa [hids], ihb hb, ihk hk⟩
  all_goals grind [Code.NotValBinder, Alts.NotValBinder, Alt.getCode]

theorem rcTyped_clearBack {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {pId : FVarId}
    {J : RcJCtx} {Γ : RcCtx} {c : Code .impure}
    (h : RcTyped S retTy rl? J Γ c) (hnb : Code.NotValBinder pId c)
    : RcTyped S retTy rl? (clearBackJCtx pId J) (clearBackCtx pId Γ) c := by
  induction h with
  | weaken hd hwf _ ih =>
    exact .weaken (clearBack_dropsTo hd) (clearBack_wf hwf) (ih hnb)
  | @let_ _ _ decl _ _ _ hx hl hd hwf _ ih =>
    have hne : decl.fvarId ≠ pId := hnb.1
    exact .let_ (by simp [clearBackCtx, hne, hx]) (letTyped_clearBack hne hl)
      (clearBack_dropsTo hd) (clearBack_wf hwf) (ih hnb.2)
  | deadEnd hde =>
    exact .deadEnd (hde.mono fun _ hy => clearBack_nonPtr hy)
  | @letValues _ _ ps _ _ _ _ rl fps _ _ hfr hnd hrl hpos hts hne hbd hfps hsz hfit hcon hwf
      hbal hd hwf2 _ ih =>
    obtain ⟨hnp, hnk⟩ := hnb
    refine .letValues
      (fun p hp => by
        have hne' : p.fvarId ≠ pId := fun e => hnp (e ▸ List.mem_map_of_mem hp)
        exact ⟨by simp [clearBackCtx, hne', (hfr p hp).1], (hfr p hp).2⟩)
      hnd hrl hpos hts hne hbd hfps hsz
      (clearBack_argsFit hfit) (clearBack_consumeArgsWith hcon)
      (clearBack_wf hwf) (clearBack_borrowArgsLive hbal)
      (by
        rw [← clearBack_unexcl, ← clearBack_bindParams hnp]
        exact clearBack_dropsTo hd)
      (clearBack_wf hwf2) (ih hnk)
  | @deadEndLetValues _ _ _ _ _ _ _ _ _ _ a hfps hpi hpty has hnp =>
    refine .deadEndLetValues hfps hpi hpty has ?_
    cases a with
    | fvar x => exact clearBack_nonPtr hnp
    | _ => trivial
  | @jp J' _ decl _ ji hjn hps hdom htok hct hwf hfr hbacks _ _ ihb ihk =>
    rcases decl with ⟨j, bn, ps, ty, b⟩
    obtain ⟨hnp, hnb', hnk⟩ := hnb
    refine .jp (clearBackJInfo pId ji)
      (by simp [clearBackJCtx, hjn])
      hps
      (fun y hy => by
        by_cases hyp : y = pId
        · subst hyp; simp [clearBackJInfo, clearBackCtx] at hy ⊢; exact hdom y hy
        · simp [clearBackJInfo, clearBackCtx, hyp] at hy ⊢; exact hdom y hy)
      (fun y i i' hi hi' => by
        by_cases hyp : y = pId
        · subst hyp
          simp only [clearBackJInfo, clearBackCtx, ite_true, Option.map_eq_some_iff] at hi hi'
          obtain ⟨i0, hi0, rfl⟩ := hi
          obtain ⟨i0', hi0', rfl⟩ := hi'
          obtain ⟨j1, hj1, -, -, -, -, -, -, -, -, -, -, ht1⟩ := clearBack_some (pId := y) hi0
          obtain ⟨j2, hj2, -, -, -, -, -, -, -, -, -, -, ht2⟩ := clearBack_some (pId := y) hi0'
          simp only [clearBackCtx, hi0, hi0', Option.map_some] at hj1 hj2
          cases hj1; cases hj2
          exact (ht1.trans (htok y i0 i0' hi0 hi0')).trans ht2.symm
        · simp only [clearBackJInfo, clearBackCtx, hyp, ite_false] at hi hi'
          exact htok y i i' hi hi')
      (fun y i i' hi hi' => by
        by_cases hyp : y = pId
        · subst hyp
          simp only [clearBackJInfo, clearBackCtx, ite_true, Option.map_eq_some_iff] at hi hi'
          obtain ⟨i0, hi0, rfl⟩ := hi
          obtain ⟨i0', hi0', rfl⟩ := hi'
          exact hct y i0 i0' hi0 hi0'
        · simp only [clearBackJInfo, clearBackCtx, hyp, ite_false] at hi hi'
          exact hct y i i' hi hi')
      (clearBack_wf hwf)
      (fun p hp => by
        have hne : p.fvarId ≠ pId := fun e => hnp (e ▸ List.mem_map_of_mem hp)
        simp [clearBackJInfo, clearBackCtx, hne, hfr p hp])
      (fun p hp hpb q hq => by
        obtain ⟨j, hj, hrf, hne⟩ := hbacks p hp hpb q hq
        obtain ⟨j', hj', -, -, -, hrf', hex', -⟩ := clearBack_some (pId := pId) hj
        exact ⟨j', hj', hrf'.2 hrf, fun h => hne (hex'.1 h)⟩)
      (by
        dsimp only [clearBackJInfo, FunDecl.params, FunDecl.value]
        rw [← clearBack_bindParams hnp]
        exact ihb hnb')
      (by
        have hJeq : (fun i => if i = (FunDecl.mk j bn ps ty b).fvarId then some (clearBackJInfo pId ji)
            else clearBackJCtx pId J' i)
            = clearBackJCtx pId (fun i => if i = (FunDecl.mk j bn ps ty b).fvarId then some ji else J' i) := by
          funext i; unfold clearBackJCtx
          by_cases hi : i = (FunDecl.mk j bn ps ty b).fvarId <;> simp [hi]
        rw [hJeq]
        exact ihk hnk)
  | @jmp _ _ _ _ ji _ hj hsz hfit hcon hbab hd =>
    exact .jmp (ji := clearBackJInfo pId ji) (by simp [clearBackJCtx, hj]) hsz
      (clearBack_argsFit hfit) (clearBack_consumeArgsWith hcon)
      (clearBack_borrowArgsBacked hbab) (clearBack_dropsTo hd)
  | @cases _ _ c i hd hl hni hwf _ _ ihc ihd =>
    obtain ⟨i', hi', hty', -, hlv', -⟩ := clearBack_some (pId := pId) hd
    have hex : ∀ info, ¬ i'.Excludes info → ¬ i.Excludes info := fun info hne => by
      by_cases hdp : c.discr = pId
      · subst hdp
        simp only [clearBackCtx, ite_true, hd, Option.map_some, Option.some.injEq] at hi'
        subst hi'
        exact fun h => hne (clearInfo_excludes.2 h)
      · simp only [clearBackCtx, hdp, ite_false, hd, Option.some.injEq] at hi'
        subst hi'; exact hne
    refine .cases hi' (hlv'.2 hl) (hty' ▸ hni)
      (fun info k h ha hne => by
        rw [← clearBack_refine]; exact clearBack_wf (hwf info k h ha (hex info hne)))
      (fun info k h ha hne => by
        rw [← clearBack_refine]
        refine ihc info k h ha (hex info hne) ?_
        rcases c with ⟨_, _, _, ⟨alts⟩⟩
        exact Alts.notValBinder_mem hnb ha)
      (fun k ha => ihd k ha (by
        rcases c with ⟨_, _, _, ⟨alts⟩⟩
        exact Alts.notValBinder_mem hnb ha))
  | ret hx ho hcon hno =>
    obtain ⟨i', hi', hty', -⟩ := clearBack_some (pId := pId) hx
    exact .ret hi' (hty' ▸ ho) (clearBack_consume hcon) (clearBack_noOwned hno)
  | returnValues hrl hpos has hlen hobjs ht hlt hsc hcon hno =>
    obtain ⟨it', hit', hty', -, hlv', -⟩ := clearBack_some (pId := pId) ht
    exact .returnValues hrl hpos has hlen (fun a ha => clearBack_argObj (hobjs a ha))
      hit' (hlv'.2 hlt) (hty' ▸ hsc) (clearBack_consumeArgs hcon) (clearBack_noOwned hno)
  | unreach => exact .unreach
  | @inc _ Γ x _ _ _ _ _ i m hx hm hper hchk ho hpos _ ih =>
    by_cases hxp : x = pId
    · subst hxp
      have hx' : clearBackCtx x Γ x = some (clearInfo i) := by simp [clearBackCtx, hx]
      have hset : clearBackCtx x (Γ.set x (some { i with mode := m }))
          = (clearBackCtx x Γ).set x (some { clearInfo i with mode := clearMode m }) := by
        funext z
        unfold clearBackCtx RcCtx.set
        by_cases hz : z = x
        · subst hz; simp [clearInfo]
        · simp [hz]
      refine .inc hx' ?_ ?_ (fun h => clearInfo_isPtr.2 (hchk h)) (clearInfo_isObj.2 ho) hpos
        (by rw [← hset]; exact ih hnb)
      · rcases i with ⟨mi, tyi, ci⟩
        cases mi with
        | obj n' e' b' =>
          subst hm
          cases b' <;> simp [clearInfo, clearMode]
        | persistent => subst hm; simp [clearInfo, clearMode]
        | nonref => obtain ⟨h1, h2, rfl⟩ := hm; exact ⟨clearInfo_isObj.2 h1, h2, rfl⟩
        | token => exact hm.elim
      · intro hp
        rcases hper hp with h1 | h1
        · exact .inl (by simp [clearInfo, h1, clearMode])
        · exact .inr (by simp [clearInfo, h1, clearMode])
    · have hx' : clearBackCtx pId Γ x = some i := by simp [clearBackCtx, hxp, hx]
      exact .inc hx' hm hper hchk ho hpos (by rw [← clearBack_set_ne hxp]; exact ih hnb)
  | @dec _ Γ x _ _ _ _ _ _ i _ _ hx hstep hd hwf hper hchk hobj hobjs _ ih =>
    obtain ⟨i', hi', -, hct', -, -, -, -, hob', hpt', hnr', hpr', htk'⟩ :=
      clearBack_some (pId := pId) hx
    refine .dec hi' ?_ (clearBack_dropsTo hd) (clearBack_wf hwf)
      (fun hp => (hper hp).imp hpr'.2 hnr'.2)
      (fun hc => hpt'.2 (hchk hc))
      (fun hnt => hob'.2 (hobj (fun ht => hnt (htk'.2 ht))))
      (fun s hs => by rw [hct']; exact hobjs s hs)
      (ih hnb)
    rcases i with ⟨mi, tyi, ci⟩
    cases mi with
    | token =>
      have ht' : i'.mode = .token := htk'.2 rfl
      rw [ht']
      obtain ⟨h1, h2, h3, rfl⟩ := hstep
      exact ⟨h1, h2, h3, clearBack_set_none pId x Γ⟩
    | nonref =>
      have hn' : i'.mode = .nonref := hnr'.2 rfl
      rw [hn']
      obtain ⟨h1, h2, h3, rfl⟩ := hstep
      exact ⟨hob'.2 h1, h2, h3, rfl⟩
    | persistent =>
      have hp' : i'.mode = .persistent := hpr'.2 rfl
      rw [hp']
      exact clearBack_consumeN hstep
    | obj n' e' b' =>
      by_cases hxp : x = pId
      · subst hxp
        simp only [clearBackCtx, ite_true, hx, Option.map_some, Option.some.injEq] at hi'
        subst hi'
        cases b' <;> exact clearBack_consumeN hstep
      · simp only [clearBackCtx, hxp, ite_false, hx, Option.some.injEq] at hi'
        subst hi'
        exact clearBack_consumeN hstep
  | @uset _ _ x _ _ _ _ ix _ hx hm hy hyl hs hJ _ ih =>
    obtain ⟨iy', hiy', hty', -, hlv', -⟩ := clearBack_some (pId := pId) hy
    by_cases hxp : x = pId
    · subst hxp
      refine .uset (ix := clearInfo ix) (by simp [clearBackCtx, hx])
        (by simp [clearInfo, hm, clearMode])
        hiy' (hlv'.2 hyl) (hty' ▸ hs) (fun j ji hj => ?_) (ih hnb)
      simp only [clearBackJCtx, Option.map_eq_some_iff] at hj
      obtain ⟨ji0, hji0, rfl⟩ := hj
      simp [clearBackJInfo, clearBackCtx, hJ j ji0 hji0]
    · refine .uset (by simp [clearBackCtx, hxp, hx]) hm
        hiy' (hlv'.2 hyl) (hty' ▸ hs) (fun j ji hj => ?_) (ih hnb)
      simp only [clearBackJCtx, Option.map_eq_some_iff] at hj
      obtain ⟨ji0, hji0, rfl⟩ := hj
      simp [clearBackJInfo, clearBackCtx, hxp, hJ j ji0 hji0]
  | @sset _ _ x _ _ _ _ _ _ ix _ hx hm hy hyl hty hno hJ _ ih =>
    obtain ⟨iy', hiy', hty', -, hlv', -⟩ := clearBack_some (pId := pId) hy
    by_cases hxp : x = pId
    · subst hxp
      refine .sset (ix := clearInfo ix) (by simp [clearBackCtx, hx])
        (by simp [clearInfo, hm, clearMode])
        hiy' (hlv'.2 hyl) (hty'.trans hty) hno (fun j ji hj => ?_) (ih hnb)
      simp only [clearBackJCtx, Option.map_eq_some_iff] at hj
      obtain ⟨ji0, hji0, rfl⟩ := hj
      simp [clearBackJInfo, clearBackCtx, hJ j ji0 hji0]
    · refine .sset (by simp [clearBackCtx, hxp, hx]) hm
        hiy' (hlv'.2 hyl) (hty'.trans hty) hno (fun j ji hj => ?_) (ih hnb)
      simp only [clearBackJCtx, Option.map_eq_some_iff] at hj
      obtain ⟨ji0, hji0, rfl⟩ := hj
      simp [clearBackJInfo, clearBackCtx, hxp, hJ j ji0 hji0]

end ClearBack

theorem LOk.congrCtx
    {ctx ctx' : Context} {K : KCtx} {L : LiveVars}
    (hL : LOk ctx' K L) (hD : ctx'.derivedValMap = ctx.derivedValMap)
    (huc : ctx'.unconditionalBorrows = ctx.unconditionalBorrows)
    : LOk ctx K L := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL
  rw [hD, huc] at *
  exact ⟨h1, h2, h3, h4, h5, h6⟩

def jpCtx (ctx : Context) (j : FVarId) (Lj : LiveVars) : Context := {
  ctx with
  jpLiveVarMap := ctx.jpLiveVarMap.insert j Lj
}

theorem jp_ok_gen
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp)
    {j : FVarId} {bn : Name} {ps : Array (Param .impure)} {ty : Expr} {b k : Code .impure}
    (hpre : Code.RcPre S R retTy rl? JK K E (.jp ⟨j, bn, ps, ty, b⟩ k))
    (backs : FVarId → List FVarId)
    (ihb : CodeOk S retTy rl? (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) (K.bindParams ps.toList)
      (fun _ => False)
      JK J b
      (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
      (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
    (hbf : BodyFacts ctx K
      (addDecForDeadParamsF (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k)
        (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
        (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
        (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).2)
    (hbacks : ∀ p ∈ (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).toList,
      p.borrow → ∀ q ∈ backs p.fvarId,
        ∃ info, canon K (fun _ => False)
          (addDecForDeadParamsF (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k)
            (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
            (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
            (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).2
          ctx.derivedValMap q = some info ∧ info.IsRef ∧ ¬ info.IsExcl)
    (hb_typed : RcTyped S retTy rl? J
      ((canon K (fun _ => False)
        (addDecForDeadParamsF (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k)
          (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
          (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
          (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).2
        ctx.derivedValMap).bindParams backs
          (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).toList)
      (addDecForDeadParamsF (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k)
        (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
        (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
        (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).1)
    (ihk : CodeOk S retTy rl?
      (jpCtx ctx j
        (addDecForDeadParamsF (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k)
          (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
          (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
          (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).2)
      K
      (fun _ => False)
      (JK.set j (jpPre JK ps b))
      (fun i =>
        if i = j then
          some ⟨jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2,
            canon K (fun _ => False)
              (addDecForDeadParamsF (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k)
                (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
                (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
                (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).2
              ctx.derivedValMap,
            backs⟩
        else
          J i)
      k
      (codeF sp (fun x => if x == j then
          jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2 else jpp x)
        (jpCtx ctx j
          (addDecForDeadParamsF (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k)
            (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
            (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
            (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).2)
        k).1
      (codeF sp (fun x => if x == j then
          jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2 else jpp x)
        (jpCtx ctx j
          (addDecForDeadParamsF (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k)
            (jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2)
            (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).1
            (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2).2)
        k).2)
    : CodeOk S retTy rl? ctx K E JK J (.jp ⟨j, bn, ps, ty, b⟩ k)
      (codeF sp jpp ctx (.jp ⟨j, bn, ps, ty, b⟩ k)).1
      (codeF sp jpp ctx (.jp ⟨j, bn, ps, ty, b⟩ k)).2 := by
  obtain ⟨hjn, hfr, hnd, hjt, -, -⟩ := hpre
  have hfr' : ∀ p ∈ ps.toList, K p.fvarId = none := hfr
  rw [codeF]
  dsimp only [FunDecl.params, FunDecl.fvarId, FunDecl.value, FunDecl.type, FunDecl.binderName]
  generalize hctxb : jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k = ctxb at ihb hbf hbacks hb_typed ihk ⊢
  generalize codeF sp jpp ctxb b = rb at ihb hbf hbacks hb_typed ihk ⊢
  obtain ⟨b', Lb⟩ := rb
  dsimp only at ihb hbf hbacks hb_typed ihk ⊢
  generalize hps' : jpParamsF ps Lb = ps' at hbf hbacks hb_typed ihk ⊢
  have hLj : (addDecForDeadParamsF ctxb ps' b' Lb).2 = eraseAll Lb ps.toList := by
    rw [← hps', addDecForDeadParamsF_jpParamsF, addDecForDeadParamsF_eq, deadSteps_snd]
  generalize hLj' : (addDecForDeadParamsF ctxb ps' b' Lb).2 = Lj at hbf hbacks hb_typed ihk hLj ⊢
  let jpp' : FVarId → Array (Param .impure) := fun x => if x == j then ps' else jpp x
  change CodeOk S retTy rl? ctx K E JK J _ (Code.jp _ (codeF sp jpp' (jpCtx ctx j Lj) k).1)
    (codeF sp jpp' (jpCtx ctx j Lj) k).2
  generalize codeF sp jpp' (jpCtx ctx j Lj) k = rk at ihk ⊢
  obtain ⟨k', Lk⟩ := rk
  dsimp only at ihk ⊢
  have hJset
      : (JK.set j (jpPre JK ps b)).live
        = fun j' y =>
          if j' = j then
            Code.LiveIn JK.live b y ∧ y ∉ ps.toList.map (·.fvarId)
          else
            JK.live j' y := by
    funext j' y
    simp only [JPreCtx.live, JPreCtx.set, jpPre]
    by_cases hj' : j' = j <;> simp [hj']
  have hLjk : ∀ z, Lj.Mem z → Lk.Mem z := fun z hz =>
    ihk.jumps j (jpPre JK ps b) Lj (by simp [JPreCtx.set]) (by simp [jpCtx, FVarIdMap.get?_insert])
      hjt z hz
  have hlok : LOk ctx K Lk := ihk.lok.congrCtx rfl rfl
  have hjpb : ctxb.jpLiveVarMap = ctx.jpLiveVarMap := by
    rw [← hctxb]
    have hf := (jpBodyCtx_fields ctx ⟨j, bn, ps, ty, b⟩ k).2.2.1
    have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
      unfold paramsCtx; rw [← Array.foldl_toList]
    obtain ⟨-, hpf, -⟩ := CtxInv.bindParams ps.toList ctx K hnd hfr' h hK
    exact hf.trans (by dsimp only [FunDecl.params]; rw [hpc]; exact hpf.jp)
  have hfr_ps' : ∀ p ∈ ps'.toList, K p.fvarId = none := by
    intro p hp
    have : p.fvarId ∈ ps.toList.map (·.fvarId) := by
      have hm : p.fvarId ∈ ps'.toList.map (·.fvarId) := List.mem_map_of_mem hp
      have hids : ps'.toList.map (·.fvarId) = ps.toList.map (·.fvarId) := by
        rw [← hps']
        unfold jpParamsF
        cases ps with
        | mk l =>
          cases l with
          | nil => rfl
          | cons q l =>
            cases l with
            | nil => dsimp only; split <;> rfl
            | cons _ _ => rfl
      rwa [hids] at hm
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 this
    exact hqe ▸ hfr' q hq
  refine ⟨fun z => ?_, hlok, fun j'' jp'' Lj'' hj'' hLj'' hjt'' z hz => ?_, ?_⟩
  · rw [ihk.live z, hJset]; rfl
  · have hj''j : j'' ≠ j := by rintro rfl; rw [hjn] at hj''; cases hj''
    rcases hjt'' with hjb | hjk
    · have hzK := hJ.scope hj'' hLj'' hz
      have hzb := ihb.jumps j'' jp'' Lj'' hj'' (by rw [hjpb]; exact hLj'') hjb z hz
      refine hLjk z ?_
      have hnz : z ∉ ps.toList.map (·.fvarId) := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; rw [hfr' p hp] at hzK; cases hzK
      rw [hLj]
      rcases hzb with hzb | hzb
      · exact .inl ((eraseAll_vars _ _ _).2 ⟨hzb, hnz⟩)
      · exact .inr ((eraseAll_borrows _ _ _).2 ⟨hzb, hnz⟩)
    · exact ihk.jumps j'' jp'' Lj'' (by simp [JPreCtx.set, hj''j, hj''])
        (by simp [jpCtx, FVarIdMap.get?_insert, hj''j, hLj'']) hjk z hz
  · have hJn : J j = none := by have := hJ j; simp only [hjn] at this; exact this
    have hcl : ∀ z, Lj.borrows.contains z = true → ∀ p ∈ parentsOf ctx.derivedValMap z, Lj.Mem p :=
      fun z hz p hp => hbf.jl.closed z hz p (by simpa [paOf] using hp)
    refine RcTyped.jp ⟨ps', canon K (fun _ => False) Lj ctx.derivedValMap, backs⟩ hJn rfl
      (fun y hy => ?_)
      (fun y i i' hi hi' => by
        dsimp only at hi
        unfold canon at hi hi'
        rw [ctxOf_mode_token hi, ctxOf_mode_token hi'])
      (fun y i i' hi hi' => by
        dsimp only at hi
        unfold canon at hi hi'
        obtain ⟨k₁, h₁, -, e₁⟩ := ctxOf_ty hi
        obtain ⟨k₂, h₂, -, e₂⟩ := ctxOf_ty hi'
        rw [h₁] at h₂
        cases h₂
        exact .inr (e₁.trans e₂.symm))
      (canon_wf h hK hcl)
      (fun p hp =>
        ⟨by dsimp only; unfold canon; exact ctxOf_none (hfr_ps' p hp), ctxOf_none (hfr_ps' p hp)⟩)
      hbacks
      hb_typed
      ?_
    · obtain ⟨jy, hjy⟩ := Option.isSome_iff_exists.1 hy
      dsimp only at hjy
      unfold canon at hjy
      obtain ⟨iy, hiy, -, -⟩ := ctxOf_ty hjy
      cases hk : iy.kind with
      | nonref => simp [canon, ctxOf_nonref hiy hk]
      | persistent => simp [canon, ctxOf_persistent hiy hk]
      | token =>
        rw [ctxOf_token hiy hk] at hjy
        split at hjy
        · rename_i hn
          have hv : Lj.vars.contains y = true := by grind [ownCount]
          rcases hLjk y (.inl hv) with hv' | hb
          · have hb' : Lk.borrows.contains y = false := by
              rcases Bool.eq_false_or_eq_true (Lk.borrows.contains y) with hb | hb
              · exact absurd hk (ihk.lok.noToken y iy hb hiy)
              · exact hb
            simp [canon, ctxOf_token hiy hk, ownCount_eq hv' hb']
          · exact absurd hk (ihk.lok.noToken y iy hb hiy)
        · cases hjy
      | obj =>
        have hm : Lj.Mem y := by
          by_cases hB : Lj.borrows.contains y = true
          · exact .inr hB
          · by_cases hn : 0 < ownCount Lj y
            · simp only [ownCount] at hn
              split at hn
              · rename_i hc; exact .inl hc.1
              · omega
            · rw [ctxOf_dead hiy hk hB (by omega)] at hjy; cases hjy
        obtain ⟨j', hj', -⟩ := canon_live (E := E) (ctx := ctx) hK hiy (by simp [hk]) (hLjk y hm)
        simp [hj']
    · refine RcTyped.weaken ?_ (canon_wf h hK hlok.closed) ihk.typed
      unfold canon
      exact ctxOf_dropsTo fun z i _ => DropCond.of_eq fun _ _ h => h.elim

end Lean.Compiler.LCNF.ExplicitRcModel
