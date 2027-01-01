module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.InsLive
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Extend
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.InsLive
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CoverWeak
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic

/-!
The live variables that `explicitRc` computes for alternatives that a `cases` never enters
(`KInfo.Excludes`). The pass may view the discriminant of such an alternative differently from the
typing context, so `CtxInv` does not hold in it, and its output need not be typed. The facts of
`LOk` and `CodeOk.jumps` that the enclosing `cases` needs only depend on how the derived value tree
grows from the context `ctx₀` of the `cases`, which `DeadInv` tracks.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

theorem parentsOf_of_not_mem {D : DerivedValMap} {x : FVarId} (h : x ∉ D)
    : parentsOf D x = #[] := by
  rw [parentsOf_eq]
  rw [dm_mem_iff] at h
  cases hx : D.get? x <;> simp_all

theorem KCtx.bind_isSome_iff
    {K : KCtx} {x : FVarId} {ty : Expr} {k : RcKind} {c : Option CtorInfo} {u : Prop} {z : FVarId}
    : ((K.bind x ty k c u) z).isSome ↔ z = x ∨ (K z).isSome := by
  unfold KCtx.bind KCtx.set; split <;> simp_all

/-! ## Extensions of the derived value tree -/

/--
`ctx'` arises from `ctx` by binding `x`, whose parents satisfy `P`: only `x` is added to the derived
value tree, as a child of its parents, and to the unconditional borrows, as a root.
-/
structure CtxExt (ctx ctx' : Context) (x : FVarId) (P : FVarId → Prop) : Prop where
  keys : ∀ z, z ∈ ctx'.derivedValMap → z = x ∨ z ∈ ctx.derivedValMap
  keys_mono : ∀ z, z ∈ ctx.derivedValMap → z ∈ ctx'.derivedValMap
  parents_x : ∀ p ∈ parentsOf ctx'.derivedValMap x, P p
  parents : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z
  children
    : ∀ z y,
      y ∈ childrenOf ctx'.derivedValMap z
        → y ∈ childrenOf ctx.derivedValMap z ∨ (y = x ∧ z ∈ parentsOf ctx'.derivedValMap x)
  children_mono : ∀ z y, y ∈ childrenOf ctx.derivedValMap z → y ∈ childrenOf ctx'.derivedValMap z
  uc
    : ∀ z ∈ ctx'.unconditionalBorrows,
      z ∈ ctx.unconditionalBorrows ∨ (z = x ∧ parentsOf ctx'.derivedValMap x = #[])
  uc_mono : ∀ z ∈ ctx.unconditionalBorrows, z ∈ ctx'.unconditionalBorrows
  jp : ctx'.jpLiveVarMap = ctx.jpLiveVarMap

namespace CtxExt

variable {ctx ctx' : Context} {x : FVarId} {P : FVarId → Prop}

theorem mono {Q : FVarId → Prop} (h : CtxExt ctx ctx' x P) (hPQ : ∀ p, P p → Q p)
    : CtxExt ctx ctx' x Q := {
  h with
  parents_x := fun p hp => hPQ p (h.parents_x p hp)
}

theorem congr_left
    {ctx₁ : Context} (h : CtxExt ctx₁ ctx' x P) (hD : ctx₁.derivedValMap = ctx.derivedValMap)
    (hU : ctx₁.unconditionalBorrows = ctx.unconditionalBorrows)
    (hJ : ctx₁.jpLiveVarMap = ctx.jpLiveVarMap)
    : CtxExt ctx ctx' x P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  rw [hD] at h1 h2 h4 h5 h6
  rw [hU] at h7 h8
  rw [hJ] at h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem of_eq
    (hx : x ∉ ctx.derivedValMap) (hD : ctx'.derivedValMap = ctx.derivedValMap)
    (hU : ctx'.unconditionalBorrows = ctx.unconditionalBorrows)
    (hJ : ctx'.jpLiveVarMap = ctx.jpLiveVarMap)
    : CtxExt ctx ctx' x P where
  keys z hz := .inr (hD ▸ hz)
  keys_mono z hz := hD ▸ hz
  parents_x p hp := by rw [hD, parentsOf_of_not_mem hx] at hp; simp at hp
  parents z _ := by rw [hD]
  children z y hy := .inl (hD ▸ hy)
  children_mono z y hy := hD ▸ hy
  uc z hz := .inl (hU ▸ hz)
  uc_mono z hz := hU ▸ hz
  jp := hJ

theorem addDerivedValue
    (ctx : Context) {ps : Array FVarId} (hx : x ∉ ctx.derivedValMap) (hxp : x ∉ ps)
    : CtxExt ctx (ctx.addDerivedValue ps x) x (· ∈ ps) := by
  obtain ⟨hmem, hpx, hpz, hcx, hcz⟩ := addDerivedValue_derived ctx ps x hx hxp
  obtain ⟨-, hU, hJ, -⟩ := addDerivedValue_fields ctx ps x
  refine ⟨
    fun z hz => (hmem z).1 hz,
    fun z hz => (hmem z).2 (.inr hz),
    fun p hp => by rwa [hpx] at hp,
    hpz,
    fun z y hy => ?_,
    fun z y hy => ?_,
    fun z hz => .inl (by rwa [hU] at hz),
    fun z hz => by rwa [hU],
    hJ
  ⟩
  · by_cases hzx : z = x
    · subst hzx; rw [hcx] at hy; cases hy
    · rcases (hcz z hzx y).1 hy with hy | ⟨rfl, -, hzp, -⟩
      · exact .inl hy
      · exact .inr ⟨rfl, by rw [hpx]; exact hzp⟩
  · have hzx : z ≠ x := fun e => hx (e ▸ childrenOf_key hy)
    exact (hcz z hzx y).2 (.inl hy)

theorem addDerivedLetValue
    (ctx : Context) (ps : Array FVarId) (decl : LetDecl .impure)
    (hx : decl.fvarId ∉ ctx.derivedValMap) (hxp : decl.fvarId ∉ ps)
    : CtxExt ctx (ctx.addDerivedLetValue ps decl) decl.fvarId (· ∈ ps) := by
  unfold Context.addDerivedLetValue
  split
  · exact .of_eq hx rfl rfl rfl
  · exact (CtxExt.addDerivedValue ctx hx fun h => hxp (Array.mem_filter.1 h).1).mono fun p hp =>
      (Array.mem_filter.1 hp).1

theorem addUncond (h : CtxExt ctx ctx' x P) (hp : parentsOf ctx'.derivedValMap x = #[])
    : CtxExt ctx (ctx'.addUnconditionalBorrow x) x P := {
  h with
  uc := fun z hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inr ⟨rfl, hp⟩
    · exact h.uc z hz
  uc_mono := fun z hz => List.mem_cons_of_mem _ (h.uc_mono z hz)
}

theorem parents_nil (h : CtxExt ctx ctx' x (· ∈ (#[] : Array FVarId)))
    : parentsOf ctx'.derivedValMap x = #[] :=
  Array.eq_empty_iff_forall_not_mem.2 fun p hp => by simpa using h.parents_x p hp

theorem addDerivedLetDecl
    (ctx : Context) (decl : LetDecl .impure)
    (hx : decl.fvarId ∉ ctx.derivedValMap) (hfv : ∀ y, LetValue.fv decl.value y → y ≠ decl.fvarId)
    : CtxExt ctx (ctx.addDerivedLetDecl decl) decl.fvarId (LetValue.fv decl.value) := by
  have base
      : ∀ ps,
        (∀ p ∈ ps, LetValue.fv decl.value p)
          → CtxExt ctx (ctx.addDerivedLetValue ps decl) decl.fvarId (LetValue.fv decl.value) :=
    fun ps hps => (CtxExt.addDerivedLetValue ctx ps decl hx fun h => hfv _ (hps _ h) rfl).mono hps
  have nil := CtxExt.addDerivedLetValue ctx #[] decl hx (by simp)
  obtain ⟨x, bn, ty, v⟩ := decl
  simp only at *
  cases v with
  | oproj i y h => exact base #[y] (by simp [LetValue.fv])
  | fap f as h =>
    rw [Context.addDerivedLetDecl_fap]
    repeat' split
    all_goals
      first
      | exact .of_eq hx rfl rfl rfl
      | exact (nil.addUncond nil.parents_nil).mono (by simp)
      | exact nil.mono (by simp)
      | (
          rename_i p hp
          exact base #[p] (by simpa [LetValue.fv] using Arg.mem_of_getElem! hp)
        )
      | refine base _ fun p hp => ?_
        obtain ⟨a, ha, hga⟩ := Array.mem_filterMap.1 hp
        rcases Arg.impure_cases a with rfl | ⟨y, rfl⟩
        · cases hga
        · cases hga
          simp only [List.mem_toArray, List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with h1 | h1 <;> exact Arg.mem_of_getElem! h1.symm
  | ctor | reuse => exact base #[] (by simp)
  | _ => exact .of_eq hx rfl rfl rfl

theorem letCtx
    (ctx : Context) (decl : LetDecl .impure)
    (hx : decl.fvarId ∉ ctx.derivedValMap) (hfv : ∀ y, LetValue.fv decl.value y → y ≠ decl.fvarId)
    : CtxExt ctx (ExplicitRcModel.letCtx ctx decl) decl.fvarId (LetValue.fv decl.value) := by
  rw [letCtx_eq]
  exact (CtxExt.addDerivedLetDecl (ctx₁Of ctx decl.fvarId (letVI ctx decl)) decl hx hfv).congr_left
    rfl rfl rfl

theorem paramCtx (ctx : Context) (p : Param .impure) (hx : p.fvarId ∉ ctx.derivedValMap)
    : CtxExt ctx (ExplicitRcModel.paramCtx ctx p) p.fvarId (fun _ => False) := by
  let ctx₁ : Context := {
    ctx with
    idx := ctx.idx + 1
    varMap := ctx.varMap.insert p.fvarId (paramVI ctx p)
  }
  have h₁ := CtxExt.addDerivedValue ctx₁ (ps := #[]) hx (by simp)
  have h₂ : CtxExt ctx (ctx₁.addDerivedValue #[] p.fvarId) p.fvarId (fun _ => False) :=
    (h₁.mono (by simp)).congr_left rfl rfl rfl
  have hpc
      : ExplicitRcModel.paramCtx ctx p
        = if p.borrow && p.type.isPossibleRef then
            (ctx₁.addDerivedValue #[] p.fvarId).addUnconditionalBorrow p.fvarId
          else
            ctx₁.addDerivedValue #[] p.fvarId :=
    rfl
  rw [hpc]
  split
  · exact h₂.addUncond ((h₁.congr_left rfl rfl rfl).parents_nil)
  · exact h₂

theorem paramCtx_parent (ctx : Context) (p : Param .impure) (parent : FVarId)
    (hx : p.fvarId ∉ ctx.derivedValMap) (hpb : p.borrow = false) (hne : parent ≠ p.fvarId)
    : CtxExt ctx ((ExplicitRcModel.paramCtx ctx p).addDerivedValue #[parent] p.fvarId)
        p.fvarId (· = parent) := by
  let ctx₁ : Context := {
    ctx with
    idx := ctx.idx + 1
    varMap := ctx.varMap.insert p.fvarId (paramVI ctx p)
  }
  have hpc : ExplicitRcModel.paramCtx ctx p = ctx₁.addDerivedValue #[] p.fvarId := by
    unfold ExplicitRcModel.paramCtx; simp [hpb, ctx₁, paramVI]
  obtain ⟨hmem1, -, hpz1, -, hcz1⟩ := addDerivedValue_derived ctx₁ #[] p.fvarId hx (by simp)
  have hf1 := addDerivedValue_fields ctx₁ #[] p.fvarId
  obtain ⟨hmem2, hpx2, hpz2, hcx2, hcz2⟩ :=
    addDerivedValue_derived_any (ExplicitRcModel.paramCtx ctx p) #[parent] p.fvarId
      (by simp [Ne.symm hne])
  have hf2 := addDerivedValue_fields (ExplicitRcModel.paramCtx ctx p) #[parent] p.fvarId
  have hU : ((ExplicitRcModel.paramCtx ctx p).addDerivedValue #[parent] p.fvarId).unconditionalBorrows
      = ctx.unconditionalBorrows := by
    rw [hf2.2.1, hpc, hf1.2.1]
  have hJ : ((ExplicitRcModel.paramCtx ctx p).addDerivedValue #[parent] p.fvarId).jpLiveVarMap
      = ctx.jpLiveVarMap := by
    rw [hf2.2.2.1, hpc, hf1.2.2.1]
  refine ⟨
    fun z hz => by
      have := (hmem2 z).1 hz; rw [hpc, hmem1] at this; grind,
    fun z hz => (hmem2 z).2 (.inr (by rw [hpc, hmem1]; exact .inr hz)),
    fun q hq => by rw [hpx2] at hq; simpa using hq,
    fun z hz => by rw [hpz2 z hz, hpc, hpz1 z hz],
    fun z y hy => ?_,
    fun z y hy => ?_,
    fun z hz => .inl (hU ▸ hz),
    fun z hz => hU ▸ hz,
    hJ
  ⟩
  · by_cases hzx : z = p.fvarId
    · subst hzx; rw [hcx2] at hy; cases hy
    · rw [hcz2 z hzx y, hpc, hcz1 z hzx y] at hy
      simp only [Array.not_mem_empty, false_and, and_false, or_false] at hy
      rcases hy with hy | ⟨rfl, -, hzp, -⟩
      · exact .inl hy
      · exact .inr ⟨rfl, by rw [hpx2]; exact hzp⟩
  · have hzx : z ≠ p.fvarId := fun e => hx (e ▸ childrenOf_key hy)
    rw [hcz2 z hzx y, hpc, hcz1 z hzx y]
    exact .inl (.inl hy)

end CtxExt

/-! ## The invariant -/

/--
The facts about the live variables `L` of a join point body that a jump relies on, for the
derived value tree of `ctx` and the scope `K`. Unowned variables of `K₀` are relative to the
context of the enclosing `cases`.
-/
structure DeadPre (K₀ : KCtx) (ctx : Context) (K : KCtx) (L : LiveVars) : Prop where
  scope : ∀ x, L.Mem x → (K x).isSome
  closed : ∀ x, L.borrows.contains x = true → ∀ p ∈ parentsOf ctx.derivedValMap x, L.Mem p
  borrowable
    : ∀ x,
      L.borrows.contains x = true
        → x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p
  unowned
    : ∀ x i,
      K₀ x = some i → i.unowned → i.ty.isPossibleRef = true → L.vars.contains x = true
        → L.borrows.contains x = true

/-- The facts of `LOk` about the live variables `L` computed in `ctx`, relative to `ctx₀`, `K₀`. -/
structure DeadL (ctx₀ : Context) (K₀ : KCtx) (ctx : Context) (K : KCtx) (L : LiveVars) : Prop where
  scope : ∀ x, L.Mem x → (K x).isSome
  closed : ∀ x, L.borrows.contains x = true → ∀ p ∈ parentsOf ctx.derivedValMap x, L.Mem p
  borrowable
    : ∀ x,
      L.borrows.contains x = true
        → x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p
  uc : ∀ x ∈ ctx₀.unconditionalBorrows, L.borrows.contains x = true
  unowned
    : ∀ x i, K₀ x = some i → i.unowned → i.ty.isPossibleRef = true → L.borrows.contains x = true

/--
The reader context `ctx` of the pass, with scope `K` and join points `JK`, extends the context
`ctx₀` with typing context `K₀` of a `cases`: the derived value tree of `ctx₀` is kept, and the
variables added to it are in scope.
-/
structure DeadInv (ctx₀ : Context) (K₀ : KCtx) (ctx : Context) (K : KCtx) (JK : JPreCtx)
    : Prop where
  sub : ∀ x, (K₀ x).isSome → (K x).isSome
  keys : ∀ x, x ∈ ctx.derivedValMap → (K x).isSome
  pars : ∀ x p, p ∈ parentsOf ctx.derivedValMap x → (K p).isSome
  ucs : ∀ x ∈ ctx.unconditionalBorrows, (K x).isSome ∧ parentsOf ctx.derivedValMap x = #[]
  uc₀ : ∀ x ∈ ctx₀.unconditionalBorrows, x ∈ ctx.unconditionalBorrows
  par₀ : ∀ x, (K₀ x).isSome → parentsOf ctx.derivedValMap x = parentsOf ctx₀.derivedValMap x
  child₀ : ∀ p c, c ∈ childrenOf ctx₀.derivedValMap p → c ∈ childrenOf ctx.derivedValMap p
  ranked : ∃ rk, Ranked ctx.derivedValMap rk
  jps : ∀ j jp, JK j = some jp → ∃ Lj, ctx.jpLiveVarMap.get? j = some Lj ∧ DeadPre K₀ ctx K Lj

variable {ctx₀ ctx : Context} {K₀ K : KCtx} {JK : JPreCtx}

theorem DeadL.toPre {L : LiveVars} (h : DeadL ctx₀ K₀ ctx K L) : DeadPre K₀ ctx K L :=
  ⟨h.scope, h.closed, h.borrowable, fun x i hx hu hp _ => h.unowned x i hx hu hp⟩

theorem DeadL.congrL
    {L L' : LiveVars} (h : DeadL ctx₀ K₀ ctx K L) (hv : ∀ z, L'.vars.contains z = L.vars.contains z)
    (hb : ∀ z, L'.borrows.contains z = L.borrows.contains z)
    : DeadL ctx₀ K₀ ctx K L' := by
  have hm : ∀ z, L'.Mem z ↔ L.Mem z := fun z => by simp only [LiveVars.Mem, hv, hb]
  exact ⟨
    fun z hz => h.scope z ((hm z).1 hz),
    fun z hz p hp => (hm p).2 (h.closed z (hb z ▸ hz) p hp),
    fun z hz => h.borrowable z (hb z ▸ hz),
    fun z hz => (hb z).trans (h.uc z hz),
    fun z i hz hu hp => (hb z).trans (h.unowned z i hz hu hp)
  ⟩

theorem DeadInv.not_key (hI : DeadInv ctx₀ K₀ ctx K JK) {x : FVarId} (hx : K x = none)
    : x ∉ ctx.derivedValMap := fun h => by
  have := hI.keys x h; simp [hx] at this

theorem DeadInv.child_dom
    (hI : DeadInv ctx₀ K₀ ctx K JK) {p c : FVarId} (h : c ∈ childrenOf ctx.derivedValMap p)
    : (K c).isSome := by
  obtain ⟨rk, hr⟩ := hI.ranked
  exact hI.keys c (hr.child_key p c h)

theorem DeadInv.ofCtxInv
    {R : FVarId → Prop} {E : FVarId → Prop} {J : RcJCtx} {jpp : FVarId → Array (Param .impure)}
    (h₀ : CtxInv R ctx₀ K₀) (hJ : JInv ctx₀ K₀ E JK J jpp)
    : DeadInv ctx₀ K₀ ctx₀ K₀ JK where
  sub _ h := h
  keys x hx := by obtain ⟨i, hi, -⟩ := h₀.dm_keys x hx; simp [hi]
  pars x p hp := by obtain ⟨i, hi, -⟩ := h₀.key_of_parent hp; simp [hi]
  ucs x hx := ⟨by obtain ⟨i, hi, -⟩ := (h₀.uc x hx).2.2; simp [hi], (h₀.uc x hx).2.1⟩
  uc₀ _ h := h
  par₀ _ _ := rfl
  child₀ _ _ h := h
  ranked := h₀.ranked
  jps j jp hj := by
    have := hJ j
    simp only [hj] at this
    obtain ⟨Kj, Lj, Dj, hLj, -, -, -, -, hsub, hjlok, hpaj, -, hbor, -⟩ := this
    refine ⟨
      Lj,
      hLj,
      fun z hz => hJ.scope hj hLj hz,
      fun z hz p hp => ?_,
      hbor,
      fun z i hz hu hp hv => ?_
    ⟩
    · have hkz := hjlok.scope z (.inr hz)
      exact hjlok.closed z hz p (by rw [hpaj z hkz]; simpa [paOf] using hp)
    · obtain ⟨ij, hij⟩ := Option.isSome_iff_exists.1 (hjlok.scope z (.inl hv))
      obtain ⟨i', hi', hty, hu', -⟩ := hsub z ij hij
      rw [hz] at hi'
      cases hi'
      exact hjlok.unowned z ij hij (hu'.1 hu) (hty ▸ hp)

theorem DeadInv.congr
    {ctx' : Context} {K' : KCtx}
    (hI : DeadInv ctx₀ K₀ ctx K JK) (hD : ctx'.derivedValMap = ctx.derivedValMap)
    (hU : ctx'.unconditionalBorrows = ctx.unconditionalBorrows)
    (hJ : ctx'.jpLiveVarMap = ctx.jpLiveVarMap) (hK : ∀ z, (K' z).isSome = (K z).isSome)
    : DeadInv ctx₀ K₀ ctx' K' JK := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hI
  refine ⟨
    fun z hz => (hK z).trans (h1 z hz),
    fun z hz => (hK z).trans (h2 z (hD ▸ hz)),
    fun z p hp => (hK p).trans (h3 z p (hD ▸ hp)),
    fun z hz => ?_,
    fun z hz => hU ▸ h5 z hz,
    fun z hz => hD ▸ h6 z hz,
    fun p c hc => hD ▸ h7 p c hc,
    hD ▸ h8,
    fun j jp hj => ?_
  ⟩
  · obtain ⟨a, b⟩ := h4 z (hU ▸ hz); exact ⟨(hK z).trans a, hD ▸ b⟩
  · obtain ⟨Lj, hLj, a, b, c, d⟩ := h9 j jp hj
    exact ⟨
      Lj,
      hJ ▸ hLj,
      fun z hz => (hK z).trans (a z hz),
      fun z hz p hp => b z hz p (hD ▸ hp),
      fun z hz => hU ▸ hD ▸ c z hz,
      d
    ⟩

theorem DeadL.congr
    {ctx' : Context} {K' : KCtx} {L : LiveVars}
    (hL : DeadL ctx₀ K₀ ctx' K' L) (hD : ctx'.derivedValMap = ctx.derivedValMap)
    (hU : ctx'.unconditionalBorrows = ctx.unconditionalBorrows)
    (hK : ∀ z, (K' z).isSome = (K z).isSome)
    : DeadL ctx₀ K₀ ctx K L := ⟨
  fun z hz => (hK z).symm.trans (hL.scope z hz),
  fun z hz p hp => hL.closed z hz p (hD ▸ hp),
  fun z hz => hU ▸ hD ▸ hL.borrowable z hz,
  hL.uc,
  hL.unowned
⟩

theorem DeadInv.extend
    (hI : DeadInv ctx₀ K₀ ctx K JK)
    {x : FVarId} (hx : K x = none)
    {ctx' : Context} {P : FVarId → Prop} (he : CtxExt ctx ctx' x P) (hP : ∀ p, P p → (K p).isSome)
    {K' : KCtx} (hK' : ∀ z, (K' z).isSome ↔ z = x ∨ (K z).isSome)
    : DeadInv ctx₀ K₀ ctx' K' JK := by
  have hne : ∀ z, (K z).isSome → z ≠ x := fun z hz e => by subst e; simp [hx] at hz
  have hxD := hI.not_key hx
  refine {
    sub := fun z hz => (hK' z).2 (.inr (hI.sub z hz))
    keys := fun z hz => ?_
    pars := fun z p hp => ?_
    ucs := fun z hz => ?_
    uc₀ := fun z hz => he.uc_mono z (hI.uc₀ z hz)
    par₀ := fun z hz => by rw [he.parents z (hne z (hI.sub z hz))]; exact hI.par₀ z hz
    child₀ := fun p c hc => he.children_mono p c (hI.child₀ p c hc)
    ranked := ?_
    jps := fun j jp hj => ?_
  }
  · rcases he.keys z hz with rfl | hz
    · exact (hK' _).2 (.inl rfl)
    · exact (hK' z).2 (.inr (hI.keys z hz))
  · by_cases hzx : z = x
    · subst hzx; exact (hK' p).2 (.inr (hP p (he.parents_x p hp)))
    · rw [he.parents z hzx] at hp; exact (hK' p).2 (.inr (hI.pars z p hp))
  · rcases he.uc z hz with hz | ⟨rfl, hp⟩
    · obtain ⟨h1, h2⟩ := hI.ucs z hz
      exact ⟨(hK' z).2 (.inr h1), by rw [he.parents z (hne z h1)]; exact h2⟩
    · exact ⟨(hK' _).2 (.inl rfl), hp⟩
  · obtain ⟨rk, hr⟩ := hI.ranked
    have hxP : x ∉ parentsOf ctx'.derivedValMap x := fun h => by
      have := hP x (he.parents_x x h); simp [hx] at this
    refine ⟨
      fun z => if z = x then 1 + ((parentsOf ctx'.derivedValMap x).toList.map rk).sum else rk z,
      ⟨fun p y hy => ?_, fun p y hy => ?_⟩
    ⟩
    · rcases he.children p y hy with hy | ⟨rfl, hp⟩
      · exact he.keys_mono y (hr.child_key p y hy)
      · exact parentsOf_key hp
    · rcases he.children p y hy with hy | ⟨hyx, hp⟩
      · have hpx : p ≠ x := fun e => hxD (e ▸ childrenOf_key hy)
        have hyx : y ≠ x := fun e => hxD (e ▸ hr.child_key p y hy)
        simp only [hpx, hyx, ite_false]
        exact hr.child_rank p y hy
      · rw [hyx]
        have hpx : p ≠ x := fun e => hxP (e ▸ hp)
        simp only [hpx, ite_false, ite_true]
        have := le_sum_map (f := rk) (Array.mem_toList_iff.2 hp)
        omega
  · obtain ⟨Lj, hLj, a, b, c, d⟩ := hI.jps j jp hj
    refine ⟨
      Lj,
      by rw [he.jp]; exact hLj,
      fun z hz => (hK' z).2 (.inr (a z hz)),
      fun z hz p hp => ?_,
      fun z hz => ?_,
      d
    ⟩
    · rw [he.parents z (hne z (a z (.inr hz)))] at hp; exact b z hz p hp
    · rcases c z hz with hz | ⟨p, hp⟩
      · exact .inl (he.uc_mono z hz)
      · exact .inr ⟨p, he.children_mono p z hp⟩

theorem DeadL.erase
    (hI : DeadInv ctx₀ K₀ ctx K JK)
    {x : FVarId} (hx : K x = none)
    {ctx' : Context} {P : FVarId → Prop} (he : CtxExt ctx ctx' x P)
    {K' : KCtx} (hK' : ∀ z, (K' z).isSome → z = x ∨ (K z).isSome)
    {L : LiveVars} (hL : DeadL ctx₀ K₀ ctx' K' L)
    : DeadL ctx₀ K₀ ctx K (L.erase x) := by
  have hne : ∀ z, (K z).isSome → z ≠ x := fun z hz e => by subst e; simp [hx] at hz
  refine
    ⟨fun z hz => ?_, fun z hz p hp => ?_, fun z hz => ?_, fun z hz => ?_, fun z i hz hu hp => ?_⟩
  · obtain ⟨hzx, hz⟩ := (erase_mem L x z).1 hz
    rcases hK' z (hL.scope z hz) with rfl | h
    · exact absurd rfl hzx
    · exact h
  · obtain ⟨hzx, hz⟩ := (erase_borrows L x z).1 hz
    have hpK := hI.pars z p hp
    rw [← he.parents z hzx] at hp
    exact (erase_mem L x p).2 ⟨hne p hpK, hL.closed z hz p hp⟩
  · obtain ⟨hzx, hz⟩ := (erase_borrows L x z).1 hz
    rcases hL.borrowable z hz with hz | ⟨p, hp⟩
    · rcases he.uc z hz with hz | ⟨rfl, -⟩
      · exact .inl hz
      · exact absurd rfl hzx
    · rcases he.children p z hp with hp | ⟨rfl, -⟩
      · exact .inr ⟨p, hp⟩
      · exact absurd rfl hzx
  · exact (erase_borrows L x z).2 ⟨hne z (hI.ucs z (hI.uc₀ z hz)).1, hL.uc z hz⟩
  · exact (erase_borrows L x z).2 ⟨hne z (hI.sub z (by simp [hz])), hL.unowned z i hz hu hp⟩

theorem DeadInv.bindParams
    : ∀ (ps : List (Param .impure)) (ctx : Context) (K : KCtx),
      (ps.map (·.fvarId)).Nodup → (∀ p ∈ ps, K p.fvarId = none) → DeadInv ctx₀ K₀ ctx K JK
        → DeadInv ctx₀ K₀ (ps.foldl ExplicitRcModel.paramCtx ctx) (K.bindParams ps) JK
          ∧ (∀ L,
            DeadL ctx₀ K₀ (ps.foldl ExplicitRcModel.paramCtx ctx) (K.bindParams ps) L
              → DeadL ctx₀ K₀ ctx K (eraseAll L ps))
          ∧ (∀ p c, c ∈ childrenOf (ps.foldl ExplicitRcModel.paramCtx ctx).derivedValMap p
              ↔ c ∈ childrenOf ctx.derivedValMap p)
          ∧ (∀ z, z ∉ ps.map (·.fvarId)
              → parentsOf (ps.foldl ExplicitRcModel.paramCtx ctx).derivedValMap z
                = parentsOf ctx.derivedValMap z)
          ∧ (ps.foldl ExplicitRcModel.paramCtx ctx).jpLiveVarMap = ctx.jpLiveVarMap
  | [], ctx, K, _, _, hI => ⟨hI, fun _ h => h, fun _ _ => Iff.rfl, fun _ _ => rfl, rfl⟩
  | p :: ps, ctx, K, hnd, hps, hI => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp := hps p (.head _)
    have he := CtxExt.paramCtx ctx p (hI.not_key hp)
    have hK'
        : ∀ z,
          ((K.bind p.fvarId p.type .obj none p.borrow) z).isSome ↔ z = p.fvarId ∨ (K z).isSome :=
      fun z => KCtx.bind_isSome_iff
    have hI₁ := hI.extend hp he (fun _ h => h.elim) hK'
    have hps'
        : ∀ q ∈ ps, K.bind p.fvarId p.type .obj none p.borrow q.fvarId = none := fun q hq => by
      grind [KCtx.bind_ne]
    obtain ⟨hI₂, hback, hch, hpar, hjp⟩ := DeadInv.bindParams ps _ _ hnd.2 hps' hI₁
    refine ⟨hI₂, fun L hL => ?_, fun q c => ?_, fun z hz => ?_, hjp.trans he.jp⟩
    · have h1 := (hback L hL).erase hI hp he (fun z => (hK' z).1)
      refine h1.congrL (fun z => ?_) (fun z => ?_)
      · rw [Bool.eq_iff_iff, eraseAll_vars, erase_vars, eraseAll_vars]
        simp only [List.map_cons, List.mem_cons, not_or]
        grind
      · rw [Bool.eq_iff_iff, eraseAll_borrows, erase_borrows, eraseAll_borrows]
        simp only [List.map_cons, List.mem_cons, not_or]
        grind
    · rw [List.foldl_cons, hch q c]
      constructor
      · intro h; rcases he.children q c h with h | ⟨-, h⟩; exact h; exact (he.parents_x q h).elim
      · exact he.children_mono q c
    · simp only [List.map_cons, List.mem_cons, not_or] at hz
      rw [List.foldl_cons, hpar z hz.2, he.parents z hz.1]

theorem DeadPre.congr
    {ctx' : Context} {L : LiveVars}
    (h : DeadPre K₀ ctx K L) (hD : ctx'.derivedValMap = ctx.derivedValMap)
    (hU : ctx'.unconditionalBorrows = ctx.unconditionalBorrows)
    : DeadPre K₀ ctx' K L := ⟨
  h.scope,
  fun z hz p hp => h.closed z hz p (hD ▸ hp),
  fun z hz => hU ▸ hD ▸ h.borrowable z hz,
  h.unowned
⟩

theorem DeadInv.insertJp
    (hI : DeadInv ctx₀ K₀ ctx K JK) (j : FVarId) (jp : JPre)
    (Lj : LiveVars) (hLj : DeadPre K₀ ctx K Lj)
    : DeadInv ctx₀ K₀ { ctx with jpLiveVarMap := ctx.jpLiveVarMap.insert j Lj } K (JK.set j jp) := {
  hI with
  jps := fun j' jp' hj' => by
    simp only [JPreCtx.set] at hj'
    rw [FVarIdMap.get?_insert]
    split
    · exact ⟨Lj, rfl, hLj.congr rfl rfl⟩
    · rename_i hj
      simp only [hj, ite_false] at hj'
      obtain ⟨Lj', h1, h2⟩ := hI.jps j' jp' hj'
      exact ⟨Lj', h1, h2.congr rfl rfl⟩
}

/-! ## Steps of the model -/

theorem DeadL.addBorrowsF
    {R : FVarId → Prop} (h₀ : CtxInv R ctx₀ K₀)
    (hI : DeadInv ctx₀ K₀ ctx K JK)
    {L₀ : LiveVars} (hL : DeadPre K₀ ctx K L₀)
    : DeadL ctx₀ K₀ ctx K (addBorrowsF ctx L₀) where
  scope x hx := by
    rcases hx with hx | hx
    · rw [addBorrowsF_vars] at hx; exact hL.scope x (.inl hx)
    · rcases addBorrowsF_new ctx L₀ x hx with hx | hx | ⟨⟨p, hp⟩, -, -⟩
      · exact hL.scope x (.inr hx)
      · exact (hI.ucs x hx).1
      · exact hI.child_dom hp
  closed x hx p hp := by
    rcases addBorrowsF_new ctx L₀ x hx with hx | hx | ⟨-, -, hpar⟩
    · exact addBorrowsF_mem ctx L₀ p (hL.closed x hx p hp)
    · rw [(hI.ucs x hx).2] at hp; simp at hp
    · exact hpar p hp
  borrowable x hx := by
    rcases addBorrowsF_new ctx L₀ x hx with hx | hx | ⟨hc, -, -⟩
    · exact hL.borrowable x hx
    · exact .inl hx
    · exact .inr hc
  uc x hx := addBorrowsF_uncond ctx L₀ x (hI.uc₀ x hx)
  unowned := by
    obtain ⟨rk, hrk⟩ := h₀.ranked'
    obtain ⟨rk', hrk'⟩ := hI.ranked
    intro x
    induction hn : rk x using Nat.strongRecOn generalizing x with
    | _ m ih =>
      intro i hx hu hp
      have hxK : (K₀ x).isSome := by simp [hx]
      rcases h₀.unowned x i hx hu hp with hr | ⟨hD, -, hne, hpar⟩
      · exact addBorrowsF_uncond ctx L₀ x (hI.uc₀ x hr)
      · rcases Bool.eq_false_or_eq_true (L₀.vars.contains x) with hv | hv
        · exact addBorrowsF_mono ctx L₀ x (hL.unowned x i hx hu hp hv)
        rw [← hI.par₀ x hxK] at hpar hne
        refine addBorrowsF_closed ctx L₀ x (pathsLt_of_ranked hrk')
          (fun _ c _ hc => hI.child₀ c x (hpar c hc).2)
          (fun r _ hr => hI.child₀ r x (hpar r hr).2)
          ?_ hv
          fun q hq => ?_
        · obtain ⟨p, hp'⟩ := List.exists_mem_of_ne_nil _ hne
          have hp'' : p ∈ parentsOf ctx.derivedValMap x := by simpa using hp'
          exact ⟨p, hp'', hI.child₀ p x (hpar p hp'').2⟩
        · obtain ⟨⟨j, hj, hju, hpj⟩, hxq⟩ := hpar q hq
          have hlt := hrk q x hxq
          exact .inr (ih (rk q) (hn ▸ hlt) q rfl j hj hju hpj)

theorem DeadL.useVarsF
    (hI : DeadInv ctx₀ K₀ ctx K JK)
    {L : LiveVars} (hL : DeadL ctx₀ K₀ ctx K L)
    {xs : Array FVarId} (hxs : ∀ x ∈ xs, (K x).isSome)
    : DeadL ctx₀ K₀ ctx K (useVarsF ctx xs L) where
  scope y hy := by
    rcases hy with hy | hy
    · rcases (useVarsF_vars ctx xs L y).1 hy with hy | hy
      · exact hxs y hy
      · exact hL.scope y (.inl hy)
    · rcases useVarsF_new ctx xs L y hy with hy | ⟨-, -, ⟨p, hp⟩, -⟩
      · exact hL.scope y (.inr hy)
      · exact hI.child_dom hp
  closed y hy p hp := by
    rcases useVarsF_new ctx xs L y hy with hy | ⟨-, -, -, hpar⟩
    · exact useVarsF_mem ctx xs L p (hL.closed y hy p hp)
    · exact hpar p hp
  borrowable y hy := by
    rcases useVarsF_new ctx xs L y hy with hy | ⟨-, -, hc, -⟩
    · exact hL.borrowable y hy
    · exact .inr hc
  uc y hy := useVarsF_mono ctx xs L y (hL.uc y hy)
  unowned y i hy hu hp := useVarsF_mono ctx xs L y (hL.unowned y i hy hu hp)

theorem DeadL.useVarF
    (hI : DeadInv ctx₀ K₀ ctx K JK)
    {L : LiveVars} (hL : DeadL ctx₀ K₀ ctx K L)
    {x : FVarId} (hx : (K x).isSome)
    : DeadL ctx₀ K₀ ctx K (useVarF ctx x L) :=
  hL.useVarsF hI (by simp [hx])

theorem DeadL.useArgsF
    (hI : DeadInv ctx₀ K₀ ctx K JK)
    {L : LiveVars} (hL : DeadL ctx₀ K₀ ctx K L)
    {args : Array (Arg .impure)} (hargs : ∀ x, Arg.fvar x ∈ args → (K x).isSome)
    : DeadL ctx₀ K₀ ctx K (useArgsF ctx args L) :=
  hL.useVarsF hI fun x hx => hargs x ((mem_argsUsed args x).1 hx)

theorem DeadL.useLetValueF
    (hI : DeadInv ctx₀ K₀ ctx K JK)
    {L : LiveVars} (hL : DeadL ctx₀ K₀ ctx K L)
    {v : LetValue .impure} (hv : ∀ z, LetValue.fv v z → (K z).isSome)
    : DeadL ctx₀ K₀ ctx K (useLetValueF ctx v L) := by
  cases v <;> simp only [ExplicitRcModel.useLetValueF]
  all_goals
    first
    | exact hL
    | exact hL.useVarF hI (hv _ rfl)
    | exact hL.useArgsF hI fun z hz => hv z hz
    | refine hL.useVarsF hI fun z hz => ?_
      rw [Array.mem_append, mem_argsUsed] at hz
      rcases hz with hz | hz
      · simp only [List.mem_toArray, List.mem_singleton] at hz; exact hv z (.inl hz)
      · exact hv z (.inr hz)

theorem DeadL.ofCover
    {α : Type} {l : List α} {g : α → LiveVars} {L : LiveVars}
    (hne : l ≠ []) (hl : ∀ p ∈ l, DeadL ctx₀ K₀ ctx K (g p))
    (hv : ∀ z, L.vars.contains z = true ↔ ∃ p ∈ l, (g p).vars.contains z = true)
    (hb : ∀ z, L.borrows.contains z = true ↔ ∃ p ∈ l, (g p).borrows.contains z = true)
    : DeadL ctx₀ K₀ ctx K L := by
  have hmem : ∀ z, L.Mem z ↔ ∃ p ∈ l, (g p).Mem z := fun z => by grind [LiveVars.Mem]
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil l hne
  refine ⟨
    fun z hz => ?_,
    fun z hz q hq => ?_,
    fun z hz => ?_,
    fun z hz => (hb z).2 ⟨p₀, hp₀, (hl p₀ hp₀).uc z hz⟩,
    fun z i hz hu hpr => (hb z).2 ⟨p₀, hp₀, (hl p₀ hp₀).unowned z i hz hu hpr⟩
  ⟩
  · obtain ⟨p, hp, h⟩ := (hmem z).1 hz; exact (hl p hp).scope z h
  · obtain ⟨p, hp, h⟩ := (hb z).1 hz; exact (hmem q).2 ⟨p, hp, (hl p hp).closed z h q hq⟩
  · obtain ⟨p, hp, h⟩ := (hb z).1 hz; exact (hl p hp).borrowable z h

theorem jpMap_get!_empty (j : FVarId) : Std.TreeMap.get! (∅ : JPLiveVarMap) j = default := by
  have key
      : ∀ t : FVarIdMap.Tree LiveVars,
        Std.TreeMap.get? t j = none → Std.TreeMap.get! t j = default := by
    intro t h
    simp only [Std.TreeMap.get!_eq_getElem!, Std.TreeMap.getElem!_eq_get!_getElem?,
      ← Std.TreeMap.get?_eq_getElem?, h]
    rfl
  exact key ∅ (FVarIdMap.get?_empty j)

theorem jlOf_paramsCtx_empty (r : FVarIdHashSet) (ps : Array (Param .impure)) (j y : FVarId)
    : ¬ jlOf (paramsCtx { resetTargets := r } ps) j y := by
  unfold jlOf
  rw [paramsCtx_jp]
  erw [jpMap_get!_empty]
  rw [show (default : LiveVars).vars = ∅ from rfl]
  simp

theorem JLOf.paramsCtx_empty (r : FVarIdHashSet) (ps : Array (Param .impure))
    : JLOf (paramsCtx { resetTargets := r } ps) (fun _ => none) := fun j y =>
  ⟨fun h => absurd h (jlOf_paramsCtx_empty _ _ j y), fun ⟨_, h, _⟩ => by cases h⟩

theorem LOk.ofDead
    {R : FVarId → Prop} (h₀ : CtxInv R ctx₀ K₀)
    (hK : KOk K₀)
    {L : LiveVars} (hL : DeadL ctx₀ K₀ ctx₀ K₀ L)
    : LOk ctx₀ K₀ L where
  scope := hL.scope
  closed := hL.closed
  borrowable := hL.borrowable
  uc := hL.uc
  unowned := hL.unowned
  noToken x i hx hi := by
    obtain ⟨j, hj, ht⟩ := h₀.borrowable_ok hK (hL.borrowable x hx)
    rw [hi] at hj
    cases hj
    exact ht

/-! ## The model on dead code -/

variable (sp : Name → Array (Param .impure))

/--
The live variables that the model computes for `Code.RcPre` code satisfy the facts of `LOk` and
`CodeOk.jumps`, relative to the context `ctx₀`, `K₀` of an enclosing `cases`.
-/
theorem codeF_dead {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    (h₀ : CtxInv R ctx₀ K₀)
    : ∀ (jpp : FVarId → Array (Param .impure)) (c : Code .impure) (ctx : Context)
        {K : KCtx} {E : FVarId → Prop} {JK : JPreCtx},
      Code.RcPre S R retTy rl? JK K E c → DeadInv ctx₀ K₀ ctx K JK
        → DeadL ctx₀ K₀ ctx K (codeF sp jpp ctx c).2
          ∧ ∀ j jp Lj,
            JK j = some jp → ctx.jpLiveVarMap.get? j = some Lj → Code.JumpsTo c j
              → ∀ x, Lj.Mem x → (codeF sp jpp ctx c).2.Mem x
  | jpp, .let decl k, ctx, K, E, JK, hpre, hI => by
    have hx : K decl.fvarId = none := hpre.1
    have hfv : ∀ y, LetValue.fv decl.value y → y ≠ decl.fvarId := fun y hy hyx => by
      have := fv_dom hpre.2.1 y hy; rw [hyx, hx] at this; cases this
    have he := CtxExt.letCtx ctx decl (hI.not_key hx) hfv
    have hK' := fun z =>
      KCtx.bind_isSome_iff (K := K) (x := decl.fvarId) (ty := decl.type)
        (k := LetValue.rcKind decl.value) (c := LetValue.ctor? decl.value)
        (u := LetValue.Unowned R K decl.fvarId decl.value) (z := z)
    have hI' := hI.extend hx he (fv_dom hpre.2.1) hK'
    obtain ⟨ih, ihj⟩ := codeF_dead h₀ jpp k (letCtx ctx decl) hpre.2.2.2.2 hI'
    rw [codeF]
    refine ⟨
      ((ih.useLetValueF hI' fun z hz => KCtx.bind_isSome (fv_dom hpre.2.1 z hz)).erase hI hx he
        fun z => (hK' z).1),
      fun j jp Lj hj hLj hjt z hz => ?_
    ⟩
    obtain ⟨Lj', hLj', hpj⟩ := hI.jps j jp hj
    rw [hLj] at hLj'
    cases hLj'
    have hzK := hpj.scope z hz
    refine (erase_mem _ _ z).2 ⟨fun e => by subst e; simp [hx] at hzK, ?_⟩
    exact useLetValueF_mem _ (ihj j jp Lj hj (by rw [he.jp]; exact hLj) hjt z hz)
  | jpp, .letValues results f args k _, ctx, K, E, JK, hpre, hI => by
    obtain ⟨hfr, hnd, -, -, -, ⟨_, -, -, -, hlive⟩, hk⟩ := hpre
    have hpc : paramsCtx ctx results = results.toList.foldl ExplicitRcModel.paramCtx ctx := by
      unfold paramsCtx; rw [← Array.foldl_toList]
    obtain ⟨hI', hback, hch, hpar, hjp⟩ :=
      DeadInv.bindParams results.toList ctx K hnd (fun p hp => (hfr p hp).1) hI
    rw [← hpc] at hI' hback hch hpar hjp
    obtain ⟨ih, ihj⟩ := codeF_dead h₀ jpp k (paramsCtx ctx results) hk hI'
    have hL := hback _ ih
    have hargs : ∀ x, Arg.fvar x ∈ args → (K x).isSome := fun x hx => by
      obtain ⟨i, hi, -⟩ := toRc_live (hlive _ (Array.mem_toList_iff.2 hx)); simp [hi]
    rw [codeF]
    dsimp only
    rw [addDecForDeadParamsF_eq, deadSteps_snd]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun j jp Lj hj hLj hjt z hz => ?_⟩
    · intro y hy
      rcases hy with hy | hy
      · rcases (useArgsF_vars _ _ _ y).1 hy with hy | hy
        · exact hargs y hy
        · exact hL.scope y (.inl hy)
      · rcases useArgsF_new _ _ _ y hy with hy | ⟨-, -, ⟨p, hp⟩, -⟩
        · exact hL.scope y (.inr hy)
        · exact hI.child_dom ((hch p y).1 hp)
    · intro y hy p hp
      rcases useArgsF_new _ _ _ y hy with hy | ⟨-, -, ⟨q, hq⟩, hpar'⟩
      · exact useArgsF_mem _ _ _ _ (hL.closed y hy p hp)
      · have hyK : (K y).isSome := hI.child_dom ((hch q y).1 hq)
        have hny : y ∉ results.toList.map (·.fvarId) := fun hm => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm; rw [(hfr r hr).1] at hyK; cases hyK
        exact hpar' p (by rw [hpar y hny]; exact hp)
    · intro y hy
      rcases useArgsF_new _ _ _ y hy with hy | ⟨-, -, ⟨p, hp⟩, -⟩
      · exact hL.borrowable y hy
      · exact .inr ⟨p, (hch p y).1 hp⟩
    · intro y hy; exact useArgsF_mono _ _ _ _ (hL.uc y hy)
    · intro y i hy hu hp; exact useArgsF_mono _ _ _ _ (hL.unowned y i hy hu hp)
    · obtain ⟨Lj', hLj', hpj⟩ := hI.jps j jp hj
      rw [hLj] at hLj'; cases hLj'
      have hzK := hpj.scope z hz
      have hnz : z ∉ results.toList.map (·.fvarId) := fun hm => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm; rw [(hfr r hr).1] at hzK; cases hzK
      have hzk := ihj j jp Lj hj (by rw [hjp]; exact hLj) hjt z hz
      refine useArgsF_mem _ _ _ _ ?_
      rcases hzk with hzk | hzk
      · exact .inl ((eraseAll_vars _ _ z).2 ⟨hzk, hnz⟩)
      · exact .inr ((eraseAll_borrows _ _ z).2 ⟨hzk, hnz⟩)
  | jpp, .jp ⟨j, bn, ps, ty, b⟩ k, ctx, K, E, JK, hpre, hI => by
    obtain ⟨hjn, hfr, hnd, hjt, hpb, hpk⟩ := hpre
    have hpk' : Code.RcPre S R retTy rl? (JK.set j (jpPre JK ps b)) K (fun _ => False) k := hpk
    have hbody : DeadInv ctx₀ K₀ (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) (K.bindParams ps.toList) JK
        ∧ ∀ L, DeadL ctx₀ K₀ (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) (K.bindParams ps.toList) L
            → DeadL ctx₀ K₀ ctx K (eraseAll L ps.toList) := by
      rcases addJoinParent_cases (paramsCtx ctx ps) ⟨j, bn, ps, ty, b⟩ k with
          hunch | ⟨p, c, parent, hps, hpb', -, -, hk, hne, hok, -, hadd⟩
      · have heq : jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k = paramsCtx ctx ps := hunch
        rw [heq]
        have hpc : paramsCtx ctx ps = ps.toList.foldl ExplicitRcModel.paramCtx ctx := by
          unfold paramsCtx; rw [← Array.foldl_toList]
        rw [hpc]
        obtain ⟨h1, h2, -⟩ := DeadInv.bindParams ps.toList ctx K hnd hfr hI
        exact ⟨h1, h2⟩
      · dsimp only [FunDecl.params] at hps
        subst hps
        have heq : jpBodyCtx ctx ⟨j, bn, #[p], ty, b⟩ k
            = (ExplicitRcModel.paramCtx ctx p).addDerivedValue #[parent] p.fvarId := by
          unfold jpBodyCtx; dsimp only [FunDecl.params]; rw [hadd]; rfl
        rw [heq]
        have hp : K p.fvarId = none := hfr p (by simp)
        have hparK : (K parent).isSome = true := by
          subst hk
          rcases c with ⟨tn, rt, discr, ⟨alts⟩⟩
          obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil alts hne
          obtain ⟨d, idx, hh, ha0c, hdv, -⟩ := hok a₀ ha₀
          obtain ⟨-, i, hd, -, -, halts, -⟩ := hpk'
          have hap := alts_rcPre_mem halts a₀ ha₀
          cases a₀ with
          | ctorAlt info body h =>
            simp only [Alt.getCode] at ha0c
            subst ha0c
            have hv := hap.2.1
            rw [hdv] at hv
            have hK' := fv_dom hv parent (by simp [LetValue.fv])
            rwa [refine_isSome] at hK'
          | default body =>
            simp only [Alt.getCode] at ha0c
            subst ha0c
            have hv := hap.2.1
            rw [hdv] at hv
            exact fv_dom hv parent (by simp [LetValue.fv])
          | alt _ _ _ _ => exact hap.elim
        have hne_pp : parent ≠ p.fvarId := fun e => by subst e; simp [hp] at hparK
        have he := CtxExt.paramCtx_parent ctx p parent (hI.not_key hp) hpb' hne_pp
        have hK' : ∀ z, (K.bindParams [p] z).isSome ↔ z = p.fvarId ∨ (K z).isSome := by
          intro z; simp only [KCtx.bindParams]; exact KCtx.bind_isSome_iff
        refine ⟨hI.extend hp he (fun q hq => hq ▸ hparK) hK', fun L hL => ?_⟩
        refine (hL.erase hI hp he (fun z => (hK' z).1)).congrL (fun z => ?_) (fun z => ?_)
        · rw [Bool.eq_iff_iff, eraseAll_vars, erase_vars]; simp [and_comm]
        · rw [Bool.eq_iff_iff, eraseAll_borrows, erase_borrows]; simp [and_comm]
    obtain ⟨hIb, hback⟩ := hbody
    obtain ⟨ihb, ihbj⟩ := codeF_dead h₀ jpp b (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) hpb hIb
    have hLj := hback _ ihb
    have hIk := hI.insertJp j (jpPre JK ps b) _ hLj.toPre
    obtain ⟨ihk, ihkj⟩ := codeF_dead h₀
      (fun x => if x == j then jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2 else jpp x)
      k _ hpk' hIk
    rw [codeF]
    dsimp only
    rw [addDecForDeadParamsF_jpParamsF, addDecForDeadParamsF_eq, deadSteps_snd] at *
    refine ⟨ihk.congr rfl rfl fun _ => rfl, fun j' jp' Lj' hj' hLj' hjt' z hz => ?_⟩
    have hjj : j' ≠ j := fun e => by subst e; rw [hjn] at hj'; cases hj'
    have hj'' : JK.set j (jpPre JK ps b) j' = some jp' := by
      simp only [JPreCtx.set, hjj, ite_false]; exact hj'
    have hLj''
        : Std.TreeMap.get?
            (ctx.jpLiveVarMap.insert j
              (eraseAll (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2 ps.toList))
            j'
          = some Lj' := by
      rw [FVarIdMap.get?_insert]; simp only [hjj, ite_false]; exact hLj'
    rcases hjt' with hjt' | hjt'
    · have hzb := ihbj j' jp' Lj' hj' (by rw [jpBodyCtx_jp]; exact hLj') hjt' z hz
      obtain ⟨Lj₀, hLj₀, hpj⟩ := hI.jps j' jp' hj'
      rw [hLj'] at hLj₀
      cases hLj₀
      have hzK := hpj.scope z hz
      have hzps : z ∉ ps.toList.map (·.fvarId) := fun hm => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
        rw [hfr q hq] at hzK
        cases hzK
      refine ihkj j (jpPre JK ps b)
        (eraseAll (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2 ps.toList)
        (by simp [JPreCtx.set]) (by rw [FVarIdMap.get?_insert]; simp) hjt z ?_
      rcases hzb with hzb | hzb
      · exact .inl ((eraseAll_vars _ _ z).2 ⟨hzb, hzps⟩)
      · exact .inr ((eraseAll_borrows _ _ z).2 ⟨hzb, hzps⟩)
    · exact ihkj j' jp' Lj' hj'' hLj'' hjt' z hz
  | jpp, .cases ⟨tn, rt, d, ⟨alts⟩⟩, ctx, K, E, JK, hpre, hI => by
    obtain ⟨hne, i, hd, -, -, halts, -⟩ := hpre
    have hdK : (K d).isSome := by simp [hd]
    have ih
        : ∀ a ∈ alts,
          DeadL ctx₀ K₀ ctx K (codeF sp jpp (altCtx ctx d a) a.getCode).2
            ∧ ∀ j jp Lj,
              JK j = some jp → ctx.jpLiveVarMap.get? j = some Lj → Code.JumpsTo a.getCode j
                → ∀ x, Lj.Mem x → (codeF sp jpp (altCtx ctx d a) a.getCode).2.Mem x := by
      intro a ha
      have hap := alts_rcPre_mem halts a ha
      have hlt :=
        Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (a := a)
          (Array.mem_toList_iff.1 ha)
      match a, hap, hlt with
      | .ctorAlt info k h, hap, hlt =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        have hIa : DeadInv ctx₀ K₀ (ctorAltCtx ctx d info) (K.refine d info) JK :=
          hI.congr rfl rfl rfl fun _ => refine_isSome
        obtain ⟨h1, h2⟩ := codeF_dead h₀ jpp k _ hap hIa
        exact ⟨h1.congr rfl rfl fun _ => refine_isSome, h2⟩
      | .default k, hap, hlt =>
        have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
        exact codeF_dead h₀ jpp k ctx hap hI
    have key
        : ∀ f : Alt .impure → Alt .impure × LiveVars,
          (∀ a ∈ alts, (f a).2 = (codeF sp jpp (altCtx ctx d a) a.getCode).2)
            → let L :=
                useVarF ctx d ((alts.map f).foldl (fun acc x => acc.union x.2) {})
              DeadL ctx₀ K₀ ctx K L
                ∧ ∀ j jp Lj,
                  JK j = some jp → ctx.jpLiveVarMap.get? j = some Lj
                    → Code.JumpsTo (.cases ⟨tn, rt, d, ⟨alts⟩⟩) j
                    → ∀ x, Lj.Mem x → L.Mem x := by
      intro f hf L
      have hcov := fun z => foldl_union (fun x : Alt .impure × LiveVars => x.2) z (alts.map f) {}
      have hv
          : ∀ z,
            ((alts.map f).foldl (fun (acc : LiveVars) x => acc.union x.2) {}).vars.contains z = true
              ↔ ∃ a ∈ alts,
                (codeF sp jpp (altCtx ctx d a) a.getCode).2.vars.contains z = true := fun z => by
        rw [(hcov z).1]
        simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or, List.mem_map]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, hz⟩; exact ⟨a, ha, by rw [← hf a ha]; exact hz⟩
        · rintro ⟨a, ha, hz⟩; exact ⟨_, ⟨a, ha, rfl⟩, by rw [hf a ha]; exact hz⟩
      have hb
          : ∀ z,
            ((alts.map f).foldl (fun (acc : LiveVars) x => acc.union x.2) {}).borrows.contains z
                = true
              ↔ ∃ a ∈ alts,
                (codeF sp jpp (altCtx ctx d a) a.getCode).2.borrows.contains z = true := fun z => by
        rw [(hcov z).2]
        simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or, List.mem_map]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, hz⟩; exact ⟨a, ha, by rw [← hf a ha]; exact hz⟩
        · rintro ⟨a, ha, hz⟩; exact ⟨_, ⟨a, ha, rfl⟩, by rw [hf a ha]; exact hz⟩
      refine ⟨
        (DeadL.ofCover hne (fun a ha => (ih a ha).1) hv hb).useVarF hI hdK,
        fun j jp Lj hj hLj hjt z hz => useVarF_mem _ _ _ _ ?_
      ⟩
      simp only [Code.JumpsTo, Alts.jumpsTo_iff] at hjt
      obtain ⟨a, ha, hjt⟩ := hjt
      rcases (ih a ha).2 j jp Lj hj hLj hjt z hz with hm | hm
      · exact .inl ((hv z).2 ⟨a, ha, hm⟩)
      · exact .inr ((hb z).2 ⟨a, ha, hm⟩)
    rw [codeF]
    simp only [Cases.alts, arr_map_mk, ← Array.foldl_toList]
    exact key _ fun a ha => by
      cases a with
      | ctorAlt => rfl
      | default => rfl
      | alt => exact (alts_rcPre_mem halts _ ha).elim
  | jpp, .jmp j as, ctx, K, E, JK, hpre, hI => by
    obtain ⟨jp, hjp, -, -, hl, -⟩ := hpre
    obtain ⟨Lj, hLj, hpj⟩ := hI.jps j jp hjp
    rw [codeF]
    dsimp only
    rw [treeMap_get!_of_get? hLj]
    refine ⟨
      (DeadL.addBorrowsF h₀ hI hpj).useArgsF hI fun z hz => ?_,
      fun j' jp' Lj' hj' hLj' hjt z hz => ?_
    ⟩
    · obtain ⟨i, hi, -⟩ := toRc_live (hl _ (Array.mem_toList_iff.2 hz)); simp [hi]
    · have hjj : j' = j := hjt
      subst hjj
      rw [hLj] at hLj'
      cases hLj'
      exact useArgsF_mem _ _ _ _ (addBorrowsF_mem _ _ _ hz)
  | jpp, .return x, ctx, K, E, JK, hpre, hI => by
    obtain ⟨i, hi, -⟩ := hpre
    rw [codeF]
    refine ⟨
      (DeadL.addBorrowsF h₀ hI ⟨?_, ?_, ?_, ?_⟩).useVarF hI (by simp [hi]),
      fun _ _ _ _ _ hjt => hjt.elim
    ⟩
    all_goals intro z; simp [LiveVars.Mem]
  | jpp, .returnValues args _, ctx, K, E, JK, hpre, hI => by
    obtain ⟨_, objs, t, -, -, has, -, hobjs, it, ht, -⟩ := hpre
    rw [codeF]
    refine ⟨
      (DeadL.addBorrowsF h₀ hI ⟨?_, ?_, ?_, ?_⟩).useArgsF hI fun z hz => ?_,
      fun _ _ _ _ _ hjt => hjt.elim
    ⟩
    · intro w; simp [LiveVars.Mem]
    · intro w; simp
    · intro w; simp
    · intro w; simp
    · have hz' : Arg.fvar z ∈ objs ++ [.fvar t] := by rw [← has]; exact Array.mem_toList_iff.2 hz
      rcases List.mem_append.1 hz' with hz' | hz'
      · obtain ⟨i, hi, -⟩ := toRc_live (hobjs _ hz').2; simp [hi]
      · simp only [List.mem_singleton, Arg.fvar.injEq] at hz'; subst hz'; simp [ht]
  | jpp, .unreach _, ctx, K, E, JK, _, hI => by
    rw [codeF]
    refine ⟨DeadL.addBorrowsF h₀ hI ⟨?_, ?_, ?_, ?_⟩, fun _ _ _ _ _ hjt => hjt.elim⟩
    all_goals intro z; simp [LiveVars.Mem]
  | jpp, .uset x _ y k _, ctx, K, E, JK, hpre, hI => by
    obtain ⟨-, ⟨i, hi, -⟩, -, -, hk⟩ := hpre
    obtain ⟨ih, ihj⟩ := codeF_dead h₀ jpp k ctx hk hI
    rw [codeF]
    exact ⟨
      ih.useVarF hI (by simp [hi]),
      fun j jp Lj hj hLj hjt z hz => useVarF_mem _ _ _ _ (ihj j jp Lj hj hLj hjt z hz)
    ⟩
  | jpp, .sset x _ _ y _ k _, ctx, K, E, JK, hpre, hI => by
    obtain ⟨-, ⟨i, hi, -⟩, -, -, -, hk⟩ := hpre
    obtain ⟨ih, ihj⟩ := codeF_dead h₀ jpp k ctx hk hI
    rw [codeF]
    exact ⟨
      ih.useVarF hI (by simp [hi]),
      fun j jp Lj hj hLj hjt z hz => useVarF_mem _ _ _ _ (ihj j jp Lj hj hLj hjt z hz)
    ⟩
  | _, .oset .., _, _, _, _, hpre, _
  | _, .setTag .., _, _, _, _, hpre, _
  | _, .inc .., _, _, _, _, hpre, _
  | _, .dec .., _, _, _, _, hpre, _
  | _, .del .., _, _, _, _, hpre, _
  | _, .fun .., _, _, _, _, hpre, _ =>
    hpre.elim
termination_by _ c => sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

end Lean.Compiler.LCNF.ExplicitRcModel
