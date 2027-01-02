module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic

/-!
The invariants of the typing proof of `explicitRc`: how the reader context of the pass relates to
the typing context `K` of the precondition (`CtxInv`), which live variables the pass computes
(`LOk`), and what it records about join points (`JInv`). The output of the pass for live variables
`L` is typed in the canonical context `canon K E L D`: owned variables hold one reference, borrowed
ones are backed by their parents in the derived value tree.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

def paOf (D : DerivedValMap) (x : FVarId) : List FVarId := (parentsOf D x).toList

/-- The number of references of `x` in the canonical context. -/
def ownCount (L : LiveVars) (x : FVarId) : Nat :=
  if L.vars.contains x = true ∧ L.borrows.contains x = false then 1 else 0

noncomputable def canon (K : KCtx) (E : FVarId → Prop) (L : LiveVars) (D : DerivedValMap) : RcCtx :=
  ctxOf K E (fun x => L.borrows.contains x = true) (ownCount L) (paOf D)

/-- Facts about the types and kinds of a typing context. -/
structure KOk (K : KCtx) : Prop where
  possRef : ∀ x i, K x = some i → i.kind ≠ .nonref → i.ty.isPossibleRef = true
  token : ∀ x i, K x = some i → i.kind = .token → i.ty = ImpureType.tobject
  unowned : ∀ x i, K x = some i → i.unowned → i.kind ≠ .token

/-- What the pass records about a variable agrees with its typing. -/
structure VarInfoOk (i : KInfo) (vi : VarInfo) : Prop where
  possRef : vi.isPossibleRef = true ↔ i.kind ≠ .nonref
  defRef : vi.isDefiniteRef = true → i.IsPtr
  nonrefDef : i.kind = .nonref → vi.isDefiniteRef = false
  persistent : vi.persistent = true → i.kind = .persistent ∨ i.kind = .nonref
  ctor
    : ∀ c,
      vi.ctorInfo = some c → vi.isPossibleRef = true
        → c.isRef = true ∧ ∃ c', i.ctor? = some c' ∧ c'.isRef = true ∧ c'.size = c.size
  token : i.kind = .token → vi.isDefiniteRef = false ∧ vi.ctorInfo = none ∧ vi.persistent = false

/-- The reader context of the pass agrees with the typing context `K`. -/
structure CtxInv (R : FVarId → Prop) (ctx : Context) (K : KCtx) : Prop where
  resetTargets : ∀ x, ctx.resetTargets.contains x = true ↔ R x
  vm : ∀ x i, K x = some i → ∃ vi, ctx.varMap.get? x = some vi ∧ VarInfoOk i vi
  vm_dom : ∀ x, (ctx.varMap.get? x).isSome → (K x).isSome
  dm_keys : ∀ x, x ∈ ctx.derivedValMap → ∃ i, K x = some i ∧ i.kind ≠ .token
  dm_parents
    : ∀ x p,
      x ∈ ctx.derivedValMap → p ∈ parentsOf ctx.derivedValMap x
        → ∃ i, K p = some i ∧ ¬ IsIgnoredTy i.ty ∧ i.kind ≠ .token
  dm_child
    : ∀ p c,
      c ∈ childrenOf ctx.derivedValMap p
        → c ∈ ctx.derivedValMap ∧ p ∈ parentsOf ctx.derivedValMap c ∧ ¬ R c
  dm_child_ref
    : ∀ p c, c ∈ childrenOf ctx.derivedValMap p → ∃ i, K c = some i ∧ i.ty.isPossibleRef = true
  dm_par_child
    : ∀ p c,
      c ∈ ctx.derivedValMap → p ∈ parentsOf ctx.derivedValMap c → p ∈ ctx.derivedValMap → ¬ R c
        → c ∈ childrenOf ctx.derivedValMap p
  ranked : ∃ rk, Ranked ctx.derivedValMap rk
  uc
    : ∀ r ∈ ctx.unconditionalBorrows,
      ((∃ i, K r = some i ∧ i.ty.isPossibleRef = true) → r ∈ ctx.derivedValMap)
        ∧ parentsOf ctx.derivedValMap r = #[] ∧ ∃ i, K r = some i ∧ i.unowned
  pers : ∀ x i, K x = some i → i.kind = .persistent → x ∈ ctx.unconditionalBorrows
  unowned
    : ∀ x i,
      K x = some i → i.unowned → i.ty.isPossibleRef = true
        → x ∈ ctx.unconditionalBorrows
          ∨ (x ∈ ctx.derivedValMap ∧ ¬ R x ∧ (parentsOf ctx.derivedValMap x).toList ≠ []
            ∧ ∀ p ∈ parentsOf ctx.derivedValMap x,
              (∃ j, K p = some j ∧ j.unowned ∧ j.ty.isPossibleRef = true)
                ∧ x ∈ childrenOf ctx.derivedValMap p)

/-- Facts about the live variables `L` computed in context `ctx` with typing context `K`. -/
structure LOk (ctx : Context) (K : KCtx) (L : LiveVars) : Prop where
  scope : ∀ x, L.Mem x → (K x).isSome
  closed : ∀ x, L.borrows.contains x = true → ∀ p ∈ parentsOf ctx.derivedValMap x, L.Mem p
  borrowable
    : ∀ x,
      L.borrows.contains x = true
        → x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p
  uc : ∀ x ∈ ctx.unconditionalBorrows, L.borrows.contains x = true
  unowned
    : ∀ x i, K x = some i → i.unowned → i.ty.isPossibleRef = true → L.borrows.contains x = true
  noToken : ∀ x i, L.borrows.contains x = true → K x = some i → i.kind ≠ .token

/-- `K` arises from `Kj` by binding variables and refining discriminants. -/
def KSub (Kj K : KCtx) : Prop :=
  ∀ x i,
    Kj x = some i
      → ∃ i',
        K x = some i' ∧ i'.ty = i.ty ∧ (i'.unowned ↔ i.unowned)
          ∧ (i'.kind = i.kind ∨ (i'.kind = .nonref ∧ (i.kind = .obj ∨ i.kind = .persistent)))
          ∧ (i.ctor? = none ∨ i'.ctor? = i.ctor?)

/-- The facts about the live variables of a join point body that jumps rely on. -/
structure JLOk (Kj : KCtx) (Lj : LiveVars) (Dj : DerivedValMap) : Prop where
  scope : ∀ x, Lj.Mem x → (Kj x).isSome
  closed : ∀ x, Lj.borrows.contains x = true → ∀ p ∈ paOf Dj x, Lj.Mem p
  unowned
    : ∀ x i, Kj x = some i → i.unowned → i.ty.isPossibleRef = true → Lj.borrows.contains x = true
  noToken : ∀ x i, Lj.borrows.contains x = true → Kj x = some i → i.kind ≠ .token
  parents
    : ∀ x,
      Lj.borrows.contains x = true
        → ∀ p ∈ paOf Dj x, ∃ i, Kj p = some i ∧ ¬ IsIgnoredTy i.ty ∧ i.kind ≠ .token

/-- What the pass and the typing record about the join points in scope. -/
def JInv
    (ctx : Context) (K : KCtx) (E : FVarId → Prop) (JK : JPreCtx) (J : RcJCtx)
    (jpp : FVarId → Array (Param .impure))
    : Prop :=
  ∀ j,
    match JK j with
    | none => J j = none
    | some jp =>
      ∃ Kj Lj Dj,
        ctx.jpLiveVarMap.get? j = some Lj
          ∧ J j = some ⟨jp.params, canon Kj (fun _ => False) Lj Dj, fun _ => []⟩ ∧ jpp j = jp.params
          ∧ (∀ x, Lj.vars.contains x = true ↔ jp.live x) ∧ KOk Kj ∧ KSub Kj K ∧ JLOk Kj Lj Dj
          ∧ (∀ x, (Kj x).isSome → paOf Dj x = paOf ctx.derivedValMap x) ∧ (∀ x, E x → Kj x = none)
          ∧ (∀ x,
            Lj.borrows.contains x = true
              → x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p)
          ∧ (∀ x, (Kj x).isSome → x ∈ ctx.unconditionalBorrows → Lj.borrows.contains x = true)

/-! ## Live variables -/

section

variable {R : FVarId → Prop} {ctx : Context} {K : KCtx}

theorem CtxInv.child_key
    (h : CtxInv R ctx K) {p c : FVarId} (hc : c ∈ childrenOf ctx.derivedValMap p)
    : ∃ i, K c = some i ∧ i.kind ≠ .token :=
  h.dm_keys c (h.dm_child p c hc).1

theorem CtxInv.uc_key
    (hK : KOk K) (h : CtxInv R ctx K) {r : FVarId} (hr : r ∈ ctx.unconditionalBorrows)
    : ∃ i, K r = some i ∧ i.kind ≠ .token := by
  obtain ⟨i, hi, hu⟩ := (h.uc r hr).2.2
  exact ⟨i, hi, hK.unowned r i hi hu⟩

theorem CtxInv.borrowable_ok
    (hK : KOk K) (h : CtxInv R ctx K)
    {x : FVarId} (hx : x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p)
    : ∃ i, K x = some i ∧ i.kind ≠ .token := by
  rcases hx with hx | ⟨p, hp⟩
  · exact h.uc_key hK hx
  · exact h.child_key hp

theorem CtxInv.pathsLt (h : CtxInv R ctx K) (x : FVarId)
    : PathsLt ctx.derivedValMap x ctx.derivedValMap.size := by
  obtain ⟨rk, hr⟩ := h.ranked
  exact pathsLt_of_ranked hr x

theorem CtxInv.ranked' (h : CtxInv R ctx K)
    : ∃ rk : FVarId → Nat, ∀ p c, c ∈ childrenOf ctx.derivedValMap p → rk p < rk c := by
  obtain ⟨rk, hr⟩ := h.ranked
  exact ⟨rk, hr.child_rank⟩

/-- The facts of `LOk` that `addBorrows` needs from the live variables it starts with. -/
structure LPre (ctx : Context) (K : KCtx) (L : LiveVars) : Prop where
  scope : ∀ x, L.Mem x → (K x).isSome
  closed : ∀ x, L.borrows.contains x = true → ∀ p ∈ parentsOf ctx.derivedValMap x, L.Mem p
  borrowable
    : ∀ x,
      L.borrows.contains x = true
        → x ∈ ctx.unconditionalBorrows ∨ ∃ p, x ∈ childrenOf ctx.derivedValMap p
  unowned
    : ∀ x i,
      K x = some i → i.unowned → i.ty.isPossibleRef = true → L.vars.contains x = true
        → L.borrows.contains x = true

theorem LPre.empty : LPre ctx K {} where
  scope x h := by rcases h with h | h <;> simp at h
  closed x h := by simp at h
  borrowable x h := by simp at h
  unowned x _ _ _ _ h := by simp at h

/-- All unowned variables are borrowed after `addBorrows`. -/
theorem unowned_addBorrows (h : CtxInv R ctx K) {L₀ : LiveVars} (hL : LPre ctx K L₀)
    : ∀ x i,
      K x = some i → i.unowned → i.ty.isPossibleRef = true
        → (addBorrowsF ctx L₀).borrows.contains x = true := by
  obtain ⟨rk, hrk⟩ := h.ranked'
  intro x
  induction hn : rk x using Nat.strongRecOn generalizing x with
  | _ m ih =>
    intro i hx hu hp
    rcases h.unowned x i hx hu hp with hr | ⟨hD, hR, hne, hpar⟩
    · exact addBorrowsF_uncond ctx L₀ x hr
    · rcases Bool.eq_false_or_eq_true (L₀.vars.contains x) with hv | hv
      · exact addBorrowsF_mono ctx L₀ x (hL.unowned x i hx hu hp hv)
      refine addBorrowsF_closed ctx L₀ x h.pathsLt ?_ ?_ ?_ hv ?_
      · grind
      · grind
      · obtain ⟨p, hp'⟩ := List.exists_mem_of_ne_nil _ hne
        have hp'' : p ∈ parentsOf ctx.derivedValMap x := by simpa using hp'
        exact ⟨p, hp'', (hpar p hp'').2⟩
      · intro q hq
        obtain ⟨⟨j, hj, hju, hpj⟩, hxq⟩ := hpar q hq
        have hlt := hrk q x hxq
        exact .inr (ih (rk q) (hn ▸ hlt) q rfl j hj hju hpj)

/-- `addBorrows` establishes `LOk`. -/
theorem LOk.addBorrowsF (h : CtxInv R ctx K) (hK : KOk K) {L₀ : LiveVars} (hL : LPre ctx K L₀)
    : LOk ctx K (addBorrowsF ctx L₀) where
  scope x hx := by
    rcases hx with hx | hx
    · rw [addBorrowsF_vars] at hx; exact hL.scope x (.inl hx)
    · rcases addBorrowsF_new ctx L₀ x hx with hx | hx | ⟨hc, -, -⟩
      · exact hL.scope x (.inr hx)
      · obtain ⟨i, hi, -⟩ := h.uc_key hK hx; simp [hi]
      · obtain ⟨p, hp⟩ := hc
        obtain ⟨i, hi, -⟩ := h.child_key hp
        simp [hi]
  closed x hx p hp := by
    rcases addBorrowsF_new ctx L₀ x hx with hx | hx | ⟨-, -, hpar⟩
    · exact addBorrowsF_mem ctx L₀ p (hL.closed x hx p hp)
    · rw [(h.uc x hx).2.1] at hp; simp at hp
    · exact hpar p hp
  borrowable x hx := by
    rcases addBorrowsF_new ctx L₀ x hx with hx | hx | ⟨hc, -, -⟩
    · exact hL.borrowable x hx
    · exact .inl hx
    · exact .inr hc
  uc x hx := addBorrowsF_uncond ctx L₀ x hx
  unowned := unowned_addBorrows h hL
  noToken x i hx hi := by
    rcases addBorrowsF_new ctx L₀ x hx with hx | hx | ⟨hc, -, -⟩
    · obtain ⟨j, hj, hjt⟩ := h.borrowable_ok hK (hL.borrowable x hx)
      rw [hi] at hj
      cases hj
      exact hjt
    · obtain ⟨j, hj, hjt⟩ := h.uc_key hK hx; rw [hi] at hj; cases hj; exact hjt
    · obtain ⟨p, hp⟩ := hc
      obtain ⟨j, hj, hjt⟩ := h.child_key hp
      rw [hi] at hj
      cases hj
      exact hjt

theorem LOk.useVarsF
    (h : CtxInv R ctx K)
    {L : LiveVars} (hL : LOk ctx K L)
    {xs : Array FVarId} (hxs : ∀ x ∈ xs, (K x).isSome)
    : LOk ctx K (useVarsF ctx xs L) where
  scope y hy := by
    rcases hy with hy | hy
    · rcases (useVarsF_vars ctx xs L y).1 hy with hy | hy
      · exact hxs y hy
      · exact hL.scope y (.inl hy)
    · rcases useVarsF_new ctx xs L y hy with hy | ⟨-, -, ⟨p, hp⟩, -⟩
      · exact hL.scope y (.inr hy)
      · obtain ⟨i, hi, -⟩ := h.child_key hp; simp [hi]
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
  noToken y i hy hi := by
    rcases useVarsF_new ctx xs L y hy with hy | ⟨-, -, ⟨p, hp⟩, -⟩
    · exact hL.noToken y i hy hi
    · obtain ⟨j, hj, hjt⟩ := h.child_key hp; rw [hi] at hj; cases hj; exact hjt

theorem LOk.useVarF
    (h : CtxInv R ctx K)
    {L : LiveVars} (hL : LOk ctx K L)
    {x : FVarId} (hx : (K x).isSome)
    : LOk ctx K (useVarF ctx x L) :=
  hL.useVarsF h (by simp [hx])

theorem LOk.useArgsF
    (h : CtxInv R ctx K)
    {L : LiveVars} (hL : LOk ctx K L)
    {args : Array (Arg .impure)} (hargs : ∀ x, Arg.fvar x ∈ args → (K x).isSome)
    : LOk ctx K (useArgsF ctx args L) :=
  hL.useVarsF h fun x hx => hargs x ((mem_argsUsed args x).1 hx)

end

end Lean.Compiler.LCNF.ExplicitRcModel
