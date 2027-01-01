module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Types

/-!
Binding a variable in the reader context of `explicitRc` preserves `CtxInv`, given what the binding
adds to the variable map, the unconditional borrows, and the derived value tree.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

theorem ne_of_some {K : KCtx} {x z : FVarId} (hx : K x = none) {i : KInfo} (hz : K z = some i)
    : z ≠ x := by
  rintro rfl; rw [hx] at hz; cases hz

theorem CtxInv.not_key (h : CtxInv R ctx K) {x : FVarId} (hx : K x = none)
    : x ∉ ctx.derivedValMap := fun hm => by
  obtain ⟨i, hi, -⟩ := h.dm_keys x hm
  rw [hx] at hi
  cases hi

theorem le_sum_map {f : FVarId → Nat}
    : ∀ {l : List FVarId} {p : FVarId}, p ∈ l → f p ≤ (l.map f).sum
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by
    simp only [List.map_cons, List.sum_cons]; have := le_sum_map (f := f) h; omega

theorem CtxInv.extend
    {R : FVarId → Prop} {ctx ctx' : Context} {K : KCtx} (h : CtxInv R ctx K) (_hK : KOk K)
    {x : FVarId} {ty : Expr} {kind : RcKind} {c : Option CtorInfo} {u : Prop} {vi : VarInfo}
    {hasEntry isRoot : Prop} {qs : Array FVarId} (hx : K x = none)
    (hR : ctx'.resetTargets = ctx.resetTargets)
    (hvm : ∀ z, ctx'.varMap.get? z = if z = x then some vi else ctx.varMap.get? z)
    (huc : ∀ z, z ∈ ctx'.unconditionalBorrows ↔ z ∈ ctx.unconditionalBorrows ∨ (z = x ∧ isRoot))
    (hmem : ∀ z, z ∈ ctx'.derivedValMap ↔ (z = x ∧ hasEntry) ∨ z ∈ ctx.derivedValMap)
    (hpx : parentsOf ctx'.derivedValMap x = qs)
    (hpz : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    (hcx : childrenOf ctx'.derivedValMap x = [])
    (hcz : ∀ z,
      z ≠ x
        → ∀ y,
          y ∈ childrenOf ctx'.derivedValMap z
            ↔ y ∈ childrenOf ctx.derivedValMap z
              ∨ (y = x ∧ hasEntry ∧ ¬ R x ∧ z ∈ qs ∧ z ∈ ctx.derivedValMap))
    (hqs : ∀ p ∈ qs, ∃ i, K p = some i ∧ ¬ IsIgnoredTy i.ty ∧ i.kind ≠ .token)
    (hentry : hasEntry → (if ty.isPossibleRef then kind else .nonref) ≠ .token)
    (hety : ∀ z ∈ qs, hasEntry → ty.isPossibleRef = true)
    (hroot : isRoot → u ∧ qs = #[] ∧ (ty.isPossibleRef = true → hasEntry))
    (hu : ty.isPossibleRef = true → u
      → isRoot ∨ (hasEntry ∧ ¬ R x ∧ qs.toList ≠ []
        ∧ ∀ p ∈ qs, ∃ j, K p = some j ∧ j.unowned ∧ j.ty.isPossibleRef = true))
    (hpers : (if ty.isPossibleRef then kind else .nonref) = .persistent → isRoot)
    (hvi : VarInfoOk ⟨if ty.isPossibleRef then kind else .nonref, ty, c, u⟩ vi)
    : CtxInv R ctx' (K.bind x ty kind c u) := by
  have hxD := h.not_key hx
  have hK' : ∀ z i, K z = some i → K.bind x ty kind c u z = some i := fun z i hz => by
    rw [KCtx.bind_ne _ _ _ _ _ (ne_of_some hx hz)]; exact hz
  have hqx : ∀ p ∈ qs, p ≠ x := fun p hp => by obtain ⟨i, hi, -⟩ := hqs p hp; exact ne_of_some hx hi
  refine {
    resetTargets := fun z => by rw [hR]; exact h.resetTargets z
    vm := fun z i hz => ?_
    vm_dom := fun z hz => ?_
    dm_keys := fun z hz => ?_
    dm_parents := fun z p hz hp => ?_
    dm_child := fun p y hy => ?_
    dm_child_ref := fun p y hy => ?_
    dm_par_child := fun p y hy hp hpD hR' => ?_
    ranked := ?_
    uc := fun r hr => ?_
    pers := fun z i hz hk => ?_
    unowned := fun z i hz hu' hp => ?_
  }
  · rw [hvm]
    by_cases hzx : z = x
    · subst hzx
      rw [KCtx.bind_self] at hz
      cases hz
      exact ⟨vi, by simp, hvi⟩
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz
      simp only [hzx, ite_false]
      exact h.vm z i hz
  · rw [hvm] at hz
    by_cases hzx : z = x
    · subst hzx; simp [KCtx.bind_self]
    · simp only [hzx, ite_false] at hz
      rw [KCtx.bind_ne _ _ _ _ _ hzx]
      exact h.vm_dom z hz
  · rcases (hmem z).1 hz with ⟨rfl, he⟩ | hz
    · exact ⟨_, KCtx.bind_self .., hentry he⟩
    · obtain ⟨i, hi, ht⟩ := h.dm_keys z hz
      exact ⟨i, hK' z i hi, ht⟩
  · by_cases hzx : z = x
    · subst hzx
      rw [hpx] at hp
      obtain ⟨i, hi, hni, ht⟩ := hqs p hp
      exact ⟨i, hK' p i hi, hni, ht⟩
    · rw [hpz z hzx] at hp
      rcases (hmem z).1 hz with ⟨h', -⟩ | hz
      · exact absurd h' hzx
      obtain ⟨i, hi, h1, h2⟩ := h.dm_parents z p hz hp
      exact ⟨i, hK' p i hi, h1, h2⟩
  · by_cases hpx' : p = x
    · subst hpx'; rw [hcx] at hy; cases hy
    · rcases (hcz p hpx' y).1 hy with hy | ⟨rfl, he, hRx, hpq, -⟩
      · obtain ⟨h1, h2, h3⟩ := h.dm_child p y hy
        have hyx : y ≠ x := fun e => hxD (e ▸ h1)
        exact ⟨(hmem y).2 (.inr h1), by rw [hpz y hyx]; exact h2, h3⟩
      · exact ⟨(hmem y).2 (.inl ⟨rfl, he⟩), by rw [hpx]; exact hpq, hRx⟩
  · by_cases hpx' : p = x
    · subst hpx'; rw [hcx] at hy; cases hy
    · rcases (hcz p hpx' y).1 hy with hy | ⟨rfl, he, -, hpq, -⟩
      · obtain ⟨i, hi, hr⟩ := h.dm_child_ref p y hy
        exact ⟨i, hK' y i hi, hr⟩
      · exact ⟨_, KCtx.bind_self _ _ _ _ _ _, hety p hpq he⟩
  · by_cases hyx : y = x
    · subst hyx
      rw [hpx] at hp
      have hpne := hqx p hp
      have he : hasEntry := by
        rcases (hmem y).1 hy with ⟨-, he⟩ | hy'
        · exact he
        · exact absurd hy' hxD
      rcases (hmem p).1 hpD with ⟨h', -⟩ | hpD'
      · exact absurd h' hpne
      exact (hcz p hpne y).2 (.inr ⟨rfl, he, hR', hp, hpD'⟩)
    · rw [hpz y hyx] at hp
      rcases (hmem y).1 hy with ⟨h', -⟩ | hy'
      · exact absurd h' hyx
      obtain ⟨i, hi, -, -⟩ := h.dm_parents y p hy' hp
      have hpne := ne_of_some hx hi
      rcases (hmem p).1 hpD with ⟨h', -⟩ | hpD'
      · exact absurd h' hpne
      exact (hcz p hpne y).2 (.inl (h.dm_par_child p y hy' hp hpD' hR'))
  · obtain ⟨rk, hr⟩ := h.ranked
    refine ⟨
      fun z => if z = x then 1 + (qs.toList.map rk).sum else rk z,
      ⟨fun p y hy => ?_, fun p y hy => ?_⟩
    ⟩
    · by_cases hpx' : p = x
      · subst hpx'; rw [hcx] at hy; cases hy
      · rcases (hcz p hpx' y).1 hy with hy | ⟨rfl, he, -, -, -⟩
        · exact (hmem y).2 (.inr (hr.child_key p y hy))
        · exact (hmem y).2 (.inl ⟨rfl, he⟩)
    · by_cases hpx' : p = x
      · subst hpx'; rw [hcx] at hy; cases hy
      · simp only [hpx', ite_false]
        rcases (hcz p hpx' y).1 hy with hy | ⟨rfl, -, -, hpq, -⟩
        · have hyx : y ≠ x := fun e => hxD (e ▸ hr.child_key p y hy)
          simp only [hyx, ite_false]
          exact hr.child_rank p y hy
        · simp only [ite_true]
          have := le_sum_map (f := rk) (Array.mem_toList_iff.2 hpq)
          omega
  · rcases (huc r).1 hr with hr | ⟨rfl, hroot'⟩
    · obtain ⟨h1, h2, i, hi, hiu⟩ := h.uc r hr
      have hrx := ne_of_some hx hi
      refine ⟨fun ⟨j, hj, hjp⟩ => ?_, by rw [hpz r hrx]; exact h2, i, hK' r i hi, hiu⟩
      rw [KCtx.bind_ne _ _ _ _ _ hrx] at hj
      exact (hmem r).2 (.inr (h1 ⟨j, hj, hjp⟩))
    · obtain ⟨hu', hq0, hpe⟩ := hroot hroot'
      refine ⟨fun ⟨j, hj, hjp⟩ => ?_, by rw [hpx, hq0], _, KCtx.bind_self .., hu'⟩
      rw [KCtx.bind_self] at hj
      cases hj
      exact (hmem r).2 (.inl ⟨rfl, hpe hjp⟩)
  · by_cases hzx : z = x
    · subst hzx
      rw [KCtx.bind_self] at hz
      cases hz
      exact (huc z).2 (.inr ⟨rfl, hpers hk⟩)
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz
      exact (huc z).2 (.inl (h.pers z i hz hk))
  · by_cases hzx : z = x
    · subst hzx
      rw [KCtx.bind_self] at hz
      cases hz
      rcases hu hp hu' with hroot' | ⟨he, hRx, hne, hall⟩
      · exact .inl ((huc z).2 (.inr ⟨rfl, hroot'⟩))
      · refine .inr ⟨(hmem z).2 (.inl ⟨rfl, he⟩), hRx, by rw [hpx]; exact hne, fun p hp' => ?_⟩
        rw [hpx] at hp'
        obtain ⟨j, hj, hju, hpj⟩ := hall p hp'
        have hpne := hqx p hp'
        refine ⟨⟨j, hK' p j hj, hju, hpj⟩, (hcz p hpne z).2 (.inr ⟨rfl, he, hRx, hp', ?_⟩)⟩
        rcases h.unowned p j hj hju hpj with hpu | ⟨hpD, -⟩
        · exact (h.uc p hpu).1 ⟨j, hj, hpj⟩
        · exact hpD
    · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz
      rcases h.unowned z i hz hu' hp with hzu | ⟨hzD, hRz, hne, hall⟩
      · exact .inl ((huc z).2 (.inl hzu))
      · refine .inr ⟨(hmem z).2 (.inr hzD), hRz, by rw [hpz z hzx]; exact hne, fun p hp' => ?_⟩
        rw [hpz z hzx] at hp'
        obtain ⟨⟨j, hj, hju, hpj⟩, hzc⟩ := hall p hp'
        have hpne := ne_of_some hx hj
        exact ⟨⟨j, hK' p j hj, hju, hpj⟩, (hcz p hpne z).2 (.inl hzc)⟩

/-! ## Bindings of the pass -/

theorem varMap_get?_insert (m : VarMap) (x z : FVarId) (vi : VarInfo)
    : (m.insert x vi).get? z = if z = x then some vi else m.get? z :=
  FVarIdMap.get?_insert m x z vi

/--
A binding that adds `x` to the variable map, possibly to the derived value tree with parents
`ps` (filtered by `addDerivedLetValue`), and possibly to the unconditional borrows.
-/
theorem CtxInv.bindEntry
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K) (hK : KOk K)
    {x : FVarId} {ty : Expr} {kind : RcKind} {c : Option CtorInfo} {u : Prop} {vi : VarInfo}
    (hx : K x = none)
    (ps : Array FVarId) (root entry : Bool)
    (hps : ∀ p ∈ ps, ∃ i, K p = some i ∧ i.kind ≠ .token)
    (hrootE : root = true → entry = true ∧ ps = #[])
    (hentry : entry = true → ty.isPossibleRef = true → kind ≠ .token)
    (hu : ty.isPossibleRef = true → u
      → root = true
        ∨ (entry = true ∧ ¬ R x ∧ K.refParents ps.toList ≠ []
          ∧ ∀ p ∈ K.refParents ps.toList, ∃ j, K p = some j ∧ j.unowned))
    (hroot : root = true → u)
    (hpers : (if ty.isPossibleRef then kind else .nonref) = .persistent → root = true)
    (hvi : VarInfoOk ⟨if ty.isPossibleRef then kind else .nonref, ty, c, u⟩ vi)
    (decl : LetDecl .impure) (hdx : decl.fvarId = x) (hdty : decl.type = ty)
    : let ctx₁ : Context := { ctx with varMap := ctx.varMap.insert x vi, idx := ctx.idx + 1 }
      let ctx₂ := if entry then ctx₁.addDerivedLetValue ps decl else ctx₁
      let ctx' := if root then ctx₂.addUnconditionalBorrow x else ctx₂
      CtxInv R ctx' (K.bind x ty kind c u)
        ∧ (x ∈ ctx'.derivedValMap
          → (parentsOf ctx'.derivedValMap x).toList = K.refParents ps.toList)
        ∧ (∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
        ∧ (∀ z,
          z ≠ x
            → ∀ y, y ∈ childrenOf ctx'.derivedValMap z → y ∈ childrenOf ctx.derivedValMap z ∨ y = x)
        ∧ (∀ z,
          z ∈ ctx'.unconditionalBorrows ↔ z ∈ ctx.unconditionalBorrows ∨ (z = x ∧ root = true))
        ∧ ctx'.jpLiveVarMap = ctx.jpLiveVarMap
        ∧ (∀ z y, y ∈ childrenOf ctx.derivedValMap z → y ∈ childrenOf ctx'.derivedValMap z) := by
  intro ctx₁ ctx₂ ctx'
  obtain ⟨dx, dbn, dty, dv⟩ := decl
  simp only at hdx hdty
  subst dx dty
  have hxD := h.not_key hx
  have hfilt
      : (ps.filter fun p => (ctx₁.varMap.get? p).any (·.isPossibleRef)).toList
        = K.refParents ps.toList := by
    rw [Array.toList_filter]
    unfold KCtx.refParents
    refine List.filter_congr fun p hp => ?_
    obtain ⟨i, hi, -⟩ := hps p (Array.mem_toList_iff.1 hp)
    have hpx := ne_of_some hx hi
    obtain ⟨vi', hvi', hok⟩ := h.vm p i hi
    simp only [ctx₁, varMap_get?_insert, hpx, ite_false, hvi', Option.any_some, hi]
    cases hpr : vi'.isPossibleRef
    · have := hok.possRef; simp_all
    · have := hok.possRef.1 hpr; simp [this]
  generalize hfl : ps.filter (fun p => (ctx₁.varMap.get? p).any (·.isPossibleRef)) = fl at hfilt
  have hflK : ∀ p ∈ fl, ∃ i, K p = some i ∧ i.kind ≠ .nonref ∧ i.kind ≠ .token := by
    intro p hp
    have hp' : p ∈ K.refParents ps.toList := by rw [← hfilt]; exact Array.mem_toList_iff.2 hp
    unfold KCtx.refParents at hp'
    rw [List.mem_filter] at hp'
    obtain ⟨hp1, hp2⟩ := hp'
    obtain ⟨i, hi, ht⟩ := hps p (Array.mem_toList_iff.1 hp1)
    rw [hi] at hp2
    exact ⟨i, hi, by simpa using hp2, ht⟩
  have hflx : x ∉ fl := fun hm => by obtain ⟨i, hi, -⟩ := hflK x hm; rw [hx] at hi; cases hi
  have hctx₂
      : ctx₂ = if entry ∧ ty.isPossibleRef = true then ctx₁.addDerivedValue fl x else ctx₁ := by
    simp only [ctx₂, Context.addDerivedLetValue, ← hfl]
    by_cases he : entry = true <;> by_cases hp : ty.isPossibleRef = true <;> simp [he, hp]
  have hxnone : ctx.derivedValMap.get? x = none := by
    rw [← Option.not_isSome_iff_eq_none, ← dm_mem_iff]; exact hxD
  have hRx := h.resetTargets x
  have hDyes := addDerivedValue_derived ctx₁ fl x hxD hflx
  have hcz1
      : ∀ z,
        z ≠ x
          → ∀ y,
            y ∈ childrenOf (ctx₁.addDerivedValue fl x).derivedValMap z
              ↔ y ∈ childrenOf ctx.derivedValMap z
                ∨ (y = x ∧ ¬ R x ∧ z ∈ fl ∧ z ∈ ctx.derivedValMap) := by
    intro z hz y
    rw [hDyes.2.2.2.2 z hz y]
    constructor <;> grind
  have hpx0 : parentsOf ctx.derivedValMap x = #[] := by rw [parentsOf_eq, hxnone]; rfl
  have hcx0 : childrenOf ctx.derivedValMap x = [] := by rw [childrenOf_eq, hxnone]; rfl
  have hR'
      : (if root then ctx₂.addUnconditionalBorrow x else ctx₂).resetTargets = ctx.resetTargets := by
    rw [hctx₂]
    cases root <;> by_cases hE : entry = true ∧ ty.isPossibleRef = true
      <;> simp [hE, Context.addUnconditionalBorrow, Context.addDerivedValue, ctx₁]
  have hvm'
      : (if root then ctx₂.addUnconditionalBorrow x else ctx₂).varMap = ctx.varMap.insert x vi := by
    rw [hctx₂]
    cases root <;> by_cases hE : entry = true ∧ ty.isPossibleRef = true
      <;> simp [hE, Context.addUnconditionalBorrow, Context.addDerivedValue, ctx₁]
  have huc'
      : (if root then ctx₂.addUnconditionalBorrow x else ctx₂).unconditionalBorrows
        = if root then x :: ctx.unconditionalBorrows else ctx.unconditionalBorrows := by
    rw [hctx₂]
    cases root <;> by_cases hE : entry = true ∧ ty.isPossibleRef = true
      <;> simp [hE, Context.addUnconditionalBorrow, Context.addDerivedValue, ctx₁]
  have hD'
      : (if root then ctx₂.addUnconditionalBorrow x else ctx₂).derivedValMap
        = if entry = true ∧ ty.isPossibleRef = true then
            (ctx₁.addDerivedValue fl x).derivedValMap
          else
            ctx.derivedValMap := by
    rw [hctx₂]
    cases root <;> by_cases hE : entry = true ∧ ty.isPossibleRef = true
      <;> simp [hE, Context.addUnconditionalBorrow, Context.addDerivedValue, ctx₁]
  have hjp'
      : (if root then ctx₂.addUnconditionalBorrow x else ctx₂).jpLiveVarMap = ctx.jpLiveVarMap := by
    rw [hctx₂]
    cases root <;> by_cases hE : entry = true ∧ ty.isPossibleRef = true
      <;> simp [hE, Context.addUnconditionalBorrow, Context.addDerivedValue, ctx₁]
  refine
    ⟨?_, fun hm => ?_, fun z hz => ?_, fun z hz y hy => ?_, fun z => ?_, hjp', fun z y hy => ?_⟩
  rotate_left
  · grind
  · simp only [ctx', hD']
    split
    · exact hDyes.2.2.1 z hz
    · rfl
  · grind
  · simp only [ctx', huc']; cases root <;> simp [or_comm]
  · grind
  refine CtxInv.extend (ctx' := if root then ctx₂.addUnconditionalBorrow x else ctx₂) h hK
    (hasEntry := entry = true ∧ ty.isPossibleRef = true) (isRoot := root = true)
    (qs := if entry = true ∧ ty.isPossibleRef = true then fl else #[]) hx hR' ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
    (fun _ _ h => h.2)
    ?_ ?_ ?_ hvi
  · intro z; rw [hvm']; exact varMap_get?_insert _ _ _ _
  · intro z; rw [huc']; cases root <;> simp [or_comm]
  · grind
  · rw [hD']
    split
    · exact hDyes.2.1
    · exact hpx0
  · intro z hz
    rw [hD']
    split
    · exact hDyes.2.2.1 z hz
    · rfl
  · grind
  · intro z hz y
    rw [hD']
    split
    · rename_i hE; rw [hcz1 z hz y]; simp [hE]
    · rename_i hE; simp [hE]
  · intro p hp
    split at hp
    · obtain ⟨i, hi, hn, ht⟩ := hflK p hp
      exact ⟨i, hi, not_ignored_of_possibleRef (hK.possRef p i hi hn), ht⟩
    · simp at hp
  · intro ⟨he, hp⟩; simp only [hp, ite_true]; exact hentry he hp
  · grind
  · intro hp hu'
    rcases hu hp hu' with hr | ⟨he, hRx', hne, hall⟩
    · exact .inl hr
    · refine .inr ⟨⟨he, hp⟩, hRx', ?_, fun p hp' => ?_⟩
      · simp only [he, hp, and_self, ite_true]; rw [hfilt]; exact hne
      · simp only [he, hp, and_self, ite_true] at hp'
        obtain ⟨j, hj, hju⟩ := hall p (by rw [← hfilt]; exact Array.mem_toList_iff.2 hp')
        obtain ⟨j', hj', hn', -⟩ := hflK p hp'
        rw [hj] at hj'; cases hj'
        exact ⟨j, hj, hju, hK.possRef p j hj hn'⟩
  · exact hpers

end Lean.Compiler.LCNF.ExplicitRcModel
