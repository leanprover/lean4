module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC

/-!
How `Context.addDerivedValue` changes the derived value tree: it adds a fresh child with its
parents, and records the child in the children of each parent that is already in the tree.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

theorem fvarCmp_eq_iff {a b : FVarId} : Name.quickCmp a.name b.name = .eq ↔ a = b := by
  constructor
  · exact Std.LawfulEqCmp.eq_of_compare (cmp := fun a b : FVarId => Name.quickCmp a.name b.name)
  · rintro rfl
    exact Std.ReflCmp.compare_self (cmp := fun a b : FVarId => Name.quickCmp a.name b.name)

theorem dm_get?_insert (D : DerivedValMap) (c z : FVarId) (v : DerivedValInfo)
    : (D.insert c v).get? z = if z = c then some v else D.get? z := by
  grind [fvarCmp_eq_iff, Std.TreeMap.get]

theorem dm_get?_modify (D : DerivedValMap) (p z : FVarId) (f : DerivedValInfo → DerivedValInfo)
    : (D.modify p f).get? z = if z = p then (D.get? p).map f else D.get? z := by
  grind [fvarCmp_eq_iff, Std.TreeMap.get]

theorem dm_mem_iff (D : DerivedValMap) (z : FVarId) : z ∈ D ↔ (D.get? z).isSome := by
  rw [Std.TreeMap.mem_iff_isSome_getElem?, Std.TreeMap.get?_eq_getElem?]

theorem parentsOf_eq (D : DerivedValMap) (z : FVarId)
    : parentsOf D z = ((D.get? z).map (·.parents)).getD #[] := by
  unfold parentsOf
  rw [Std.TreeMap.get!_eq_getElem!, Std.TreeMap.getElem!_eq_get!_getElem?,
    ← Std.TreeMap.get?_eq_getElem?]
  cases D.get? z <;> rfl

theorem childrenOf_eq (D : DerivedValMap) (z : FVarId)
    : childrenOf D z = ((D.get? z).map (·.children)).getD [] := by
  grind [childrenOf]

theorem parentsOf_key {D : DerivedValMap} {z p : FVarId} (h : p ∈ parentsOf D z) : z ∈ D := by
  rw [parentsOf_eq] at h
  rw [dm_mem_iff]
  cases hz : D.get? z <;> simp_all

def addChild (c : FVarId) (info : DerivedValInfo) : DerivedValInfo := {
  info with
  children := c :: info.children
}

theorem foldl_modify_get? (c : FVarId)
    : ∀ (ps : List FVarId) (D : DerivedValMap) (z : FVarId),
      ((ps.foldl (fun m p => m.modify p (addChild c)) D).get? z).map (·.parents)
          = (D.get? z).map (·.parents)
        ∧ (∀ y,
          y ∈ (((ps.foldl (fun m p => m.modify p (addChild c)) D).get? z).map (·.children)).getD []
            ↔ y ∈ ((D.get? z).map (·.children)).getD [] ∨ (y = c ∧ z ∈ ps ∧ (D.get? z).isSome))
  | [], D, z => by simp
  | p :: ps, D, z => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_modify_get? c ps (D.modify p (addChild c)) z
    rw [h1, dm_get?_modify]
    refine ⟨?_, fun y => ?_⟩
    · split
      · subst_vars; cases D.get? z <;> rfl
      · rfl
    · rw [h2, dm_get?_modify]
      by_cases hz : z = p
      · subst hz
        cases hd : D.get? z <;> simp [addChild, or_assoc]
        grind
      · simp [hz]

theorem addDerivedValue_derived_any
    (ctx : Context) (ps : Array FVarId) (c : FVarId) (hcp : c ∉ ps)
    : let D := ctx.derivedValMap
      let D' := (ctx.addDerivedValue ps c).derivedValMap
      (∀ z, z ∈ D' ↔ z = c ∨ z ∈ D) ∧ parentsOf D' c = ps
        ∧ (∀ z, z ≠ c → parentsOf D' z = parentsOf D z) ∧ childrenOf D' c = []
        ∧ (∀ z,
          z ≠ c
            → ∀ y,
              y ∈ childrenOf D' z
                ↔ y ∈ childrenOf D z
                  ∨ (y = c ∧ ctx.resetTargets.contains c = false ∧ z ∈ ps ∧ z ∈ D)) := by
  intro D D'
  have hD'
      : D'
        = if ctx.resetTargets.contains c then
            D.insert c { parents := ps }
          else
            ps.toList.foldl
              (fun m p => m.modify p (addChild c))
              (D.insert c { parents := ps }) := by
    simp only [D', D, Context.addDerivedValue]
    split <;> simp [← Array.foldl_toList] <;> rfl
  have key
      : ∀ z,
        (D'.get? z).map (·.parents) = ((D.insert c { parents := ps }).get? z).map (·.parents)
          ∧ ∀ y,
            y ∈ ((D'.get? z).map (·.children)).getD []
              ↔ y ∈ (((D.insert c { parents := ps }).get? z).map (·.children)).getD []
                ∨ (y = c ∧ ctx.resetTargets.contains c = false ∧ z ∈ ps
                  ∧ ((D.insert c { parents := ps }).get? z).isSome) := by
    intro z
    rw [hD']
    split
    · rename_i hr; simp [hr]
    · rename_i hr
      obtain ⟨h1, h2⟩ := foldl_modify_get? c ps.toList (D.insert c { parents := ps }) z
      refine ⟨h1, fun y => ?_⟩
      rw [h2]
      simp [hr]
  refine ⟨fun z => ?_, ?_, fun z hz => ?_, ?_, fun z hz y => ?_⟩
  · rw [dm_mem_iff, dm_mem_iff, ← Option.isSome_map (f := (·.parents)), (key z).1,
      Option.isSome_map, dm_get?_insert]
    by_cases hzc : z = c <;> simp [hzc]
  · rw [parentsOf_eq, (key c).1, dm_get?_insert]; simp
  · rw [parentsOf_eq, parentsOf_eq, (key z).1, dm_get?_insert, ite_eq_right hz]
  · rw [childrenOf_eq]
    apply List.eq_nil_iff_forall_not_mem.2
    intro y hy
    rw [(key c).2, dm_get?_insert] at hy
    simp only [ite_true, Option.map_some, Option.getD_some, List.not_mem_nil, false_or] at hy
    exact hcp (by simpa using hy.2.2.1)
  · rw [childrenOf_eq, childrenOf_eq, (key z).2, dm_get?_insert, ite_eq_right hz, dm_mem_iff]

theorem addDerivedValue_derived
    (ctx : Context) (ps : Array FVarId) (c : FVarId) (_hc : c ∉ ctx.derivedValMap) (hcp : c ∉ ps)
    : let D := ctx.derivedValMap
      let D' := (ctx.addDerivedValue ps c).derivedValMap
      (∀ z, z ∈ D' ↔ z = c ∨ z ∈ D) ∧ parentsOf D' c = ps
        ∧ (∀ z, z ≠ c → parentsOf D' z = parentsOf D z) ∧ childrenOf D' c = []
        ∧ (∀ z,
          z ≠ c
            → ∀ y,
              y ∈ childrenOf D' z
                ↔ y ∈ childrenOf D z
                  ∨ (y = c ∧ ctx.resetTargets.contains c = false ∧ z ∈ ps ∧ z ∈ D)) :=
  addDerivedValue_derived_any ctx ps c hcp

end Lean.Compiler.LCNF.ExplicitRcModel
