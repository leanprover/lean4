module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap
public import Std.Data.TreeSet.Lemmas
import all Lean.Expr

/-! Membership in an `FVarIdSet`, a `Std.TreeSet` ordered by `Name.quickCmp`, behaves like a set. -/

@[expose] public section

namespace Lean.FVarIdSet

abbrev Cmp : FVarId → FVarId → Ordering := fun a b => Name.quickCmp a.name b.name

abbrev Tree := Std.TreeSet FVarId Cmp

theorem contains_insert (s : FVarIdSet) (x y : FVarId)
    : Std.TreeSet.contains (s.insert x) y = (y == x || Std.TreeSet.contains s y) := by
  have key : ∀ t : Tree, (t.insert x).contains y = (y == x || t.contains y) := by
    intro t
    rw [Std.TreeSet.contains_insert]
    by_cases h : y = x
    · subst h; simp [Std.ReflCmp.compare_self (cmp := Cmp)]
    · have : ¬ Name.quickCmp x.name y.name = .eq := fun he =>
        h (Std.LawfulEqCmp.eq_of_compare (cmp := Cmp) he).symm
      rw [show (y == x) = false from beq_false_of_ne h]
      cases hq : Name.quickCmp x.name y.name <;> simp_all
  exact key s

theorem contains_insert_eq (s : FVarIdSet) (x : FVarId)
    : Std.TreeSet.contains (s.insert x) = fun y => y == x || Std.TreeSet.contains s y :=
  funext (contains_insert s x)

theorem contains_empty (y : FVarId) : Std.TreeSet.contains (∅ : FVarIdSet) y = false := by
  have key : Std.TreeSet.contains (∅ : Tree) y = false := Std.TreeSet.contains_emptyc
  exact key

theorem contains_empty_eq : Std.TreeSet.contains (∅ : FVarIdSet) = fun _ => false :=
  funext contains_empty

end Lean.FVarIdSet
