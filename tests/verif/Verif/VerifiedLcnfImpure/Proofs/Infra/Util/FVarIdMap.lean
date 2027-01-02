module

public import Lean.Expr
public import Std.Data.TreeMap.Lemmas
import all Lean.Data.Name
import all Lean.Expr

/-!
`FVarIdMap` is a `Std.TreeMap` ordered by `Name.quickCmp`. This file shows that this comparison is a
lawful total order, which makes the `Std.TreeMap` lemmas available for `FVarIdMap`.
-/

@[expose] public section

namespace Lean.Name

/-- The components of a name, innermost first, which `quickCmpAux` compares lexicographically. -/
def quickKey : Name → List (Nat ⊕ String)
  | .anonymous => []
  | .num p v => .inl v :: quickKey p
  | .str p s => .inr s :: quickKey p

def quickKeyCmp : Nat ⊕ String → Nat ⊕ String → Ordering
  | .inl a, .inl b => compare a b
  | .inl _, .inr _ => .lt
  | .inr _, .inl _ => .gt
  | .inr a, .inr b => compare a b

instance : Std.OrientedCmp quickKeyCmp where
  eq_swap {a b} := by
    cases a <;> cases b <;> simp only [quickKeyCmp, Ordering.swap] <;> exact Std.OrientedCmp.eq_swap

instance : Std.TransCmp quickKeyCmp where
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [quickKeyCmp]
      <;> exact Std.TransCmp.isLE_trans hab hbc

instance : Std.LawfulEqCmp quickKeyCmp where
  compare_self {a} := by cases a <;> simp [quickKeyCmp]
  eq_of_compare {a b} h := by
    cases a <;> cases b
      <;> simp_all [quickKeyCmp, Std.LawfulEqCmp.compare_eq_iff_eq (cmp := compare)]

theorem quickKey_injective {a b : Name} (h : quickKey a = quickKey b) : a = b := by
  induction a generalizing b with
  | anonymous => cases b <;> simp_all [quickKey]
  | num p v ih =>
    cases b <;> simp only [quickKey, reduceCtorEq, List.cons.injEq, Sum.inl.injEq, false_and] at h
    obtain ⟨rfl, h⟩ := h
    rw [ih h]
  | str p s ih =>
    cases b <;> simp only [quickKey, reduceCtorEq, List.cons.injEq, Sum.inr.injEq, false_and] at h
    obtain ⟨rfl, h⟩ := h
    rw [ih h]

theorem quickCmpAux_eq (a b : Name)
    : quickCmpAux a b = List.compareLex quickKeyCmp (quickKey a) (quickKey b) := by
  induction a generalizing b with
  | anonymous => cases b <;> simp [quickCmpAux, quickKey, List.compareLex]
  | num p v ih | str p s ih =>
    cases b <;> simp only [quickCmpAux, quickKey, List.compareLex, quickKeyCmp, ih] <;> split
      <;> split <;> simp_all

theorem quickCmp_eq (a b : Name)
    : quickCmp a b
      = compareLex (compareOn fun n : Name => n.hash)
        (fun a b => List.compareLex quickKeyCmp (quickKey a) (quickKey b))
        a b := by
  grind [quickCmp, compareLex, compareOn, quickCmpAux_eq, Ordering.then]

theorem quickCmp_transCmp : Std.TransCmp quickCmp := by
  have : Std.TransCmp fun a b : Name => List.compareLex quickKeyCmp (quickKey a) (quickKey b) := {
    eq_swap := Std.OrientedCmp.eq_swap (cmp := List.compareLex quickKeyCmp)
    isLE_trans := Std.TransCmp.isLE_trans (cmp := List.compareLex quickKeyCmp)
  }
  have h
      : quickCmp
        = compareLex (compareOn fun n : Name => n.hash)
          (fun a b => List.compareLex quickKeyCmp (quickKey a) (quickKey b)) := by
    funext a b; exact quickCmp_eq a b
  rw [h]
  infer_instance

theorem quickCmp_eq_eq {a b : Name} (h : quickCmp a b = .eq) : a = b := by
  rw [quickCmp_eq, compareLex_eq_eq] at h
  exact quickKey_injective (Std.LawfulEqCmp.eq_of_compare h.2)

end Lean.Name

namespace Lean

instance : Std.TransCmp (fun a b : FVarId => Name.quickCmp a.name b.name) :=
  have := Name.quickCmp_transCmp
  {
    eq_swap := Std.OrientedCmp.eq_swap (cmp := Name.quickCmp)
    isLE_trans := Std.TransCmp.isLE_trans (cmp := Name.quickCmp)
  }

instance : Std.LawfulEqCmp (fun a b : FVarId => Name.quickCmp a.name b.name) where
  compare_self {a} := by
    have := Name.quickCmp_transCmp
    exact Std.ReflCmp.compare_self (cmp := Name.quickCmp)
  eq_of_compare {a b} h := by cases a; cases b; cases Name.quickCmp_eq_eq h; rfl

namespace FVarIdMap

abbrev Tree (α : Type) := Std.TreeMap FVarId α (fun a b => Name.quickCmp a.name b.name)

theorem get?_insert {α} (m : FVarIdMap α) (x y : FVarId) (a : α)
    : Std.TreeMap.get? (m.insert x a) y = if y = x then some a else Std.TreeMap.get? m y := by
  have key
      : ∀ t : Tree α,
        Std.TreeMap.get? (t.insert x a) y = if y = x then some a else Std.TreeMap.get? t y := by
    intro t
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.TreeMap.get?_eq_getElem?]
    by_cases h : y = x
    · subst h
      simp [Std.ReflCmp.compare_self (cmp := fun a b : FVarId => Name.quickCmp a.name b.name)]
    · have : ¬ Name.quickCmp x.name y.name = .eq := fun he =>
        h (Std.LawfulEqCmp.eq_of_compare
          (cmp := fun a b : FVarId => Name.quickCmp a.name b.name)
          he).symm
      simp [h, this]
  exact key m

theorem get?_empty {α} (y : FVarId) : Std.TreeMap.get? (∅ : FVarIdMap α) y = none := by
  have key : Std.TreeMap.get? (∅ : Tree α) y = none := by grind
  exact key

end FVarIdMap

end Lean
