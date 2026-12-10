module

public import Lean.Data.Name
public import Verif.Init.Data.Ordering
import all Init.Meta.Defs
import all Lean.Data.Name

@[expose] public section

theorem Function.Surjective.exists (f : α → β) (hf : f.Surjective) (p : β → Prop)
    : (∃ b, p b) ↔ ∃ a, p (f a) := by
  constructor
  · intro ⟨b, hb⟩
    have ⟨a, ha⟩ := hf b
    exists a
    rwa [ha]
  · intro ⟨a, ha⟩
    exists f a

namespace Lean

inductive NameComponent where
  | str (s : String)
  | num (i : Nat)

namespace Name

local infixl:65 " +-+ " => Name.appendCore

@[simp]
def toListRev : Name → List NameComponent
  | .anonymous => []
  | .str pre s => .str s :: pre.toListRev
  | .num pre i => .num i :: pre.toListRev

@[simp]
def ofListRev : List NameComponent → Name
  | [] => .anonymous
  | .str s :: pre => .str (.ofListRev pre) s
  | .num i :: pre => .num (.ofListRev pre) i

def reverse (nm : Name) : Name := ofListRev (toListRev nm).reverse

@[simp]
theorem ofListRev_toListRev (nm) : ofListRev (toListRev nm) = nm := by induction nm <;> simp_all

@[simp]
theorem toListRev_ofListRev (l) : toListRev (ofListRev l) = l := by
  fun_induction ofListRev <;> simp_all

@[simp]
theorem ofListRev_inj : ofListRev l₁ = ofListRev l₂ ↔ l₁ = l₂ :=
  ⟨fun h => by simpa using congrArg toListRev h, fun h => h ▸ rfl⟩

@[simp]
theorem toListRev_inj : toListRev n₁ = toListRev n₂ ↔ n₁ = n₂ :=
  ⟨fun h => by simpa using congrArg ofListRev h, fun h => h ▸ rfl⟩

theorem surjective_toListRev : toListRev.Surjective := fun a => ⟨ofListRev a, toListRev_ofListRev a⟩

theorem surjective_ofListRev : ofListRev.Surjective := fun a => ⟨toListRev a, ofListRev_toListRev a⟩

@[simp]
theorem appendCore_anonymous : nm +-+ anonymous = nm := rfl

@[simp]
theorem appendCore_str : nm +-+ .str p s = .str (nm +-+ p) s := rfl

@[simp]
theorem appendCore_num : nm +-+ .num p i = .num (nm +-+ p) i := rfl

@[simp]
theorem toListRev_appendCore : toListRev (a +-+ b) = toListRev b ++ toListRev a := by
  induction b <;> simp_all

@[simp]
theorem anonymous_appendCore : anonymous +-+ nm = nm := by simp [← toListRev_inj]

@[simp]
theorem appendCore_assoc : a +-+ (b +-+ c) = (a +-+ b) +-+ c := by simp [← toListRev_inj]

@[simp]
theorem appendCore_eq_anonymous_iff : a +-+ b = anonymous ↔ a = anonymous ∧ b = anonymous := by
  simp [← toListRev_inj, and_comm]

theorem appendCore_eq_str_iff
    : a +-+ b = .str p s ↔ a = .str p s ∧ b = .anonymous ∨ ∃ c, p = a +-+ c ∧ b = .str c s := by
  simp [← toListRev_inj, List.append_eq_cons_iff, and_comm, surjective_toListRev.exists]

theorem appendCore_eq_num_iff
    : a +-+ b = .num p i ↔ a = .num p i ∧ b = .anonymous ∨ ∃ c, p = a +-+ c ∧ b = .num c i := by
  simp [← toListRev_inj, List.append_eq_cons_iff, and_comm, surjective_toListRev.exists]

@[simp]
theorem appendCore_eq_left_iff : a +-+ b = a ↔ b = anonymous := by simp [← toListRev_inj]

@[simp]
theorem appendCore_eq_right_iff : a +-+ b = b ↔ a = anonymous := by simp [← toListRev_inj]

@[simp]
theorem appendCore_left_inj : a +-+ c = b +-+ c ↔ a = b := by simp [← toListRev_inj]

@[simp]
theorem appendCore_right_inj : a +-+ b = a +-+ c ↔ b = c := by simp [← toListRev_inj]

@[simp]
theorem toListRev_reverse : toListRev nm.reverse = (toListRev nm).reverse := by simp [reverse]

@[simp]
theorem reverse_ofListRev : (ofListRev l).reverse = ofListRev l.reverse := by simp [reverse]

@[simp]
theorem reverse_anonymous : anonymous.reverse = anonymous := by simp [reverse]

@[simp]
theorem reverse_eq_anonymous_iff : reverse nm = anonymous ↔ nm = anonymous := by
  simp [← toListRev_inj]

@[simp]
theorem reverse_appendCore : reverse (a +-+ b) = reverse b +-+ reverse a := by
  simp [← toListRev_inj]

@[simp]
theorem reverse_str : reverse (.str p s) = .str .anonymous s +-+ reverse p := by
  simp [← toListRev_inj]

@[simp]
theorem reverse_num : reverse (.num p i) = .num .anonymous i +-+ reverse p := by
  simp [← toListRev_inj]

@[simp]
theorem reverse_reverse : reverse (reverse nm) = nm := by simp [← toListRev_inj]

@[simp]
theorem hasNum_anonymous : hasNum anonymous = false := (rfl)

@[simp]
theorem hasNum_str : hasNum (.str p s) = p.hasNum := (rfl)

@[simp]
theorem hasNum_num : hasNum (.num p i) = true := (rfl)

@[simp]
theorem hasNum_appendCore : hasNum (a +-+ b) = (hasNum a || hasNum b) := by induction b <;> simp_all

@[simp]
theorem hasNum_ofListRev_iff : hasNum (ofListRev l) ↔ ∃ i, .num i ∈ l := by
  fun_induction ofListRev <;> simp_all

theorem hasNum_iff_toListRev : hasNum nm ↔ ∃ i, .num i ∈ nm.toListRev := by
  rw [← ofListRev_toListRev nm, hasNum_ofListRev_iff]
  simp

@[simp]
theorem hasNum_reverse : hasNum (reverse nm) = hasNum nm := by
  rw [Bool.eq_iff_iff]
  simp [hasNum_iff_toListRev]

@[simp]
theorem anyS_ofListRev_iff : anyS (ofListRev l) p ↔ ∃ s, .str s ∈ l ∧ p s := by
  fun_induction ofListRev <;> simp_all [anyS]

theorem anyS_iff_toListRev : anyS nm p ↔ ∃ s, .str s ∈ nm.toListRev ∧ p s := by
  rw [← ofListRev_toListRev nm, anyS_ofListRev_iff]
  simp

@[simp]
theorem anyS_appendCore : anyS (a +-+ b) p = (anyS a p || anyS b p) := by
  rw [Bool.eq_iff_iff]
  simp [anyS_iff_toListRev, exists_or, or_and_right, or_comm]

@[simp]
theorem anyS_reverse : anyS (reverse nm) p = anyS nm p := by
  rw [Bool.eq_iff_iff]
  simp [anyS_iff_toListRev]

theorem isPrefixOf_iff_exists : isPrefixOf a b ↔ ∃ c, a +-+ c = b := by
  fun_induction isPrefixOf <;> simp_all [appendCore_eq_num_iff, appendCore_eq_str_iff, exists_or,
    exists_comm, eq_comm (b := _ +-+ _)]

theorem isPrefixOf_appendCore : isPrefixOf a (a +-+ b) := by simp [isPrefixOf_iff_exists]

theorem isSuffixOf_iff_exists : isSuffixOf a b ↔ ∃ c, c +-+ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [isSuffixOf, and_comm]

theorem isSuffixOf_appendCore : isSuffixOf b (a +-+ b) := by simp [isSuffixOf_iff_exists]

theorem isPrefixOf_iff_toListRev : isPrefixOf a b ↔ List.IsSuffix a.toListRev b.toListRev := by
  simp [List.IsSuffix, isPrefixOf_iff_exists, ← toListRev_inj, surjective_toListRev.exists]

theorem isSuffixOf_iff_toListRev : isSuffixOf a b ↔ List.IsPrefix a.toListRev b.toListRev := by
  simp [List.IsPrefix, isSuffixOf_iff_exists, ← toListRev_inj, surjective_toListRev.exists]

@[simp]
theorem getNumParts_ofListRev : getNumParts (ofListRev l) = l.length := by
  fun_induction ofListRev <;> simp_all [getNumParts]

theorem getNumParts_eq_toListRev : getNumParts nm = nm.toListRev.length := by
  rw [← ofListRev_toListRev nm, getNumParts_ofListRev]
  simp

@[simp]
theorem getNumParts_appendCore : getNumParts (a +-+ b) = getNumParts a + getNumParts b := by
  simp [getNumParts_eq_toListRev, Nat.add_comm]

@[simp]
theorem getNumParts_anonymous : getNumParts anonymous = 0 := (rfl)

@[simp]
theorem getNumParts_str : getNumParts (str p s) = p.getNumParts + 1 := (rfl)

@[simp]
theorem getNumParts_num : getNumParts (num p i) = p.getNumParts + 1 := (rfl)

@[simp]
theorem getNumParts_eq_zero_iff : getNumParts nm = 0 ↔ nm = anonymous := by cases nm <;> simp

instance : Std.TransCmp Name.cmp :=
  .of_transRotate <| by
    intro a b c
    induction a generalizing b c <;> cases b <;> cases c <;> simp [Name.cmp]
      <;> apply Ordering.TransRotate.then <;> simp [*]

instance : Std.TransCmp Name.quickCmpAux :=
  .of_transRotate <| by
    intro a b c
    induction a generalizing b c <;> cases b <;> cases c <;> simp [Name.quickCmpAux]
      <;> apply Ordering.TransRotate.then <;> simp [*]

instance : Std.TransCmp Name.quickCmp :=
  .of_transRotate <| by
    intro a b c
    simp only [quickCmp]
    apply Ordering.TransRotate.then <;> simp [Std.TransCmp.transRotate]

instance : Std.LawfulEqCmp Name.cmp where
  eq_of_compare {a b} := by
    apply Iff.mp
    induction a generalizing b <;> cases b <;> simp [Name.cmp] <;> split <;> simp_all

instance : Std.LawfulEqCmp Name.quickCmpAux where
  eq_of_compare {a b} := by
    apply Iff.mp
    induction a generalizing b <;> cases b <;> simp [Name.quickCmpAux] <;> split <;> simp_all

instance : Std.LawfulEqCmp Name.quickCmp where
  eq_of_compare {a b} := by simp [Name.quickCmp] <;> split <;> simp_all [ne_of_apply_ne Name.hash]

end Lean.Name
