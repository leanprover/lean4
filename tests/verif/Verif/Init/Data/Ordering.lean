module

@[expose] public section

/--
Are `o₁, o₂, o₃` valid results for `o₁ = compare a b`, `o₂ = compare b c`, `o₃ = compare c a`?
-/
def Ordering.TransRotate (o₁ o₂ o₃ : Ordering) : Prop :=
  (match o₁, o₂, o₃ with
      | .lt, .lt, .gt => true
      | .lt, .eq, .gt => true
      | .lt, .gt, _ => true
      | .eq, .lt, .gt => true
      | .eq, .eq, .eq => true
      | .eq, .gt, .lt => true
      | .gt, .lt, _ => true
      | .gt, .eq, .lt => true
      | .gt, .gt, .lt => true
      | _, _, _ => false)
    = true
deriving Decidable

theorem Ordering.TransRotate.rotateL : TransRotate a b c → TransRotate b c a := by decide +revert
theorem Ordering.TransRotate.rotateR : TransRotate a b c → TransRotate c a b := by decide +revert
theorem Ordering.transRotate_rotate_iff : TransRotate a b c ↔ TransRotate b c a := by decide +revert

@[simp]
theorem Ordering.transRotate_lt_gt_any : TransRotate lt gt a := by decide +revert

@[simp]
theorem Ordering.transRotate_gt_lt_any : TransRotate gt lt a := by decide +revert

@[simp]
theorem Ordering.transRotate_any_lt_gt : TransRotate a lt gt := by decide +revert

@[simp]
theorem Ordering.transRotate_any_gt_lt : TransRotate a gt lt := by decide +revert

@[simp]
theorem Ordering.transRotate_lt_any_gt : TransRotate lt a gt := by decide +revert

@[simp]
theorem Ordering.transRotate_gt_any_lt : TransRotate gt a lt := by decide +revert

@[simp]
theorem Ordering.transRotate_refl_iff : TransRotate a a a ↔ a = .eq := by decide +revert

@[simp]
theorem Ordering.transRotate_eq_left_iff : TransRotate eq a b ↔ a = b.swap := by decide +revert

@[simp]
theorem Ordering.transRotate_eq_middle_iff : TransRotate a eq b ↔ a = b.swap := by decide +revert

@[simp]
theorem Ordering.transRotate_eq_right_iff : TransRotate a b eq ↔ a = b.swap := by decide +revert

@[simp]
theorem Ordering.TransRotate.isGE_right_of_isLE (h : TransRotate a b c) (ha : a.isLE) (hb : b.isLE)
    : c.isGE := by
  decide +revert

set_option synthInstance.maxSize 100 in
theorem Ordering.TransRotate.of_isLE_trans
    (h₁ : a.isLE → b.isLE → c.isGE) (h₁ : b.isLE → c.isLE → a.isGE) (h₁ : c.isLE → a.isLE → b.isGE)
    (h₁ : a.isGE → b.isGE → c.isLE) (h₁ : b.isGE → c.isGE → a.isLE) (h₁ : c.isGE → a.isGE → b.isLE)
    : TransRotate a b c := by
  decide +revert

theorem Ordering.TransRotate.then (h : TransRotate a₁ b₁ c₁) (h : TransRotate a₂ b₂ c₂)
    : TransRotate (a₁.then a₂) (b₁.then b₂) (c₁.then c₂) := by
  decide +revert

theorem Std.TransCmp.transRotate [@Std.TransCmp α cmp] {a b c : α}
    : Ordering.TransRotate (cmp a b) (cmp b c) (cmp c a) := by
  apply Ordering.TransRotate.of_isLE_trans
    <;> simp only [← Ordering.isLE_swap, ← Std.OrientedCmp.eq_swap]
    <;> first | apply Std.TransCmp.isLE_trans | rw [imp.swap]; apply Std.TransCmp.isLE_trans

@[simp]
theorem Std.transRotate_compare [Ord α] [Std.TransOrd α] {a b c : α}
    : Ordering.TransRotate (compare a b) (compare b c) (compare c a) :=
  Std.TransCmp.transRotate

theorem Std.TransCmp.of_transRotate
    {cmp : α → α → Ordering} (h : ∀ a b c, Ordering.TransRotate (cmp a b) (cmp b c) (cmp c a))
    : Std.TransCmp cmp where
  eq_swap {a b} := by
    have hrefl : cmp b b = .eq := by simpa using h b b b
    simpa [hrefl] using h a b b
  isLE_trans {a b c} h₁ h₂ := by
    have hrefl : cmp c c = .eq := by simpa using h c c c
    have hswap : cmp a c = (cmp c a).swap := by simpa [hrefl] using h a c c
    simpa [hswap] using (h a b c).isGE_right_of_isLE h₁ h₂
