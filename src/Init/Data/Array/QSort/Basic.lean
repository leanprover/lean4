/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init.Data.Vector.Basic
public import Init.Data.Ord.Basic
public import Init.Data.UInt.Basic
import Init.Data.UInt.Lemmas
import Init.Data.Vector.Lemmas
import Init.ByCases
import Init.Omega
import Init.WFTactics

public section

/-!
# Array quicksort

`Array.qsort` handles the empty array and clamps the bounds before calling `qsortCore`.
In proofs, `qsortCore` unfolds to `qsort.sort`, which uses `Nat` indices and calls `qpartition`
to split each subarray.

When compiling `qsort`, the `@[local csimp]` theorem `qsortCore_eq_qsortImpl` replaces
`qsortCore` with `qsortImpl`. The separate abbreviation lets us rewrite just the entry point
and keep `qsort.sort` available as a fallback if the array size does not fit in `USize`.

The size of every runtime array fits in `USize`, so `qsortImpl` calls `qsortImpl.sort`.
This loop uses machine-sized indices and fuses partitioning with sorting. It passes the pivot
index directly to the recursive calls, avoiding a pair allocation for each partition.

The equivalence proof relates each state of the fused loop to `refSort`, which finishes the
current scan with `qpartition.loop` and sorts both sides with `qsort.sort`. The proof works
for any Boolean comparator.
-/

set_option linter.listVariables true -- Enforce naming conventions for `List`/`Array`/`Vector` variables.
-- We do not enable `linter.indexVariables` because it is helpful to name index variables `lo`, `mid`, `hi`, etc.


namespace Array

/--
Internal implementation of `Array.qsort`.

`qpartition as lt lo hi hlo hhi` returns a pair `(⟨m, h₁, h₂⟩, as')` where
`as'` is a permutation of `as` and `m` is a number such that:
- `lo ≤ m`
- `m < n`
- `∀ i, lo ≤ i → i < m → lt as[i] as[m]`
- `∀ j, m < j → j < hi → !lt as[j] as[m]`

It does so by first swapping the elements at indices `lo`, `mid := (lo + hi) / 2`, and `hi`
if necessary so that the middle (pivot) element is at index `hi`.
We then iterate from `k = lo` to `k = hi`, with a pointer `i` starting at `lo`, and
swapping each element which is less than the pivot to position `i`, and then incrementing `i`.
-/
@[inline]
def qpartition {n} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi := by omega)
    (hlo : lo < n := by omega) (hhi : hi < n := by omega) : {m : Nat // lo ≤ m ∧ m ≤ hi} × Vector α n :=
  let mid := (lo + hi) / 2
  let as  := if lt as[mid] as[lo] then as.swap lo mid else as
  let as  := if lt as[hi]  as[lo] then as.swap lo hi  else as
  let as  := if lt as[mid] as[hi] then as.swap mid hi else as
  let pivot := as[hi]
  -- During this loop, elements below in `[lo, i)` are less than `pivot`,
  -- elements in `[i, k)` are greater than or equal to `pivot`,
  -- elements in `[k, hi)` are unexamined,
  -- while `as[hi]` is (by definition) the pivot.
  let rec @[specialize] loop (as : Vector α n) (i k : Nat)
      (ilo : lo ≤ i := by omega) (ik : i ≤ k := by omega) (w : k ≤ hi := by omega) :=
    if h : k < hi then
      if lt as[k] pivot then
        loop (as.swap i k) (i+1) (k+1)
      else
        loop as i (k+1)
    else
      (⟨i, ilo, by omega⟩, as.swap i hi)
  loop as lo lo

@[nospecialize] private def qsort.sort (lt : α → α → Bool) {n} (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi := by omega) (hlo : lo < n := by omega) (hhi : hi < n := by omega) :
    Vector α n :=
  if h₁ : lo < hi then
    let ⟨⟨mid, hmid⟩, as⟩ := qpartition as lt lo hi
    if h₂ : mid ≥ hi then
      -- This only occurs when `hi ≤ lo`,
      -- and thus `as[lo...(hi+1)]` is trivially already sorted.
      as
    else
      -- Otherwise, we recursively sort the two subarrays.
      qsort.sort lt (qsort.sort lt as lo mid) (mid+1) hi
  else as

@[extern "lean_array_uswap"]
private def uswap (as : Array α) (i j : USize) (hi : i.toNat < as.size) (hj : j.toNat < as.size) :
    Array α :=
  as.swap i.toNat j.toNat hi hj

@[inline] private def _root_.Vector.uswap {n} (as : Vector α n) (i j : USize)
    (hi : i.toNat < n) (hj : j.toNat < n) : Vector α n :=
  ⟨as.toArray.uswap i j (by simpa) (by simpa), by simp [Array.uswap]⟩

private theorem toNat_add_one_of_lt {i hi : USize} (h : i.toNat < hi.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt h hi.toNat_lt_two_pow_numBits)]

private theorem mid_eq {lo hi : USize} (h : lo.toNat ≤ hi.toNat) :
    (lo + (hi - lo) / 2).toNat = (lo.toNat + hi.toNat) / 2 := by
  rw [USize.toNat_add, USize.toNat_div, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr h),
      USize.toNat_ofNat_of_lt (n := 2) (by have := USize.le_size; omega)]
  rw [Nat.mod_eq_of_lt (by have := hi.toNat_lt_two_pow_numBits; omega)]
  omega

@[inline] private def qsortPivot (lt : α → α → Bool) {n} (as : Vector α n)
    (lo hi : USize) (w : lo.toNat ≤ hi.toNat) (hhn : hi.toNat < n) : Vector α n :=
  let mid := lo + (hi - lo) / 2
  have hm : mid.toNat < n := by unfold mid; rw [mid_eq w]; omega
  have hl : lo.toNat < n := by omega
  let as := if lt (as.uget mid hm) (as.uget lo hl) then as.uswap lo mid hl hm else as
  let as := if lt (as.uget hi hhn) (as.uget lo hl) then as.uswap lo hi hl hhn else as
  if lt (as.uget mid hm) (as.uget hi hhn) then as.uswap mid hi hm hhn else as

-- The first iteration selects the pivot. It stays at hi while k scans the subarray.
@[specialize] private def qsortImpl.sort (lt : α → α → Bool) {n}
    (as : Vector α n) (lo hi : USize) (i := lo) (k := lo)
    (hli : lo.toNat ≤ i.toNat := by omega) (hik : i.toNat ≤ k.toNat := by omega)
    (hkh : k.toNat ≤ hi.toNat := by omega) (hhn : hi.toNat < n := by omega) : Vector α n :=
  if h : k < hi then
    have hk := USize.lt_iff_toNat_lt.mp h
    have hk' := toNat_add_one_of_lt hk
    have hi' := toNat_add_one_of_lt (Nat.lt_of_le_of_lt hik hk)
    let as := if k == lo then qsortPivot lt as lo hi (by omega) hhn else as
    if lt (as.uget k (by omega)) (as.uget hi hhn) then
      sort lt (as.uswap i k (by omega) (by omega)) lo hi (i+1) (k+1)
    else
      sort lt as lo hi i (k+1)
  else if lo == hi then as
  else
    let as := as.uswap i hi (by omega) hhn
    if h : i ≥ hi then as else
      have hlt : i.toNat < hi.toNat := Nat.lt_of_not_le (mt USize.le_iff_toNat_le.mpr h)
      have hi' := toNat_add_one_of_lt hlt
      sort lt (sort lt as lo i) (i+1) hi
termination_by (hi.toNat - lo.toNat, hi.toNat - k.toNat)
decreasing_by
  all_goals first | apply Prod.Lex.right; omega | apply Prod.Lex.left; omega

@[inline] private def qsortImpl (lt : α → α → Bool) {n} (as : Vector α n)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) : Vector α n :=
  -- This is equivalent to n < USize.size. The round trip lets Clang eliminate the check
  -- when n comes from Array.size.
  if h : n.toUSize.toNat = n then
    have hn : n < USize.size := h ▸ n.toUSize.toNat_lt_size
    let lo := USize.ofNatLT lo (Nat.lt_trans hlo hn)
    let hi := USize.ofNatLT hi (Nat.lt_trans hhi hn)
    qsortImpl.sort lt as lo hi lo lo (Nat.le_refl _) (Nat.le_refl _) w hhi
  else
    qsort.sort lt as lo hi w hlo hhi

section

variable {α : Type u} {n : Nat} (lt : α → α → Bool)

private theorem uget_eq (as : Vector α n) (k : USize) (h : k.toNat < n) :
    as.uget k h = as[k.toNat] := rfl

private theorem uswap_eq (as : Vector α n) (i j : USize) (hi hj) :
    as.uswap i j hi hj = as.swap i.toNat j.toNat hi hj := rfl

private noncomputable def finishPartition (lo hi : Nat) (hhi : hi < n)
    (p : {m : Nat // lo ≤ m ∧ m ≤ hi} × Vector α n) : Vector α n :=
  let ⟨⟨mid, hmid⟩, as⟩ := p
  if h : mid ≥ hi then as else qsort.sort lt (qsort.sort lt as lo mid) (mid+1) hi

private noncomputable def refSort (as : Vector α n) (lo hi i k : USize)
    (hli : lo.toNat ≤ i.toNat) (hik : i.toNat ≤ k.toNat) (hkh : k.toNat ≤ hi.toNat)
    (hhn : hi.toNat < n) : Vector α n :=
  if lo == hi then as else
    let as := if k == lo then qsortPivot lt as lo hi (by omega) hhn else as
    finishPartition lt lo.toNat hi.toNat hhn
      (qpartition.loop lt lo.toNat hi.toNat hhn as[hi.toNat] as i.toNat k.toNat)

private theorem refSort_start (as : Vector α n) (lo hi : USize)
    (hli hik hkh hhn) : refSort lt as lo hi lo lo hli hik hkh hhn =
      qsort.sort lt as lo.toNat hi.toNat hkh (by omega) hhn := by
  unfold refSort
  rw [qsort.sort]
  by_cases h : lo = hi
  · subst lo; simp
  · have hlt : lo.toNat < hi.toNat := Nat.lt_of_le_of_ne hkh (mt USize.toNat_inj.mp h)
    simp only [beq_iff_eq, h, ↓reduceIte, hlt, ↓reduceDIte, qsortPivot, qpartition, uswap_eq,
      uget_eq, mid_eq hkh]
    rfl

private theorem sort_eq_refSort (as : Vector α n) (lo hi i k : USize) (hli hik hkh hhn) :
    qsortImpl.sort lt as lo hi i k hli hik hkh hhn =
      refSort lt as lo hi i k hli hik hkh hhn := by
  fun_induction qsortImpl.sort
  case' case1 | case2 =>
    rename_i as lo hi i k hli hik hkh hhn h hk hk' hi' bs c ih
    have hne : ¬ (lo == hi) = true := by
      rw [beq_iff_eq, ← USize.toNat_inj]; omega
    have hnext : ¬ (k + 1 == lo) = true := by
      rw [beq_iff_eq, ← USize.toNat_inj]; omega
    rw [ih]
    simp only [refSort, hne, hnext, Bool.false_eq_true, ↓reduceIte, hk']
    conv => rhs; rw [qpartition.loop, dite_eq_left hk]
    simp only [bs, uget_eq, dite_eq_ite] at c
  case case1 =>
    -- Swapping below hi preserves the pivot expected by qpartition.loop.
    simp only [uswap_eq, hi']
    rw [ite_eq_left c, Vector.getElem_swap_of_ne (by omega) (by omega)]
    rfl
  case case2 =>
    rw [ite_eq_right c]
    rfl
  case case3 h' =>
    simp only [refSort, h', ↓reduceIte]
  case' case4 as lo hi i k hli hik hkh hhn h h' bs hge
      | case5 as lo hi i k hli hik hkh hhn h h' bs hlt hi' hi'' ih₁ ih₂ =>
    have hn : ¬ k.toNat < hi.toNat := mt USize.lt_iff_toNat_lt.mpr h
    have he : k = hi := USize.toNat_inj.mp (by omega)
    have hne : ¬ (k == lo) = true := by
      rw [he, beq_iff_eq]; exact Ne.symm (mt beq_iff_eq.mpr h')
    conv => rhs; simp only [refSort, h', hne, Bool.false_eq_true, ↓reduceIte]
    rw [qpartition.loop, dite_eq_right hn]
  case case4 =>
    have hge' := USize.le_iff_toNat_le.mp hge
    simp only [finishPartition, hge', ↓reduceDIte]
    rfl
  case case5 =>
    have hge' : ¬ i.toNat ≥ hi.toNat := Nat.not_le_of_lt hi'
    rw [ih₂, refSort_start, ih₁, refSort_start]
    simp only [finishPartition, hge', ↓reduceDIte, hi'']
    rfl

end

private noncomputable abbrev qsortCore (lt : α → α → Bool) {n} (as : Vector α n)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) : Vector α n :=
  qsort.sort lt as lo hi w hlo hhi

@[local csimp] private theorem qsortCore_eq_qsortImpl : @qsortCore = @qsortImpl := by
  funext α lt n as lo hi w hlo hhi
  unfold qsortImpl
  split
  · dsimp only
    erw [sort_eq_refSort, refSort_start]
    rfl
  · rfl

/--
In-place quicksort.

`qsort as lt lo hi` sorts the subarray `as[lo...=hi]` in-place using `lt` to compare elements.
-/
@[inline] def qsort (as : Array α) (lt : α → α → Bool := by exact (· < ·))
    (lo := 0) (hi := as.size - 1) : Array α :=
  if h : as.size = 0 then
    as
  else
    let lo := min lo (as.size - 1)
    let hi := max lo (min hi (as.size - 1))
    qsortCore lt as.toVector lo hi (by omega) (by omega) (by omega) |>.toArray

set_option linter.unusedVariables.funArgs false in
/--
Sort an array using `compare` to compare elements.
-/
def qsortOrd [ord : Ord α] (xs : Array α) : Array α :=
  xs.qsort fun x y => compare x y |>.isLT

end Array
