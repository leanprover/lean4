module

import all Lean.ConstTrie

/-!
Verification of `Lean.ImportedConsts.sortCandChildren`, which orders the children of several
modules' nodes for one name prefix by key hash: the result is a permutation of the children in
candidate order, sorted by key hash, in which children with equal hashes keep nondecreasing module
indices.
-/

open Lean ImportedConsts

namespace ConstTrieSortSpec

variable {α : Type} {cands : Array (Nat × ConstTrie α)}

/-- The children of the candidates with their module indices, in candidate order. -/
def flatPairs (cands : Array (Nat × ConstTrie α)) : List (Nat × ConstTrie α) :=
  cands.toList.flatMap fun p => p.2.children.toList.map fun c => (p.1, c)

/-- The bucket of a child. -/
def bkt (shift : UInt64) (x : Nat × ConstTrie α) : Nat := hashBucket x.2.key.hash shift

/-- The number of elements of `l` in bucket `j`. -/
def cnt (shift : UInt64) (l : List (Nat × ConstTrie α)) (j : Nat) : Nat :=
  (l.filter (bkt shift · == j)).length

/-- The sum of `f k` for `k < n`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-! ## Counting -/

def countL (shift : UInt64) (l : List (Nat × ConstTrie α)) (counts : Array Nat) : Array Nat :=
  l.foldl (fun counts x => counts.modify (bkt shift x + 1) (· + 1)) counts

theorem counts_eq (shift : UInt64) (counts : Array Nat) :
    (cands.foldl (init := counts) fun counts p =>
      p.2.children.foldl (init := counts) fun counts c =>
        counts.modify (hashBucket c.key.hash shift + 1) (· + 1)) =
      countL shift (flatPairs cands) counts := by
  simp only [countL, flatPairs, ← Array.foldl_toList, List.foldl_flatMap, List.foldl_map, bkt]

theorem countL_getElem (shift : UInt64) (l : List (Nat × ConstTrie α)) (counts : Array Nat)
    (i : Nat) (hi : i < counts.size) :
    (countL shift l counts)[i]! = counts[i]! + (l.filter (bkt shift · + 1 == i)).length := by
  induction l generalizing counts with
  | nil => simp [countL]
  | cons x l ih =>
    simp only [countL, List.foldl_cons] at ih ⊢
    rw [ih _ (by simpa using hi)]
    by_cases h : bkt shift x + 1 = i
    · simp [h, hi, Array.getElem_modify]
      omega
    · simp [h, hi, Array.getElem_modify]

theorem countL_size (shift : UInt64) (l : List (Nat × ConstTrie α)) (counts : Array Nat) :
    (countL shift l counts).size = counts.size := by
  induction l generalizing counts with
  | nil => rfl
  | cons x l ih => simp only [countL, List.foldl_cons] at ih ⊢; rw [ih]; simp

/-! ## Prefix sums -/

theorem prefixSums_size (a : Array Nat) (j acc : Nat) : (prefixSums a j acc).size = a.size := by
  fun_induction prefixSums a j acc with
  | case1 a j acc h acc' ih => rw [ih]; simp
  | case2 => rfl

theorem prefixSums_spec (f : Nat → Nat) (a : Array Nat) (j acc : Nat)
    (hacc : acc = sumTo f j)
    (hlo : ∀ i, i < j → i < a.size → a[i]! = sumTo f (i + 1))
    (hhi : ∀ i, j ≤ i → i < a.size → a[i]! = f i) :
    ∀ i, i < a.size → (prefixSums a j acc)[i]! = sumTo f (i + 1) := by
  fun_induction prefixSums a j acc with
  | case1 a j acc h acc' ih =>
    intro i hi
    have hacc' : acc' = sumTo f (j + 1) := by
      simp only [acc', sumTo, hacc]
      have := hhi j (Nat.le_refl _) h
      rw [getElem!_pos a j h] at this
      omega
    refine ih hacc' ?_ ?_ i (by simpa using hi)
    · intro i hij hi
      simp only [Array.size_set] at hi
      by_cases e : i = j
      · subst e; simp [hi, hacc']
      · have e2 : (a.set j acc' h)[i]! = a[i]! := by
          rw [getElem!_pos _ i (by simpa using hi), getElem!_pos a i hi, Array.getElem_set]
          split <;> first | omega | rfl
        rw [e2]
        exact hlo i (by omega) hi
    · intro i hij hi
      simp only [Array.size_set] at hi
      have e2 : (a.set j acc' h)[i]! = a[i]! := by
        rw [getElem!_pos _ i (by simpa using hi), getElem!_pos a i hi, Array.getElem_set]
        split <;> first | omega | rfl
      rw [e2]
      exact hhi i (by omega) hi
  | case2 a j acc h =>
    intro i hi
    exact hlo i (by omega) hi

/-! ## Placement -/

/-- The placement state (next free positions, module indices, children) without subtype proofs. -/
abbrev St (α : Type) := Array Nat × Array Nat × Array (ConstTrie α)

def placeStep (shift : UInt64) (s : St α) (x : Nat × ConstTrie α) : St α :=
  let dst := s.1[bkt shift x]!
  (s.1.set! (bkt shift x) (dst + 1), s.2.1.set! dst x.1, s.2.2.set! dst x.2)

def placeL (shift : UInt64) (l : List (Nat × ConstTrie α)) (s : St α) : St α :=
  l.foldl (placeStep shift) s

theorem placeChildren_eq (shift : UInt64) (p : Nat × ConstTrie α) (hp : p ∈ cands) (j : Nat)
    (pos idxs : Array Nat) (cs : Array (CandChild cands)) :
    (let r := placeChildren cands shift p hp j pos idxs cs
     ((r.1, r.2.1, r.2.2.map (·.1)) : St α)) =
      placeL shift ((p.2.children.toList.drop j).map fun c => (p.1, c))
        (pos, idxs, cs.map (·.1)) := by
  fun_induction placeChildren cands shift p hp j pos idxs cs with
  | case1 j pos idxs cs h c b dst ih =>
    rw [ih, List.drop_eq_getElem_cons (show j < p.2.children.toList.length by simpa using h)]
    simp [placeL, placeStep, bkt, b, dst, c, Array.map_setIfInBounds]
  | case2 j pos idxs cs h =>
    rw [List.drop_eq_nil_of_le (by simpa using h)]
    rfl

theorem placeCandChildren_eq (shift : UInt64) (k : Nat) (pos idxs : Array Nat)
    (cs : Array (CandChild cands)) :
    (let r := placeCandChildren cands shift k pos idxs cs
     (r.1, r.2.map (·.1))) =
      (let s := placeL shift
          ((cands.toList.drop k).flatMap fun p => p.2.children.toList.map fun c => (p.1, c))
          (pos, idxs, cs.map (·.1))
       (s.2.1, s.2.2)) := by
  fun_induction placeCandChildren cands shift k pos idxs cs with
  | case1 k pos idxs cs h pos' idxs' cs' hpc ih =>
    have := placeChildren_eq shift cands[k] (Array.getElem_mem h) 0 pos idxs cs
    rw [hpc] at this
    simp only [List.drop_zero] at this
    rw [ih, List.drop_eq_getElem_cons (show k < cands.toList.length by simpa using h),
      List.flatMap_cons]
    simp only [placeL, List.foldl_append, Array.getElem_toList] at this ⊢
    rw [← this]
  | case2 k pos idxs cs h =>
    rw [List.drop_eq_nil_of_le (by simpa using h)]
    rfl

theorem get_set!_eq [Inhabited β] (a : Array β) (i : Nat) (v : β) (h : i < a.size) :
    (a.set! i v)[i]! = v := by
  simp [h]

theorem get_set!_ne [Inhabited β] (a : Array β) (i j : Nat) (v : β) (h : i ≠ j) :
    (a.set! i v)[j]! = a[j]! := by
  by_cases hj : j < a.size
  · simp [hj, h]
  · simp [hj]

theorem cnt_append (shift : UInt64) (P Q : List (Nat × ConstTrie α)) (j : Nat) :
    cnt shift (P ++ Q) j = cnt shift P j + cnt shift Q j := by
  simp [cnt, List.filter_append]

theorem cnt_cons (shift : UInt64) (x : Nat × ConstTrie α) (Q : List (Nat × ConstTrie α))
    (j : Nat) : cnt shift (x :: Q) j = (if bkt shift x = j then 1 else 0) + cnt shift Q j := by
  by_cases h : bkt shift x = j <;> simp [cnt, h] <;> omega

theorem sumTo_ind (g : Nat → Nat) (b nb : Nat) :
    sumTo (fun j => (if b = j then 1 else 0) + g j) nb = (if b < nb then 1 else 0) + sumTo g nb := by
  induction nb with
  | zero => simp [sumTo]
  | succ nb ih =>
    simp only [sumTo, ih]
    by_cases h1 : b = nb
    · subst h1; simp; omega
    · by_cases h2 : b < nb
      · simp [h1, h2, show b < nb + 1 by omega]; omega
      · simp [h1, h2, show ¬b < nb + 1 by omega]

theorem sumTo_cnt (shift : UInt64) (F : List (Nat × ConstTrie α)) (nb : Nat)
    (hb : ∀ x ∈ F, bkt shift x < nb) : sumTo (cnt shift F) nb = F.length := by
  induction F with
  | nil => induction nb with
    | zero => rfl
    | succ nb ih => simp [sumTo, cnt] at ih ⊢; exact ih
  | cons x F ih =>
    have : cnt shift (x :: F) = fun j => (if bkt shift x = j then 1 else 0) + cnt shift F j :=
      funext (cnt_cons shift x F)
    rw [this, sumTo_ind, ih (fun y hy => hb y (by simp [hy]))]
    simp [hb x (by simp)]; omega

section Place
variable (shift : UInt64) (F : List (Nat × ConstTrie α)) (nb : Nat)

/-- The first position of bucket `j`. -/
def start (j : Nat) : Nat := sumTo (cnt shift F) j

theorem start_succ (j : Nat) : start shift F (j + 1) = start shift F j + cnt shift F j := rfl

theorem start_mono {j j' : Nat} (h : j ≤ j') : start shift F j ≤ start shift F j' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [start_succ]; omega

/--
The invariant of the placement after the elements `P`: the elements of each bucket so far occupy
the first positions of the bucket in order.
-/
structure Inv (P : List (Nat × ConstTrie α)) (s : St α) : Prop where
  size₁ : s.1.size = nb + 1
  size₂ : s.2.1.size = F.length
  size₃ : s.2.2.size = F.length
  pos : ∀ j, j < nb → s.1[j]! = start shift F j + cnt shift P j
  val : ∀ j, j < nb → ∀ t, t < cnt shift P j →
    (P.filter (bkt shift · == j))[t]? =
      some (s.2.1[start shift F j + t]!, s.2.2[start shift F j + t]!)

variable {shift F nb}

theorem inv_step (hb : ∀ x ∈ F, bkt shift x < nb) (hn : start shift F nb = F.length)
    {P Q : List (Nat × ConstTrie α)} {x : Nat × ConstTrie α} (hF : F = P ++ x :: Q) {s : St α}
    (h : Inv shift F nb P s) : Inv shift F nb (P ++ [x]) (placeStep shift s x) := by
  have hbx : bkt shift x < nb := hb x (by simp [hF])
  have hcF : ∀ j, cnt shift F j = cnt shift P j + (if bkt shift x = j then 1 else 0) +
      cnt shift Q j := by
    intro j; rw [hF, cnt_append, cnt_cons]; omega
  have hcP : ∀ j, cnt shift (P ++ [x]) j = cnt shift P j + (if bkt shift x = j then 1 else 0) := by
    intro j; rw [cnt_append, cnt_cons]; simp [cnt]
  have hdst : s.1[bkt shift x]! = start shift F (bkt shift x) + cnt shift P (bkt shift x) :=
    h.pos _ hbx
  have hup : ∀ j, j < nb → start shift F j + cnt shift F j ≤ F.length := by
    intro j hj
    rw [← start_succ, ← hn]
    exact start_mono shift F (by omega)
  have hlt : s.1[bkt shift x]! < F.length := by
    have := hup _ hbx
    have := hcF (bkt shift x)
    simp at this
    omega
  -- positions of other elements differ from the destination
  have hne : ∀ j, j < nb → ∀ t, t < cnt shift P j →
      s.1[bkt shift x]! ≠ start shift F j + t := by
    intro j hj t ht e
    rcases Nat.lt_trichotomy j (bkt shift x) with hlt' | heq | hgt
    · have h1 := start_mono shift F (show j + 1 ≤ bkt shift x by omega)
      rw [start_succ] at h1
      have := hcF j
      omega
    · subst heq; omega
    · have h1 := start_mono shift F (show bkt shift x + 1 ≤ j by omega)
      rw [start_succ] at h1
      have := hcF (bkt shift x)
      simp at this
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [placeStep, h.size₁]
  · simp [placeStep, h.size₂]
  · simp [placeStep, h.size₃]
  · intro j hj
    rw [hcP]
    by_cases e : bkt shift x = j
    · subst e
      simp only [placeStep]
      rw [get_set!_eq _ _ _ (by rw [h.size₁]; omega), hdst]
      simp; omega
    · simp only [placeStep]
      rw [get_set!_ne _ _ _ _ e, h.pos j hj]
      simp [e]
  · intro j hj t ht
    rw [hcP] at ht
    rw [List.filter_append]
    by_cases e : bkt shift x = j ∧ t = cnt shift P j
    · obtain ⟨e1, e2⟩ := e
      subst e1 e2
      simp only [placeStep]
      rw [← hdst, get_set!_eq _ _ _ (by rw [h.size₂]; exact hlt),
        get_set!_eq _ _ _ (by rw [h.size₃]; exact hlt)]
      simp [cnt]
    · have ht' : t < cnt shift P j := by
        by_cases e1 : bkt shift x = j
        · simp [e1] at ht e; omega
        · simpa [e1] using ht
      have := hne j hj t ht'
      simp only [placeStep]
      rw [get_set!_ne _ _ _ _ this, get_set!_ne _ _ _ _ this,
        List.getElem?_append_left (by simpa [cnt] using ht')]
      exact h.val j hj t ht'

theorem inv_placeL (hb : ∀ x ∈ F, bkt shift x < nb) (hn : start shift F nb = F.length) :
    ∀ (Q P : List (Nat × ConstTrie α)) (s : St α), F = P ++ Q → Inv shift F nb P s →
      Inv shift F nb F (placeL shift Q s) := by
  intro Q
  induction Q with
  | nil => intro P s hF h; simp at hF; subst hF; exact h
  | cons x Q ih =>
    intro P s hF h
    simp only [placeL, List.foldl_cons]
    exact ih (P ++ [x]) _ (by simp [hF]) (inv_step hb hn hF h)

end Place

/-! ## The result of the placement -/

/-- The pairs stored in two parallel arrays. -/
def pairs (idxs : Array Nat) (vs : Array (ConstTrie α)) : List (Nat × ConstTrie α) :=
  (List.range vs.size).map fun k => (idxs[k]!, vs[k]!)

theorem sumTo_mono (f : Nat → Nat) {j j' : Nat} (h : j ≤ j') : sumTo f j ≤ sumTo f j' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [sumTo]; omega

theorem flatMap_congr_mem {l : List β} {f g : β → List γ} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

/-- A list whose consecutive blocks agree with the lists `g j` is their concatenation. -/
theorem eq_flatMap_of_blocks (g : Nat → List β) (nb : Nat) :
    ∀ (L : List β), L.length = sumTo (fun i => (g i).length) nb →
      (∀ j, j < nb → ∀ t, t < (g j).length →
        L[sumTo (fun i => (g i).length) j + t]? = (g j)[t]?) →
      L = (List.range nb).flatMap g := by
  induction nb with
  | zero => intro L hlen _; simpa [sumTo] using hlen
  | succ nb ih =>
    intro L hlen h
    simp only [sumTo] at hlen
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← List.take_append_drop (sumTo (fun i => (g i).length) nb) L]
    congr 1
    · apply ih
      · simp; omega
      · intro j hj t ht
        have := sumTo_mono (fun i => (g i).length) (show j + 1 ≤ nb by omega)
        simp only [sumTo] at this
        rw [List.getElem?_take_of_lt (by omega)]
        exact h j (by omega) t ht
    · apply List.ext_getElem?
      intro t
      rw [List.getElem?_drop]
      by_cases ht : t < (g nb).length
      · exact h nb (by omega) t ht
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Distributing a list over the buckets of its elements permutes it. -/
theorem flatMap_filter_perm (b : β → Nat) (nb : Nat) :
    ∀ (F : List β), (∀ x ∈ F, b x < nb) →
      ((List.range nb).flatMap fun j => F.filter (b · == j)).Perm F := by
  have ins : ∀ (x : β) (g : Nat → List β) (b0 nb : Nat), b0 < nb →
      ((List.range nb).flatMap fun j => if b0 = j then x :: g j else g j).Perm
        (x :: (List.range nb).flatMap g) := by
    intro x g b0 nb
    induction nb with
    | zero => intro h; omega
    | succ nb ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_singleton]
      by_cases e : b0 = nb
      · subst e
        have : ((List.range b0).flatMap fun j => if b0 = j then x :: g j else g j) =
            (List.range b0).flatMap g := by
          apply flatMap_congr_mem
          intro j hj
          have : j < b0 := by simpa using hj
          simp [show b0 ≠ j by omega]
        rw [this]
        simp only [↓reduceIte]
        exact List.perm_middle
      · simp only [e, ↓reduceIte]
        exact (ih (by omega)).append_right _
  intro F
  induction F with
  | nil => intro _; simp
  | cons x F ih =>
    intro hb
    have : (fun j => (x :: F).filter (b · == j)) =
        fun j => if b x = j then x :: F.filter (b · == j) else F.filter (b · == j) := by
      funext j
      by_cases e : b x = j <;> simp [e]
    rw [this]
    exact (ins x _ (b x) nb (hb x (by simp))).trans
      ((ih fun y hy => hb y (by simp [hy])).cons x)

/-- Elements with equal key hashes have nondecreasing module indices. -/
def Stab (l : List (Nat × ConstTrie α)) : Prop :=
  l.Pairwise fun a b => a.2.key.hash = b.2.key.hash → a.1 ≤ b.1

theorem stab_buckets (shift : UInt64) (F : List (Nat × ConstTrie α)) (nb : Nat)
    (hF : F.Pairwise fun a b => a.1 ≤ b.1) :
    Stab ((List.range nb).flatMap fun j => F.filter (bkt shift · == j)) := by
  unfold Stab
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · have h1 : (F.filter (bkt shift · == j)).Pairwise fun a b => a.1 ≤ b.1 :=
      hF.sublist List.filter_sublist
    refine List.Pairwise.imp ?_ h1
    intro a b h _
    exact h
  · refine List.nodup_range.imp ?_
    intro j j' hne a ha b hb heq
    simp only [List.mem_filter, beq_iff_eq, bkt] at ha hb
    rw [heq] at ha
    exact absurd (ha.2.symm.trans hb.2) hne

theorem pairs_of_inv {shift : UInt64} {F : List (Nat × ConstTrie α)} {nb : Nat} {s : St α}
    (hn : start shift F nb = F.length) (h : Inv shift F nb F s) :
    pairs s.2.1 s.2.2 = (List.range nb).flatMap fun j => F.filter (bkt shift · == j) := by
  apply eq_flatMap_of_blocks
  · simp only [pairs, List.length_map, List.length_range, h.size₃]
    exact hn.symm
  · intro j hj t ht
    have hup : start shift F j + t < F.length := by
      have := start_mono shift F (show j + 1 ≤ nb by omega)
      rw [start_succ] at this
      have : t < cnt shift F j := ht
      omega
    rw [h.val j hj t ht]
    show (pairs s.2.1 s.2.2)[start shift F j + t]? = _
    simp [pairs, h.size₃, hup]

/-! ## The insertion pass -/

/-- `swapDown` without subtype proofs. -/
def swapDownE (idxs : Array Nat) (vs : Array (ConstTrie α)) (k : Nat) :
    Array Nat × Array (ConstTrie α) :=
  if h : 0 < k ∧ k < vs.size then
    if vs[k].key.hash < vs[k - 1].key.hash then
      swapDownE (idxs.swapIfInBounds (k - 1) k) (vs.swap (k - 1) k) (k - 1)
    else
      (idxs, vs)
  else
    (idxs, vs)
termination_by k
decreasing_by omega

/-- `insertionPass` without subtype proofs. -/
def insertionPassE (n : Nat) (idxs : Array Nat) (vs : Array (ConstTrie α)) (j : Nat) :
    Array Nat × Array (ConstTrie α) :=
  if _ : j < n then
    let r := swapDownE idxs vs j
    insertionPassE n r.1 r.2 (j + 1)
  else
    (idxs, vs)
termination_by n - j

theorem map_swap (f : β → γ) (a : Array β) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (a.swap i j hi hj).map f = (a.map f).swap i j (by simpa using hi) (by simpa using hj) := by
  apply Array.ext
  · simp
  · intro k h1 h2
    simp only [Array.getElem_map, Array.getElem_swap]
    split <;> (try split) <;> rfl

theorem swapDown_eq (idxs : Array Nat) (cs : Array (CandChild cands)) (k : Nat) :
    (let r := swapDown idxs cs k
     (r.1, r.2.map (·.1))) = swapDownE idxs (cs.map (·.1)) k := by
  fun_induction swapDown idxs cs k with
  | case1 idxs cs k h hlt ih =>
    rw [ih, map_swap]
    conv => rhs; unfold swapDownE
    simp only [Array.size_map, Array.getElem_map, h, hlt, and_self, ↓reduceDIte, ↓reduceIte]
  | case2 idxs cs k h hlt =>
    conv => rhs; unfold swapDownE
    simp only [Array.size_map, Array.getElem_map, h, hlt, and_self, ↓reduceDIte, ↓reduceIte]
  | case3 idxs cs k h =>
    conv => rhs; unfold swapDownE
    simp only [Array.size_map, h, ↓reduceDIte]

theorem insertionPass_eq (n : Nat) (idxs : Array Nat) (cs : Array (CandChild cands)) (j : Nat) :
    (let r := insertionPass n idxs cs j
     (r.1, r.2.map (·.1))) = insertionPassE n idxs (cs.map (·.1)) j := by
  fun_induction insertionPass n idxs cs j with
  | case1 idxs cs j h idxs' cs' hsd ih =>
    have := swapDown_eq idxs cs j
    rw [hsd] at this
    rw [ih]
    conv => rhs; rw [insertionPassE]
    simp only [h, dite_true]
    rw [← this]
  | case2 idxs cs j h =>
    rw [insertionPassE]
    simp [h]

theorem get!_swap [Inhabited β] (a : Array β) (i j k : Nat) (hi : i < a.size) (hj : j < a.size) :
    (a.swap i j hi hj)[k]! = if k = i then a[j]! else if k = j then a[i]! else a[k]! := by
  by_cases hk : k < a.size
  · rw [getElem!_pos _ k (by simpa using hk), Array.getElem_swap]
    split
    · rw [getElem!_pos a j hj]
    · split
      · rw [getElem!_pos a i hi]
      · rw [getElem!_pos a k hk]
  · have h1 : k ≠ i := by omega
    have h2 : k ≠ j := by omega
    simp [hk, h1, h2]

/-- The key hash at a position. -/
def hashAt (vs : Array (ConstTrie α)) (k : Nat) : Nat := vs[k]!.key.hash.toNat

/-- Positions with equal key hashes have nondecreasing module indices. -/
def PStab (idxs : Array Nat) (vs : Array (ConstTrie α)) : Prop :=
  ∀ p q, p < q → q < vs.size → hashAt vs p = hashAt vs q → idxs[p]! ≤ idxs[q]!

/-- The transposition of `k - 1` and `k`. -/
def tr (k q : Nat) : Nat := if q = k - 1 then k else if q = k then k - 1 else q

theorem pairs_getElem? (idxs : Array Nat) (vs : Array (ConstTrie α)) (q : Nat) :
    (pairs idxs vs)[q]? = if q < vs.size then some (idxs[q]!, vs[q]!) else none := by
  simp only [pairs, List.getElem?_map]
  split <;> simp_all

/-- The effect of one swap of `swapDownE`. -/
theorem swap_step (idxs : Array Nat) (vs : Array (ConstTrie α)) (k : Nat)
    (hsz : idxs.size = vs.size) (hk : 0 < k ∧ k < vs.size) :
    let idxs' := idxs.swapIfInBounds (k - 1) k
    let vs' := vs.swap (k - 1) k
    idxs'.size = vs'.size ∧ vs'.size = vs.size ∧
    (∀ q, vs'[q]! = vs[tr k q]!) ∧ (∀ q, idxs'[q]! = idxs[tr k q]!) ∧
    (pairs idxs' vs').Perm (pairs idxs vs) := by
  intro idxs' vs'
  have hi : idxs' = idxs.swap (k - 1) k (by omega) (by omega) := by
    simp [idxs', Array.swapIfInBounds, show k - 1 < idxs.size by omega,
      show k < idxs.size by omega]
  have hv : ∀ q, vs'[q]! = vs[tr k q]! := by
    intro q
    simp only [vs', get!_swap, tr]
    split <;> (try split) <;> rfl
  have hi' : ∀ q, idxs'[q]! = idxs[tr k q]! := by
    intro q
    rw [hi]
    simp only [get!_swap, tr]
    split <;> (try split) <;> rfl
  refine ⟨by rw [hi]; simp [vs', hsz], by simp [vs'], hv, hi', ?_⟩
  have hlen : (pairs idxs vs).length = vs.size := by simp [pairs]
  have e : pairs idxs' vs' =
      ((pairs idxs vs).toArray.swap (k - 1) k (by simp [hlen]; omega)
        (by simp [hlen]; omega)).toList := by
    apply List.ext_getElem?
    intro q
    rw [pairs_getElem?, hv, hi']
    have hsz' : vs'.size = vs.size := by simp [vs']
    rw [hsz']
    by_cases hq : q < vs.size
    · have htr : tr k q < vs.size := by simp only [tr]; split <;> (try split) <;> omega
      have h1 : (pairs idxs vs)[tr k q]? = some (idxs[tr k q]!, vs[tr k q]!) := by
        rw [pairs_getElem?]; simp [htr]
      simp only [hq, ↓reduceIte, Array.getElem?_toList]
      rw [Array.getElem?_eq_getElem (by simp [hlen]; omega), Array.getElem_swap]
      rw [← h1]
      simp only [tr, List.getElem_toArray]
      split <;> (try split) <;> simp <;> omega
    · simp only [hq, ↓reduceIte, Array.getElem?_toList]
      rw [Array.getElem?_eq_none (by simp [hlen]; omega)]
  rw [e]
  exact (Array.perm_iff_toList_perm.1 (Array.swap_perm _ _)).trans (by simp)

end ConstTrieSortSpec
