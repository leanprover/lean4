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

variable {α σ : Type} {cands : Array (Nat × ConstTrie α)}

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

/-- The properties that the insertion pass preserves. -/
structure Keeps (idxs : Array Nat) (vs : Array (ConstTrie α))
    (r : Array Nat × Array (ConstTrie α)) : Prop where
  size₁ : r.1.size = r.2.size
  size₂ : r.2.size = vs.size
  perm : (pairs r.1 r.2).Perm (pairs idxs vs)
  stab : PStab idxs vs → PStab r.1 r.2

theorem hashAt_swap (vs : Array (ConstTrie α)) (k : Nat)
    {h₁ : k - 1 < vs.size} {h₂ : k < vs.size}
    (hv : ∀ q, (vs.swap (k - 1) k h₁ h₂)[q]! = vs[tr k q]!) (q : Nat) :
    hashAt (vs.swap (k - 1) k h₁ h₂) q = hashAt vs (tr k q) := by
  simp only [hashAt, hv]

theorem swapDownE_keeps (idxs : Array Nat) (vs : Array (ConstTrie α)) (k : Nat)
    (hsz : idxs.size = vs.size) : Keeps idxs vs (swapDownE idxs vs k) := by
  fun_induction swapDownE idxs vs k with
  | case1 idxs vs k h hlt ih =>
    obtain ⟨s1, s2, hv, hi, hperm⟩ := swap_step idxs vs k hsz h
    have ih' := ih s1
    refine ⟨ih'.size₁, ih'.size₂.trans s2, ih'.perm.trans hperm, fun hst => ih'.stab ?_⟩
    intro p q hpq hq heq
    rw [hashAt_swap vs k hv, hashAt_swap vs k hv] at heq
    rw [hi p, hi q]
    have hq' : q < vs.size := by simpa using hq
    have hσ : tr k p < tr k q ∨ (p = k - 1 ∧ q = k) := by
      simp only [tr]; (repeat' split) <;> omega
    have hσq : tr k q < vs.size := by simp only [tr]; (repeat' split) <;> omega
    rcases hσ with hσ | ⟨hp', hq''⟩
    · exact hst _ _ hσ hσq heq
    · exfalso
      rw [hp', hq''] at heq
      have e1 : tr k (k - 1) = k := by simp [tr]
      have e2 : tr k k = k - 1 := by
        have : k ≠ k - 1 := by omega
        simp [tr, this]
      rw [e1, e2] at heq
      simp only [hashAt, getElem!_pos vs k h.2, getElem!_pos vs (k - 1) (by omega)] at heq
      have := UInt64.lt_iff_toNat_lt.1 hlt
      omega
  | case2 idxs vs k h hlt => exact ⟨hsz, rfl, List.Perm.refl _, id⟩
  | case3 idxs vs k h => exact ⟨hsz, rfl, List.Perm.refl _, id⟩

theorem swapDownE_sorted (idxs : Array Nat) (vs : Array (ConstTrie α)) (k : Nat)
    (hsz : idxs.size = vs.size) :
    ∀ j, k ≤ j → j < vs.size →
      (∀ p q, p ≤ q → q ≤ j → p ≠ k → q ≠ k → hashAt vs p ≤ hashAt vs q) →
      (∀ q, k < q → q ≤ j → hashAt vs k < hashAt vs q) →
      ∀ p q, p ≤ q → q ≤ j → hashAt (swapDownE idxs vs k).2 p ≤ hashAt (swapDownE idxs vs k).2 q := by
  fun_induction swapDownE idxs vs k with
  | case1 idxs vs k h hlt ih =>
    intro j hkj hj A B
    obtain ⟨s1, s2, hv, hi, -⟩ := swap_step idxs vs k hsz h
    have hlt' : hashAt vs k < hashAt vs (k - 1) := by
      simp only [hashAt, getElem!_pos vs k h.2, getElem!_pos vs (k - 1) (by omega)]
      exact UInt64.lt_iff_toNat_lt.1 hlt
    refine ih s1 j (by omega) (by simpa using hj) ?_ ?_
    · intro p q hpq hqj hp hq
      rw [hashAt_swap vs k hv, hashAt_swap vs k hv]
      by_cases e : p = q
      · subst e; exact Nat.le_refl _
      · exact A (tr k p) (tr k q) (by simp only [tr]; (repeat' split) <;> omega)
          (by simp only [tr]; (repeat' split) <;> omega)
          (by simp only [tr]; (repeat' split) <;> omega)
          (by simp only [tr]; (repeat' split) <;> omega)
    · intro q hq hqj
      rw [hashAt_swap vs k hv, hashAt_swap vs k hv]
      have e1 : tr k (k - 1) = k := by simp [tr]
      rw [e1]
      by_cases e : q = k
      · subst e
        have e2 : tr q q = q - 1 := by
          have : q ≠ q - 1 := by omega
          simp [tr, this]
        rw [e2]; exact hlt'
      · have e2 : tr k q = q := by simp only [tr]; (repeat' split) <;> omega
        rw [e2]; exact B q (by omega) hqj
  | case2 idxs vs k h hlt =>
    intro j hkj hj A B p q hpq hqj
    have hge : hashAt vs (k - 1) ≤ hashAt vs k := by
      simp only [hashAt, getElem!_pos vs k h.2, getElem!_pos vs (k - 1) (by omega)]
      have := mt UInt64.lt_iff_toNat_lt.2 hlt
      omega
    by_cases e : p = q
    · subst e; exact Nat.le_refl _
    by_cases hp : p = k
    · subst hp; exact Nat.le_of_lt (B q (by omega) hqj)
    by_cases hq : q = k
    · subst hq
      exact Nat.le_trans (A p (q - 1) (by omega) (by omega) hp (by omega)) hge
    · exact A p q hpq hqj hp hq
  | case3 idxs vs k h =>
    intro j hkj hj A B p q hpq hqj
    have hk0 : k = 0 := by omega
    by_cases e : p = q
    · subst e; exact Nat.le_refl _
    by_cases hp : p = k
    · subst hp; exact Nat.le_of_lt (B q (by omega) hqj)
    · exact A p q hpq hqj hp (by omega)

theorem insertionPassE_spec (n : Nat) (idxs : Array Nat) (vs : Array (ConstTrie α)) (j : Nat)
    (hsz : idxs.size = vs.size) (hn : n ≤ vs.size)
    (hsorted : ∀ p q, p ≤ q → q < j → hashAt vs p ≤ hashAt vs q) :
    Keeps idxs vs (insertionPassE n idxs vs j) ∧
      ∀ p q, p ≤ q → q < max j n →
        hashAt (insertionPassE n idxs vs j).2 p ≤ hashAt (insertionPassE n idxs vs j).2 q := by
  fun_induction insertionPassE n idxs vs j with
  | case1 idxs vs j h r ih =>
    have hk := swapDownE_keeps idxs vs j hsz
    have hs := swapDownE_sorted idxs vs j hsz j (Nat.le_refl _) (by omega)
      (fun p q hpq hqj hp hq => hsorted p q hpq (by omega)) (fun q h1 h2 => by omega)
    obtain ⟨ih1, ih2⟩ := ih hk.size₁ (by rw [hk.size₂]; exact hn)
      (fun p q hpq hq => hs p q hpq (by omega))
    refine ⟨⟨ih1.size₁, ih1.size₂.trans hk.size₂, ih1.perm.trans hk.perm,
      fun hst => ih1.stab (hk.stab hst)⟩, ?_⟩
    intro p q hpq hq
    exact ih2 p q hpq (by omega)
  | case2 idxs vs j h =>
    refine ⟨⟨hsz, rfl, List.Perm.refl _, id⟩, ?_⟩
    intro p q hpq hq
    exact hsorted p q hpq (by omega)

theorem pairs_length (idxs : Array Nat) (vs : Array (ConstTrie α)) :
    (pairs idxs vs).length = vs.size := by
  simp [pairs]

theorem pairs_getElem (idxs : Array Nat) (vs : Array (ConstTrie α)) (q : Nat)
    (h : q < (pairs idxs vs).length) : (pairs idxs vs)[q] = (idxs[q]!, vs[q]!) := by
  simp [pairs]

theorem stab_iff (idxs : Array Nat) (vs : Array (ConstTrie α)) :
    Stab (pairs idxs vs) ↔ PStab idxs vs := by
  unfold Stab PStab
  rw [List.pairwise_iff_getElem]
  simp only [pairs_length, pairs_getElem, hashAt, ← UInt64.toNat_inj]
  exact ⟨fun h p q hpq hq => h p q (by omega) hq hpq, fun h p q hp hq hpq => h p q hpq hq⟩

/-! ## `sortCandChildren` -/

theorem replicate_get! (n k : Nat) : (Array.replicate n 0)[k]! = 0 := by
  by_cases h : k < n <;> simp [h]

theorem bkt_lt (bits : Nat) (hbits : 1 ≤ bits) (x : Nat × ConstTrie α) :
    bkt (64 - bits).toUInt64 x < 1 <<< bits := by
  have hlt := x.2.key.hash.toNat_lt
  simp only [bkt, hashBucket, UInt64.toNat_shiftRight, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.shiftRight_eq_div_pow]
  have e : (64 - bits).toUInt64.toNat % 64 = 64 - bits := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  rw [e, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← Nat.pow_add]
  by_cases h : bits ≤ 64
  · rw [show bits + (64 - bits) = 64 by omega]; exact hlt
  · exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))

theorem total_eq (cands : Array (Nat × ConstTrie α)) :
    cands.foldl (fun n p => n + p.2.children.size) 0 = (flatPairs cands).length := by
  rw [← Array.foldl_toList, flatPairs]
  suffices ∀ (l : List (Nat × ConstTrie α)) (n : Nat),
      l.foldl (fun n p => n + p.2.children.size) n =
        n + (l.flatMap fun p => p.2.children.toList.map fun c => (p.1, c)).length from by
    simpa using this cands.toList 0
  intro l
  induction l with
  | nil => simp
  | cons a l ih => intro n; simp [ih]; omega

theorem flatPairs_nil_of_none (h : firstCandChild? cands 0 = none) : flatPairs cands = [] := by
  have key : ∀ k, firstCandChild? cands k = none →
      ∀ i (hi : i < cands.size), k ≤ i → cands[i].2.children.size = 0 := by
    intro k
    fun_induction firstCandChild? cands k with
    | case1 k h1 h2 => intro h; cases h
    | case2 k h1 h2 ih =>
      intro h i hi hki
      by_cases e : i = k
      · subst e; omega
      · exact ih h i hi (by omega)
    | case3 k h1 => intro _ i hi hki; omega
  rw [flatPairs, List.flatMap_eq_nil_iff]
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have := key 0 h i (by simpa using hi) (Nat.zero_le _)
  simp only [Array.getElem_toList] at this ⊢
  simp [Array.size_eq_zero_iff.1 this]

/--
`sortCandChildren` returns a permutation of the candidates' children in candidate order that is
sorted by key hash and in which children with equal key hashes have nondecreasing module indices.
-/
theorem sortCandChildren_spec (cands : Array (Nat × ConstTrie α)) :
    let r := sortCandChildren cands
    r.1.size = r.2.size ∧
    (pairs r.1 (r.2.map (·.1))).Perm (flatPairs cands) ∧
    ((flatPairs cands).Pairwise (fun a b => a.1 ≤ b.1) → Stab (pairs r.1 (r.2.map (·.1)))) ∧
    (pairs r.1 (r.2.map (·.1))).Pairwise
      (fun a b => a.2.key.hash.toNat ≤ b.2.key.hash.toNat) := by
  intro r
  simp only [r, sortCandChildren]
  split
  · rename_i hnone
    rw [flatPairs_nil_of_none hnone]
    simp [pairs, Stab]
  · rename_i c₀ hsome
    -- names for the pieces of the computation
    generalize hF : flatPairs cands = F
    rw [total_eq, hF]
    generalize hbits : max 1 F.length.log2 = bits
    have hb1 : 1 ≤ bits := by omega
    generalize hshift : (64 - bits).toUInt64 = shift
    rw [counts_eq, hF]
    have hb : ∀ x ∈ F, bkt shift x < 1 <<< bits := fun x _ => hshift ▸ bkt_lt bits hb1 x
    have hn : start shift F (1 <<< bits) = F.length := sumTo_cnt shift F _ hb
    generalize hcounts : countL shift F (Array.replicate ((1 <<< bits) + 1) 0) = counts
    have hcsz : counts.size = (1 <<< bits) + 1 := by rw [← hcounts, countL_size]; simp
    have hc0 : counts[0]! = 0 := by
      rw [← hcounts, countL_getElem _ _ _ 0 (by simp)]
      simp
    have hcs : ∀ i, i < 1 <<< bits → counts[i + 1]! = cnt shift F i := by
      intro i hi
      rw [← hcounts, countL_getElem _ _ _ (i + 1) (by simp; omega)]
      simp [cnt, replicate_get!]
    -- the initial positions are the starts of the buckets
    have aux : ∀ j, j ≤ 1 <<< bits → sumTo (fun i => counts[i]!) (j + 1) = start shift F j := by
      intro j
      induction j with
      | zero => intro _; simp [sumTo, start, hc0]
      | succ j ih =>
        intro hj
        rw [start_succ, ← ih (by omega), ← hcs j (by omega)]
        rfl
    have hpos : ∀ j, j ≤ 1 <<< bits → (prefixSums counts 0 0)[j]! = start shift F j := by
      intro j hj
      rw [prefixSums_spec (fun i => counts[i]!) counts 0 0 rfl (fun i hi => by omega)
        (fun i _ _ => rfl) j (by omega)]
      exact aux j hj
    -- the placement
    generalize hpos0 : prefixSums counts 0 0 = pos0 at hpos
    have hpl := placeCandChildren_eq (cands := cands) shift 0 pos0 (Array.replicate F.length 0)
      (Array.replicate F.length c₀)
    have hF' : (cands.toList.flatMap fun p => p.2.children.toList.map fun c => (p.1, c)) = F := hF
    simp only [List.drop_zero, hF'] at hpl
    generalize placeCandChildren cands shift 0 pos0 (Array.replicate F.length 0)
      (Array.replicate F.length c₀) = pl at hpl ⊢
    obtain ⟨idxs₁, cs₁⟩ := pl
    have hinv0 : Inv shift F (1 <<< bits) []
        (pos0, Array.replicate F.length 0, (Array.replicate F.length c₀).map (·.1)) :=
      ⟨by rw [← hpos0, prefixSums_size, hcsz], by simp, by simp,
        fun j hj => by simpa [cnt] using hpos j (by omega),
        fun j hj t ht => by simp [cnt] at ht⟩
    have hinv := inv_placeL hb hn F [] _ rfl hinv0
    have hpairs := pairs_of_inv hn hinv
    generalize placeL shift F
      (pos0, Array.replicate F.length 0, (Array.replicate F.length c₀).map (·.1)) = s
      at hpl hinv hpairs
    have hi1 : idxs₁ = s.2.1 := congrArg Prod.fst hpl
    have hc1 : cs₁.map (·.1) = s.2.2 := congrArg Prod.snd hpl
    -- the insertion pass
    have hins := insertionPass_eq F.length idxs₁ cs₁ 1
    have hspec := insertionPassE_spec F.length idxs₁ (cs₁.map (·.1)) 1
      (by rw [hi1, hc1, hinv.size₂, hinv.size₃])
      (by rw [hc1, hinv.size₃]; exact Nat.le_refl _)
      (fun p q hpq hq => by
        have : p = q := by omega
        subst this; exact Nat.le_refl _)
    rw [← hins] at hspec
    simp only
    generalize insertionPass F.length idxs₁ cs₁ 1 = res at hspec ⊢
    obtain ⟨hk, hsorted⟩ := hspec
    simp only at hk hsorted
    have hbk : pairs idxs₁ (cs₁.map (·.1)) =
        (List.range (1 <<< bits)).flatMap fun j => F.filter (bkt shift · == j) := by
      rw [hi1, hc1]; exact hpairs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hk.size₁
    · exact hk.perm.trans (hbk ▸ flatMap_filter_perm (bkt shift) _ F hb)
    · intro hidx
      rw [stab_iff]
      apply hk.stab
      rw [← stab_iff, hbk]
      exact stab_buckets shift F _ hidx
    · rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [pairs_getElem]
      have hq' : q < F.length := by
        rw [pairs_length, hk.size₂, hc1, hinv.size₃] at hq; exact hq
      have := hsorted p q (by omega) (by omega)
      simpa [hashAt] using this

/-! ## `foldChildGroups` in terms of a sorted array of tuples -/

/-- A child with its key hash and module index. -/
abbrev Elem (cands : Array (Nat × ConstTrie α)) :=
  UInt64 × Nat × {c : ConstTrie α // IsCandChild cands c}

/-- `foldChildGroups.gather` on an array of tuples. -/
def gatherS (sorted : Array (Elem cands)) (hash₀ : UInt64) (idx : Nat)
    (groups : Array (Array (Nat × ConstTrie α))) (hgroups : GroupsOk cands groups) :
    {r : Array (Array (Nat × ConstTrie α)) × Nat // GroupsOk cands r.1 ∧ idx ≤ r.2} :=
  if h : idx < sorted.size then
    if sorted[idx].1 == hash₀ then
      let (_, i, c) := sorted[idx]
      let ⟨groups, hgroups⟩ : {gs // GroupsOk cands gs} :=
        match groups.findIdx? fun g => lastPartEq g[0]!.2.key c.1.key with
        | some gi => ⟨groups.modify gi (·.push (i, c.1)), hgroups.modify gi (i, c.1) c.2⟩
        | none    => ⟨groups.push #[(i, c.1)], hgroups.push (i, c.1) c.2⟩
      let ⟨r, hr, hidx⟩ := gatherS sorted hash₀ (idx + 1) groups hgroups
      ⟨r, hr, by omega⟩
    else
      ⟨(groups, idx), hgroups, Nat.le_refl _⟩
  else
    ⟨(groups, idx), hgroups, Nat.le_refl _⟩
termination_by sorted.size - idx

theorem gatherS_le (sorted : Array (Elem cands)) (hash₀ : UInt64) (idx : Nat)
    (groups : Array (Array (Nat × ConstTrie α))) (hgroups : GroupsOk cands groups) :
    idx ≤ (gatherS sorted hash₀ idx groups hgroups).1.2 :=
  (gatherS sorted hash₀ idx groups hgroups).2.2

/-- `foldChildGroups.go` on an array of tuples. -/
def goS (single : σ → Nat → ConstTrie α → σ)
    (multi : σ → (g : Array (Nat × ConstTrie α)) → 0 < g.size →
      (∀ x ∈ g, IsCandChild cands x.2) → σ)
    (sorted : Array (Elem cands)) (idx : Nat) (s : σ) : σ :=
  if h : idx < sorted.size then
    let (hash₀, i, c) := sorted[idx]
    let idx := idx + 1
    if h' : idx < sorted.size then
      if sorted[idx].1 == hash₀ then
        let ⟨(groups, idx'), hgroups, _⟩ := gatherS sorted hash₀ idx #[#[(i, c.1)]]
          (GroupsOk.push (groups := #[]) (by simp [GroupsOk]) (i, c.1) c.2)
        goS single multi sorted idx' (foldChildGroups.flush cands single multi groups hgroups 0 s)
      else
        goS single multi sorted idx (single s i c.1)
    else
      goS single multi sorted idx (single s i c.1)
  else
    s
termination_by sorted.size - idx

/-- The tuples for two parallel arrays. -/
def zipE (idxs : Array Nat) (cs : Array (CandChild cands)) : Array (Elem cands) :=
  cs.mapIdx fun k c => (c.1.key.hash, idxs[k]!, c)

theorem zipE_size (idxs : Array Nat) (cs : Array (CandChild cands)) :
    (zipE idxs cs).size = cs.size := by
  simp [zipE]

theorem zipE_getElem (idxs : Array Nat) (cs : Array (CandChild cands)) (k : Nat)
    (h : k < (zipE idxs cs).size) :
    (zipE idxs cs)[k] = ((cs[k]'(by simpa [zipE] using h)).1.key.hash, idxs[k]!,
      cs[k]'(by simpa [zipE] using h)) := by
  simp [zipE]

theorem gather_eq (idxs : Array Nat) (cs : Array (CandChild cands)) (hash₀ : UInt64) (idx : Nat)
    (groups : Array (Array (Nat × ConstTrie α))) (hgroups : GroupsOk cands groups) :
    foldChildGroups.gather cands idxs cs hash₀ idx groups hgroups =
      gatherS (zipE idxs cs) hash₀ idx groups hgroups := by
  generalize hn : cs.size - idx = n
  induction n using Nat.strongRecOn generalizing idx groups with
  | _ n ih =>
    rw [foldChildGroups.gather, gatherS]
    simp only [zipE_size, zipE_getElem]
    by_cases h : idx < cs.size
    · simp only [h, ↓reduceDIte]
      by_cases hh : (cs[idx].1.key.hash == hash₀) = true
      · simp only [hh, ↓reduceIte]
        rw [ih _ (by omega) (idx + 1) _ _ rfl]
        rfl
      · simp only [hh]
        rfl
    · simp only [h, ↓reduceDIte]

theorem go_eq (single : σ → Nat → ConstTrie α → σ)
    (multi : σ → (g : Array (Nat × ConstTrie α)) → 0 < g.size →
      (∀ x ∈ g, IsCandChild cands x.2) → σ)
    (idxs : Array Nat) (cs : Array (CandChild cands)) (idx : Nat) (s : σ) :
    foldChildGroups.go cands single multi idxs cs idx s =
      goS single multi (zipE idxs cs) idx s := by
  generalize hn : cs.size - idx = n
  induction n using Nat.strongRecOn generalizing idx s with
  | _ n ih =>
    rw [foldChildGroups.go, goS]
    simp only [zipE_size, zipE_getElem]
    by_cases h : idx < cs.size
    · simp only [h, ↓reduceDIte]
      by_cases h' : idx + 1 < cs.size
      · simp only [h', ↓reduceDIte]
        by_cases hh : (cs[idx + 1].1.key.hash == cs[idx].1.key.hash) = true
        · simp only [hh, ↓reduceIte]
          rw [gather_eq]
          refine ih _ ?_ _ _ rfl
          exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (gatherS_le _ _ _ _ _) _) (by omega)
        · simp only [hh]
          exact ih _ (by omega) (idx + 1) _ rfl
      · simp only [h', ↓reduceDIte]
        exact ih _ (by omega) (idx + 1) _ rfl
    · simp only [h, ↓reduceDIte]

/-- The module index and child of a tuple. -/
def pr (x : Elem cands) : Nat × ConstTrie α := (x.2.1, x.2.2.1)

theorem map_pr_zipE (idxs : Array Nat) (cs : Array (CandChild cands)) :
    (zipE idxs cs).toList.map pr = pairs idxs (cs.map (·.1)) := by
  apply List.ext_getElem
  · simp [pairs_length, zipE_size]
  · intro k h1 h2
    have hk : k < cs.size := by simpa [zipE_size] using h1
    simp [pairs_getElem, zipE_getElem, pr, hk]

theorem flatPairs_idx_le (h : cands.toList.Pairwise fun p q => p.1 ≤ q.1) :
    (flatPairs cands).Pairwise fun a b => a.1 ≤ b.1 := by
  rw [flatPairs, List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, h.imp ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _)
  · intro p q hpq a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    exact hpq

/--
`foldChildGroups` runs `goS` on the children of the candidates with their key hashes and module
indices, sorted by key hash, in which children with equal hashes have nondecreasing module indices
if the candidates do.
-/
theorem foldChildGroups_eq_goS (cands : Array (Nat × ConstTrie α)) :
    ∃ sorted : Array (Elem cands),
      (∀ {σ : Type} (init : σ) (single : σ → Nat → ConstTrie α → σ)
          (multi : σ → (g : Array (Nat × ConstTrie α)) → 0 < g.size →
            (∀ x ∈ g, IsCandChild cands x.2) → σ),
        foldChildGroups cands init single multi = goS single multi sorted 0 init) ∧
      (∀ k (h : k < sorted.size), sorted[k].1 = sorted[k].2.2.1.key.hash) ∧
      (sorted.toList.map pr).Perm (flatPairs cands) ∧
      (∀ p q (hpq : p ≤ q) (hq : q < sorted.size),
        (sorted[p]'(by omega)).1.toNat ≤ sorted[q].1.toNat) ∧
      ((cands.toList.Pairwise fun p q => p.1 ≤ q.1) →
        (sorted.toList.map pr).Pairwise fun a b => a.2.key.hash = b.2.key.hash → a.1 ≤ b.1) := by
  obtain ⟨-, hperm, hstab, hsorted⟩ := sortCandChildren_spec cands
  refine ⟨zipE (sortCandChildren cands).1 (sortCandChildren cands).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ init single multi
    rw [← go_eq]
    rfl
  · intro k h
    rw [zipE_getElem]
  · rw [map_pr_zipE]; exact hperm
  · intro p q hpq hq
    rw [zipE_getElem, zipE_getElem]
    have hq' : q < (sortCandChildren cands).2.size := by simpa [zipE_size] using hq
    by_cases e : p = q
    · subst e; exact Nat.le_refl _
    · have := List.pairwise_iff_getElem.1 hsorted p q (by simp [pairs_length]; omega)
        (by simp [pairs_length]; omega) (by omega)
      simpa [pairs_getElem, hq', show p < (sortCandChildren cands).2.size by omega] using this
  · intro h
    rw [map_pr_zipE]
    exact hstab (flatPairs_idx_le h)

end ConstTrieSortSpec
