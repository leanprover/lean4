/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init.Data.Array.Basic
import Init.Data.Array.Bootstrap
import Init.Data.Array.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop
import Init.Data.Nat.Bitwise.Lemmas
import Init.Omega
import Init.Tactics

/-!
# Total 32-way persistent radix-trie array

`PArray α` implements a persistent array with 32-way branching and a 32-element `tail` buffer,
using structural recursion on tree height so all operations can be reasoned about in kernel proofs
without `partial`.
-/

namespace Lean.Kernel.VM

universe u

public inductive PNode (α : Type u) where
  | empty
  | leaf (xs : Array α)
  | node (cs : Array (PNode α))
  deriving Inhabited

public structure PArray (α : Type u) where
  root   : PNode α := .empty
  tail   : Array α := #[]
  depth  : Nat     := 0
  blocks : Nat     := 0
  deriving Inhabited

namespace PNode

mutual
@[expose] public def toList : PNode α → List α
  | .empty => []
  | .leaf xs => xs.toList
  | .node cs => listToList cs.toList

@[expose] public def listToList : List (PNode α) → List α
  | [] => []
  | c :: cs => toList c ++ listToList cs
end

theorem listToList_nil : listToList ([] : List (PNode α)) = [] := rfl

theorem listToList_cons (c : PNode α) (cs : List (PNode α)) :
    listToList (c :: cs) = c.toList ++ listToList cs := rfl

theorem listToList_append (l₁ l₂ : List (PNode α)) :
    listToList (l₁ ++ l₂) = listToList l₁ ++ listToList l₂ := by
  induction l₁ with
  | nil => rfl
  | cons c cs ih => simp [listToList_cons, ih, List.append_assoc]

theorem listToList_singleton (c : PNode α) : listToList [c] = c.toList := by
  simp [listToList_cons, listToList_nil]

@[inline] public def cap (d : Nat) : Nat := 1 <<< (5 * d)

theorem cap_eq_pow (d : Nat) : cap d = 2 ^ (5 * d) := by
  simp [cap, Nat.shiftLeft_eq]

theorem cap_pos (d : Nat) : 0 < cap d := by
  rw [cap_eq_pow]; exact Nat.two_pow_pos _

theorem cap_zero : cap 0 = 1 := rfl

theorem cap_succ (d : Nat) : cap (d + 1) = 32 * cap d := by
  have h5 : 2 ^ 5 = 32 := rfl
  rw [cap_eq_pow, cap_eq_pow, Nat.mul_add, Nat.pow_add, Nat.mul_comm (2 ^ (5 * d)), h5]

theorem sh_div (i sh : Nat) : i >>> sh = i / (2 ^ sh) :=
  Nat.shiftRight_eq_div_pow i sh

theorem sh_mod (i sh : Nat) : i &&& ((1 <<< sh) - 1) = i % (2 ^ sh) := by
  have h1 : 1 <<< sh = 2 ^ sh := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

theorem pow_five_succ (d : Nat) : 2 ^ (5 * (d + 1)) = 32 * cap d := by
  rw [← cap_eq_pow, cap_succ]

/-- Height-`d` trie storing `1 ≤ n ≤ cap d` full 32-element leaf blocks. -/
public def WF : Nat → Nat → PNode α → Prop
  | 0, n, t => n = 1 ∧ ∃ xs : Array α, t = .leaf xs ∧ xs.size = 32
  | d + 1, n, t =>
    1 ≤ n ∧ n ≤ cap (d + 1) ∧
    ∃ cs : Array (PNode α), t = .node cs ∧
      cs.size = (n - 1) / cap d + 1 ∧
      ∀ (j : Nat) (hj : j < cs.size),
        if j + 1 < cs.size then WF d (cap d) cs[j]
        else WF d (n - ((n - 1) / cap d) * cap d) cs[j]

theorem listToList_full_length {l : List (PNode α)} {k : Nat}
    (h : ∀ c ∈ l, c.toList.length = k) :
    (listToList l).length = l.length * k := by
  induction l with
  | nil => simp [listToList_nil]
  | cons c cs ih =>
    rw [listToList_cons, List.length_append, h c (.head _),
      ih (fun x hx => h x (.tail _ hx)), List.length_cons, Nat.add_one_mul, Nat.add_comm]

theorem qr_props {n s : Nat} (hs : 0 < s) (hn : 1 ≤ n) :
    1 ≤ n - ((n - 1) / s) * s ∧
    n - ((n - 1) / s) * s ≤ s ∧
    ((n - 1) / s) * s + (n - ((n - 1) / s) * s) = n := by
  have hdiv : s * ((n - 1) / s) + (n - 1) % s = n - 1 := Nat.div_add_mod (n - 1) s
  have hmod : (n - 1) % s < s := Nat.mod_lt (n - 1) hs
  have hmul : ((n - 1) / s) * s = s * ((n - 1) / s) := Nat.mul_comm _ _
  omega

theorem WF.bounds {d n : Nat} {t : PNode α} (h : WF d n t) : 1 ≤ n ∧ n ≤ cap d := by
  cases d with
  | zero => obtain ⟨rfl, _⟩ := h; exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | succ d => exact ⟨h.1, h.2.1⟩

theorem WF.length {d n : Nat} {t : PNode α} (h : WF d n t) :
    t.toList.length = 32 * n := by
  induction d generalizing n t with
  | zero =>
    obtain ⟨rfl, xs, rfl, hxs⟩ := h
    simp [toList, hxs]
  | succ d ih =>
    obtain ⟨hn₁, _, cs, rfl, hsz, hcs⟩ := h
    have hs := cap_pos d
    have hqr := qr_props hs hn₁
    generalize (n - 1) / cap d = q at hsz hcs hqr
    generalize n - q * cap d = r at hcs hqr
    have hq_lt : q < cs.size := by omega
    have hsplit : cs.toList = cs.toList.take q ++ [cs[q]'hq_lt] := by
      have hlen : cs.toList.length = q + 1 := by simpa using hsz
      conv => lhs; rw [← List.take_append_drop q cs.toList]
      congr 1
      have hdrop : cs.toList.drop q = [cs.toList[q]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega)]
        simp [List.drop_eq_nil_of_le (by omega : cs.toList.length ≤ q + 1)]
      simpa using hdrop
    rw [toList, hsplit, listToList_append, List.length_append, listToList_singleton]
    have htake : (listToList (cs.toList.take q)).length = q * (32 * cap d) := by
      have hl : (cs.toList.take q).length = q := by simp; omega
      rw [listToList_full_length (k := 32 * cap d), hl]
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      simp only [List.length_take] at hj
      have hj_cs : j < cs.size := by omega
      have hj1 : j + 1 < cs.size := by omega
      rw [List.getElem_take, Array.getElem_toList]
      have hcj := hcs j hj_cs
      simp only [hj1, ite_true] at hcj
      exact ih hcj
    have hlast : WF d r (cs[q]'hq_lt) := by
      have hcq := hcs q hq_lt
      have hnot : ¬ (q + 1 < cs.size) := by omega
      simpa [hnot] using hcq
    rw [htake, ih hlast]
    have hmul : q * (32 * cap d) = 32 * (q * cap d) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 32, Nat.mul_assoc]
    omega

public def getNode : Nat → PNode α → Nat → Option α
  | 0, .leaf xs, i => xs[i]?
  | d + 1, .node cs, i =>
    let sh := 5 * (d + 1)
    let j := i >>> sh
    let rem := i &&& ((1 <<< sh) - 1)
    match cs[j]? with
    | some c => getNode d c rem
    | none => none
  | _, _, _ => none

theorem listToList_getElem? {l : List (PNode α)} {k i : Nat}
    (hfull : ∀ (j : Nat), (hj : j + 1 < l.length) → (l[j]'(by omega)).toList.length = k)
    (hle : ∀ c ∈ l, c.toList.length ≤ k)
    (hk : 0 < k) (hi : i < (listToList l).length) :
    (listToList l)[i]? =
      match l[i / k]? with
      | some c => c.toList[i % k]?
      | none => none := by
  induction l generalizing i with
  | nil => simp [listToList_nil] at hi
  | cons c cs ih =>
    rw [listToList_cons, List.getElem?_append]
    cases cs with
    | nil =>
      simp only [listToList_cons, listToList_nil, List.append_nil] at hi
      have hcle : c.toList.length ≤ k := hle c (.head _)
      have hik : i < k := Nat.lt_of_lt_of_le hi hcle
      rw [Nat.div_eq_of_lt hik, Nat.mod_eq_of_lt hik]
      simp [hi]
    | cons c₂ cs' =>
      have hclen : c.toList.length = k := hfull 0 (by simp)
      rw [hclen]
      cases Decidable.em (i < k) with
      | inl hik =>
        rw [Nat.div_eq_of_lt hik, Nat.mod_eq_of_lt hik]
        simp [hik]
      | inr hik =>
        simp only [hik, ite_false]
        have hdiv : i / k = (i - k) / k + 1 := by
          conv => lhs; rw [show i = (i - k) + k from by omega]
          exact Nat.add_div_right (i - k) hk
        have hmod : i % k = (i - k) % k := by
          conv => lhs; rw [show i = (i - k) + k from by omega]
          exact Nat.add_mod_right (i - k) k
        rw [listToList_cons, List.length_append, hclen] at hi
        have hi' : i - k < (listToList (c₂ :: cs')).length := by omega
        rw [ih (fun j hj => hfull (j + 1) (by simpa using hj))
          (fun x hx => hle x (.tail _ hx)) hi', hdiv, hmod]
        rfl

theorem getNode_eq {d n i : Nat} {t : PNode α} (hwf : WF d n t) (hi : i < 32 * n) :
    getNode d t i = t.toList[i]? := by
  induction d generalizing n t i with
  | zero =>
    obtain ⟨rfl, xs, rfl, _⟩ := hwf
    simp [getNode, toList]
  | succ d ih =>
    have hlen : t.toList.length = 32 * n := hwf.length
    obtain ⟨hn₁, _, cs, rfl, hsz, hcs⟩ := hwf
    have hs := cap_pos d
    have hqr := qr_props hs hn₁
    generalize (n - 1) / cap d = q at hsz hcs hqr
    generalize n - q * cap d = r at hcs hqr
    have hk : 0 < 32 * cap d := by omega
    simp only [getNode, sh_div, sh_mod, pow_five_succ]
    have hcs_full : ∀ (j : Nat), (hj : j + 1 < cs.toList.length) →
        (cs.toList[j]'(by omega)).toList.length = 32 * cap d := by
      intro j hj
      have hj_cs : j < cs.size := by simp at hj; omega
      have hj1 : j + 1 < cs.size := by simpa using hj
      have hcj := hcs j hj_cs
      simp only [hj1, ite_true] at hcj
      simpa using hcj.length
    have hcs_le : ∀ c ∈ cs.toList, c.toList.length ≤ 32 * cap d := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hj_cs : j < cs.size := by simpa using hj
      rw [Array.getElem_toList]
      have hcj := hcs j hj_cs
      split at hcj
      · rw [hcj.length]; exact Nat.le_refl _
      · rw [hcj.length]; omega
    have hi' : i < (listToList cs.toList).length := by
      simpa [toList] using (hlen.symm ▸ hi)
    rw [toList, listToList_getElem? hcs_full hcs_le hk hi']
    have hmul : (q + 1) * (32 * cap d) = 32 * (q * cap d) + 32 * cap d := by
      rw [Nat.add_one_mul, ← Nat.mul_assoc, Nat.mul_comm q 32, Nat.mul_assoc]
    have hj_lt : i / (32 * cap d) < cs.size := by
      have hlt_mul : i < (q + 1) * (32 * cap d) := by omega
      have := (Nat.div_lt_iff_lt_mul hk).mpr hlt_mul
      omega
    rw [Array.getElem?_eq_getElem hj_lt, List.getElem?_eq_getElem (by simpa using hj_lt),
      Array.getElem_toList]
    have hcj := hcs (i / (32 * cap d)) hj_lt
    split at hcj
    · exact ih hcj (Nat.mod_lt _ hk)
    · next hnot =>
      have hjeq : i / (32 * cap d) = q := by omega
      have hrem_lt : i % (32 * cap d) < 32 * r := by
        have hdiv := Nat.div_add_mod i (32 * cap d)
        rw [hjeq] at hdiv
        have hmul2 : (32 * cap d) * q = 32 * (q * cap d) := by
          rw [Nat.mul_comm (32 * cap d) q, ← Nat.mul_assoc, Nat.mul_comm q 32, Nat.mul_assoc]
        omega
      exact ih hcj hrem_lt

public def setNode : Nat → PNode α → Nat → α → PNode α
  | 0, .leaf xs, i, v => .leaf (xs.setIfInBounds i v)
  | d + 1, .node cs, i, v =>
    let sh := 5 * (d + 1)
    let j := i >>> sh
    let rem := i &&& ((1 <<< sh) - 1)
    if h : j < cs.size then
      .node (cs.set j (setNode d cs[j] rem v))
    else
      .node cs
  | _, t, _, _ => t

theorem listToList_set {l : List (PNode α)} {k i : Nat} {v : α}
    (hfull : ∀ (j : Nat), (hj : j + 1 < l.length) → (l[j]'(by omega)).toList.length = k)
    (hle : ∀ c ∈ l, c.toList.length ≤ k)
    (hk : 0 < k) (hi : i < (listToList l).length)
    {c' : PNode α} (hj : i / k < l.length)
    (hc' : c'.toList = (l[i / k]'hj).toList.set (i % k) v) :
    listToList (l.set (i / k) c') = (listToList l).set i v := by
  induction l generalizing i with
  | nil => simp at hj
  | cons c cs ih =>
    cases cs with
    | nil =>
      rw [listToList_cons, listToList_nil, List.append_nil] at hi ⊢
      have hcle : c.toList.length ≤ k := hle c (.head _)
      have hik : i < k := Nat.lt_of_lt_of_le hi hcle
      have hdiv0 : i / k = 0 := Nat.div_eq_of_lt hik
      have hmod : i % k = i := Nat.mod_eq_of_lt hik
      simp only [hdiv0, List.set_cons_zero, listToList_cons, listToList_nil, List.append_nil]
      simpa [hdiv0, hmod] using hc'
    | cons c₂ cs' =>
      have hclen : c.toList.length = k := hfull 0 (by simp)
      rw [listToList_cons, List.set_append, hclen]
      cases Decidable.em (i < k) with
      | inl hik =>
        have hdiv0 : i / k = 0 := Nat.div_eq_of_lt hik
        have hmod : i % k = i := Nat.mod_eq_of_lt hik
        simp only [hik, ite_true, hdiv0, List.set_cons_zero, listToList_cons]
        congr 1
        simpa [hdiv0, hmod] using hc'
      | inr hik =>
        simp only [hik, ite_false]
        have hdiv : i / k = (i - k) / k + 1 := by
          conv => lhs; rw [show i = (i - k) + k from by omega]
          exact Nat.add_div_right (i - k) hk
        have hmod : i % k = (i - k) % k := by
          conv => lhs; rw [show i = (i - k) + k from by omega]
          exact Nat.add_mod_right (i - k) k
        rw [listToList_cons, List.length_append, hclen] at hi
        have hi' : i - k < (listToList (c₂ :: cs')).length := by omega
        have hj' : (i - k) / k < (c₂ :: cs').length := by
          have hj1 := hj; rw [hdiv] at hj1; simp at hj1 ⊢; omega
        rw [hdiv, List.set_cons_succ, listToList_cons]
        congr 1
        refine ih (fun j hlt => hfull (j + 1) (by simpa using hlt))
          (fun x hx => hle x (.tail _ hx)) hi' hj' ?_
        have hget : (c :: c₂ :: cs')[i / k]'hj = (c₂ :: cs')[(i - k) / k]'hj' := by
          simp [hdiv]
        rw [← hget, ← hmod]
        exact hc'

theorem setNode_wf {d n i : Nat} {t : PNode α} {v : α} (hwf : WF d n t) :
    WF d n (setNode d t i v) := by
  induction d generalizing n t i with
  | zero =>
    obtain ⟨rfl, xs, rfl, hxs⟩ := hwf
    refine ⟨rfl, xs.setIfInBounds i v, rfl, ?_⟩
    simp [hxs]
  | succ d ih =>
    obtain ⟨hn₁, hn₂, cs, rfl, hsz, hcs⟩ := hwf
    simp only [setNode]
    split
    case isTrue hj =>
      refine ⟨hn₁, hn₂, _, rfl, by simp [hsz], ?_⟩
      intro j' hj'
      simp only [Array.size_set] at hj' ⊢
      rw [Array.getElem_set]
      have hcj' := hcs j' hj'
      cases Decidable.em (j' + 1 < cs.size) with
      | inl hj1 =>
        simp only [hj1, ite_true] at hcj' ⊢
        split
        · next heq => subst heq; exact ih hcj'
        · exact hcj'
      | inr hj1 =>
        simp only [hj1, ite_false] at hcj' ⊢
        split
        · next heq => subst heq; exact ih hcj'
        · exact hcj'
    case isFalse =>
      exact ⟨hn₁, hn₂, cs, rfl, hsz, hcs⟩

theorem setNode_toList {d n i : Nat} {t : PNode α} {v : α}
    (hwf : WF d n t) (hi : i < 32 * n) :
    (setNode d t i v).toList = t.toList.set i v := by
  induction d generalizing n t i with
  | zero =>
    obtain ⟨rfl, xs, rfl, _⟩ := hwf
    simp [setNode, toList, Array.toList_setIfInBounds]
  | succ d ih =>
    have hlen : t.toList.length = 32 * n := hwf.length
    obtain ⟨hn₁, _, cs, rfl, hsz, hcs⟩ := hwf
    have hs := cap_pos d
    have hqr := qr_props hs hn₁
    generalize (n - 1) / cap d = q at hsz hcs hqr
    generalize n - q * cap d = r at hcs hqr
    have hk : 0 < 32 * cap d := by omega
    have hmul : (q + 1) * (32 * cap d) = 32 * (q * cap d) + 32 * cap d := by
      rw [Nat.add_one_mul, ← Nat.mul_assoc, Nat.mul_comm q 32, Nat.mul_assoc]
    have hj_lt : (i >>> (5 * (d + 1))) < cs.size := by
      rw [sh_div, pow_five_succ]
      have hlt_mul : i < (q + 1) * (32 * cap d) := by omega
      have := (Nat.div_lt_iff_lt_mul hk).mpr hlt_mul
      omega
    simp only [setNode, hj_lt, dite_true, toList, Array.toList_set]
    have hdiv_eq : i >>> (5 * (d + 1)) = i / (32 * cap d) := by rw [sh_div, pow_five_succ]
    have hmod_eq : i &&& ((1 <<< (5 * (d + 1))) - 1) = i % (32 * cap d) := by rw [sh_mod, pow_five_succ]
    have hcs_full : ∀ (j : Nat), (hj : j + 1 < cs.toList.length) →
        (cs.toList[j]'(by omega)).toList.length = 32 * cap d := by
      intro j hj
      have hj_cs : j < cs.size := by simp at hj; omega
      have hj1 : j + 1 < cs.size := by simpa using hj
      have hcj := hcs j hj_cs
      simp only [hj1, ite_true] at hcj
      simpa using hcj.length
    have hcs_le : ∀ c ∈ cs.toList, c.toList.length ≤ 32 * cap d := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hj_cs : j < cs.size := by simpa using hj
      rw [Array.getElem_toList]
      have hcj := hcs j hj_cs
      split at hcj
      · rw [hcj.length]; exact Nat.le_refl _
      · rw [hcj.length]; omega
    have hi' : i < (listToList cs.toList).length := by simpa [toList] using (hlen.symm ▸ hi)
    have hdl : i / (32 * cap d) < cs.size := by simpa [hdiv_eq] using hj_lt
    have hchild : (setNode d (cs[i >>> (5 * (d + 1))]'hj_lt) (i &&& ((1 <<< (5 * (d + 1))) - 1)) v).toList =
        (cs.toList[i / (32 * cap d)]'(by simpa using hdl)).toList.set (i % (32 * cap d)) v := by
      simp only [hdiv_eq, hmod_eq, Array.getElem_toList]
      have hcj := hcs (i / (32 * cap d)) hdl
      split at hcj
      · exact ih hcj (Nat.mod_lt _ hk)
      · next hnot =>
        have hjeq : i / (32 * cap d) = q := by omega
        have hrem_lt : i % (32 * cap d) < 32 * r := by
          have hdiv := Nat.div_add_mod i (32 * cap d)
          rw [hjeq] at hdiv
          have hmul2 : (32 * cap d) * q = 32 * (q * cap d) := by
            rw [Nat.mul_comm (32 * cap d) q, ← Nat.mul_assoc, Nat.mul_comm q 32, Nat.mul_assoc]
          omega
        exact ih hcj hrem_lt
    simpa [hdiv_eq] using listToList_set hcs_full hcs_le hk hi' (by simpa using hdl) hchild

public def mkSinglePath : Nat → Array α → PNode α
  | 0, blk => .leaf blk
  | d + 1, blk => .node #[mkSinglePath d blk]

theorem mkSinglePath_wf (d : Nat) {blk : Array α} (h : blk.size = 32) :
    WF d 1 (mkSinglePath d blk) := by
  induction d with
  | zero => exact ⟨rfl, blk, rfl, h⟩
  | succ d ih =>
    have hq : (1 - 1) / cap d = 0 := by simp
    refine ⟨Nat.le_refl 1, cap_pos (d + 1), #[mkSinglePath d blk], rfl, by simp [hq], ?_⟩
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simpa [hq] using ih

theorem mkSinglePath_toList (d : Nat) (blk : Array α) :
    (mkSinglePath d blk).toList = blk.toList := by
  induction d with
  | zero => rfl
  | succ d ih => simp [mkSinglePath, toList, listToList_singleton, ih]

public def insertLeaf : Nat → Nat → PNode α → Array α → PNode α
  | 0, _, t, _ => t
  | d + 1, n, .node cs, blk =>
    let sh := 5 * d
    let j := n >>> sh
    let rem := n &&& ((1 <<< sh) - 1)
    if rem == 0 then
      .node (cs.push (mkSinglePath d blk))
    else if h : j < cs.size then
      .node (cs.set j (insertLeaf d rem cs[j] blk))
    else
      .node cs
  | _, _, t, _ => t

theorem div_mod_boundary {n s : Nat} (hs : 0 < s) (hn : 1 ≤ n) :
    (n % s = 0 →
      n - ((n - 1) / s) * s = s ∧
      n / s = (n - 1) / s + 1 ∧
      (n + 1) - ((n - 1) / s + 1) * s = 1) ∧
    (n % s ≠ 0 →
      n - ((n - 1) / s) * s < s ∧
      n % s = n - ((n - 1) / s) * s ∧
      n / s = (n - 1) / s ∧
      (n + 1) - ((n - 1) / s) * s = (n - ((n - 1) / s) * s) + 1) := by
  have hqr := qr_props hs hn
  generalize (n - 1) / s = q at hqr ⊢
  generalize n - q * s = r at hqr ⊢
  have hmul : q * s = s * q := Nat.mul_comm q s
  constructor
  · intro h0
    have hr : r = s := by
      have hmod0 : (s * q + r) % s = 0 := by
        have hsq : s * q + r = n := by omega
        rw [hsq, h0]
      rw [Nat.mul_add_mod] at hmod0
      cases Decidable.em (r = s) with
      | inl hrs => exact hrs
      | inr hrs =>
        have := Nat.mod_eq_of_lt (by omega : r < s); omega
    have hns : n = s * (q + 1) := by rw [Nat.mul_add]; omega
    have hdiv : n / s = q + 1 := by rw [hns, Nat.mul_div_right _ hs]
    have hmul1 : (q + 1) * s = s * (q + 1) := Nat.mul_comm (q + 1) s
    exact ⟨hr, hdiv, by omega⟩
  · intro hne
    have hrlt : r < s := by
      cases Decidable.em (r = s) with
      | inl hrs =>
        exfalso; apply hne
        have hns : n = s * (q + 1) := by rw [Nat.mul_add]; omega
        rw [hns, Nat.mul_mod_right]
      | inr hrs => omega
    have hmod : n % s = r := by
      have hns : n = s * q + r := by omega
      rw [hns, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    have hdiv : n / s = q := by
      have hns : n = r + s * q := by omega
      rw [hns, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hrlt, Nat.zero_add]
    exact ⟨hrlt, hmod, hdiv, by omega⟩

theorem insertLeaf_spec {d n : Nat} {t : PNode α} {blk : Array α}
    (hwf : WF d n t) (hlt : n < cap d) (hblk : blk.size = 32) :
    WF d (n + 1) (insertLeaf d n t blk) ∧
    (insertLeaf d n t blk).toList = t.toList ++ blk.toList := by
  induction d generalizing n t with
  | zero =>
    have := hwf.bounds.1
    simp [cap_zero] at hlt
    omega
  | succ d ih =>
    obtain ⟨hn₁, _, cs, rfl, hsz, hcs⟩ := hwf
    have hs := cap_pos d
    have hbm := div_mod_boundary hs hn₁
    generalize (n - 1) / cap d = q at hsz hcs hbm
    generalize n - q * cap d = r at hcs hbm
    have hdiv_eq : n >>> (5 * d) = n / cap d := by rw [sh_div, ← cap_eq_pow]
    have hmod_eq : n &&& ((1 <<< (5 * d)) - 1) = n % cap d := by rw [sh_mod, ← cap_eq_pow]
    simp only [insertLeaf, hdiv_eq, hmod_eq]
    cases Decidable.em (n % cap d = 0) with
    | inl h0 =>
      obtain ⟨hrs, hq', hr'⟩ := hbm.1 h0
      simp only [h0, beq_self_eq_true, ite_true]
      constructor
      · refine ⟨by omega, by omega, cs.push (mkSinglePath d blk), rfl, ?_, ?_⟩
        · simp [hsz, hq']
        · intro j hj
          simp only [Array.size_push] at hj ⊢
          simp only [Nat.add_sub_cancel, hq', hr']
          split
          · next hj1 =>
            have hjcs : j < cs.size := by omega
            rw [Array.getElem_push_lt hjcs]
            have hcj := hcs j hjcs
            split at hcj
            · exact hcj
            · rwa [hrs] at hcj
          · next hj1 =>
            have hjeq : j = cs.size := by omega
            subst hjeq
            rw [Array.getElem_push_eq]
            exact mkSinglePath_wf d hblk
      · simp [toList, Array.toList_push, listToList_append,
          listToList_singleton, mkSinglePath_toList]
    | inr h0 =>
      obtain ⟨hrlt, hrem, hq', hr'⟩ := hbm.2 h0
      have hr_ne0 : (r == 0) = false := beq_eq_false_iff_ne.mpr (by rw [← hrem]; exact h0)
      have hjlt : n / cap d < cs.size := by omega
      simp only [hrem, hr_ne0, Bool.false_eq_true, ite_false, hjlt, dite_true]
      have hlast_wf : WF d r (cs[n / cap d]'hjlt) := by
        have hcq := hcs (n / cap d) hjlt
        have hnot : ¬ (n / cap d + 1 < cs.size) := by omega
        simpa [hnot] using hcq
      have ⟨hwf_c, htl_c⟩ := ih hlast_wf hrlt
      constructor
      · refine ⟨by omega, by omega, _, rfl, ?_, ?_⟩
        · simp [hsz, hq']
        · intro j hj
          simp only [Array.size_set, Nat.add_sub_cancel, hq', hr'] at hj ⊢
          rw [Array.getElem_set]
          split
          · next hj1 =>
            split
            · omega
            · have hcj := hcs j hj
              simpa [hj1] using hcj
          · next hj1 =>
            have hjeq : q = j := by omega
            subst hjeq
            simpa [hq'] using hwf_c
      · have hq_cs : q < cs.size := by omega
        have hsplit : cs.toList = cs.toList.take q ++ [cs[q]'hq_cs] := by
          conv => lhs; rw [← List.take_append_drop q cs.toList]
          congr 1
          have hdrop : cs.toList.drop q = [cs.toList[q]'(by simp; omega)] := by
            rw [List.drop_eq_getElem_cons (by simp [hsz])]
            simp [List.drop_eq_nil_of_le (by simp [hsz] : cs.toList.length ≤ q + 1)]
          simpa using hdrop
        have hset_last : cs.toList.set q (insertLeaf d r (cs[q]'hq_cs) blk) =
            cs.toList.take q ++ [insertLeaf d r (cs[q]'hq_cs) blk] := by
          conv => lhs; rw [hsplit]
          rw [List.set_append]
          have htk : (cs.toList.take q).length = q := by simp [hsz]
          simp [htk]
        have htl_q : (insertLeaf d r (cs[q]'hq_cs) blk).toList = (cs[q]'hq_cs).toList ++ blk.toList := by
          simpa [hq'] using htl_c
        simp only [toList, Array.toList_set, hq', hset_last,
          listToList_append, listToList_singleton, htl_q]
        conv => rhs; lhs; rw [hsplit]
        simp [listToList_append, listToList_singleton, List.append_assoc]

public def firstLeaf : Nat → PNode α → Array α
  | 0, .leaf xs => xs
  | d + 1, .node cs =>
    match cs[0]? with
    | some c => firstLeaf d c
    | none => #[]
  | _, _ => #[]

theorem firstLeaf_spec {d : Nat} {t : PNode α} (hwf : WF d 1 t) :
    (firstLeaf d t).size = 32 ∧ (firstLeaf d t).toList = t.toList := by
  induction d generalizing t with
  | zero =>
    obtain ⟨_, xs, rfl, hxs⟩ := hwf
    exact ⟨hxs, rfl⟩
  | succ d ih =>
    obtain ⟨_, _, cs, rfl, hsz, hcs⟩ := hwf
    have hq : (1 - 1) / cap d = 0 := by simp
    have h0 : 0 < cs.size := by omega
    simp only [firstLeaf, Array.getElem?_eq_getElem h0]
    have hc0 : WF d 1 (cs[0]'h0) := by
      have h := hcs 0 h0
      have hnot : ¬ (0 + 1 < cs.size) := by omega
      simpa [hnot, hq] using h
    have ⟨hsz_l, htl_l⟩ := ih hc0
    refine ⟨hsz_l, ?_⟩
    have hcs1 : cs.toList = [cs[0]'h0] := by
      have hl : cs.toList.length = 1 := by simpa [hq] using hsz
      cases hcl : cs.toList with
      | nil => simp [hcl] at hl
      | cons x xs =>
        cases xs with
        | nil =>
          have : cs[0]'h0 = x := by simpa [hcl] using (Array.getElem_toList (xs := cs) h0).symm
          rw [this]
        | cons _ _ => simp [hcl] at hl
    simp [toList, hcs1, listToList_singleton, htl_l]

public def popNode : Nat → Nat → PNode α → PNode α × Array α
  | 0, _, t => (t, #[])
  | d + 1, n, .node cs =>
    let m := n - 1
    let sh := 5 * d
    let j := m >>> sh
    let rem := m &&& ((1 <<< sh) - 1)
    if rem == 0 then
      let blk := match cs[j]? with | some c => firstLeaf d c | none => #[]
      (.node cs.pop, blk)
    else if h : j < cs.size then
      let (child', blk) := popNode d (rem + 1) cs[j]
      (.node (cs.set j child'), blk)
    else
      (.node cs, #[])
  | _, _, t => (t, #[])

theorem popNode_spec {d n : Nat} {t : PNode α} (hwf : WF d n t) (hn : 2 ≤ n) :
    let (t', blk) := popNode d n t
    WF d (n - 1) t' ∧ blk.size = 32 ∧ t.toList = t'.toList ++ blk.toList := by
  induction d generalizing n t with
  | zero =>
    obtain ⟨rfl, _⟩ := hwf; omega
  | succ d ih =>
    obtain ⟨_, hn₂, cs, rfl, hsz, hcs⟩ := hwf
    have hs := cap_pos d
    have hm1 : 1 ≤ n - 1 := by omega
    have hbm := div_mod_boundary hs hm1
    have hqr_m := qr_props hs hm1
    dsimp only [popNode]
    generalize hm_eq : n - 1 = m at hsz hcs hm1 hbm hqr_m ⊢
    generalize hqm_eq : (m - 1) / cap d = qm at hbm hqr_m
    generalize hrm_eq : m - qm * cap d = rm at hbm hqr_m
    have hdiv_eq : m >>> (5 * d) = m / cap d := by rw [sh_div, ← cap_eq_pow]
    have hmod_eq : m &&& ((1 <<< (5 * d)) - 1) = m % cap d := by rw [sh_mod, ← cap_eq_pow]
    have hmn : m + 1 = n := by omega
    simp only [hdiv_eq, hmod_eq]
    cases Decidable.em (m % cap d = 0) with
    | inl h0 =>
      obtain ⟨hrms, hqm', hrm'⟩ := hbm.1 h0
      have hrn : n - (m / cap d) * cap d = 1 := by simpa [hmn, hqm'] using hrm'
      have hj_lt : m / cap d < cs.size := by omega
      simp only [h0, beq_self_eq_true, ite_true, Array.getElem?_eq_getElem hj_lt]
      have hlast1 : WF d 1 (cs[m / cap d]'hj_lt) := by
        have h := hcs (m / cap d) hj_lt
        have hnot : ¬ (m / cap d + 1 < cs.size) := by omega
        simpa [hnot, hrn] using h
      have ⟨hlsz, hltl⟩ := firstLeaf_spec hlast1
      refine ⟨?_, hlsz, ?_⟩
      · refine ⟨hm1, by omega, cs.pop, rfl, ?_, ?_⟩
        · simp [Array.size_pop, hsz, hqm', hqm_eq]
        · intro j hj
          simp only [Array.size_pop] at hj ⊢
          rw [Array.getElem_pop]
          have hj_cs : j < cs.size := by omega
          have hj1_cs : j + 1 < cs.size := by omega
          have hcj := hcs j hj_cs
          simp only [hj1_cs, ite_true] at hcj
          split
          · exact hcj
          · simpa [hqm_eq, hrm_eq, hrms] using hcj
      · have hsplit : cs.toList = cs.toList.take (m / cap d) ++ [cs[m / cap d]'hj_lt] := by
          conv => lhs; rw [← List.take_append_drop (m / cap d) cs.toList]
          congr 1
          have hdrop : cs.toList.drop (m / cap d) = [cs.toList[m / cap d]'(by simpa using hj_lt)] := by
            rw [List.drop_eq_getElem_cons (by simpa using hj_lt)]
            simp [List.drop_eq_nil_of_le (by simp; omega : cs.toList.length ≤ m / cap d + 1)]
          simpa using hdrop
        have hpop_eq : cs.pop.toList = cs.toList.take (m / cap d) := by
          rw [Array.toList_pop]
          conv => lhs; arg 1; rw [hsplit]
          simp
        rw [toList, hsplit, listToList_append, listToList_singleton, hltl, toList, hpop_eq]
    | inr h0 =>
      obtain ⟨hrmlt, hrem, hqm', hrm'⟩ := hbm.2 h0
      have hrn : n - (m / cap d) * cap d = rm + 1 := by simpa [hmn, hqm'] using hrm'
      have hrm_ne0 : (rm == 0) = false := beq_eq_false_iff_ne.mpr (by rw [← hrem]; exact h0)
      have hj_lt : m / cap d < cs.size := by omega
      simp only [hrem, hrm_ne0, Bool.false_eq_true, ite_false, hj_lt, dite_true]
      have hrm_ge : 2 ≤ rm + 1 := by omega
      have hchild_wf : WF d (rm + 1) (cs[m / cap d]'hj_lt) := by
        have h := hcs (m / cap d) hj_lt
        have hnot : ¬ (m / cap d + 1 < cs.size) := by omega
        simpa [hnot, hrn] using h
      have ⟨hwf_c, hlsz, htl_c⟩ := ih hchild_wf hrm_ge
      refine ⟨?_, hlsz, ?_⟩
      · refine ⟨hm1, by omega, _, rfl, ?_, ?_⟩
        · simp [hsz, hqm', hqm_eq]
        · intro j hj
          simp only [Array.size_set] at hj ⊢
          rw [Array.getElem_set]
          split
          · next hj1 =>
            split
            · omega
            · have hcj := hcs j hj
              simpa [hj1] using hcj
          · next hj1 =>
            have hjeq : m / cap d = j := by omega
            simpa [hjeq, hqm_eq, hrm_eq] using hwf_c
      · have hqm_cs : qm < cs.size := by omega
        have hsplit : cs.toList = cs.toList.take qm ++ [cs[qm]'hqm_cs] := by
          conv => lhs; rw [← List.take_append_drop qm cs.toList]
          congr 1
          have hdrop : cs.toList.drop qm = [cs.toList[qm]'(by simp; omega)] := by
            rw [List.drop_eq_getElem_cons (by simp [hsz, hqm'])]
            simp [List.drop_eq_nil_of_le (by simp [hsz, hqm'] : cs.toList.length ≤ qm + 1)]
          simpa using hdrop
        have hset_last : cs.toList.set qm (popNode d (rm + 1) (cs[qm]'hqm_cs)).1 =
            cs.toList.take qm ++ [(popNode d (rm + 1) (cs[qm]'hqm_cs)).1] := by
          conv => lhs; rw [hsplit]
          rw [List.set_append]
          have htk : (cs.toList.take qm).length = qm := by simp [hsz, hqm']
          simp [htk]
        have htl_qm : (cs[qm]'hqm_cs).toList =
            (popNode d (rm + 1) (cs[qm]'hqm_cs)).1.toList ++ (popNode d (rm + 1) (cs[qm]'hqm_cs)).2.toList := by
          simpa [hqm'] using htl_c
        rw [toList, hsplit, listToList_append, listToList_singleton, htl_qm]
        simp only [toList, Array.toList_set, hqm', hset_last,
          listToList_append, listToList_singleton, List.append_assoc]

end PNode

namespace PArray

@[expose] public def empty : PArray α := {}

@[inline] public def tailOff (a : PArray α) : Nat := a.blocks <<< 5

@[inline] public def size (a : PArray α) : Nat := a.tailOff + a.tail.size

@[inline] public def isEmpty (a : PArray α) : Bool := a.size == 0

@[expose] public def toList (a : PArray α) : List α :=
  a.root.toList ++ a.tail.toList

public def WF (a : PArray α) : Prop :=
  a.tail.size ≤ 32 ∧
  ((a.blocks = 0 ∧ a.depth = 0 ∧ a.root = .empty) ∨
   (1 ≤ a.blocks ∧ 1 ≤ a.tail.size ∧ PNode.WF a.depth a.blocks a.root))

theorem tailOff_eq (a : PArray α) : a.tailOff = 32 * a.blocks := by
  simp [tailOff, Nat.shiftLeft_eq, Nat.mul_comm]

theorem root_length {a : PArray α} (h : a.WF) : a.root.toList.length = a.tailOff := by
  rw [tailOff_eq]
  rcases h.2 with ⟨hb, _, hr⟩ | ⟨_, _, hwf⟩
  · simp [hb, hr, PNode.toList]
  · exact hwf.length

public theorem wf_empty : (empty : PArray α).WF := by
  exact ⟨Nat.zero_le 32, .inl ⟨rfl, rfl, rfl⟩⟩

public theorem size_eq {a : PArray α} (h : a.WF) : a.size = a.toList.length := by
  simp [size, toList, root_length h]

public def get? (a : PArray α) (i : Nat) : Option α :=
  let off := a.tailOff
  if i ≥ off then
    a.tail[i - off]?
  else
    PNode.getNode a.depth a.root i

public theorem get?_eq {a : PArray α} {i : Nat} (h : a.WF) :
    a.get? i = a.toList[i]? := by
  dsimp only [get?]
  rw [toList, List.getElem?_append, root_length h]
  cases Decidable.em (i < a.tailOff) with
  | inl hi =>
    have hge : ¬ (i ≥ a.tailOff) := by omega
    simp only [hge, ite_false, hi, ite_true]
    rcases h.2 with ⟨hb, _, _⟩ | ⟨_, _, hwf⟩
    · rw [tailOff_eq, hb] at hi; omega
    · exact PNode.getNode_eq hwf (by rw [← tailOff_eq]; exact hi)
  | inr hi =>
    have hge : i ≥ a.tailOff := by omega
    simp only [hge, ite_true, hi, ite_false, Array.getElem?_toList]

public def set (a : PArray α) (i : Nat) (v : α) : PArray α :=
  let off := a.tailOff
  if i ≥ off then
    { a with tail := a.tail.setIfInBounds (i - off) v }
  else
    { a with root := PNode.setNode a.depth a.root i v }

public theorem wf_set {a : PArray α} {i : Nat} {v : α} (h : a.WF) :
    (a.set i v).WF := by
  dsimp only [set]
  split
  · refine ⟨by simp [h.1], ?_⟩
    rcases h.2 with ⟨hb, hd, hr⟩ | ⟨hb, ht, hwf⟩
    · exact .inl ⟨hb, hd, hr⟩
    · exact .inr ⟨hb, by simpa using ht, hwf⟩
  · next hge =>
    rcases h.2 with ⟨hb, _, _⟩ | ⟨hb, ht, hwf⟩
    · exfalso; rw [tailOff_eq, hb] at hge; omega
    · exact ⟨h.1, .inr ⟨hb, ht, PNode.setNode_wf hwf⟩⟩

public theorem toList_set {a : PArray α} {i : Nat} {v : α} (h : a.WF) :
    (a.set i v).toList = a.toList.set i v := by
  dsimp only [set]
  conv => rhs; rw [toList]
  rw [List.set_append, root_length h]
  cases Decidable.em (i < a.tailOff) with
  | inl hi =>
    have hge : ¬ (i ≥ a.tailOff) := by omega
    simp only [hge, ite_false, hi, ite_true]
    rcases h.2 with ⟨hb, _, _⟩ | ⟨_, _, hwf⟩
    · rw [tailOff_eq, hb] at hi; omega
    · simp [toList, PNode.setNode_toList hwf (by rw [← tailOff_eq]; exact hi)]
  | inr hi =>
    have hge : i ≥ a.tailOff := by omega
    simp only [hge, ite_true, hi, ite_false]
    simp [toList, Array.toList_setIfInBounds]

public def swap (a : PArray α) (i j : Nat) : PArray α :=
  if i == j then
    a
  else
    match a.get? i, a.get? j with
    | some vi, some vj => (a.set i vj).set j vi
    | _, _ => a

public theorem wf_swap {a : PArray α} {i j : Nat} (h : a.WF) : (a.swap i j).WF := by
  unfold swap
  split
  · exact h
  · split
    · exact wf_set (wf_set h)
    · exact h

public theorem toList_swap {a : PArray α} {i j : Nat} (h : a.WF)
    (hi : i < a.toList.length) (hj : j < a.toList.length) :
    (a.swap i j).toList = (a.toList.set i a.toList[j]).set j a.toList[i] := by
  unfold swap
  cases Decidable.em (i = j) with
  | inl hij =>
    subst hij
    simp [List.set_getElem_self]
  | inr hij =>
    have hbeq : (i == j) = false := beq_eq_false_iff_ne.mpr hij
    have hgi : a.get? i = some a.toList[i] := by rw [get?_eq h, List.getElem?_eq_getElem hi]
    have hgj : a.get? j = some a.toList[j] := by rw [get?_eq h, List.getElem?_eq_getElem hj]
    simp [hbeq, hgi, hgj, toList_set (wf_set h), toList_set h]

public theorem swap_oob {a : PArray α} {i j : Nat} (h : a.WF)
    (hoob : a.toList.length ≤ i ∨ a.toList.length ≤ j) :
    a.swap i j = a := by
  unfold swap
  cases Decidable.em (i = j) with
  | inl hij => simp [hij]
  | inr hij =>
    have hbeq : (i == j) = false := beq_eq_false_iff_ne.mpr hij
    rcases hoob with hi | hj
    · have hgi : a.get? i = none := by rw [get?_eq h, List.getElem?_eq_none hi]
      simp [hbeq, hgi]
    · have hgj : a.get? j = none := by rw [get?_eq h, List.getElem?_eq_none hj]
      cases a.get? i <;> simp [hbeq, hgj]

public def push (a : PArray α) (x : α) : PArray α :=
  if a.tail.size < 32 then
    { a with tail := a.tail.push x }
  else if a.blocks == 0 then
    { root := .leaf a.tail, tail := #[x], depth := 0, blocks := 1 }
  else if a.blocks == PNode.cap a.depth then
    let newDepth := a.depth + 1
    { root := .node #[a.root, PNode.mkSinglePath a.depth a.tail]
      tail := #[x]
      depth := newDepth
      blocks := a.blocks + 1 }
  else
    { a with
      root := PNode.insertLeaf a.depth a.blocks a.root a.tail
      tail := #[x]
      blocks := a.blocks + 1 }

public theorem wf_push {a : PArray α} {x : α} (h : a.WF) : (a.push x).WF := by
  unfold push
  cases Decidable.em (a.tail.size < 32) with
  | inl hlt =>
    simp only [hlt, ite_true]
    dsimp only [WF]
    refine ⟨by simp; omega, ?_⟩
    rcases h.2 with ⟨hb, hd, hr⟩ | ⟨hb, _, hwf⟩
    · exact .inl ⟨hb, hd, hr⟩
    · exact .inr ⟨hb, by simp, hwf⟩
  | inr hlt =>
    simp only [hlt, ite_false]
    have htsz : a.tail.size = 32 := by have := h.1; omega
    rcases h.2 with ⟨hb, _, _⟩ | ⟨hb, _, hwf⟩
    · simp only [hb, beq_self_eq_true, ite_true]
      dsimp only [WF]
      exact ⟨by simp, .inr ⟨Nat.le_refl 1, by simp, rfl, a.tail, rfl, htsz⟩⟩
    · have hne0 : (a.blocks == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hne0, Bool.false_eq_true, ite_false]
      cases Decidable.em (a.blocks = PNode.cap a.depth) with
      | inl hfull =>
        simp only [hfull, beq_self_eq_true, ite_true]
        dsimp only [WF]
        have hs := PNode.cap_pos a.depth
        have hcap_succ := PNode.cap_succ a.depth
        have hq : PNode.cap a.depth / PNode.cap a.depth = 1 := Nat.div_self hs
        have hr : (PNode.cap a.depth + 1) - 1 * PNode.cap a.depth = 1 := by omega
        refine ⟨by simp, .inr ⟨by omega, by simp, ?_⟩⟩
        refine ⟨by omega, by omega, #[a.root, PNode.mkSinglePath a.depth a.tail], rfl, ?_, ?_⟩
        · simp [hq]
        · intro j hj
          have hj2 : j < 2 := by simpa using hj
          simp only [Nat.add_sub_cancel, hq, hr]
          cases j with
          | zero =>
            have h01 : 0 + 1 < #[a.root, PNode.mkSinglePath a.depth a.tail].size := by simp
            simpa [h01, hfull] using hwf
          | succ j' =>
            have hj'0 : j' = 0 := by omega
            subst hj'0
            have hnot : ¬ (1 + 1 < #[a.root, PNode.mkSinglePath a.depth a.tail].size) := by simp
            simpa [hnot] using PNode.mkSinglePath_wf a.depth htsz
      | inr hfull =>
        have hbeq : (a.blocks == PNode.cap a.depth) = false := beq_eq_false_iff_ne.mpr hfull
        simp only [hbeq, Bool.false_eq_true, ite_false]
        dsimp only [WF]
        have hlt_cap : a.blocks < PNode.cap a.depth := by have := hwf.bounds.2; omega
        exact ⟨by simp, .inr ⟨by omega, by simp, (PNode.insertLeaf_spec hwf hlt_cap htsz).1⟩⟩

public theorem toList_push {a : PArray α} {x : α} (h : a.WF) :
    (a.push x).toList = a.toList ++ [x] := by
  unfold push
  cases Decidable.em (a.tail.size < 32) with
  | inl hlt =>
    simp [hlt, toList, Array.toList_push, List.append_assoc]
  | inr hlt =>
    simp only [hlt, ite_false]
    have htsz : a.tail.size = 32 := by have := h.1; omega
    rcases h.2 with ⟨hb, _, hr⟩ | ⟨hb, _, hwf⟩
    · simp [hb, hr, toList, PNode.toList]
    · have hne0 : (a.blocks == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hne0, Bool.false_eq_true, ite_false]
      cases Decidable.em (a.blocks = PNode.cap a.depth) with
      | inl hfull =>
        simp [hfull, toList, PNode.toList,
          PNode.listToList_cons, PNode.listToList_nil, PNode.mkSinglePath_toList, List.append_assoc]
      | inr hfull =>
        have hbeq : (a.blocks == PNode.cap a.depth) = false := beq_eq_false_iff_ne.mpr hfull
        have hlt_cap : a.blocks < PNode.cap a.depth := by have := hwf.bounds.2; omega
        simp [hbeq, toList, (PNode.insertLeaf_spec hwf hlt_cap htsz).2, List.append_assoc]

public def pop (a : PArray α) : PArray α :=
  if a.blocks == 0 then
    { a with tail := a.tail.pop }
  else if a.tail.size > 1 then
    { a with tail := a.tail.pop }
  else if a.blocks == 1 then
    { root := .empty, tail := PNode.firstLeaf a.depth a.root, depth := 0, blocks := 0 }
  else
    let (root', blk) := PNode.popNode a.depth a.blocks a.root
    let (root'', depth') :=
      match a.depth, root' with
      | d + 1, .node cs =>
        if h : cs.size == 1 then
          (cs[0]'(by have := beq_iff_eq.mp h; omega), d)
        else
          (.node cs, d + 1)
      | d, r => (r, d)
    { root := root'', tail := blk, depth := depth', blocks := a.blocks - 1 }

theorem shrink_root_spec {d m : Nat} {r : PNode α} (hwf : PNode.WF d m r) :
    let (r', d') :=
      match d, r with
      | d' + 1, .node cs =>
        if h : cs.size == 1 then
          (cs[0]'(by have := beq_iff_eq.mp h; omega), d')
        else
          (.node cs, d' + 1)
      | d', r' => (r', d')
    PNode.WF d' m r' ∧ r'.toList = r.toList := by
  cases d with
  | zero => exact ⟨hwf, rfl⟩
  | succ d' =>
    obtain ⟨hm1, hm2, cs, rfl, hsz, hcs⟩ := hwf
    dsimp only
    split
    · next h1 =>
      have hcs1 : cs.size = 1 := beq_iff_eq.mp h1
      have hq0 : (m - 1) / PNode.cap d' = 0 := by omega
      have hrm : m - ((m - 1) / PNode.cap d') * PNode.cap d' = m := by simp [hq0]
      have h0 : 0 < cs.size := by omega
      have hc0 : PNode.WF d' m (cs[0]'h0) := by
        have h := hcs 0 h0
        have hnot : ¬ (0 + 1 < cs.size) := by omega
        simpa [hnot, hrm] using h
      refine ⟨hc0, ?_⟩
      have hlist1 : cs.toList = [cs[0]'h0] := by
        cases hcl : cs.toList with
        | nil => have := congrArg List.length hcl; simp [hcs1] at this
        | cons x xs =>
          cases xs with
          | nil =>
            have : cs[0]'h0 = x := by
              simpa [hcl] using (Array.getElem_toList (xs := cs) h0).symm
            rw [this]
          | cons _ _ => have := congrArg List.length hcl; simp [hcs1] at this
      simp [PNode.toList, hlist1, PNode.listToList_singleton]
    · exact ⟨⟨hm1, hm2, cs, rfl, hsz, hcs⟩, rfl⟩

public theorem wf_pop {a : PArray α} (h : a.WF) : a.pop.WF := by
  unfold pop
  rcases h.2 with ⟨hb, hd, hr⟩ | ⟨hb, ht, hwf⟩
  · have htsz := h.1
    simp only [hb, beq_self_eq_true, ite_true]
    dsimp only [WF]
    exact ⟨by simp; omega, .inl ⟨rfl, hd, hr⟩⟩
  · have hne0 : (a.blocks == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne0, Bool.false_eq_true, ite_false]
    cases Decidable.em (a.tail.size > 1) with
    | inl hgt =>
      simp only [hgt, ite_true]
      dsimp only [WF]
      refine ⟨by simp; have := h.1; omega, .inr ⟨hb, by simp; omega, hwf⟩⟩
    | inr hgt =>
      simp only [hgt, ite_false]
      cases Decidable.em (a.blocks = 1) with
      | inl hb1 =>
        simp only [hb1, beq_self_eq_true, ite_true]
        dsimp only [WF]
        have ⟨hlsz, _⟩ := PNode.firstLeaf_spec (hb1 ▸ hwf)
        exact ⟨by omega, .inl ⟨rfl, rfl, rfl⟩⟩
      | inr hb1 =>
        have hbeq1 : (a.blocks == 1) = false := beq_eq_false_iff_ne.mpr hb1
        simp only [hbeq1, Bool.false_eq_true, ite_false]
        dsimp only [WF]
        have hb2 : 2 ≤ a.blocks := by omega
        have ⟨hwf_p, hlsz, _⟩ := PNode.popNode_spec hwf hb2
        have ⟨hwf_s, _⟩ := shrink_root_spec hwf_p
        exact ⟨by omega, .inr ⟨by omega, by omega, hwf_s⟩⟩

theorem dropLast_single {x : α} (l : List α) : (l ++ [x]).dropLast = l := by
  simp

theorem list_len_one {l : List α} (h : l.length = 1) : ∃ x, l = [x] := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x, rfl⟩
    | cons _ _ => simp at h

public theorem toList_pop {a : PArray α} (h : a.WF) :
    a.pop.toList = a.toList.dropLast := by
  unfold pop
  rcases h.2 with ⟨hb, _, hr⟩ | ⟨hb, ht, hwf⟩
  · simp [hb, hr, toList, PNode.toList, Array.toList_pop]
  · have hne0 : (a.blocks == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne0, Bool.false_eq_true, ite_false]
    cases Decidable.em (a.tail.size > 1) with
    | inl hgt =>
      simp only [hgt, ite_true]
      have hne : a.tail.toList ≠ [] := by
        intro he
        have hlen := congrArg List.length he
        simp only [Array.length_toList, List.length_nil] at hlen
        omega
      simp [toList, Array.toList_pop, List.dropLast_append_of_ne_nil hne]
    | inr hgt =>
      simp only [hgt, ite_false]
      have htsz1 : a.tail.toList.length = 1 := by simp; have := h.1; omega
      obtain ⟨x, htx⟩ := list_len_one htsz1
      cases Decidable.em (a.blocks = 1) with
      | inl hb1 =>
        simp only [hb1, beq_self_eq_true, ite_true]
        have ⟨_, hltl⟩ := PNode.firstLeaf_spec (hb1 ▸ hwf)
        simp [toList, PNode.toList, hltl, htx]
      | inr hb1 =>
        have hbeq1 : (a.blocks == 1) = false := beq_eq_false_iff_ne.mpr hb1
        simp only [hbeq1, Bool.false_eq_true, ite_false]
        have hb2 : 2 ≤ a.blocks := by omega
        have ⟨_, _, htl_p⟩ := PNode.popNode_spec hwf hb2
        have ⟨_, htl_s⟩ := shrink_root_spec (PNode.popNode_spec hwf hb2).1
        simp only [toList, htx, dropLast_single, htl_p, htl_s]

def pushFrom (xs : Array α) (i : Nat) (acc : PArray α) : PArray α :=
  if h : i < xs.size then
    pushFrom xs (i + 1) (acc.push xs[i])
  else
    acc
termination_by xs.size - i

theorem pushFrom_spec (xs : Array α) (i : Nat) (acc : PArray α) (h : acc.WF) :
    (pushFrom xs i acc).WF ∧ (pushFrom xs i acc).toList = acc.toList ++ (xs.toList.drop i) := by
  unfold pushFrom
  split
  · next hi =>
    have ⟨hwf', htl'⟩ := pushFrom_spec xs (i + 1) (acc.push xs[i]) (wf_push h)
    refine ⟨hwf', ?_⟩
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList]
    rw [htl', toList_push h, hdrop, List.append_assoc]
    rfl
  · next hge =>
    refine ⟨h, ?_⟩
    rw [List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
termination_by xs.size - i

public def ofArray (xs : Array α) : PArray α :=
  if xs.size ≤ 32 then
    { tail := xs }
  else
    pushFrom xs 0 empty

public theorem wf_ofArray (xs : Array α) : (ofArray xs).WF := by
  unfold ofArray
  split
  · next hle => exact ⟨hle, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact (pushFrom_spec xs 0 empty wf_empty).1

public theorem toList_ofArray (xs : Array α) : (ofArray xs).toList = xs.toList := by
  unfold ofArray
  split
  · simp [toList, PNode.toList]
  · have h := (pushFrom_spec xs 0 empty wf_empty).2
    simpa [empty, toList, PNode.toList] using h

end PArray

end Lean.Kernel.VM
