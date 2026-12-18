module

public import Simple.Mem

public section

open Std

theorem Mem.inter_empty_of_disjoint {w} {m₁ m₂ : Mem w}
    (h : ∀ k, k ∈ m₁ → k ∉ m₂) : m₁.inter m₂ = ∅ := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [Std.ExtHashMap.getElem?_empty, Std.ExtHashMap.getElem?_eq_none]
  intro hmem
  change k ∈ m₁ ∩ m₂ at hmem
  rw [Std.ExtHashMap.mem_inter_iff] at hmem
  exact h k hmem.1 hmem.2

theorem Mem.not_mem_of_inter_empty {w} {m₁ m₂ : Mem w}
    (h : m₁.inter m₂ = ∅) {k : BitVec w} (hk : k ∈ m₁) : k ∉ m₂ := by
  intro hk₂
  have hinter : k ∈ m₁ ∩ m₂ := Std.ExtHashMap.mem_inter_iff.mpr ⟨hk, hk₂⟩
  change k ∈ m₁.inter m₂ at hinter
  rw [h] at hinter
  exact absurd hinter (by simp)

theorem Mem.inter_symm_empty {w} {m₁ m₂ : Mem w} (h : m₁.inter m₂ = ∅) : m₂.inter m₁ = ∅ :=
  Mem.inter_empty_of_disjoint fun _ hk₂ hk₁ => Mem.not_mem_of_inter_empty h hk₁ hk₂

private theorem list_mapM_id_some {α} : ∀ {l : List (Option α)} {r : List α},
    l.mapM id = some r → ∀ x ∈ l, ∃ v, x = some v
  | [], _, _, _, hx => nomatch hx
  | ox :: xs, r, h, y, hy => by
    cases ox with
    | none => simp [List.mapM_cons] at h
    | some v =>
      simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      cases hrs : xs.mapM id with
      | none => simp [hrs] at h
      | some rs =>
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨v, rfl⟩
        · exact list_mapM_id_some hrs y hy

theorem Mem.loadBytes_some_mem {w} {m : Mem w} {a : BitVec w} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) {i : Nat} (hi : i < n) :
    a + BitVec.ofNat w i ∈ m := by
  unfold Mem.loadBytes at h
  have hmem : m.get? (a + BitVec.ofNat w i) ∈
      (List.range n).map (fun j => m.get? (a + BitVec.ofNat w j)) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  obtain ⟨v, hv⟩ := list_mapM_id_some h _ hmem
  rw [Std.ExtHashMap.get?_eq_getElem?] at hv
  by_cases hnm : a + BitVec.ofNat w i ∈ m
  · exact hnm
  · have hnone : m[a + BitVec.ofNat w i]? = none :=
      Std.ExtHashMap.getElem?_eq_none hnm
    rw [hnone] at hv
    cases hv

theorem Mem.storeBytes_mem_of_loadBytes_isSome {w} {m : Mem w} {a : BitVec w}
    {bs : List UInt8} (h : (m.loadBytes a bs.length).isSome = true)
    {k : BitVec w} (hk : k ∈ m.storeBytes a bs) : k ∈ m := by
  dsimp only [Mem.storeBytes] at hk
  change k ∈ m ∪ bs.At a at hk
  rw [Std.ExtHashMap.mem_union_iff] at hk
  rcases hk with hkm | hka
  · exact hkm
  · rw [mem_At_iff] at hka
    rcases hka with ⟨i, hi, rfl⟩
    obtain ⟨_, hload⟩ := Option.isSome_iff_exists.mp h
    exact Mem.loadBytes_some_mem hload hi

theorem Mem.loadBytes_disjoint_none {w} {m₁ m₂ : Mem w} {a : BitVec w} {n : Nat}
    {bs : List UInt8} (hdisj : m₁.inter m₂ = ∅) (hn : 0 < n)
    (h : m₂.loadBytes a n = some bs) : m₁.loadBytes a n = none := by
  cases h₁ : m₁.loadBytes a n with
  | none => rfl
  | some _ =>
    exact absurd (Mem.loadBytes_some_mem h hn)
      (Mem.not_mem_of_inter_empty hdisj (Mem.loadBytes_some_mem h₁ hn))

theorem Mem.mem_At_toNat_range {w} {bs : List UInt8} {base : Nat}
    (hbound : base + bs.length ≤ 2 ^ w) {k : BitVec w}
    (hk : k ∈ bs.At (BitVec.ofNat w base)) :
    base ≤ k.toNat ∧ k.toNat < base + bs.length := by
  rw [mem_At_iff] at hk
  rcases hk with ⟨i, hi, rfl⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := base) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Mem.reclaim_mem_subset {w} {m memM m_end : Mem w} {p : BitVec w}
    {bs bs' : List UInt8} (hlen : bs.length = bs'.length)
    (hdisj : memM.inter (bs'.At p) = ∅)
    (hunion : (bs'.At p).union memM = m_end)
    (hsub : ∀ k, k ∈ m_end → k ∈ m.storeBytes p bs) :
    ∀ k, k ∈ memM → k ∈ m := by
  intro k hkM
  have hkEnd : k ∈ m_end := by
    rw [← hunion]
    change k ∈ bs'.At p ∪ memM
    rw [Std.ExtHashMap.mem_union_iff]
    exact .inr hkM
  have hkAll := hsub k hkEnd
  dsimp only [Mem.storeBytes] at hkAll
  change k ∈ m ∪ bs.At p at hkAll
  rw [Std.ExtHashMap.mem_union_iff] at hkAll
  rcases hkAll with hkm | hkmb
  · exact hkm
  · rw [mem_At_iff, hlen] at hkmb
    have hkb' : k ∈ bs'.At p := by rw [mem_At_iff]; exact hkmb
    exact absurd hkb' (Mem.not_mem_of_inter_empty hdisj hkM)

end
