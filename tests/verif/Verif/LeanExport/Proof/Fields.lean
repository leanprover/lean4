module

public import Verif.LeanExport.Spec.Schema
import all Verif.LeanExport.Spec.Schema

/-!
# Object kinds as the scanner's bit tables

The scanner's slot loops record the keys an object has seen in a bitset, one bit per key of the
kind. `bitTable order fields` is the kind's field list as such a table, with the bit of a key
given by its position in `order` (the scanner's bit order), and `decodeRest` decodes an object's
members with it as the loops do. `decodeObject_toOption_obj` shows that this is the declarative
`decodeObject` of `Verif.LeanExport.Spec.Schema`, for every field list whose keys all have a bit.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-- How one key of an object kind is read: its seen-bit, and its value into the object's state. -/
structure BitField (σ : Type) where
  mask : UInt32
  read : Json → σ → Option σ

/-- The field that reads its value with `get` and stores it with `set`. -/
def BitField.of (mask : UInt32) (get : Json → Option α) (set : α → σ → σ) : BitField σ :=
  ⟨mask, fun v st => (get v).map (set · st)⟩

/-- An object's members, in order, into its state, with the bitset of the keys seen. -/
def decodeBits (fields : Key → Option (BitField σ)) :
    List (String × Json) → UInt32 → σ → Except DecodeErr (UInt32 × σ)
  | [], seen, st => .ok (seen, st)
  | (k, v) :: kvs, seen, st =>
    match fields (Key.ofString k) with
    | none => .error (.unknownKey k)
    | some f =>
      if (seen &&& f.mask) != 0 then .error .duplicateKey
      else
        match f.read v st with
        | none => .error (.badValue k)
        | some st' => decodeBits fields kvs (seen ||| f.mask) st'

/-- The rest of an object's members, decoded from a state on; `req` holds the bits that must be
seen at the end. -/
def decodeRest (fields : Key → Option (BitField σ)) (req : UInt32) (fin : σ → α)
    (kvs : List (String × Json)) (seen : UInt32) (st : σ) : Option α :=
  match decodeBits fields kvs seen st with
  | .ok (seen', st') => if (seen' &&& req) != req then none else some (fin st')
  | .error _ => none

/-! ## The bit table of a field list -/

/-- The bit of the key `k`: its position in `order`. -/
def bitOf (order : List Key) (k : Key) : UInt32 := UInt32.ofNat (2 ^ order.idxOf k)

/-- The bitset of the keys `ks`. -/
def maskOf (order : List Key) (ks : List Key) : UInt32 :=
  ks.foldl (fun m k => m ||| bitOf order k) 0

/-- The field list `fields` as a bit table. -/
def bitTable (order : List Key) (fields : List (Field σ)) (k : Key) : Option (BitField σ) :=
  (fields.find? (·.key == k)).map fun f => ⟨bitOf order f.key, f.read⟩

/-- The bits of the fields that are not optional. -/
def reqMask (order : List Key) (fields : List (Field σ)) : UInt32 :=
  maskOf order ((fields.filter (·.optional = false)).map (·.key))

/-- The keys of `fields`, in order. -/
def keysOf (fields : List (Field σ)) : List Key := fields.map (·.key)

/-- Every key of `fields` has a bit in `order`. -/
def BitsFit (order : List Key) (fields : List (Field σ)) : Prop :=
  (∀ f ∈ fields, f.key ∈ order) ∧ order.length ≤ 32

instance (order : List Key) (fields : List (Field σ)) : Decidable (BitsFit order fields) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## Bits -/
theorem maskOf_append (order : List Key) (ks : List Key) (k : Key) :
    maskOf order (ks ++ [k]) = maskOf order ks ||| bitOf order k := by
  simp [maskOf, List.foldl_append]

theorem idxOf_inj {order : List Key} {k k' : Key} (hk : k ∈ order) (hk' : k' ∈ order)
    (h : order.idxOf k = order.idxOf k') : k = k' := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hk)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hk')
  simp only [h] at h1
  exact h1.symm.trans h2

theorem getLsbD_bitOf (order : List Key) (k : Key) (j : Nat) :
    (bitOf order k).toBitVec.getLsbD j = decide (order.idxOf k = j ∧ j < 32) := by
  simp [bitOf, UInt32.toBitVec_ofNat', BitVec.getLsbD_ofNat, Nat.testBit_two_pow, Bool.and_comm]

theorem getLsbD_foldl_bitOf (order : List Key) (ks : List Key) (acc : UInt32) (j : Nat) :
    (ks.foldl (fun m k => m ||| bitOf order k) acc).toBitVec.getLsbD j =
      (acc.toBitVec.getLsbD j || decide (∃ k ∈ ks, order.idxOf k = j ∧ j < 32)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k ks ih =>
    simp [ih, UInt32.toBitVec_or, getLsbD_bitOf, Bool.or_assoc]

theorem getLsbD_maskOf (order : List Key) (ks : List Key) (j : Nat) :
    (maskOf order ks).toBitVec.getLsbD j = decide (∃ k ∈ ks, order.idxOf k = j ∧ j < 32) := by
  simp [maskOf, getLsbD_foldl_bitOf]

theorem uint32_eq_zero_iff (x : UInt32) : x = 0 ↔ ∀ j < 32, x.toBitVec.getLsbD j = false := by
  constructor
  · rintro rfl j _; simp
  · intro h; apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [h i hi]

theorem idxOf_lt_32 {order : List Key} (hlen : order.length ≤ 32) {k : Key} (hk : k ∈ order) :
    order.idxOf k < 32 := by
  have := List.idxOf_lt_length_iff.mpr hk; omega

theorem maskOf_and_bitOf {order : List Key} (hlen : order.length ≤ 32) {pre : List Key}
    (hpre : ∀ k ∈ pre, k ∈ order) {K : Key} (hK : K ∈ order) :
    ((maskOf order pre &&& bitOf order K) != 0) = decide (K ∈ pre) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, uint32_eq_zero_iff, UInt32.toBitVec_and, BitVec.getLsbD_and,
    getLsbD_maskOf, getLsbD_bitOf, decide_eq_true_eq]
  constructor
  · intro h
    simp only [Classical.not_forall, Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
      decide_eq_true_eq] at h
    obtain ⟨j, -, ⟨k, hk, hkj, -⟩, hKj, -⟩ := h
    rw [← idxOf_inj hK (hpre k hk) (hKj.trans hkj.symm)] at hk
    exact hk
  · intro h hall
    have := hall _ (idxOf_lt_32 hlen hK)
    simp [idxOf_lt_32 hlen hK] at this
    exact this K h rfl

theorem maskOf_and_req {order : List Key} (hlen : order.length ≤ 32) {ks req : List Key}
    (hks : ∀ k ∈ ks, k ∈ order) (hreq : ∀ k ∈ req, k ∈ order) :
    ((maskOf order ks &&& maskOf order req) != maskOf order req) = !decide (∀ k ∈ req, k ∈ ks) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  apply not_congr
  rw [← UInt32.toBitVec_inj]
  constructor
  · intro h k hk
    have := congrArg (·.getLsbD (order.idxOf k)) h
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, getLsbD_maskOf] at this
    simp [idxOf_lt_32 hlen (hreq k hk)] at this
    obtain ⟨k', hk', he⟩ := this k hk rfl
    rw [idxOf_inj (hks k' hk') (hreq k hk) he] at hk'
    exact hk'
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, getLsbD_maskOf]
    simp only [Bool.and_eq_right_iff_imp, decide_eq_true_eq]
    rintro ⟨k, hk, hki, hi⟩
    exact ⟨k, h k hk, hki, hi⟩

/-! ## The bit table decodes as the field list -/
theorem bitTable_ofString (order : List Key) (fields : List (Field σ)) (k : String) :
    bitTable order fields (Key.ofString k) =
      (fieldOf fields k).map fun f => ⟨bitOf order f.key, f.read⟩ := rfl

theorem decodeRest_cons (fields : Key → Option (BitField σ)) (req : UInt32) (fin : σ → α)
    (k : String) (jv : Json) (kvs : List (String × Json)) (seen : UInt32) (st : σ) :
    decodeRest fields req fin ((k, jv) :: kvs) seen st =
      match fields (Key.ofString k) with
      | none => none
      | some f =>
        if (seen &&& f.mask) != 0 then none
        else (f.read jv st).bind fun st' => decodeRest fields req fin kvs (seen ||| f.mask) st' := by
  unfold decodeRest
  rw [decodeBits]
  cases fields (Key.ofString k) with
  | none => simp
  | some f =>
    by_cases hd : ((seen &&& f.mask) != 0) = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases f.read jv st <;> simp

/-- The bit table's decode from the keys `pre` seen on, as the conditions of `decodeObject`. -/
theorem decodeRest_eq {order : List Key} {fields : List (Field σ)} (h : BitsFit order fields)
    (fin : σ → α) (kvs : List (String × Json)) (pre : List Key)
    (hpre : ∀ k ∈ pre, k ∈ order) (hnd : pre.Nodup) (st : σ) :
    decodeRest (bitTable order fields) (reqMask order fields) fin kvs (maskOf order pre) st =
      let keys := pre ++ kvs.map fun (k, _) => Key.ofString k
      if ¬ keys.Nodup then none
      else if ∃ f ∈ fields, f.optional = false ∧ f.key ∉ keys then none
      else (readMembers fields st kvs).toOption.map fin := by
  obtain ⟨hfit, hlen⟩ := h
  induction kvs generalizing pre st with
  | nil =>
    simp only [List.map_nil, List.append_nil, hnd, not_true_eq_false, ↓reduceIte]
    unfold decodeRest reqMask
    simp only [decodeBits]
    have hreq : ∀ k ∈ (fields.filter (·.optional = false)).map (·.key), k ∈ order := by
      intro k hk
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
      exact hfit f (List.mem_filter.mp hf).1
    rw [maskOf_and_req hlen hpre hreq]
    have hA : (∀ k ∈ (fields.filter (·.optional = false)).map (·.key), k ∈ pre) ↔
        ¬ ∃ f ∈ fields, f.optional = false ∧ f.key ∉ pre := by
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, forall_exists_index, and_imp,
        not_exists, not_and, Classical.not_not]
      constructor
      · intro hall f hf ho; exact hall _ f hf ho rfl
      · rintro hall _ f hf ho rfl; exact hall f hf ho
    by_cases hm : ∃ f ∈ fields, f.optional = false ∧ f.key ∉ pre
    · have : ¬ _ := fun h => hA.mp h hm
      simp only [this, hm, decide_false, Bool.not_false, ↓reduceIte]
    · rw [ite_eq_right hm]
      split
      · rename_i h1
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
        exact absurd (hA.mpr hm) h1
      · rfl
  | cons kv kvs ih =>
    obtain ⟨k, v⟩ := kv
    rw [decodeRest_cons, bitTable_ofString]
    cases hf : fieldOf fields k with
    | none =>
      simp only [Option.map_none, readMembers, hf]
      split <;> (try split) <;> rfl
    | some f =>
      have hfK : f.key = Key.ofString k := by
        have := List.find?_some hf; simpa using this
      have hmem : f ∈ fields := List.mem_of_find?_eq_some hf
      simp only [Option.map_some]
      rw [maskOf_and_bitOf hlen hpre (hfit f hmem)]
      by_cases hin : f.key ∈ pre
      · have : ¬ (pre ++ (Key.ofString k :: kvs.map fun (k, _) => Key.ofString k)).Nodup := by
          rw [List.nodup_append]; rintro ⟨-, -, h⟩
          exact h _ hin _ (List.mem_cons_self ..) hfK
        simp [hin, this]
      · have hpre' : ∀ k ∈ pre ++ [f.key], k ∈ order := by
          intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · exact hpre k hk
          · rw [List.mem_singleton.mp hk]; exact hfit f hmem
        have hnd' : (pre ++ [f.key]).Nodup := by
          rw [List.nodup_append]
          simp only [hnd, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
            and_self, List.mem_cons, or_false, true_and]
          rintro a ha b rfl rfl; exact hin ha
        simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [← maskOf_append]
        simp only [readMembers, hf]
        cases hr : f.read v st with
        | none => simp only [Option.bind_none]; split <;> (try split) <;> rfl
        | some st' =>
          simp only [Option.bind_some]
          rw [ih (pre ++ [f.key]) hpre' hnd' st']
          simp only [hfK, List.map_cons, List.append_assoc, List.singleton_append]

/-- **The bit table decodes as the field list.** -/
theorem decodeObject_toOption_obj {order : List Key} {fields : List (Field σ)}
    (h : BitsFit order fields) (init : σ) (fin : σ → α) (kvs : List (String × Json)) :
    (decodeObject fields init fin (.obj kvs)).toOption =
      decodeRest (bitTable order fields) (reqMask order fields) fin kvs 0 init := by
  have := decodeRest_eq h fin kvs [] (by simp) List.nodup_nil init
  simp only [maskOf, List.foldl_nil, List.nil_append] at this
  rw [this, decodeObject]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · cases readMembers fields init kvs <;> rfl

theorem decodeObject_toOption_nonobj (fields : List (Field σ)) (init : σ) (fin : σ → α) (j : Json)
    (hj : ∀ kvs, j ≠ .obj kvs) :
    (decodeObject fields init fin j).toOption = none := by
  cases j with
  | obj kvs => exact absurd rfl (hj kvs)
  | _ => rfl

end LeanExport.Scan
