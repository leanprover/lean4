module

public import Verif.LeanExport.Spec.Schema
import all Verif.LeanExport.Spec.Schema
public import LeanExport.Scan.Scanner
import all LeanExport.Scan.Scanner

/-!
# Object kinds as the scanner's bit tables

The scanner's slot loops record the keys an object has seen in a bitset, one bit per key of the
kind. `bitTable order fields` is the kind's field list as such a table, indexed by the scanner's
`Key` of each field's key, with the bit of a key given by its position in `order` (the scanner's bit
order), and `decodeRest` decodes an object's
members with it as the loops do. `decodeObject_obj` shows that this is the declarative
`decodeObject` of `Verif.LeanExport.Spec.Schema`, for every field list whose keys all have a bit.
`decodeObject_one` and `decodeObject_two` spell out the objects of one and two fields.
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
    List (String × Json) → UInt32 → σ → Option (UInt32 × σ)
  | [], seen, st => some (seen, st)
  | (k, v) :: kvs, seen, st =>
    match fields (Key.ofString k) with
    | none => none
    | some f =>
      if (seen &&& f.mask) != 0 then none
      else
        match f.read v st with
        | none => none
        | some st' => decodeBits fields kvs (seen ||| f.mask) st'

/-- The rest of an object's members, decoded from a state on; `req` holds the bits that must be
seen at the end. -/
def decodeRest (fields : Key → Option (BitField σ)) (req : UInt32) (fin : σ → α)
    (kvs : List (String × Json)) (seen : UInt32) (st : σ) : Option α :=
  match decodeBits fields kvs seen st with
  | some (seen', st') => if (seen' &&& req) != req then none else some (fin st')
  | none => none

/-! ## The bit table of a field list -/

/-- The bit of the key `k`: its position in `order`. -/
def bitOf (order : List Key) (k : Key) : UInt32 := UInt32.ofNat (2 ^ order.idxOf k)

/-- The bitset of the keys `ks`. -/
def maskOf (order : List Key) (ks : List Key) : UInt32 :=
  ks.foldl (fun m k => m ||| bitOf order k) 0

/-- The field list `fields` as a bit table. -/
def bitTable (order : List Key) (fields : List (Field σ)) (k : Key) : Option (BitField σ) :=
  (fields.find? (Key.ofString ·.key == k)).map fun f => ⟨bitOf order (Key.ofString f.key), f.read⟩

/-- The keys of `fields`, in order. -/
def keysOf (fields : List (Field σ)) : List Key := fields.map (Key.ofString ·.key)

/-- The bits of all the fields: an object must have every one. -/
def reqMask (order : List Key) (fields : List (Field σ)) : UInt32 :=
  maskOf order (keysOf fields)

/-- Every key of `fields` is a key of the format with a bit in `order`. -/
def BitsFit (order : List Key) (fields : List (Field σ)) : Prop :=
  (∀ f ∈ fields, Key.ofString f.key ∈ order) ∧ .kUnknown ∉ order ∧ order.length ≤ 32

instance (order : List Key) (fields : List (Field σ)) : Decidable (BitsFit order fields) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## Keys of the format -/

theorem Key.ofString_mem {s : String} (h : Key.ofString s ≠ .kUnknown) :
    (s, Key.ofString s) ∈ keyTable := by
  unfold Key.ofString at h ⊢
  cases hf : keyTable.find? (·.1 == s) with
  | none => simp [hf] at h
  | some e =>
    obtain ⟨a, k⟩ := e
    have ha := List.find?_some hf
    simp only [beq_iff_eq] at ha
    subst ha
    exact List.mem_of_find?_eq_some hf

theorem eq_of_mem_of_snd_nodup {a b : String × Key} :
    ∀ {l : List (String × Key)}, (l.map (·.2)).Nodup → a ∈ l → b ∈ l → a.2 = b.2 → a = b
  | [], _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, hnd, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', he.symm⟩ : a.2 ∈ l.map (·.2)) hnd.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', he⟩ : b.2 ∈ l.map (·.2)) hnd.1
    · exact eq_of_mem_of_snd_nodup hnd.2 ha' hb' he

/-- `Key.ofString` tells the keys of the format apart. -/
theorem Key.ofString_inj {s t : String} (h : Key.ofString s = Key.ofString t)
    (hu : Key.ofString s ≠ .kUnknown) : s = t := by
  have hnd : (keyTable.map (·.2)).Nodup := by decide
  have h1 := Key.ofString_mem hu
  have h2 := Key.ofString_mem (h ▸ hu)
  rw [← h] at h2
  exact congrArg Prod.fst (eq_of_mem_of_snd_nodup hnd h1 h2 rfl)

theorem Key.ofString_mem_map {s : String} (hu : Key.ofString s ≠ .kUnknown) (l : List String) :
    Key.ofString s ∈ l.map Key.ofString ↔ s ∈ l := by
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    rw [Key.ofString_inj he.symm hu]; exact ht
  · exact List.mem_map_of_mem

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
theorem bitTable_ofString {order : List Key} {fields : List (Field σ)} (h : BitsFit order fields)
    (k : String) :
    bitTable order fields (Key.ofString k) =
      (fieldOf fields k).map fun f => ⟨bitOf order (Key.ofString f.key), f.read⟩ := by
  obtain ⟨hfit, hunk, -⟩ := h
  unfold bitTable fieldOf
  congr 1
  induction fields with
  | nil => rfl
  | cons f fs ih =>
    have hf : Key.ofString f.key ≠ .kUnknown := fun he => hunk (he ▸ hfit f List.mem_cons_self)
    have hb : (Key.ofString f.key == Key.ofString k) = (f.key == k) := by
      by_cases he : f.key = k
      · simp [he]
      · rw [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne]
        exact fun h => he (Key.ofString_inj h hf)
    rw [List.find?_cons, List.find?_cons, hb, ih (fun g hg => hfit g (List.mem_cons_of_mem _ hg))]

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
    (fin : σ → α) (kvs : List (String × Json)) (pre : List String)
    (hpre : ∀ k ∈ pre, Key.ofString k ∈ order) (hnd : pre.Nodup) (st : σ) :
    decodeRest (bitTable order fields) (reqMask order fields) fin kvs
        (maskOf order (pre.map Key.ofString)) st =
      let keys := pre ++ kvs.map (·.1)
      if ¬ keys.Nodup then none
      else if ∃ f ∈ fields, f.key ∉ keys then none
      else (readMembers fields st kvs).map fin := by
  have h' := h
  obtain ⟨hfit, hunk, hlen⟩ := h
  have hknown : ∀ s, Key.ofString s ∈ order → Key.ofString s ≠ .kUnknown :=
    fun s hs he => hunk (he ▸ hs)
  induction kvs generalizing pre st with
  | nil =>
    have hpreK : ∀ K ∈ pre.map Key.ofString, K ∈ order := by
      intro K hK; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hK; exact hpre s hs
    simp only [List.map_nil, List.append_nil, hnd, not_true_eq_false, ↓reduceIte]
    unfold decodeRest reqMask
    simp only [decodeBits]
    have hreq : ∀ k ∈ keysOf fields, k ∈ order := by
      intro k hk
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
      exact hfit f hf
    rw [maskOf_and_req hlen hpreK hreq]
    have hA : (∀ k ∈ keysOf fields, k ∈ pre.map Key.ofString) ↔ ¬ ∃ f ∈ fields, f.key ∉ pre := by
      simp only [keysOf, List.mem_map, forall_exists_index, and_imp, not_exists, not_and,
        Classical.not_not]
      constructor
      · intro hall f hf
        obtain ⟨a, ha, he⟩ := hall _ f hf rfl
        rw [← Key.ofString_inj he (hknown a (hpre a ha))]; exact ha
      · rintro hall _ f hf rfl; exact ⟨f.key, hall f hf, rfl⟩
    by_cases hm : ∃ f ∈ fields, f.key ∉ pre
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
    have hpreK : ∀ K ∈ pre.map Key.ofString, K ∈ order := by
      intro K hK; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hK; exact hpre s hs
    rw [decodeRest_cons, bitTable_ofString h']
    cases hf : fieldOf fields k with
    | none =>
      simp only [Option.map_none, readMembers, hf]
      split <;> (try split) <;> rfl
    | some f =>
      have hfK : f.key = k := by
        have := List.find?_some hf; simpa using this
      have hmem : f ∈ fields := List.mem_of_find?_eq_some hf
      simp only [Option.map_some]
      simp only [maskOf_and_bitOf hlen hpreK (hfit f hmem),
        Key.ofString_mem_map (hknown _ (hfit f hmem))]
      by_cases hin : f.key ∈ pre
      · have : ¬ (pre ++ (k :: kvs.map (·.1))).Nodup := by
          rw [List.nodup_append]; rintro ⟨-, -, h⟩
          exact h _ hin _ List.mem_cons_self hfK
        simp [hin, this]
      · have hpre' : ∀ k ∈ pre ++ [f.key], Key.ofString k ∈ order := by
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
        have hm : maskOf order (pre.map Key.ofString) ||| bitOf order (Key.ofString f.key) =
            maskOf order ((pre ++ [f.key]).map Key.ofString) := by
          rw [List.map_append, List.map_singleton, maskOf_append]
        rw [hm]
        simp only [readMembers, hf, Option.bind_eq_bind, Option.bind_some]
        cases hr : f.read v st with
        | none => simp only [Option.bind_none]; split <;> (try split) <;> rfl
        | some st' =>
          simp only [Option.bind_some]
          rw [ih (pre ++ [f.key]) hpre' hnd' st']
          simp only [hfK, List.map_cons, List.append_assoc, List.singleton_append]

/-- **The bit table decodes as the field list.** -/
theorem decodeObject_obj {order : List Key} {fields : List (Field σ)}
    (h : BitsFit order fields) (init : σ) (fin : σ → α) (kvs : List (String × Json)) :
    decodeObject fields init fin (.obj kvs) =
      decodeRest (bitTable order fields) (reqMask order fields) fin kvs 0 init := by
  have := decodeRest_eq h fin kvs [] (by simp) List.nodup_nil init
  simp only [List.map_nil, maskOf, List.foldl_nil, List.nil_append] at this
  rw [this, decodeObject]
  dsimp only
  by_cases h1 : (kvs.map (·.1)).Nodup
  · by_cases h2 : ∀ f ∈ fields, f.key ∈ kvs.map (·.1)
    · have h3 : ¬ ∃ f ∈ fields, f.key ∉ kvs.map (·.1) := fun ⟨f, hf, hn⟩ => hn (h2 f hf)
      simp only [eq_true h1, eq_true h2, eq_false h3, and_self, not_true_eq_false, ↓reduceIte]
      rfl
    · have h3 : ∃ f ∈ fields, f.key ∉ kvs.map (·.1) := Classical.byContradiction
        fun hn => h2 fun f hf => Classical.byContradiction fun hk => hn ⟨f, hf, hk⟩
      simp only [eq_true h1, eq_false h2, eq_true h3, and_false, not_true_eq_false, ↓reduceIte]
  · simp only [eq_false h1, false_and, not_false_eq_true, ↓reduceIte]

theorem decodeObject_nonobj (fields : List (Field σ)) (init : σ) (fin : σ → α) (j : Json)
    (hj : ∀ kvs, j ≠ .obj kvs) :
    decodeObject fields init fin j = none := by
  cases j with
  | obj kvs => exact absurd rfl (hj kvs)
  | _ => rfl

/-! ## Objects of one and two fields -/

theorem readMembers_keys {fields : List (Field σ)} :
    ∀ {st kvs s}, readMembers fields st kvs = some s → ∀ p ∈ kvs, ∃ f ∈ fields, f.key = p.1
  | _, [], _, _ => by simp
  | st, (k, v) :: kvs, s, h => by
    simp only [readMembers, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, s', -, h⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨f, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    · exact readMembers_keys h p hp

theorem decodeObject_one (f : Field σ) (init : σ) (fin : σ → α) (kvs : List (String × Json)) :
    decodeObject [f] init fin (.obj kvs) =
      match kvs with
      | [(k, v)] => if k = f.key then fin <$> f.read v init else none
      | _ => none := by
  match kvs with
  | [] => simp [decodeObject]
  | [(k, v)] =>
    by_cases hk : k = f.key
    · subst hk; simp [decodeObject, readMembers, fieldOf]
    · simp [decodeObject, hk, Ne.symm hk]
  | (k₁, v₁) :: (k₂, v₂) :: kvs =>
    simp only [decodeObject]
    split
    · rename_i h
      cases hr : readMembers [f] init ((k₁, v₁) :: (k₂, v₂) :: kvs) with
      | none => rfl
      | some s =>
        have h1 := readMembers_keys hr (k₁, v₁) (by simp)
        have h2 := readMembers_keys hr (k₂, v₂) (by simp)
        simp at h1 h2 h
        exact absurd (h1.symm.trans h2) h.1.1.1
    · rfl

theorem decodeObject_two {f g : Field σ} (hfg : f.key ≠ g.key) (init : σ) (fin : σ → α)
    (kvs : List (String × Json)) :
    decodeObject [f, g] init fin (.obj kvs) =
      match kvs with
      | [(k₁, v₁), (k₂, v₂)] =>
        if k₁ = f.key ∧ k₂ = g.key then fin <$> (f.read v₁ init >>= g.read v₂)
        else if k₁ = g.key ∧ k₂ = f.key then fin <$> (g.read v₁ init >>= f.read v₂)
        else none
      | _ => none := by
  match kvs with
  | [] => exact ite_eq_right fun h => by simpa using h.2 f (by simp)
  | [(k, v)] =>
    refine ite_eq_right fun h => ?_
    have hf := h.2 f (by simp)
    have hg := h.2 g (by simp)
    simp at hf hg
    exact hfg (hf.trans hg.symm)
  | [(k₁, v₁), (k₂, v₂)] =>
    simp only [decodeObject, List.map_cons, List.map_nil]
    by_cases h₁ : k₁ = f.key ∧ k₂ = g.key
    · obtain ⟨rfl, rfl⟩ := h₁
      simp [hfg, readMembers, fieldOf, Ne.symm hfg]
    · by_cases h₂ : k₁ = g.key ∧ k₂ = f.key
      · obtain ⟨rfl, rfl⟩ := h₂
        simp [hfg, readMembers, fieldOf, Ne.symm hfg]
      · simp only [h₁, h₂, ite_false]
        refine ite_eq_right fun ⟨_, hall⟩ => ?_
        have hf := hall f (by simp)
        have hg := hall g (by simp)
        simp at hf hg
        rcases hf with hf | hf <;> rcases hg with hg | hg <;> simp_all
  | (k₁, v₁) :: (k₂, v₂) :: (k₃, v₃) :: kvs =>
    simp only [decodeObject]
    split
    · rename_i h
      cases hr : readMembers [f, g] init ((k₁, v₁) :: (k₂, v₂) :: (k₃, v₃) :: kvs) with
      | none => rfl
      | some s =>
        have h1 := readMembers_keys hr (k₁, v₁) (by simp)
        have h2 := readMembers_keys hr (k₂, v₂) (by simp)
        have h3 := readMembers_keys hr (k₃, v₃) (by simp)
        simp at h1 h2 h3 h
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
          simp_all
    · rfl

end LeanExport.Scan
