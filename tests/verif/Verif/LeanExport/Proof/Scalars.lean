module

public import Verif.LeanExport.Proof.Kit
import all Verif.LeanExport.Proof.Kit
import all Verif.LeanExport.Proof.JsonParseCorrect
public import Verif.LeanExport.Proof.JsonParse
import all Verif.LeanExport.Proof.JsonParse
public import Verif.LeanExport.Spec.Schema
import all Verif.LeanExport.Spec.Schema
import all Init.Data.String.Slice.Numeric
import all Init.Data.String.Search

/-!
# The scalars: the scanner's primitives against the JSON reading

Each primitive of `LeanExport.Scan.Scanner` against the
corresponding reader of `Verif.LeanExport.Proof.JsonParse` on the rest of the
line: whitespace, digit runs and numbers, literals.  The proofs are the
primitives' own inductions, with `lineRest_of_lt` turning the byte at
`i` into the head of the line.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-! ## The scanner's helpers are the specification's -/

theorem decimalValue_spec (s : String) : Spec.decimalValue? s = decimalValue? s := by
  simp [Spec.decimalValue?, decimalValue?, String.foldl_eq_foldl_toList, String.all_bool_eq,
    List.all_eq_true]

theorem binderInfoOfString_spec (s : String) :
    Spec.binderInfoOfString? s = BinderInfoRec.ofString? s := by
  rfl

theorem hintsOfString_spec (s : String) : Spec.hintsOfString? s = HintsRec.ofString? s := by
  rfl

/-! ## Lists -/

theorem takeWhile_takeWhile_of_imp {p q : UInt8 → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List UInt8, (l.takeWhile q).takeWhile p = l.takeWhile p
  | [] => rfl
  | x :: l => by
    by_cases hp : p x = true
    · simp [hp, h x hp, takeWhile_takeWhile_of_imp h l]
    · by_cases hq : q x = true
      · simp [hp, hq]
      · simp [hp, hq]

/-- A run of bytes that are no newline, read on the line or on the
array, is the same run. -/
theorem lineRest_takeWhile (b : ByteArray) (i : USize) {p : UInt8 → Bool} (hp : p 10 = false) :
    (lineRest b i).takeWhile p = (tailAt b i).takeWhile p := by
  unfold lineRest
  apply takeWhile_takeWhile_of_imp
  intro x hx
  simp only [bne_iff_ne, ne_eq]
  intro h; subst h; simp [hp] at hx

theorem toNat_toUSize {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  simp [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem posOf_eq_iff {b : ByteArray} {i e : USize} {r : List UInt8} (hr : r <:+ lineRest b i) :
    e = posOf b i r ↔ e.toNat = i.toNat + ((lineRest b i).length - r.length) := by
  rw [← toNat_posOf hr]
  exact ⟨fun h => h ▸ rfl, fun h => USize.toNat_inj.mp h⟩

theorem posOf_self (b : ByteArray) (i : USize) : posOf b i (lineRest b i) = i := by
  simp [posOf, Nat.toUSize]

/-! ## Whitespace -/

theorem isWs_json {c : UInt8} (h : isWs c = true) : Json.isWs c = true := by
  simp only [isWs, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h <;> subst h <;> decide

theorem not_isWs_json {c : UInt8} (h : isWs c = false) (h10 : c ≠ 10) : Json.isWs c = false := by
  simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  simp only [Json.isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨⟨⟨h.1.1, h.1.2⟩, h10⟩, h.2⟩

/-- The scanner's whitespace skip is JSON's on the line. -/
theorem skipWs_eq (b : ByteArray) (i : USize) :
    skipWs b i = posOf b i (Json.skipWs (lineRest b i)) := by
  fun_induction skipWs b i with
  | case1 i h hws ih =>
    have h10 : b.uget i (usizeInBounds b i h) ≠ 10 := by intro hc; rw [hc] at hws; simp [isWs] at hws
    have hL := lineRest_of_lt h h10
    have hsuf : Json.skipWs (lineRest b (i + 1)) <:+ lineRest b (i + 1) := List.dropWhile_suffix _
    rw [ih]
    have hJ : Json.skipWs (lineRest b i) = Json.skipWs (lineRest b (i + 1)) := by
      rw [hL]; simp [Json.skipWs, isWs_json hws]
    rw [hJ]
    have hpos : posOf b i (lineRest b (i + 1)) = i + 1 := by
      refine ((posOf_eq_iff (by rw [hL]; exact List.suffix_cons _ _)).mpr ?_).symm
      rw [hL, usizeStep b i h]; simp
    have := posOf_shift (b := b) (i := i) (r' := lineRest b (i + 1)) (r := Json.skipWs (lineRest b (i + 1)))
      (by rw [hL]; exact List.suffix_cons _ _) hsuf
    rw [hpos] at this
    exact this
  | case2 i h hws =>
    by_cases h10 : b.uget i (usizeInBounds b i h) = 10
    · have hl := lineRest_nl h h10
      simp [Json.skipWs, posOf, Nat.toUSize, hl]
    · have hL := lineRest_of_lt h h10
      have hws' : isWs (b.uget i (usizeInBounds b i h)) = false := by simpa using hws
      have : Json.skipWs (lineRest b i) = lineRest b i := by
        rw [hL]; simp [Json.skipWs, not_isWs_json hws' h10]
      rw [this, posOf_self]
  | case3 i h =>
    have hl := lineRest_of_not_lt h
    simp [Json.skipWs, posOf, Nat.toUSize, hl]

theorem skipWs_suffix (b : ByteArray) (i : USize) : Json.skipWs (lineRest b i) <:+ lineRest b i :=
  List.dropWhile_suffix _

theorem lineRest_skipWs (b : ByteArray) (i : USize) :
    lineRest b (skipWs b i) = Json.skipWs (lineRest b i) := by
  rw [skipWs_eq, lineRest_posOf (skipWs_suffix b i)]

/-! ## Digit runs -/

theorem isDigit_json : Json.isDigit = isDigit := by rfl

theorem skipDigits_toNat (b : ByteArray) (i : USize) :
    (skipDigits b i).toNat = i.toNat + ((tailAt b i).takeWhile isDigit).length := by
  fun_induction skipDigits b i with
  | case1 i h hd ih =>
    rw [ih, tailAt_of_lt h, List.takeWhile_cons_of_pos hd, usizeStep b i h]
    simp; omega
  | case2 i h hd =>
    rw [tailAt_of_lt h, List.takeWhile_cons_of_neg hd]; simp
  | case3 i h =>
    rw [tailAt_of_not_lt h]; simp

theorem le_skipDigits (b : ByteArray) (i : USize) : i ≤ skipDigits b i := by
  rw [USize.le_iff_toNat_le, skipDigits_toNat]; omega

/-- A digit byte is the one-byte UTF-8 encoding of its character, which
`String.toNat?` reads as its digit. -/
theorem digit_char : ∀ d : UInt8, isDigit d = true →
    String.utf8EncodeChar (Char.ofNat d.toNat) = [d] ∧ (Char.ofNat d.toNat).isDigit = true ∧
      Char.ofNat d.toNat ≠ '_' ∧ (Char.ofNat d.toNat).toNat - '0'.toNat = d.toNat - 48 :=
  uint8_forall (by decide +kernel)

/-- The characters of a digit run. -/
def digitChars (ds : List UInt8) : List Char := ds.map fun d => Char.ofNat d.toNat

theorem utf8Encode_digitChars (ds : List UInt8) (h : ∀ d ∈ ds, isDigit d = true) :
    (digitChars ds).utf8Encode = ⟨ds.toArray⟩ := by
  suffices (digitChars ds).flatMap String.utf8EncodeChar = ds by
    rw [List.utf8Encode, this]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [digitChars, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [(digit_char d (h d (by simp))).1, ih (fun d hd => h d (by simp [hd]))]
    rfl

/-- The loop of `String.Slice.isNat` runs through a digit run. -/
theorem forIn_digitChars (ds : List UInt8) (h : ∀ d ∈ ds, isDigit d = true) (x : Bool) :
    (forIn (m := Id) ds ((none : Option Bool), x) fun a (s : Option Bool × Bool) =>
      if Char.ofNat a.toNat = '_' then
        if s.snd = false then pure (ForInStep.done (some false, s.snd))
        else pure (ForInStep.yield (none, false))
      else
        if (Char.ofNat a.toNat).isDigit = true then pure (ForInStep.yield (none, true))
        else pure (ForInStep.done (some false, s.snd)))
      = ((none : Option Bool), x || !ds.isEmpty) := by
  induction ds generalizing x with
  | nil => simp; rfl
  | cons d ds ih =>
    obtain ⟨-, hdig, hne, -⟩ := digit_char d (h d (by simp))
    rw [List.forIn_cons]
    simp only [hdig, hne, ite_false, ite_true, pure_bind]
    rw [ih (fun d hd => h d (by simp [hd]))]
    simp

theorem isNat_digitChars (ds : List UInt8) (hne : ds ≠ []) (h : ∀ d ∈ ds, isDigit d = true) :
    (String.ofList (digitChars ds)).toSlice.isNat = true := by
  simp [String.Slice.isNat, digitChars, forIn_digitChars ds h]
  cases ds with
  | nil => exact absurd rfl hne
  | cons => rfl

theorem foldl_digitChars (ds : List UInt8) (h : ∀ d ∈ ds, isDigit d = true) (acc : Nat) :
    ds.foldl (fun n d => if Char.ofNat d.toNat = '_' then n
      else n * 10 + ((Char.ofNat d.toNat).toNat - '0'.toNat)) acc
      = ds.foldl (fun acc d => acc * 10 + (d.toNat - 48)) acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨-, -, hne, hv⟩ := digit_char d (h d (by simp))
    simp only [List.foldl_cons, hne, hv, ite_false]
    exact ih (fun d hd => h d (by simp [hd])) _

/-- `String.toNat?` on the bytes of a digit run is its value. -/
theorem toNat?_digits (ds : List UInt8) (hne : ds ≠ []) (h : ∀ d ∈ ds, isDigit d = true) :
    (String.fromUTF8? ⟨ds.toArray⟩ |>.bind String.toNat?)
      = some (ds.foldl (fun acc d => acc * 10 + (d.toNat - 48)) 0) := by
  have hv : String.fromUTF8? ⟨ds.toArray⟩ = some (String.ofList (digitChars ds)) := by
    rw [← utf8Encode_digitChars ds h]
    simp only [String.fromUTF8?, ByteArray.isValidUTF8_utf8Encode, dite_true]
    rfl
  rw [hv, Option.bind_some, String.toNat?, String.Slice.toNat?,
    ite_eq_left_of_eq_true _ _ (eq_true (isNat_digitChars ds hne h)),
    String.Slice.foldl_eq_foldl_toList, String.copy_toSlice, String.toList_ofList, digitChars,
    List.foldl_map, foldl_digitChars ds h]

/-- The bytes of the digit run at `i`. -/
theorem extract_skipDigits (b : ByteArray) (i : USize) :
    b.extract i.toNat (skipDigits b i).toNat = ⟨((tailAt b i).takeWhile isDigit).toArray⟩ := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.toList_inj.mp
  rw [Array.toList_extract, skipDigits_toNat, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  have hpre := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (p := isDigit) (l := tailAt b i))
  have hlen := (List.takeWhile_prefix (p := isDigit) (l := tailAt b i)).length_le
  generalize (tailAt b i).takeWhile isDigit = ds at hpre hlen ⊢
  conv => rhs; rw [hpre]
  unfold tailAt bytes at hlen ⊢
  rw [List.drop_take, List.take_take]
  rw [List.drop_take, List.length_take, List.length_drop] at hlen
  show _ = List.take _ _
  congr 1
  omega

theorem digitStep (acc : UInt64) (c : UInt8) (hdig : isDigit c = true) (k : Nat)
    (hb : acc.toNat * 10 ^ (k + 1) + (10 ^ (k + 1) - 1) < 2 ^ 64) :
    (acc * 10 + (c - 48).toUInt64).toNat = acc.toNat * 10 + (c.toNat - 48) ∧
      (acc * 10 + (c - 48).toUInt64).toNat * 10 ^ k + (10 ^ k - 1) < 2 ^ 64 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
  have h48 : (48 : UInt8).toNat = 48 := by decide
  have h57 : (57 : UInt8).toNat = 57 := by decide
  have hlo : 48 ≤ c.toNat := by rw [← h48]; exact UInt8.le_iff_toNat_le.mp hdig.1
  have hhi : c.toNat ≤ 57 := by rw [← h57]; exact UInt8.le_iff_toNat_le.mp hdig.2
  have hd : (c - 48).toUInt64.toNat = c.toNat - 48 := by
    rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le c 48 hdig.1, h48]
  have hP : 1 ≤ (10 : Nat) ^ k := Nat.one_le_pow k 10 (by decide)
  rw [Nat.pow_succ] at hb
  have h10P : (10 : Nat) ≤ 10 ^ k * 10 := by omega
  have hmul : acc.toNat * 10 ≤ acc.toNat * (10 ^ k * 10) := Nat.mul_le_mul (Nat.le_refl _) h10P
  have h10 : (10 : UInt64).toNat = 10 := by decide
  have hb1 : acc.toNat * 10 < 2 ^ 64 := by omega
  have hb2 : acc.toNat * 10 + (c.toNat - 48) < 2 ^ 64 := by omega
  have haccval : (acc * 10 + (c - 48).toUInt64).toNat = acc.toNat * 10 + (c.toNat - 48) := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, hd, h10, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2]
  refine ⟨haccval, ?_⟩
  rw [haccval]
  have hexp : (acc.toNat * 10 + (c.toNat - 48)) * 10 ^ k
      = acc.toNat * (10 ^ k * 10) + (c.toNat - 48) * 10 ^ k := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ k)]
  have hle : (c.toNat - 48) * 10 ^ k ≤ 9 * 10 ^ k := Nat.mul_le_mul (by omega) (Nat.le_refl _)
  omega

/-- The machine-word accumulation over the digit run at `i` is the
naive fold, as long as the run cannot overflow. -/
theorem readNat64_eq (b : ByteArray) (i e : USize) (acc : UInt64) :
    skipDigits b i = e →
    acc.toNat * 10 ^ ((tailAt b i).takeWhile isDigit).length
        + (10 ^ ((tailAt b i).takeWhile isDigit).length - 1) < 2 ^ 64 →
    (readNat64 b i e acc).toNat
      = ((tailAt b i).takeWhile isDigit).foldl (fun a d => a * 10 + (d.toNat - 48)) acc.toNat := by
  fun_induction readNat64 b i e acc with
  | case1 i acc h hie ih =>
    intro he hb
    have hT := tailAt_of_lt h
    have hsd := skipDigits_toNat b i
    have hstep := usizeStep b i h
    have hdig : isDigit (b.uget i (usizeInBounds b i h)) = true := by
      cases hnd : isDigit (b.uget i (usizeInBounds b i h)) with
      | true => rfl
      | false =>
        exfalso
        have hnil : (tailAt b i).takeWhile isDigit = [] := by
          rw [hT, List.takeWhile_cons_of_neg (by simp [hnd])]
        rw [hnil, List.length_nil, Nat.add_zero, he] at hsd
        exact absurd (USize.lt_iff_toNat_lt.mp hie) (by omega)
    have hds : (tailAt b i).takeWhile isDigit
        = b.uget i (usizeInBounds b i h) :: (tailAt b (i + 1)).takeWhile isDigit := by
      rw [hT, List.takeWhile_cons_of_pos hdig]
    have hsd' := skipDigits_toNat b (i + 1)
    have hev : e.toNat = i.toNat + ((tailAt b i).takeWhile isDigit).length := by rw [← he, hsd]
    have he' : skipDigits b (i + 1) = e := by
      apply USize.toNat_inj.mp
      rw [hsd', hev, hds]
      simp only [List.length_cons]
      omega
    rw [hds] at hb
    simp only [List.length_cons] at hb
    obtain ⟨haccval, hb'⟩ := digitStep acc (b.uget i (usizeInBounds b i h)) hdig
      ((tailAt b (i + 1)).takeWhile isDigit).length hb
    rw [ih he' hb', haccval, hds, List.foldl_cons]
  | case2 i acc h hie =>
    intro he _hb
    have hsd := skipDigits_toNat b i
    have hnil : (tailAt b i).takeWhile isDigit = [] := by
      apply List.eq_nil_of_length_eq_zero
      have hev : e.toNat = i.toNat + ((tailAt b i).takeWhile isDigit).length := by rw [← he, hsd]
      have h2 : ¬ i.toNat < e.toNat := fun hx => hie (USize.lt_iff_toNat_lt.mpr hx)
      omega
    rw [hnil, List.foldl_nil]
  | case3 i acc h =>
    intro _he _hb
    rw [tailAt_of_not_lt h, List.takeWhile_nil, List.foldl_nil]

/-- `readNatAt` over the digit run at `i` is its value: the machine-word
path (at most 18 digits, which cannot overflow) and the `Nat` path agree
with the naive fold. -/

theorem digitsValue_eq (ds : List UInt8) :
    Json.digitsValue ds = ds.foldl (fun acc d => acc * 10 + (d.toNat - 48)) 0 := by
  unfold Json.digitsValue
  congr 1
  funext n d
  rw [Nat.mul_comm]

/-- `readNatAt` over a digit run is its value: the machine-word path
(at most 18 digits, which cannot overflow) and the `Nat` path agree. -/
theorem readNatAt_digits (b : ByteArray) (i : USize) (h45 : byteAt b i ≠ 45) :
    readNatAt b i (skipDigits b i) = Json.digitsValue ((tailAt b i).takeWhile isDigit) := by
  unfold readNatAt
  rw [digitsValue_eq]
  split
  · rename_i hle
    have h45' : (byteAt b i == 45) = false := by simpa using h45
    simp only [h45', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hi := le_skipDigits b i
    have hsd := skipDigits_toNat b i
    have h1 : (skipDigits b i - i).toNat = (skipDigits b i).toNat - i.toNat :=
      USize.toNat_sub_of_le _ _ hi
    have h2 : (skipDigits b i - i).toNat ≤ (18 : USize).toNat := USize.le_iff_toNat_le.mp hle
    have h3 : ((18 : USize)).toNat = 18 := by simp
    have hk : ((tailAt b i).takeWhile isDigit).length ≤ 18 := by omega
    have h0 : (0 : UInt64).toNat = 0 := by decide
    have hmono : (10 : Nat) ^ ((tailAt b i).takeWhile isDigit).length ≤ 10 ^ 18 :=
      Nat.pow_le_pow_right (by decide) hk
    have h18 : (10 : Nat) ^ 18 < 2 ^ 64 := by decide
    have hbound : (0 : UInt64).toNat * 10 ^ ((tailAt b i).takeWhile isDigit).length
        + (10 ^ ((tailAt b i).takeWhile isDigit).length - 1) < 2 ^ 64 := by
      rw [h0, Nat.zero_mul]; omega
    rw [readNat64_eq b i (skipDigits b i) 0 rfl hbound, h0]
  · rename_i hgt
    have hne : (tailAt b i).takeWhile isDigit ≠ [] := by
      intro hnil
      apply hgt
      have hsd := skipDigits_toNat b i
      rw [hnil, List.length_nil, Nat.add_zero] at hsd
      rw [USize.toNat_inj.mp hsd, USize.sub_self]
      decide
    rw [extract_skipDigits, toNat?_digits _ hne (List.all_eq_true.mp List.all_takeWhile),
      Option.getD_some]

/-! ## Agreement, generically -/

/-- The specification of a reader: a JSON value, decoded. -/
def valueSpec (D : Json → Option α) (l : List UInt8) : Option (α × List UInt8) :=
  (Json.parseValue l).bind fun (j, r) => (D j).map (·, r)

theorem lt_posOf {b : ByteArray} {i : USize} {r : List UInt8} (hr : r <:+ lineRest b i)
    (hlt : r.length < (lineRest b i).length) : i < posOf b i r := by
  rw [USize.lt_iff_toNat_lt, toNat_posOf hr]; omega

/-- An agreement at a later position `j` of the line at `i` is one at `i`. -/
theorem Agrees.shift {b : ByteArray} {i j : USize} {res : ScanRes α} {spec : Option (α × List UInt8)}
    (h : Agrees b j res spec) (hj : lineRest b j <:+ lineRest b i)
    (hpos : j = posOf b i (lineRest b j)) : Agrees b i res spec := by
  cases res with
  | err e => cases spec <;> exact h
  | ok x e =>
    cases spec with
    | none => simp [Agrees] at h
    | some p =>
      obtain ⟨y, r⟩ := p
      obtain ⟨rfl, hr, rfl⟩ := h
      refine ⟨rfl, hr.trans hj, ?_⟩
      conv => lhs; rw [hpos]
      exact posOf_shift hj hr

theorem parseValue_suffix {l r : List UInt8} {v : Json} (h : Json.parseValue l = some (v, r)) :
    r <:+ l := by
  obtain ⟨s, rfl, _⟩ := Json.parseValue_sound h
  exact List.suffix_append _ _

theorem parseValue_length {l r : List UInt8} {v : Json} (h : Json.parseValue l = some (v, r)) :
    r.length < l.length := by
  obtain ⟨s, rfl, hv⟩ := Json.parseValue_sound h
  have := hv.length_pos
  simp; omega

/-! ## The head of a line -/

theorem byteAt_of_lt {b : ByteArray} {j : USize} (h : j < b.usize) :
    byteAt b j = b.uget j (usizeInBounds b j h) := by
  unfold byteAt
  split
  · rfl
  · contradiction

theorem lt_of_byteAt {b : ByteArray} {j : USize} (h : byteAt b j ≠ 0) : j < b.usize := by
  unfold byteAt at h
  split at h
  · assumption
  · exact absurd rfl h

theorem lineRest_cons {b : ByteArray} {j : USize} {c : UInt8} {t : List UInt8}
    (h : lineRest b j = c :: t) :
    j < b.usize ∧ byteAt b j = c ∧ c ≠ 10 ∧ t = lineRest b (j + 1) ∧
      (j + 1).toNat = j.toNat + 1 := by
  have hne : lineRest b j ≠ [] := by rw [h]; simp
  obtain ⟨hj, hc⟩ := lt_of_lineRest_ne_nil hne
  rw [lineRest_of_lt hj hc] at h
  simp only [List.cons.injEq] at h
  refine ⟨hj, ?_, h.1 ▸ hc, h.2.symm, usizeStep b j hj⟩
  rw [byteAt_of_lt hj]; exact h.1

theorem lineRest_nil {b : ByteArray} {j : USize} (h : lineRest b j = []) :
    byteAt b j = 0 ∨ byteAt b j = 10 := by
  unfold byteAt
  split
  · rename_i hj
    by_cases hc : b.uget j (usizeInBounds b j hj) = 10
    · exact Or.inr hc
    · rw [lineRest_of_lt hj hc] at h; simp at h
  · exact Or.inl rfl

theorem lineRest_of_byteAt {b : ByteArray} {j : USize} (h0 : byteAt b j ≠ 0) (h10 : byteAt b j ≠ 10) :
    lineRest b j = byteAt b j :: lineRest b (j + 1) := by
  cases hl : lineRest b j with
  | nil => rcases lineRest_nil hl with h | h <;> contradiction
  | cons c t =>
    obtain ⟨_, hc, _, ht, _⟩ := lineRest_cons hl
    rw [hc, ht]

theorem takeWhile_lineRest_nil {b : ByteArray} {j : USize} {p : UInt8 → Bool}
    (hp : p (byteAt b j) = false) :
    (lineRest b j).takeWhile p = [] ∧ (lineRest b j).dropWhile p = lineRest b j := by
  cases hl : lineRest b j with
  | nil => simp
  | cons c t =>
    obtain ⟨_, hc, _, _, _⟩ := lineRest_cons hl
    rw [hc] at hp
    simp [hp]

theorem foldl_digits_ge (ds : List UInt8) (a : Nat) :
    a ≤ ds.foldl (fun n d => 10 * n + (d.toNat - 0x30)) a := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

/-! ## Numbers -/

theorem parseInt_nondigit {c : UInt8} (r : List UInt8) (h : isDigit c = false) :
    Json.parseInt (c :: r) = none := by
  simp [Json.parseInt, isDigit_json, h]

theorem valueSpec_nat (l : List UInt8) : valueSpec Json.nat? l =
    match l with
    | 0x2D :: r => (Json.parseInt r).bind fun p => if p.1 = 0 then some (0, p.2) else none
    | _ => Json.parseInt l := by
  unfold valueSpec
  rw [Json.parseValue.eq_def]
  match l with
  | [] => simp [Json.parseInt]
  | c :: r =>
    simp only
    by_cases h34 : c = 34
    · subst h34; simp [parseInt_nondigit r (c := 34) (by decide), Json.nat?]
      intros; subst_vars; rfl
    by_cases h91 : c = 91
    · subst h91; simp [parseInt_nondigit r (c := 91) (by decide), Json.nat?]
      intros; subst_vars; rfl
    by_cases h123 : c = 123
    · subst h123; simp [parseInt_nondigit r (c := 123) (by decide), Json.nat?]
      intros; subst_vars; rfl
    by_cases h110 : c = 110
    · subst h110; simp [parseInt_nondigit r (c := 110) (by decide), Json.nat?]
    by_cases h116 : c = 116
    · subst h116; simp [parseInt_nondigit r (c := 116) (by decide), Json.nat?]
    by_cases h102 : c = 102
    · subst h102; simp [parseInt_nondigit r (c := 102) (by decide), Json.nat?]
    simp only [beq_iff_eq, h34, h91, h123, h110, h116, h102, ↓reduceIte]
    by_cases h45 : c = 45
    · subst h45
      simp only [Json.parseNumber]
      cases Json.parseInt r with
      | none => rfl
      | some p =>
        obtain ⟨n, r'⟩ := p
        by_cases hn : n = 0
        · subst hn; simp [Json.nat?]
        · simp [Json.nat?, hn]
    · have : Json.parseNumber (c :: r) = (Json.parseInt (c :: r)).map fun (n, r) => ((n : Int), r) := by
        simp [Json.parseNumber, h45]
      rw [this]
      split
      · rename_i heq; simp at heq; exact absurd heq.1 h45
      · cases Json.parseInt (c :: r) with
        | none => rfl
        | some p => simp [Json.nat?]

theorem intEnd_spec (b : ByteArray) (v : USize) :
    match Json.parseInt (lineRest b v) with
    | none => intEnd b v = v
    | some (n, r) => r <:+ lineRest b v ∧ intEnd b v = posOf b v r ∧
        r.length < (lineRest b v).length ∧ (byteAt b v ≠ 45 → readNatAt b v (intEnd b v) = n) := by
  have hT : (lineRest b v).takeWhile isDigit = (tailAt b v).takeWhile isDigit :=
    lineRest_takeWhile b v (by decide)
  have hsd := skipDigits_toNat b v
  have hsplit := List.takeWhile_append_dropWhile (p := isDigit) (l := lineRest b v)
  have hlen := congrArg List.length hsplit
  rw [List.length_append] at hlen
  have hsuf : (lineRest b v).dropWhile isDigit <:+ lineRest b v := List.dropWhile_suffix _
  unfold Json.parseInt
  simp only [isDigit_json, hT]
  cases hds : (tailAt b v).takeWhile isDigit with
  | nil =>
    have hei : skipDigits b v = v := by
      apply USize.toNat_inj.mp; rw [hsd, hds]; simp
    simp [intEnd, hei]
  | cons d ds' =>
    rw [hT, hds] at hlen
    have hne : tailAt b v ≠ [] := by
      intro hnil; rw [hnil] at hds; simp at hds
    have hlt : v < b.usize := by
      rw [USize.lt_iff_toNat_lt]
      have h1 := length_tailAt b v
      have h2 : (tailAt b v).length ≠ 0 := fun hx => hne (List.eq_nil_of_length_eq_zero hx)
      omega
    have hTl := tailAt_of_lt hlt
    have hhead : b.uget v (usizeInBounds b v hlt) = d := by
      rw [hTl] at hds
      by_cases hdg : isDigit (b.uget v (usizeInBounds b v hlt)) = true
      · rw [List.takeWhile_cons_of_pos hdg] at hds
        simp only [List.cons.injEq] at hds
        exact hds.1
      · rw [List.takeWhile_cons_of_neg hdg] at hds
        simp at hds
    have hstep := usizeStep b v hlt
    have hlen' : (skipDigits b v).toNat = v.toNat + (ds'.length + 1) := by
      rw [hsd, hds]; simp
    have hnei : skipDigits b v ≠ v := by
      intro hx; rw [hx] at hlen'; omega
    have hbyte : byteAt b v = d := by rw [byteAt_eq, hTl, List.headD_cons, hhead]
    simp only [List.length_cons] at hlen
    have hkey : (skipDigits b v != v + 1) = (ds'.length + 1 != 1) := by
      by_cases h0 : ds'.length = 0
      · have : skipDigits b v = v + 1 := by
          apply USize.toNat_inj.mp; rw [hlen', hstep]; omega
        simp [this, h0]
      · have : skipDigits b v ≠ v + 1 := by
          intro hx
          have hc := congrArg USize.toNat hx
          rw [hlen', hstep] at hc; omega
        have h1 : (skipDigits b v != v + 1) = true := by simpa using this
        have h2 : (ds'.length + 1 != 1) = true := by simpa using h0
        rw [h1, h2]
    have hnei' : (skipDigits b v == v) = false := by simpa using hnei
    simp only [List.isEmpty_cons, List.head?_cons, Bool.false_or, List.length_cons]
    by_cases hC : (d == 48 && ds'.length + 1 != 1) = true
    · have hC' : (some d == some 48 && ds'.length + 1 != 1) = true := by simpa using hC
      simp only [hC', ↓reduceIte]
      simp only [intEnd, hnei', hbyte, hkey, hC, Bool.false_eq_true, ↓reduceIte]
    · have hie : intEnd b v = skipDigits b v := by
        simp only [intEnd, hbyte, hkey, hnei']
        simp only [Bool.not_eq_true] at hC
        simp only [hC, Bool.false_eq_true, ↓reduceIte]
      have hC' : (some d == some 48 && ds'.length + 1 != 1) = false := by simpa using hC
      simp only [hC', Bool.false_eq_true, ↓reduceIte]
      refine ⟨hsuf, ?_, ?_, ?_⟩
      · rw [posOf_eq_iff hsuf, hie, hlen']; omega
      · omega
      · intro h45
        rw [hie, readNatAt_digits b v h45, hds]

/-- The `Nat` reader the slot loops inline: `numEnd`, then `readNatAt`. -/
def natRes (b : ByteArray) (v : USize) : ScanRes Nat :=
  let e := numEnd b v
  if e == v then .err ⟨v.toNat, .expectedNat⟩ else .ok (readNatAt b v e) e

theorem natRes_agrees (b : ByteArray) (v : USize) :
    Agrees b v (natRes b v) (valueSpec Json.nat? (lineRest b v)) := by
  rw [valueSpec_nat]
  by_cases h45 : byteAt b v = 45
  · have hL : lineRest b v = 45 :: lineRest b (v + 1) := by
      rw [lineRest_of_byteAt (by rw [h45]; decide) (by rw [h45]; decide), h45]
    have hv := lt_of_byteAt (b := b) (j := v) (by rw [h45]; decide)
    have hstep := usizeStep b v hv
    rw [hL]
    simp only
    have hne : numEnd b v = if byteAt b (v + 1) == 48 && !isDigit (byteAt b (v + 1 + 1))
        then v + 1 + 1 else v := by
      have h2 : v + 2 = v + 1 + 1 := by
        apply USize.toNat_inj.mp; simp only [USize.toNat_add]; simp
      simp only [numEnd, h45, BEq.rfl, ↓reduceIte, h2]
    by_cases hz : byteAt b (v + 1) = 48 ∧ isDigit (byteAt b (v + 1 + 1)) = false
    · have hL1 : lineRest b (v + 1) = 48 :: lineRest b (v + 1 + 1) := by
        rw [lineRest_of_byteAt (by rw [hz.1]; decide) (by rw [hz.1]; decide), hz.1]
      have hv1 := lt_of_byteAt (b := b) (j := v + 1) (by rw [hz.1]; decide)
      have hstep1 := usizeStep b (v + 1) hv1
      obtain ⟨ht, hd⟩ := takeWhile_lineRest_nil (b := b) (j := v + 1 + 1) hz.2
      have hP : Json.parseInt (lineRest b (v + 1)) = some (0, lineRest b (v + 1 + 1)) := by
        rw [hL1, Json.parseInt]
        simp only [isDigit_json, List.takeWhile_cons_of_pos (show isDigit 48 = true by decide), ht,
          List.dropWhile_cons_of_pos (show isDigit 48 = true by decide), hd]
        rfl
      rw [hP]
      have hnum : numEnd b v = v + 1 + 1 := by rw [hne]; simp [hz.1, hz.2]
      have hvv : (v + 1 + 1 == v) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro hx; have := congrArg USize.toNat hx; omega
      have hsub : v + 1 + 1 - v = 2 := by
        apply USize.toNat_inj.mp
        rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le]; omega), hstep1, hstep]
        simp; omega
      simp only [natRes, hnum, hvv, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      refine ⟨?_, ?_, ?_⟩
      · have h218 : (2 : USize) ≤ 18 := by rw [USize.le_iff_toNat_le]; simp
        simp only [readNatAt, hsub, h45, h218, BEq.rfl, Bool.and_self, ↓reduceIte]
      · rw [hL, hL1]; exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
      · rw [posOf_eq_iff (by rw [hL, hL1]; exact (List.suffix_cons _ _).trans (List.suffix_cons _ _))]
        rw [hL, hL1, hstep1, hstep]; simp; omega
    · have hnum : numEnd b v = v := by
        rw [hne]
        by_cases h48 : byteAt b (v + 1) = 48
        · have : isDigit (byteAt b (v + 1 + 1)) = true := by
            cases hdd : isDigit (byteAt b (v + 1 + 1))
            · exact absurd ⟨h48, hdd⟩ hz
            · rfl
          simp [h48, this]
        · simp [h48]
      have hspec : (Json.parseInt (lineRest b (v + 1))).bind
          (fun p => if p.1 = 0 then some (0, p.2) else none) = none := by
        cases hl : lineRest b (v + 1) with
        | nil => simp [Json.parseInt]
        | cons c t =>
          obtain ⟨_, hc, _, ht, _⟩ := lineRest_cons hl
          cases hdc : isDigit c with
          | false => rw [parseInt_nondigit t hdc]; rfl
          | true =>
            by_cases h48 : c = 48
            · subst h48
              have hd2 : isDigit (byteAt b (v + 1 + 1)) = true := by
                cases hdd : isDigit (byteAt b (v + 1 + 1))
                · exact absurd ⟨hc, hdd⟩ hz
                · rfl
              have h0 : byteAt b (v + 1 + 1) ≠ 0 := by intro h; rw [h] at hd2; revert hd2; decide
              have h10 : byteAt b (v + 1 + 1) ≠ 10 := by intro h; rw [h] at hd2; revert hd2; decide
              rw [ht, lineRest_of_byteAt h0 h10, Json.parseInt]
              simp [isDigit_json, List.takeWhile_cons_of_pos hdc, List.takeWhile_cons_of_pos hd2]
            · rw [Json.parseInt]
              simp only [isDigit_json, List.takeWhile_cons_of_pos hdc]
              split
              · rfl
              · simp only [Option.bind_some]
                have hge := foldl_digits_ge (t.takeWhile isDigit) (10 * 0 + (c.toNat - 0x30))
                have hc1 : 49 ≤ c.toNat := by
                  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdc
                  have := UInt8.le_iff_toNat_le.mp hdc.1
                  have : c.toNat ≠ 48 := fun h => h48 (UInt8.toNat_inj.mp h)
                  simp at *; omega
                have : Json.digitsValue (c :: t.takeWhile isDigit) ≠ 0 := by
                  unfold Json.digitsValue; rw [List.foldl_cons]; omega
                simp [this]
      simp [natRes, hnum, hspec, Agrees]
  · have hnum : numEnd b v = intEnd b v := by
      have : (byteAt b v == 45) = false := by simpa using h45
      simp only [numEnd, this, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i r hr
      obtain ⟨_, hc, _⟩ := lineRest_cons hr
      exact absurd hc h45
    have hI := intEnd_spec b v
    revert hI
    cases Json.parseInt (lineRest b v) with
    | none => intro hI; simp [natRes, hnum, hI, Agrees]
    | some p =>
      obtain ⟨n, r⟩ := p
      intro hI
      obtain ⟨hsuf, hpos, hlen, hval⟩ := hI
      have hne : (intEnd b v == v) = false := by
        have := lt_posOf hsuf hlen
        rw [← hpos] at this
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; rw [h] at this; exact USize.lt_irrefl v this
      simp only [natRes, hnum, hne, Bool.false_eq_true, ↓reduceIte, Agrees]
      exact ⟨hval h45, hsuf, hpos⟩

/-! ## Literals -/

theorem matchLit_eq (b : ByteArray) (i : USize) (lit : ByteArray) (k : USize) :
    matchLit b i lit k = (tailAt lit k).isPrefixOf (tailAt b i) := by
  fun_induction matchLit b i lit k with
  | case1 k i hk h ih =>
        rw [tailAt_of_lt hk, tailAt_of_lt h, List.isPrefixOf_cons_cons, ih, BEq.comm]
  | case2 k i hk h =>
        rw [tailAt_of_lt hk, tailAt_of_not_lt h]; rfl
  | case3 k i hk =>
        rw [tailAt_of_not_lt hk]; rfl

theorem isPrefixOf_takeWhile {f : UInt8 → Bool} :
    ∀ (p l : List UInt8), (∀ x ∈ p, f x = true) → p.isPrefixOf (l.takeWhile f) = p.isPrefixOf l
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: p, y :: l, h => by
    have hx := h x List.mem_cons_self
    by_cases hy : f y = true
    · rw [List.takeWhile_cons_of_pos hy, List.isPrefixOf_cons_cons, List.isPrefixOf_cons_cons,
        isPrefixOf_takeWhile p l (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    · rw [List.takeWhile_cons_of_neg hy, List.isPrefixOf_cons_cons]
      have : (x == y) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro hxy; subst hxy; exact hy hx
      simp [this]

/-- `matchLit` against a string literal without a newline is `isPrefixOf`
on the line. -/
theorem matchLit_lineRest (b : ByteArray) (i : USize) (s : String) (n : Nat)
    (hs : s.toByteArray.size = n) (hn : n < 2 ^ 32) (h10 : ∀ x ∈ lit s, (x != 10) = true) :
    matchLit b i s.toUTF8 0 = (lit s).isPrefixOf (lineRest b i) := by
  have hsz : s.toUTF8.size < USize.size := by
    rw [String.toUTF8_eq_toByteArray, hs]
    exact Nat.lt_of_lt_of_le hn USize.le_size
  rw [matchLit_eq, tailAt_zero_of_size_lt hsz, lineRest, isPrefixOf_takeWhile _ _ h10]
  rfl

theorem posOf_drop (b : ByteArray) (i k : USize) (hk : k.toNat ≤ (lineRest b i).length) :
    posOf b i ((lineRest b i).drop k.toNat) = i + k := by
  have hsuf : (lineRest b i).drop k.toNat <:+ lineRest b i := List.drop_suffix _ _
  have hlt := lineRest_add_lt b i k.toNat (by omega)
  refine ((posOf_eq_iff hsuf).mpr ?_).symm
  rw [USize.toNat_add, Nat.mod_eq_of_lt hlt]
  simp; omega

theorem lit_true : lit "true" = [116, 114, 117, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_false : lit "false" = [102, 97, 108, 115, 101] := by rw [lit_eq_toByteArray]; rfl

theorem valueSpec_bool (l : List UInt8) : valueSpec Json.bool? l =
    match l with
    | 116 :: r => (Json.literal [114, 117, 101] r).map (true, ·)
    | 102 :: r => (Json.literal [97, 108, 115, 101] r).map (false, ·)
    | _ => none := by
  unfold valueSpec
  rw [Json.parseValue.eq_def]
  match l with
  | [] => rfl
  | c :: r =>
    simp only
    by_cases h34 : c = 34
    · subst h34; simp [Json.bool?]; intros; subst_vars; rfl
    by_cases h91 : c = 91
    · subst h91; simp [Json.bool?]; intros; subst_vars; rfl
    by_cases h123 : c = 123
    · subst h123; simp [Json.bool?]; intros; subst_vars; rfl
    by_cases h110 : c = 110
    · subst h110; simp [Json.bool?]
    by_cases h116 : c = 116
    · subst h116; simp [Json.bool?]
      cases Json.literal [114, 117, 101] r <;> rfl
    by_cases h102 : c = 102
    · subst h102; simp [Json.bool?]
      cases Json.literal [97, 108, 115, 101] r <;> rfl
    simp only [beq_iff_eq, h34, h91, h123, h110, h116, h102, ↓reduceIte]
    split
    · rename_i heq; simp at heq; exact absurd heq.1 h116
    · rename_i heq; simp at heq; exact absurd heq.1 h102
    · cases Json.parseNumber (c :: r) with
      | none => rfl
      | some p => simp [Json.bool?]

theorem scanBool_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanBool b v) (valueSpec Json.bool? (lineRest b v)) := by
  rw [valueSpec_bool]
  unfold scanBool
  rw [matchLit_lineRest b v "true" 4 rfl (by decide) (by rw [lit_true]; decide),
    matchLit_lineRest b v "false" 5 rfl (by decide) (by rw [lit_false]; decide), lit_true, lit_false]
  have h4 : (4 : USize).toNat = 4 := by simp
  have h5 : (5 : USize).toNat = 5 := by simp
  cases hl : lineRest b v with
  | nil => simp [Agrees]
  | cons c r =>
    by_cases h116 : c = 116
    · subst h116
      simp only [List.isPrefixOf_cons_cons, BEq.rfl, Bool.true_and]
      by_cases ht : [114, 117, 101].isPrefixOf r = true
      · have hlen := (List.isPrefixOf_iff_prefix.mp ht).length_le
        simp only [ht, ↓reduceIte, Json.literal, Option.map_some, Agrees, List.length_cons,
          List.length_nil]
        simp only [List.length_cons, List.length_nil] at hlen
        have hd : r.drop 3 = (lineRest b v).drop (4 : USize).toNat := by rw [h4, hl]; rfl
        refine ⟨by trivial, ?_, ?_⟩
        · rw [hd, hl]; exact List.drop_suffix _ _
        · rw [hd, posOf_drop]; rw [h4, hl]; simp; omega
      · simp [ht, Json.literal, Agrees]
    by_cases h102 : c = 102
    · subst h102
      simp only [List.isPrefixOf_cons_cons, BEq.rfl, Bool.true_and]
      by_cases ht : [97, 108, 115, 101].isPrefixOf r = true
      · have hlen := (List.isPrefixOf_iff_prefix.mp ht).length_le
        simp only [ht, ↓reduceIte, Json.literal, Option.map_some, Agrees, List.length_cons,
          List.length_nil]
        simp only [List.length_cons, List.length_nil] at hlen
        have hd : r.drop 4 = (lineRest b v).drop (5 : USize).toNat := by rw [h5, hl]; rfl
        refine ⟨by trivial, ?_, ?_⟩
        · rw [hd, hl]; exact List.drop_suffix _ _
        · rw [hd, posOf_drop]; rw [h5, hl]; simp; omega
      · simp [ht, Json.literal, Agrees]
    have e1 : (116 == c) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => h116 h.symm
    have e2 : (102 == c) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => h102 h.symm
    simp only [List.isPrefixOf_cons_cons, e1, e2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i heq; simp at heq; exact absurd heq.1 h116
    · rename_i heq; simp at heq; exact absurd heq.1 h102
    · trivial

/-! ## Strings -/

/-! ### The string primitives -/

theorem hexVal_eq : Json.hexValue? = hexVal := by
  funext c
  revert c
  exact uint8_forall (by decide +kernel)

theorem shortEscape_eq : ∀ c : UInt8, Json.shortEscape? c = (escChar c).map Char.ofNat := by
  exact uint8_forall (by decide +kernel)

theorem hexVal_zero : hexVal 0 = none := by decide
theorem escChar_zero : escChar 0 = none := by decide

/-- A byte that is not `0` is inside the array: the tail steps there. -/
theorem step_of_byteAt {b : ByteArray} {p : USize} (h : byteAt b p ≠ 0) :
    tailAt b p = byteAt b p :: tailAt b (p + 1) ∧ (p + 1).toNat = p.toNat + 1 := by
  have hp := lt_of_byteAt h
  exact ⟨by rw [tailAt_of_lt hp, byteAt_of_lt hp], usizeStep b p hp⟩

theorem byteAt_ne_zero_of_hexVal {b : ByteArray} {p : USize} {a : Nat}
    (h : hexVal (byteAt b p) = some a) : byteAt b p ≠ 0 := by
  intro h0; rw [h0, hexVal_zero] at h; cases h

theorem json_hex4_eq (l : List UInt8) : Json.hex4 l =
    (do
      let a ← hexVal (l.headD 0)
      let c ← hexVal ((l.drop 1).headD 0)
      let d ← hexVal ((l.drop 2).headD 0)
      let e ← hexVal ((l.drop 3).headD 0)
      some (((a * 16 + c) * 16 + d) * 16 + e)) := by
  rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩
  all_goals simp only [Json.hex4, hexVal_eq, List.headD_nil, List.headD_cons, List.drop_nil,
    List.drop_succ_cons, List.drop_zero, hexVal_zero, Option.bind_eq_bind, Option.bind_none]
  all_goals first
    | rfl
    | (cases hexVal a <;> simp only [Option.bind_none, Option.bind_some] <;>
        cases hexVal c <;> simp only [Option.bind_none, Option.bind_some] <;>
        cases hexVal d <;> simp only [Option.bind_none, Option.bind_some] <;>
        try (cases hexVal e <;> rfl))

/-- `hex4` at `p` is JSON's four digits on the tail there; when they
are digits, the tail four bytes on is the rest. -/
theorem hex4_eq (b : ByteArray) (p : USize) :
    hex4 b p = Json.hex4 (tailAt b p) ∧
    ∀ u, hex4 b p = some u →
      tailAt b (p + 1 + 1 + 1 + 1) = (tailAt b p).drop 4 ∧
        (p + 1 + 1 + 1 + 1).toNat = p.toNat + 4 := by
  rw [json_hex4_eq]
  unfold hex4
  rw [← byteAt_eq]
  cases ha : hexVal (byteAt b p) with
  | none => simp
  | some a =>
    obtain ⟨h1, s1⟩ := step_of_byteAt (byteAt_ne_zero_of_hexVal ha)
    rw [h1]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [← byteAt_eq]
    cases hc : hexVal (byteAt b (p + 1)) with
    | none => simp
    | some c =>
      obtain ⟨h2, s2⟩ := step_of_byteAt (byteAt_ne_zero_of_hexVal hc)
      rw [h2]
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [← byteAt_eq]
      cases hd : hexVal (byteAt b (p + 1 + 1)) with
      | none => simp
      | some d =>
        obtain ⟨h3, s3⟩ := step_of_byteAt (byteAt_ne_zero_of_hexVal hd)
        rw [h3]
        simp only [List.drop_succ_cons, List.drop_zero]
        rw [← byteAt_eq]
        cases he : hexVal (byteAt b (p + 1 + 1 + 1)) with
        | none => simp
        | some e =>
          obtain ⟨h4, s4⟩ := step_of_byteAt (byteAt_ne_zero_of_hexVal he)
          rw [h4]
          simp only [Option.bind_eq_bind, Option.bind_some, List.drop_succ_cons, List.drop_zero,
            true_and]
          intro _ _
          first | exact ⟨rfl, by omega⟩ | omega

/-- The test for a second escape at `p` is JSON's on the tail, and when
it holds the tail two bytes on is the rest. -/
theorem uEsc_eq (b : ByteArray) (p : USize) :
    (byteAt b p == 92 && byteAt b (p + 1) == 117) = ((tailAt b p).take 2 == [92, 117]) ∧
    ((byteAt b p == 92 && byteAt b (p + 1) == 117) = true →
      tailAt b (p + 1 + 1) = (tailAt b p).drop 2 ∧ (p + 1 + 1).toNat = p.toNat + 2) := by
  by_cases h1 : byteAt b p = 92
  · obtain ⟨t1, s1⟩ := step_of_byteAt (by rw [h1]; decide)
    rw [t1, h1]
    by_cases h2 : byteAt b (p + 1) = 117
    · obtain ⟨t2, s2⟩ := step_of_byteAt (by rw [h2]; decide)
      rw [t2, h2]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      exact ⟨by decide, fun _ => ⟨trivial, by omega⟩⟩
    · have hf : (byteAt b (p + 1) == 117) = false := by simpa using h2
      simp only [beq_self_eq_true, hf, Bool.and_false, Bool.false_eq_true, false_implies,
        and_true]
      rw [byteAt_eq] at h2
      rcases ht : tailAt b (p + 1) with _ | ⟨x, t⟩
      · decide
      · rw [ht] at h2
        simp only [List.headD_cons] at h2
        simp [h2]
  · have hf : (byteAt b p == 92) = false := by simpa using h1
    simp only [hf, Bool.false_and, Bool.false_eq_true, false_implies, and_true]
    rw [byteAt_eq] at h1
    rcases ht : tailAt b p with _ | ⟨x, t⟩
    · decide
    · rw [ht] at h1
      simp only [List.headD_cons] at h1
      simp [h1]

/-- The end of the raw run at `j`: the `takeWhile`/`dropWhile` split of
the tail. -/
theorem runEnd_eq (b : ByteArray) (j : USize) :
    tailAt b (runEnd b j) = (tailAt b j).dropWhile (· != 92) ∧
    (runEnd b j).toNat = j.toNat + ((tailAt b j).takeWhile (· != 92)).length := by
  fun_induction runEnd b j with
  | case1 j h hc =>
    have hc' : b.uget j (usizeInBounds b j h) = 92 := by simpa using hc
    rw [tailAt_of_lt h, hc']
    simp
  | case2 j h hc ih =>
    have hc' : (b.uget j (usizeInBounds b j h) != 92) = true := by simpa using hc
    have hstep := usizeStep b j h
    rw [tailAt_of_lt h]
    simp only [List.dropWhile_cons, List.takeWhile_cons, hc', ↓reduceIte, List.length_cons]
    exact ⟨ih.1, by rw [ih.2]; omega⟩
  | case3 j h =>
    rw [tailAt_of_not_lt h]
    simp

theorem take_length_takeWhile (p : UInt8 → Bool) (l : List UInt8) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  calc l.take (l.takeWhile p).length
      = (l.takeWhile p ++ l.dropWhile p).take (l.takeWhile p).length := by rw [h]
    _ = l.takeWhile p := List.take_left

/-- The slice the scanner validates. -/
theorem extract_eq (b : ByteArray) (s e : USize) (hs : s.toNat ≤ e.toNat)
    (he : e.toNat ≤ (bytes b).length) :
    b.extract s.toNat e.toNat = ⟨⟨(tailAt b s).take (e.toNat - s.toNat)⟩⟩ := by
  apply ByteArray.ext
  apply Array.ext'
  rw [ByteArray.data_extract, Array.toList_extract]
  show (b.data.toList.drop s.toNat).take (e.toNat - s.toNat) = _
  simp only [length_bytes] at he
  simp only [tailAt, bytes, List.drop_take, List.take_take]
  congr 1
  omega

theorem map_append_map (acc s : String) (x : Option String) :
    (acc ++ ·) <$> ((s ++ ·) <$> x) = ((acc ++ s) ++ ·) <$> x := by
  cases x <;> simp [String.append_assoc]

theorem map_push (acc : String) (c : Char) (x : Option String) :
    (acc ++ ·) <$> ((String.singleton c ++ ·) <$> x) = (acc.push c ++ ·) <$> x := by
  rw [map_append_map, String.push_eq_append]

/-- **The escape decoder is JSON's**: from any position, `unescapeGo`
appends to `acc` what `Json.unescape` reads from the tail. -/
theorem unescapeGo_eq (b : ByteArray) (j : USize) (acc : String) :
    (unescapeGo b j acc).toOption = (acc ++ ·) <$> Json.unescape (tailAt b j) := by
  generalize hn : b.size - j.toNat = n
  induction n using Nat.strongRecOn generalizing j acc with
  | _ n ih =>
  have step : ∀ (j' : USize) (acc' : String), j.toNat < j'.toNat → j.toNat < b.size →
      (unescapeGo b j' acc').toOption = (acc' ++ ·) <$> Json.unescape (tailAt b j') :=
    fun j' acc' hj hjb => ih (b.size - j'.toNat) (by omega) j' acc' rfl
  rw [unescapeGo]
  by_cases h : j < b.usize
  case neg =>
    simp only [h, ↓reduceDIte]
    rw [tailAt_of_not_lt h, Json.unescape.eq_def]
    simp [Except.toOption]
  simp only [h, ↓reduceDIte]
  have hT := tailAt_of_lt h
  have hjb := usizeInBounds b j h
  have hstep := usizeStep b j h
  by_cases hc : b.uget j (usizeInBounds b j h) = 92
  · -- an escape
    rw [hT, Json.unescape.eq_def]
    simp only [hc, beq_self_eq_true, ↓reduceIte]
    by_cases hd0 : byteAt b (j + 1) = 0
    · rw [hd0]
      have h0 := hd0
      rw [byteAt_eq] at h0
      rcases ht : tailAt b (j + 1) with _ | ⟨d, t⟩
      · simp [escChar_zero, Except.toOption]
      · rw [ht] at h0
        simp only [List.headD_cons] at h0
        subst h0
        simp [escChar_zero, shortEscape_eq, Except.toOption]
    obtain ⟨t1, s1⟩ := step_of_byteAt hd0
    rw [t1]
    simp only
    by_cases hu : byteAt b (j + 1) = 117
    · rw [hu]
      simp only [beq_self_eq_true, ↓reduceIte]
      obtain ⟨hx, hr⟩ := hex4_eq b (j + 1 + 1)
      rw [hx]
      cases hn4 : Json.hex4 (tailAt b (j + 1 + 1)) with
      | none => rfl
      | some u =>
        obtain ⟨r6, s6⟩ := hr u (hx.trans hn4)
        simp only
        by_cases hok : (decide (u < 55296) || decide (57344 ≤ u)) = true
        · rw [ite_eq_left hok, ite_eq_left hok,
            dite_eq_left (show j < j + 1 + 1 + 1 + 1 + 1 + 1 from
              USize.lt_iff_toNat_lt.mpr (by omega)),
            step _ _ (by omega) (by omega), r6, map_push]
        · rw [ite_eq_right hok, ite_eq_right hok]
          by_cases hhi : 56320 ≤ u
          · rw [ite_eq_left hhi, ite_eq_left hhi]; rfl
          rw [ite_eq_right hhi, ite_eq_right hhi]
          obtain ⟨ht, hr2⟩ := uEsc_eq b (j + 1 + 1 + 1 + 1 + 1 + 1)
          rw [ht, r6]
          by_cases hp : (List.take 2 ((tailAt b (j + 1 + 1)).drop 4) == [92, 117]) = true
          · obtain ⟨r8, s8⟩ := hr2 (ht.trans (by rw [r6]; exact hp))
            rw [ite_eq_left hp, ite_eq_left hp]
            obtain ⟨hx2, hr3⟩ := hex4_eq b (j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
            have e8 : tailAt b (j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
                (tailAt b (j + 1 + 1)).drop 6 := by
              rw [r8, r6, List.drop_drop]
            rw [hx2, e8]
            cases hn5 : Json.hex4 ((tailAt b (j + 1 + 1)).drop 6) with
            | none => rfl
            | some u2 =>
              obtain ⟨r12, s12⟩ := hr3 u2 (hx2.trans (by rw [e8]; exact hn5))
              simp only
              by_cases hlo : (decide (56320 ≤ u2) && decide (u2 < 57344)) = true
              · rw [ite_eq_left hlo, ite_eq_left hlo,
                  dite_eq_left (show j < j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from
                    USize.lt_iff_toNat_lt.mpr (by omega)),
                  step _ _ (by omega) (by omega), r12, e8, List.drop_drop, map_push]
              · rw [ite_eq_right hlo, ite_eq_right hlo]; rfl
          · rw [ite_eq_right hp, ite_eq_right hp]; rfl
    · have hu' : (byteAt b (j + 1) == 117) = false := by simpa using hu
      rw [hu']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [shortEscape_eq]
      cases he : escChar (byteAt b (j + 1)) with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        rw [dite_eq_left (show j < j + 1 + 1 from USize.lt_iff_toNat_lt.mpr (by omega)),
          step _ _ (by omega) (by omega), map_push]
  · -- a raw run
    rw [hT, Json.unescape.eq_def]
    have hc' : (b.uget j (usizeInBounds b j h) == 92) = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    have hcne : (b.uget j (usizeInBounds b j h) != 92) = true := by simpa using hc
    obtain ⟨rd, rn⟩ := runEnd_eq b (j + 1)
    have hle : ((tailAt b (j + 1)).takeWhile (· != 92)).length ≤ (tailAt b (j + 1)).length :=
      (List.takeWhile_prefix (p := (· != 92)) (l := tailAt b (j + 1))).length_le
    have hlen := length_tailAt b (j + 1)
    have hbl := toNat_usize_le b
    have hub := USize.lt_iff_toNat_lt.mp h
    have hk : (runEnd b (j + 1)).toNat ≤ (bytes b).length := by
      simp only [length_bytes]; omega
    rw [extract_eq b j _ (by omega) hk]
    have htw : (tailAt b j).take ((runEnd b (j + 1)).toNat - j.toNat) =
        b.uget j (usizeInBounds b j h) :: (tailAt b (j + 1)).takeWhile (· != 92) := by
      rw [hT, rn, show (j + 1).toNat + ((tailAt b (j + 1)).takeWhile (· != 92)).length - j.toNat
          = ((tailAt b (j + 1)).takeWhile (· != 92)).length + 1 by omega,
        List.take_succ_cons, take_length_takeWhile]
    rw [htw]
    simp only [List.takeWhile_cons, List.dropWhile_cons, hcne, ↓reduceIte]
    cases hf : String.fromUTF8?
        ⟨⟨b.uget j (usizeInBounds b j h) :: (tailAt b (j + 1)).takeWhile (· != 92)⟩⟩ with
    | none => rfl
    | some s =>
      simp only
      rw [dite_eq_left (show j < runEnd b (j + 1) from USize.lt_iff_toNat_lt.mpr (by omega)),
        step _ _ (by omega) (by omega), rd, map_append_map]

theorem strClose_eq (b : ByteArray) (j : USize) :
    strClose b j = match Json.strBody (tailAt b j) with
      | none => 0
      | some (body, _) => (j.toNat + body.length).toUSize := by
  fun_induction strClose b j with
  | case1 j h c hc =>
    have hc' : (b.uget j (usizeInBounds b j h) == 34) = true := hc
    rw [tailAt_of_lt h, Json.strBody.eq_def]
    simp only [hc', ↓reduceIte, List.length_nil, Nat.add_zero]
    exact USize.ofNat_toNat.symm
  | case2 j h c hc hb h2 hd =>
    have hc' : ¬ (b.uget j (usizeInBounds b j h) == 34) = true := hc
    have hb' : (b.uget j (usizeInBounds b j h) == 92) = true := hb
    have hd' : b.uget (j + 1) (usizeInBounds b (j + 1) h2) < 32 := hd
    rw [tailAt_of_lt h, tailAt_of_lt h2, Json.strBody.eq_def]
    simp only [hc', hb', hd', ↓reduceIte, Bool.false_eq_true]
  | case3 j h c hc hb h2 hd ih =>
    have hc' : ¬ (b.uget j (usizeInBounds b j h) == 34) = true := hc
    have hb' : (b.uget j (usizeInBounds b j h) == 92) = true := hb
    have hd' : ¬ b.uget (j + 1) (usizeInBounds b (j + 1) h2) < 32 := hd
    have hstep := usizeStep b j h
    have hstep2 := usizeStep b (j + 1) h2
    rw [tailAt_of_lt h, tailAt_of_lt h2, Json.strBody.eq_def]
    simp only [hc', hb', hd', ↓reduceIte, Bool.false_eq_true]
    cases hs : Json.strBody (tailAt b (j + 1 + 1)) with
    | none => rw [ih, hs]; simp only [Option.map_none]
    | some p =>
      obtain ⟨body, r⟩ := p
      rw [ih, hs]
      simp only [Option.map_some, List.length_cons]
      congr 1
      omega
  | case4 j h c hc hb h2 =>
    have hc' : ¬ (b.uget j (usizeInBounds b j h) == 34) = true := hc
    have hb' : (b.uget j (usizeInBounds b j h) == 92) = true := hb
    rw [tailAt_of_lt h, tailAt_of_not_lt h2, Json.strBody.eq_def]
    simp only [hc', hb', ↓reduceIte, Bool.false_eq_true]
  | case5 j h c hc hb hlt =>
    have hc' : ¬ (b.uget j (usizeInBounds b j h) == 34) = true := hc
    have hb' : ¬ (b.uget j (usizeInBounds b j h) == 92) = true := hb
    have hlt' : b.uget j (usizeInBounds b j h) < 32 := hlt
    rw [tailAt_of_lt h, Json.strBody.eq_def]
    simp only [hc', hb', hlt', ↓reduceIte, Bool.false_eq_true]
  | case6 j h c hc hb hlt ih =>
    have hc' : ¬ (b.uget j (usizeInBounds b j h) == 34) = true := hc
    have hb' : ¬ (b.uget j (usizeInBounds b j h) == 92) = true := hb
    have hlt' : ¬ b.uget j (usizeInBounds b j h) < 32 := hlt
    have hstep := usizeStep b j h
    rw [tailAt_of_lt h, Json.strBody.eq_def]
    simp only [hc', hb', hlt', ↓reduceIte, Bool.false_eq_true]
    cases hs : Json.strBody (tailAt b (j + 1)) with
    | none => rw [ih, hs]; simp only [Option.map_none]
    | some p =>
      obtain ⟨body, r⟩ := p
      rw [ih, hs]
      simp only [Option.map_some, List.length_cons]
      congr 1
      omega
  | case7 j h =>
    rw [tailAt_of_not_lt h, Json.strBody.eq_def]

theorem hasEscape_eq (b : ByteArray) (j e : USize) :
    hasEscape b j e = ((tailAt b j).take (e.toNat - j.toNat)).contains 92 := by
  fun_induction hasEscape b j e with
  | case1 j h hje hc =>
    have hc' : b.uget j (usizeInBounds b j h) = 92 := by simpa using hc
    have hlt : j.toNat < e.toNat := USize.lt_iff_toNat_lt.mp hje
    have hs : e.toNat - j.toNat = (e.toNat - j.toNat - 1) + 1 := by omega
    rw [tailAt_of_lt h, hs, List.take_succ_cons, hc']
    simp
  | case2 j h hje hc ih =>
    have hc' : ¬ b.uget j (usizeInBounds b j h) = 92 := by simpa using hc
    have hstep := usizeStep b j h
    have hlt : j.toNat < e.toNat := USize.lt_iff_toNat_lt.mp hje
    have hs : e.toNat - j.toNat = (e.toNat - (j + 1).toNat) + 1 := by omega
    rw [tailAt_of_lt h, hs, List.take_succ_cons, ih]
    simp [Ne.symm hc']
  | case3 j h hje =>
    have : e.toNat ≤ j.toNat := Nat.le_of_not_lt fun h' => hje (USize.lt_iff_toNat_lt.mpr h')
    have : e.toNat - j.toNat = 0 := by omega
    rw [this]
    simp
  | case4 j h =>
    rw [tailAt_of_not_lt h]
    simp

/-- The string body on the line is the one on the tail: a body never
holds a newline, so the line's end only cuts the rest. -/
theorem strBody_takeWhile (l : List UInt8) :
    Json.strBody (l.takeWhile (· != 10)) =
      (Json.strBody l).map fun p => (p.1, p.2.takeWhile (· != 10)) := by
  fun_induction Json.strBody l with
  | case1 => rfl
  | case2 c l hc =>
    have : c = 34 := by simpa using hc
    subst this
    rw [List.takeWhile_cons_of_pos (by decide), Json.strBody.eq_def]
    simp
  | case3 c hc hb =>
    have : c = 92 := by simpa using hb
    subst this
    rw [List.takeWhile_cons_of_pos (by decide), Json.strBody.eq_def]
    simp
  | case4 c hc hb d l' hd =>
    have : c = 92 := by simpa using hb
    subst this
    rw [List.takeWhile_cons_of_pos (by decide), Json.strBody.eq_def]
    by_cases h10 : d = 10
    · subst h10; simp
    · rw [List.takeWhile_cons_of_pos (by simpa using h10)]
      simp [hd]
  | case5 c hc hb d l' hd ih =>
    have : c = 92 := by simpa using hb
    subst this
    have h10 : (d != 10) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hd (by decide)
    rw [List.takeWhile_cons_of_pos (by decide), List.takeWhile_cons_of_pos (p := fun x => x != 10) h10,
      Json.strBody.eq_def]
    simp only [BEq.rfl, ↓reduceIte, hd, ih]
    cases Json.strBody l' <;> simp
  | case6 c l hc hb hlt =>
    by_cases h10 : c = 10
    · subst h10; simp [Json.strBody]
    · rw [List.takeWhile_cons_of_pos (by simpa using h10), Json.strBody.eq_def]
      simp [hc, hb, hlt]
  | case7 c l hc hb hlt ih =>
    have h10 : (c != 10) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hlt (by decide)
    rw [List.takeWhile_cons_of_pos (p := fun x => x != 10) h10, Json.strBody.eq_def]
    simp only [hc, hb, hlt, ↓reduceIte, Bool.false_eq_true, ih]
    cases Json.strBody l <;> simp

theorem tailAt_add {b : ByteArray} {j k : USize} {m : Nat} (h : k.toNat = j.toNat + m) :
    tailAt b k = (tailAt b j).drop m := by
  unfold tailAt; rw [List.drop_drop, h, Nat.add_comm]

theorem unescape_noesc {body : List UInt8} (h : ∀ x ∈ body, x ≠ 92) :
    Json.unescape body = String.fromUTF8? ⟨⟨body⟩⟩ := by
  cases body with
  | nil => rw [Json.unescape.eq_def]; rfl
  | cons c t =>
    have := Json.unescape_run (p := c :: t) (t := []) (by simp) h (by simp)
    rw [List.append_nil] at this
    rw [this]
    rw [Json.unescape.eq_def]
    cases String.fromUTF8? ⟨⟨c :: t⟩⟩ <;> simp

/-- A string's text, read from its opening quote. -/
def strSpec (l : List UInt8) : Option (String × List UInt8) :=
  match l with
  | 0x22 :: t => Json.parseStringRest t
  | _ => none

theorem scanString_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanString b v) (strSpec (lineRest b v)) := by
  unfold scanString
  by_cases h34 : byteAt b v = 34
  · have hv := lt_of_byteAt (b := b) (j := v) (by rw [h34]; decide)
    have hstep := usizeStep b v hv
    have hL : lineRest b v = 34 :: lineRest b (v + 1) := by
      rw [lineRest_of_byteAt (by rw [h34]; decide) (by rw [h34]; decide), h34]
    have hb34 : (byteAt b v != 34) = false := by simp [h34]
    simp only [hb34, Bool.false_eq_true, ↓reduceIte]
    rw [hL]
    simp only [strSpec, Json.parseStringRest]
    have hTW : lineRest b (v + 1) = (tailAt b (v + 1)).takeWhile (· != 10) := rfl
    have hsc := strClose_eq b (v + 1)
    have hbl := USize.toNat_lt_size b.usize
    have hib : v.toNat < b.usize.toNat := USize.lt_iff_toNat_lt.mp hv
    have hlenT := length_tailAt b (v + 1)
    cases hb : Json.strBody (tailAt b (v + 1)) with
    | none =>
      simp only [hb] at hsc
      have : Json.strBody (lineRest b (v + 1)) = none := by
        rw [hTW, strBody_takeWhile, hb]; rfl
      simp only [hsc, BEq.rfl, ↓reduceIte, this, Agrees]
    | some pr =>
      obtain ⟨body, rest⟩ := pr
      simp only [hb] at hsc
      have hLb : Json.strBody (lineRest b (v + 1)) = some (body, rest.takeWhile (· != 10)) := by
        rw [hTW, strBody_takeWhile, hb]; rfl
      have happ := (Json.strBody_sound hb).1
      have happL := (Json.strBody_sound hLb).1
      have hlen2 : (tailAt b (v + 1)).length = body.length + 1 + rest.length := by
        rw [happ]; simp only [List.length_append, List.length_cons]; omega
      have hEnat : (strClose b (v + 1)).toNat = v.toNat + 1 + body.length := by
        rw [hsc, toNat_toUSize (by omega)]; omega
      have hElt : (strClose b (v + 1)) < b.usize := by
        rw [USize.lt_iff_toNat_lt, hEnat]; omega
      have hEstep := usizeStep b (strClose b (v + 1)) hElt
      have hEne0' : strClose b (v + 1) ≠ 0 := by
        intro hx
        have hz := congrArg USize.toNat hx
        rw [hEnat] at hz
        have h0 : (0 : USize).toNat = 0 := by simp
        omega
      have hEne0 : (strClose b (v + 1) == 0) = false := by simp [hEne0']
      have htake : (tailAt b (v + 1)).take ((strClose b (v + 1)).toNat - (v + 1).toNat)
          = body := by
        rw [hEnat, happ, show v.toNat + 1 + body.length - (v + 1).toNat = body.length by omega,
          List.take_left]
      have hesc : hasEscape b (v + 1) (strClose b (v + 1)) = body.contains 92 := by
        rw [hasEscape_eq, htake]
      have hex : b.extract (v + 1).toNat (strClose b (v + 1)).toNat = ⟨⟨body⟩⟩ := by
        rw [extract_eq b (v + 1) _ (by omega) (by simp only [length_bytes]; omega), htake]
      have hsuf : rest.takeWhile (· != 10) <:+ 34 :: lineRest b (v + 1) := by
        rw [happL]
        exact ((List.suffix_cons 34 _).trans (List.suffix_append body _)).trans (List.suffix_cons 34 _)
      have hpos : strClose b (v + 1) + 1 = posOf b v (rest.takeWhile (· != 10)) := by
        rw [posOf_eq_iff (hL ▸ hsuf), hL, happL, hEstep, hEnat]
        simp; omega
      simp only [hEne0, Bool.false_eq_true, ↓reduceIte, hesc, hex, hLb]
      by_cases hcon : body.contains 92 = true
      · simp only [hcon, ↓reduceIte]
        have hsz : (⟨⟨body⟩⟩ : ByteArray).size < USize.size := by
          show body.length < USize.size
          omega
        have hu := unescapeGo_eq ⟨⟨body⟩⟩ 0 ""
        rw [tailAt_zero_of_size_lt hsz] at hu
        change _ = ("" ++ ·) <$> Json.unescape body at hu
        cases hg : unescapeGo ⟨⟨body⟩⟩ 0 "" with
        | error t =>
          rw [hg] at hu
          cases hj : Json.unescape body with
          | none => simp [Agrees]
          | some s => rw [hj] at hu; simp [Except.toOption] at hu
        | ok s =>
          rw [hg] at hu
          cases hj : Json.unescape body with
          | none => rw [hj] at hu; simp [Except.toOption] at hu
          | some s' =>
            rw [hj] at hu
            simp [Except.toOption] at hu
            simp only [Option.map_some, Agrees]
            exact ⟨hu, hL ▸ hsuf, hpos⟩
      · simp only [hcon, Bool.false_eq_true, ↓reduceIte]
        rw [unescape_noesc (fun x hx h => hcon (by simp; exact h ▸ hx))]
        cases hf : String.fromUTF8? (⟨⟨body⟩⟩ : ByteArray) with
        | none => simp [Agrees]
        | some s => exact ⟨rfl, hL ▸ hsuf, hpos⟩
  · have hb34 : (byteAt b v != 34) = true := by simpa using h34
    simp only [hb34, ↓reduceIte]
    cases hl : lineRest b v with
    | nil => simp [strSpec, Agrees]
    | cons c t =>
      obtain ⟨_, hc, _⟩ := lineRest_cons hl
      have : c ≠ 34 := hc ▸ h34
      simp only [strSpec]
      split
      · rename_i heq; simp at heq; exact absurd heq.1 this
      · trivial

/-- A decoder that reads only strings: the value is the string's. -/
theorem valueSpec_ofStr (D : Json → Option α) (hD : ∀ j, (∀ s, j ≠ .str s) → D j = none)
    (l : List UInt8) :
    valueSpec D l = (strSpec l).bind fun p => (D (.str p.1)).map (·, p.2) := by
  unfold valueSpec
  rw [Json.parseValue.eq_def]
  match l with
  | [] => rfl
  | c :: r =>
    simp only
    by_cases h34 : c = 34
    · subst h34
      simp only [BEq.rfl, ↓reduceIte, strSpec]
      cases Json.parseStringRest r <;> rfl
    have hs : strSpec (c :: r) = none := by
      simp only [strSpec]; split
      · rename_i heq; simp at heq; exact absurd heq.1 h34
      · rfl
    rw [hs, Option.bind_none]
    have h34' : (c == 34) = false := by simpa using h34
    simp only [h34', Bool.false_eq_true, ↓reduceIte]
    split
    · cases Json.parseArrayRest r with
      | none => rfl
      | some p => simp; exact hD _ (fun _ h => Json.noConfusion h)
    split
    · cases Json.parseObjectRest r with
      | none => rfl
      | some p => simp; exact hD _ (fun _ h => Json.noConfusion h)
    split
    · cases Json.literal [117, 108, 108] r with
      | none => rfl
      | some p => simp; exact hD _ (fun _ h => Json.noConfusion h)
    split
    · cases Json.literal [114, 117, 101] r with
      | none => rfl
      | some p => simp; exact hD _ (fun _ h => Json.noConfusion h)
    split
    · cases Json.literal [97, 108, 115, 101] r with
      | none => rfl
      | some p => simp; exact hD _ (fun _ h => Json.noConfusion h)
    cases Json.parseNumber (c :: r) with
    | none => rfl
    | some p => simp; exact hD _ (fun _ h => Json.noConfusion h)

theorem valueSpec_str (l : List UInt8) : valueSpec Json.str? l = strSpec l := by
  rw [valueSpec_ofStr Json.str? (fun j hj => by cases j <;> first | rfl | exact absurd rfl (hj _))]
  cases strSpec l <;> rfl

/-! ## Quoted decimals -/

theorem isDigit_bounds {d : UInt8} (h : isDigit d = true) : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨UInt8.le_iff_toNat_le.mp h.1, UInt8.le_iff_toNat_le.mp h.2⟩

theorem strBody_digits (r : List UInt8) :
    ∀ ds : List UInt8, (∀ d ∈ ds, isDigit d = true) → Json.strBody (ds ++ 34 :: r) = some (ds, r)
  | [], _ => by rw [List.nil_append, Json.strBody.eq_def]; simp
  | d :: ds, h => by
    have hd := isDigit_bounds (h d List.mem_cons_self)
    have h1 : (d == 34) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro hx; subst hx; simp at hd
    have h2 : (d == 92) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro hx; subst hx; simp at hd
    have h3 : ¬ d < 32 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
    rw [List.cons_append, Json.strBody.eq_def]
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
      strBody_digits r ds (fun x hx => h x (List.mem_cons_of_mem _ hx)), Option.map_some]

theorem utf8_digit : ∀ d : UInt8, isDigit d = true →
    String.utf8EncodeChar (Char.ofNat d.toNat) = [d] := by
  exact uint8_forall (by decide +kernel)

theorem flatMap_digits : ∀ {ds : List UInt8}, (∀ d ∈ ds, isDigit d = true) →
    (ds.map fun d => Char.ofNat d.toNat).flatMap String.utf8EncodeChar = ds
  | [], _ => rfl
  | d :: ds, h => by
    rw [List.map_cons, List.flatMap_cons, utf8_digit d (h d List.mem_cons_self),
      flatMap_digits (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem fromUTF8_digits {ds : List UInt8} (h : ∀ d ∈ ds, isDigit d = true) :
    String.fromUTF8? ⟨⟨ds⟩⟩ = some (String.ofList (ds.map fun d => Char.ofNat d.toNat)) := by
  conv => lhs; rw [← flatMap_digits h]
  exact Json.fromUTF8_flatMap _

theorem foldl_congr_mem {f g : Nat → UInt8 → Nat} {S : List UInt8}
    (h : ∀ a d, d ∈ S → f a d = g a d) :
    ∀ ds : List UInt8, (∀ d ∈ ds, d ∈ S) → ∀ a, ds.foldl f a = ds.foldl g a
  | [], _, _ => rfl
  | d :: ds, hS, a => by
    rw [List.foldl_cons, List.foldl_cons, h a d (hS d List.mem_cons_self),
      foldl_congr_mem h ds (fun x hx => hS x (List.mem_cons_of_mem _ hx))]

theorem decimalValue_digits {ds : List UInt8} (hne : ds ≠ []) (h : ∀ d ∈ ds, isDigit d = true) :
    decimalValue? (String.ofList (ds.map fun d => Char.ofNat d.toNat)) =
      some (Json.digitsValue ds) := by
  have hc : ∀ d ∈ ds, (Char.ofNat d.toNat).toNat = d.toNat := by
    intro d hd
    have := isDigit_bounds (h d hd)
    apply Json.charOfNat_toNat
    simp [Nat.isValidChar]; omega
  unfold decimalValue?
  have hall : (String.ofList (ds.map fun d => Char.ofNat d.toNat)).all Char.isDigit = true := by
    rw [String.all_bool_eq, String.toList_ofList, List.all_eq_true]
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    have := isDigit_bounds (h d hd)
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]
    have hv : (Char.ofNat d.toNat).val.toNat = d.toNat := hc d hd
    constructor
    · show '0'.val ≤ _
      rw [UInt32.le_iff_toNat_le, hv]; simp; omega
    · rw [UInt32.le_iff_toNat_le, hv]; simp; omega
  have hemp : (String.ofList (ds.map fun d => Char.ofNat d.toNat)).isEmpty = false := by
    rw [String.isEmpty_eq_false_iff]
    intro he
    have := congrArg String.toList he
    rw [String.toList_ofList] at this
    simp at this
    exact hne this
  simp only [hemp, hall, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
    String.foldl_eq_foldl_toList, String.toList_ofList, List.foldl_map, Json.digitsValue]
  exact foldl_congr_mem (fun a d hd => by rw [hc d hd]) ds (fun x hx => hx) 0

theorem Agrees.err_none {b : ByteArray} {v : USize} {e : ScanErr}
    {spec : Option (α × List UInt8)} (h : Agrees b v (.err e : ScanRes α) spec) : spec = none := by
  cases spec with
  | none => rfl
  | some _ => exact absurd h id

theorem natVal_ofStr : ∀ j : Json, (∀ s, j ≠ .str s) → Json.natVal? j = none := by
  intro j hj; cases j <;> first | rfl | exact absurd rfl (hj _)

theorem scanQuotedNat_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanQuotedNat b v) (valueSpec Json.natVal? (lineRest b v)) := by
  rw [valueSpec_ofStr Json.natVal? natVal_ofStr]
  have hS := scanString_agrees b v
  unfold scanQuotedNat
  by_cases h34 : byteAt b v = 34
  · have hb34 : (byteAt b v != 34) = false := by simp [h34]
    simp only [hb34, Bool.false_eq_true, ↓reduceIte]
    by_cases hfast : (skipDigits b (v + 1) != v + 1 && byteAt b (skipDigits b (v + 1)) == 34) = true
    · simp only [hfast, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hfast
      obtain ⟨hne, he34⟩ := hfast
      have hv := lt_of_byteAt (b := b) (j := v) (by rw [h34]; decide)
      have hstep := usizeStep b v hv
      have hL : lineRest b v = 34 :: lineRest b (v + 1) := by
        rw [lineRest_of_byteAt (by rw [h34]; decide) (by rw [h34]; decide), h34]
      generalize hE : skipDigits b (v + 1) = e at hne he34
      have hsd := skipDigits_toNat b (v + 1)
      rw [hE] at hsd
      generalize hds : (tailAt b (v + 1)).takeWhile isDigit = ds at hsd
      have hdig : ∀ d ∈ ds, isDigit d = true := by
        rw [← hds]; intro d hd; exact List.all_eq_true.mp List.all_takeWhile d hd
      have hdsne : ds ≠ [] := by
        intro h; rw [h] at hsd; exact hne (USize.toNat_inj.mp (by simpa using hsd))
      have he := lt_of_byteAt (b := b) (j := e) (by rw [he34]; decide)
      have hestep := usizeStep b e he
      have hTe : tailAt b e = (tailAt b (v + 1)).drop ds.length := tailAt_add (by omega)
      have hT : tailAt b (v + 1) = ds ++ tailAt b e := by
        rw [hTe]
        conv => rhs; lhs; rw [← hds, ← take_length_takeWhile, hds]
        exact (List.take_append_drop _ _).symm
      have hLv1 : lineRest b (v + 1) = ds ++ 34 :: lineRest b (e + 1) := by
        have h1 : lineRest b (v + 1) = ds ++ lineRest b e := by
          unfold lineRest
          rw [hT, List.takeWhile_append_of_pos]
          intro d hd
          have := isDigit_bounds (hdig d hd)
          simp only [bne_iff_ne, ne_eq]; intro hx; subst hx; simp at this
        rw [h1, lineRest_of_byteAt (by rw [he34]; decide) (by rw [he34]; decide), he34]
      have hd0 : byteAt b (v + 1) ≠ 45 := by
        rw [byteAt_eq, hT]
        cases ds with
        | nil => exact absurd rfl hdsne
        | cons d ds' =>
          have := isDigit_bounds (hdig d List.mem_cons_self)
          simp only [List.cons_append, List.headD_cons]
          intro hx; subst hx; simp at this
      have hval := readNatAt_digits b (v + 1) hd0
      rw [hE, hds] at hval
      rw [hL, hLv1]
      simp only [strSpec, Json.parseStringRest, strBody_digits _ ds hdig,
        unescape_noesc (fun x hx h => by
          have := isDigit_bounds (hdig x hx); subst h; simp at this),
        fromUTF8_digits hdig, Option.map_some, Option.bind_some, Json.natVal?, decimalValue_spec,
        decimalValue_digits hdsne hdig, Agrees]
      have hsuf : lineRest b (e + 1) <:+ lineRest b v := by
        rw [hL, hLv1]
        exact (List.suffix_cons _ _).trans ((List.suffix_append _ _).trans (List.suffix_cons _ _))
      refine ⟨hval, hsuf, ?_⟩
      rw [posOf_eq_iff hsuf, hestep, hsd, hstep, hL, hLv1]
      simp; omega
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      revert hS
      cases scanString b v with
      | err e => intro hS; rw [hS.err_none]; trivial
      | ok s e =>
        intro hS
        cases hsp : strSpec (lineRest b v) with
        | none => rw [hsp] at hS; exact absurd hS id
        | some p =>
          obtain ⟨y, r⟩ := p
          rw [hsp] at hS
          obtain ⟨rfl, hr, rfl⟩ := hS
          simp only [Option.bind_some, Json.natVal?, decimalValue_spec]
          cases decimalValue? s with
          | none => trivial
          | some n => exact ⟨rfl, hr, rfl⟩
  · have hb34 : (byteAt b v != 34) = true := by simpa using h34
    have hsn : scanString b v = .err ⟨v.toNat, .expectedString⟩ := by
      simp only [scanString, hb34, ↓reduceIte]
    rw [hsn] at hS
    rw [hS.err_none]
    simp only [hb34, ↓reduceIte, Option.bind_none]
    trivial

/-! ## Byte array literals -/

/-- `Spec.hexBytes?` on bytes, with the scanner's digit reader. -/
def hexBytesB : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | hi :: lo :: cs => do
    let h ← hexDigitValue? hi
    let l ← hexDigitValue? lo
    let bs ← hexBytesB cs
    return UInt8.ofNat (16 * h + l) :: bs

theorem hexBytesB_head_none {x : UInt8} (hx : hexDigitValue? x = none) (t : List UInt8) :
    hexBytesB (x :: t) = none := by
  cases t <;> simp [hexBytesB, hx]

theorem hexBytesB_second_none (x : UInt8) {y : UInt8} (hy : hexDigitValue? y = none)
    (t : List UInt8) : hexBytesB (x :: y :: t) = none := by
  simp only [hexBytesB, hy]; cases hexDigitValue? x <;> rfl

theorem digit_high {x : UInt8} (h : 0x80 ≤ x) : hexDigitValue? x = none := by
  rw [UInt8.le_iff_toNat_le] at h
  unfold hexDigitValue?
  simp [UInt8.le_iff_toNat_le] at h ⊢
  have h1 : ¬ (48 ≤ x.toNat ∧ x.toNat ≤ 57) := by omega
  have h2 : ¬ (97 ≤ x.toNat ∧ x.toNat ≤ 102) := by omega
  simp only [h1, h2, ite_false]

theorem hexDigit_high {c : Char} (h : 0x80 ≤ c.toNat) : Spec.hexDigit? c = none := by
  have h' : 0x80 ≤ c.val.toNat := h
  unfold Spec.hexDigit?
  simp only [Char.le_def, UInt32.le_iff_toNat_le]
  simp at h' ⊢
  have h1 : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by omega
  have h2 : ¬ (97 ≤ c.toNat ∧ c.toNat ≤ 102) := by omega
  simp only [h1, h2, ite_false]

theorem digit_ascii {c : Char} (h : c.toNat < 0x80) :
    hexDigitValue? c.val.toUInt8 = Spec.hexDigit? c := by
  have h' : c.val.toNat < 0x80 := h
  show _ = Spec.hexDigit? c
  unfold hexDigitValue? Spec.hexDigit?
  simp only [Char.le_def, UInt32.le_iff_toNat_le, UInt8.le_iff_toNat_le]
  have e : c.val.toUInt8.toNat = c.toNat := by
    show c.val.toNat % 2 ^ 8 = c.val.toNat; omega
  simp only [Char.toUInt8_val] at e
  simp at h' ⊢
  simp only [e, decide_eq_true_eq]
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · have hs : (c.toUInt8 - 48).toNat = c.toNat - 48 := by
      rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, e]; simp; omega), e]; rfl
    simp only [h1, and_self, ite_true, hs]
  · simp only [h1, ite_false]
    by_cases h2 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
    · have hs : (c.toUInt8 - 87).toNat = c.toNat - 97 + 10 := by
        rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, e]; simp; omega), e]
        simp; omega
      simp only [h2, and_self, ite_true, hs]
    · simp only [h2, ite_false]

/-- The first byte of a character outside ASCII is no digit. -/
theorem utf8EncodeChar_high {c : Char} (h : 0x80 ≤ c.toNat) :
    ∃ x t, String.utf8EncodeChar c = x :: t ∧ hexDigitValue? x = none := by
  rcases Json.utf8EncodeChar_bytes c with ⟨h', _⟩ | ⟨_, hb⟩
  · omega
  · cases he : String.utf8EncodeChar c with
    | nil => exact absurd he String.utf8EncodeChar_ne_nil
    | cons x t => exact ⟨x, t, rfl, digit_high (hb x (by rw [he]; exact List.mem_cons_self))⟩

theorem hexBytesB_flatMap : ∀ cs : List Char,
    hexBytesB (cs.flatMap String.utf8EncodeChar) = Spec.hexBytes? cs
  | [] => rfl
  | [c] => by
    rcases Json.utf8EncodeChar_bytes c with ⟨_, he⟩ | ⟨hc, _⟩
    · simp [he, hexBytesB, Spec.hexBytes?]
    · obtain ⟨x, t, he, hx⟩ := utf8EncodeChar_high hc
      simp [he, hexBytesB_head_none hx, Spec.hexBytes?]
  | hi :: lo :: cs => by
    rcases Json.utf8EncodeChar_bytes hi with ⟨hhi, ehi⟩ | ⟨hhi, _⟩
    · rcases Json.utf8EncodeChar_bytes lo with ⟨hlo, elo⟩ | ⟨hlo, _⟩
      · simp only [List.flatMap_cons, ehi, elo, List.cons_append, List.nil_append, hexBytesB,
          Spec.hexBytes?, digit_ascii hhi, digit_ascii hlo, hexBytesB_flatMap cs]
      · obtain ⟨x, t, he, hx⟩ := utf8EncodeChar_high hlo
        simp only [List.flatMap_cons, ehi, he, List.cons_append, List.nil_append,
          hexBytesB_second_none _ hx, Spec.hexBytes?, hexDigit_high hlo]
        cases Spec.hexDigit? hi <;> rfl
    · obtain ⟨x, t, he, hx⟩ := utf8EncodeChar_high hhi
      simp only [List.flatMap_cons, he, List.cons_append, hexBytesB_head_none hx, Spec.hexBytes?,
        hexDigit_high hhi]
      rfl

theorem byteArray_drop_cons (cs : ByteArray) {i : Nat} (h : i < cs.size) :
    cs.data.toList.drop i = cs[i] :: cs.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  rfl

/-- The scanner's digit-pair loop is `hexBytesB` on the bytes from `i` on. -/
theorem hexPairs_eq (cs : ByteArray) (i : Nat) (r : ByteArray) :
    hexPairs? cs i r =
      (hexBytesB (cs.data.toList.drop i)).map fun l => ⟨r.data ++ l.toArray⟩ := by
  fun_induction hexPairs? cs i r
  case case1 i r h hi lo elo ehi ih =>
    rw [ih, byteArray_drop_cons cs (i := i) (by omega), byteArray_drop_cons cs (i := i + 1) h]
    simp only [hexBytesB, ehi, elo]
    cases hexBytesB (List.drop (i + 1 + 1) cs.data.toList) <;> simp [ByteArray.push]
  case case2 i r h hne =>
    rw [byteArray_drop_cons cs (i := i) (by omega), byteArray_drop_cons cs (i := i + 1) h]
    cases ha : hexDigitValue? cs[i] with
    | none => rw [hexBytesB_head_none ha]; rfl
    | some hi =>
      cases hb : hexDigitValue? cs[i + 1] with
      | none => rw [hexBytesB_second_none _ hb]; rfl
      | some lo => exact (hne hi lo ha hb).elim
  case case3 i r h hi =>
    rw [byteArray_drop_cons cs hi, List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  case case4 i r h hi =>
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp [hexBytesB]

/-- **The scanner's `hexValue?` is the specification's.** -/
theorem hexValue_spec (s : String) : Spec.hexValue? s = hexValue? s := by
  have key : s.toUTF8.data.toList = s.toList.flatMap String.utf8EncodeChar := by
    rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode]
  simp only [Spec.hexValue?, hexValue?, hexPairs_eq, List.drop_zero, key, hexBytesB_flatMap]
  cases Spec.hexBytes? s.toList <;> simp [ByteArray.emptyWithCapacity] <;> rfl

theorem byteArrayVal_ofStr : ∀ j : Json, (∀ s, j ≠ .str s) → Json.byteArrayVal? j = none := by
  intro j hj; cases j <;> first | rfl | exact absurd rfl (hj _)

theorem scanQuotedHex_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanQuotedHex b v) (valueSpec Json.byteArrayVal? (lineRest b v)) := by
  rw [valueSpec_ofStr Json.byteArrayVal? byteArrayVal_ofStr]
  have hS := scanString_agrees b v
  unfold scanQuotedHex
  revert hS
  cases scanString b v with
  | err e => intro hS; rw [hS.err_none]; trivial
  | ok s e =>
    intro hS
    cases hsp : strSpec (lineRest b v) with
    | none => rw [hsp] at hS; exact absurd hS id
    | some p =>
      obtain ⟨y, r⟩ := p
      rw [hsp] at hS
      obtain ⟨rfl, hr, rfl⟩ := hS
      simp only [Option.bind_some, Json.byteArrayVal?, hexValue_spec]
      cases hexValue? s with
      | none => trivial
      | some n => exact ⟨rfl, hr, rfl⟩

/-! ## Binder infos -/

theorem strBody_plain (r : List UInt8) :
    ∀ ds : List UInt8, (∀ d ∈ ds, 32 ≤ d.toNat ∧ d ≠ 34 ∧ d ≠ 92) →
      Json.strBody (ds ++ 34 :: r) = some (ds, r)
  | [], _ => by rw [List.nil_append, Json.strBody.eq_def]; simp
  | d :: ds, h => by
    obtain ⟨h0, h34, h92⟩ := h d List.mem_cons_self
    have h1 : (d == 34) = false := by simpa using h34
    have h2 : (d == 92) = false := by simpa using h92
    have h3 : ¬ d < 32 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
    rw [List.cons_append, Json.strBody.eq_def]
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
      strBody_plain r ds (fun x hx => h x (List.mem_cons_of_mem _ hx)), Option.map_some]

theorem binderInfo_ofStr : ∀ j : Json, (∀ s, j ≠ .str s) → Json.binderInfo? j = none := by
  intro j hj; cases j <;> first | rfl | exact absurd rfl (hj _)

theorem binderInfo_fast (b : ByteArray) (v : USize) (w : List UInt8) (s : String)
    (x : BinderInfoRec) (k : USize)
    (hL : lineRest b v = 34 :: lineRest b (v + 1))
    (hpre : (w ++ [34]).isPrefixOf (lineRest b (v + 1)) = true)
    (hw : ∀ d ∈ w, 32 ≤ d.toNat ∧ d ≠ 34 ∧ d ≠ 92)
    (hu : String.fromUTF8? ⟨⟨w⟩⟩ = some s) (hx : BinderInfoRec.ofString? s = some x)
    (hk : k.toNat = w.length + 2) :
    Agrees b v (.ok x (v + k)) (valueSpec Json.binderInfo? (lineRest b v)) := by
  rw [valueSpec_ofStr Json.binderInfo? binderInfo_ofStr]
  obtain ⟨rest, hrest⟩ := List.isPrefixOf_iff_prefix.mp hpre
  rw [List.append_assoc, List.singleton_append] at hrest
  have hd : rest = (lineRest b v).drop k.toNat := by
    rw [hk, hL, ← hrest]; simp
  rw [hL, ← hrest]
  simp only [strSpec, Json.parseStringRest, strBody_plain _ w hw,
    unescape_noesc (fun d hd h => (hw d hd).2.2 h), hu, Option.map_some, Option.bind_some,
    Json.binderInfo?, binderInfoOfString_spec, hx, Agrees]
  have hlen : k.toNat ≤ (lineRest b v).length := by
    rw [hk, hL, ← hrest]; simp
  refine ⟨trivial, ?_, ?_⟩
  · rw [hd]; exact List.drop_suffix _ _
  · rw [hd, posOf_drop b v k hlen]

theorem lit_default : lit "default\"" = [100, 101, 102, 97, 117, 108, 116] ++ [34] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_implicit : lit "implicit\"" = [105, 109, 112, 108, 105, 99, 105, 116] ++ [34] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_strictImplicit : lit "strictImplicit\"" =
    [115, 116, 114, 105, 99, 116, 73, 109, 112, 108, 105, 99, 105, 116] ++ [34] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_instImplicit : lit "instImplicit\"" =
    [105, 110, 115, 116, 73, 109, 112, 108, 105, 99, 105, 116] ++ [34] := by
  rw [lit_eq_toByteArray]; rfl

theorem scanBinderInfo_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanBinderInfo b v) (valueSpec Json.binderInfo? (lineRest b v)) := by
  have hS := scanString_agrees b v
  unfold scanBinderInfo
  by_cases h34 : byteAt b v = 34
  · have hb34 : (byteAt b v != 34) = false := by simp [h34]
    simp only [hb34, Bool.false_eq_true, ↓reduceIte]
    have hL : lineRest b v = 34 :: lineRest b (v + 1) := by
      rw [lineRest_of_byteAt (by rw [h34]; decide) (by rw [h34]; decide), h34]
    rw [matchLit_lineRest b (v + 1) "default\"" 8 rfl (by decide) (by rw [lit_default]; decide),
      matchLit_lineRest b (v + 1) "implicit\"" 9 rfl (by decide) (by rw [lit_implicit]; decide),
      matchLit_lineRest b (v + 1) "strictImplicit\"" 15 rfl (by decide)
        (by rw [lit_strictImplicit]; decide),
      matchLit_lineRest b (v + 1) "instImplicit\"" 13 rfl (by decide)
        (by rw [lit_instImplicit]; decide),
      lit_default, lit_implicit, lit_strictImplicit, lit_instImplicit]
    split
    · rename_i h
      exact binderInfo_fast b v _ "default" _ _ hL h (by decide) (by decide) rfl (by simp)
    split
    · rename_i h
      exact binderInfo_fast b v _ "implicit" _ _ hL h (by decide) (by decide) rfl (by simp)
    split
    · rename_i h
      exact binderInfo_fast b v _ "strictImplicit" _ _ hL h (by decide) (by decide) rfl (by simp)
    split
    · rename_i h
      exact binderInfo_fast b v _ "instImplicit" _ _ hL h (by decide) (by decide) rfl (by simp)
    rw [valueSpec_ofStr Json.binderInfo? binderInfo_ofStr]
    revert hS
    cases scanString b v with
    | err e => intro hS; rw [hS.err_none]; trivial
    | ok s e =>
      intro hS
      cases hsp : strSpec (lineRest b v) with
      | none => rw [hsp] at hS; exact absurd hS id
      | some p =>
        obtain ⟨y, r⟩ := p
        rw [hsp] at hS
        obtain ⟨rfl, hr, rfl⟩ := hS
        simp only [Option.bind_some, Json.binderInfo?, binderInfoOfString_spec]
        cases BinderInfoRec.ofString? s with
        | none => trivial
        | some n => exact ⟨rfl, hr, rfl⟩
  · have hb34 : (byteAt b v != 34) = true := by simpa using h34
    have hsn : scanString b v = .err ⟨v.toNat, .expectedString⟩ := by
      simp only [scanString, hb34, ↓reduceIte]
    rw [hsn] at hS
    rw [valueSpec_ofStr Json.binderInfo? binderInfo_ofStr, hS.err_none]
    simp only [hb34, ↓reduceIte, Option.bind_none]
    trivial
