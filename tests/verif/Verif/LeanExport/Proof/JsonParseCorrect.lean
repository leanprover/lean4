module

public import Verif.LeanExport.Proof.JsonParse
import all Verif.LeanExport.Proof.JsonParse

/-!
# The parser reads the grammar

`parseJson b = some v ↔ JsonText b v` (`parseJson_eq_some_iff`), and
therefore the grammar is unambiguous (`jsonText_det`).  Each reader of
`Verif.LeanExport.Proof.JsonParse` is proved against its production in both
directions:

* **soundness** — a reader that returns `v` and the rest `r` read a
  prefix `s` of its input with `s ++ r` the input and `s` a derivation
  of `v`;
* **completeness** — a derivation `s` of `v`, followed by any rest that
  does not continue it, is read as `v` with that rest.  Only a number
  can be continued (by a digit); every other production ends at a
  closing byte of its own.
-/

@[expose] public section

namespace LeanExport.Spec.Json

/-! ## Character classes -/

theorem isWs_iff (c : UInt8) : isWs c = true ↔ IsWs c := by
  simp [isWs, IsWs, or_assoc]

theorem isDigit_iff (c : UInt8) : isDigit c = true ↔ IsDigit c := by
  simp [isDigit, IsDigit]

/-- The rest after a production: its first byte, if any, is no digit. -/
def NoDigitHead (r : List UInt8) : Prop := ∀ c ∈ r.head?, ¬ IsDigit c

/-- A list whose first byte, if any, is no whitespace. -/
def NoWsHead (r : List UInt8) : Prop := ∀ c ∈ r.head?, ¬ IsWs c

/-! ## Whitespace -/

theorem skipWs_ws_append {w : List UInt8} (hw : Ws w) (s : List UInt8) :
    skipWs (w ++ s) = skipWs s := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : isWs c = true := (isWs_iff c).mpr (hw c List.mem_cons_self)
    simp only [skipWs, List.cons_append, List.dropWhile_cons, hc, ↓reduceIte] at ih ⊢
    exact ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))

theorem skipWs_of_noWsHead {s : List UInt8} (h : NoWsHead s) : skipWs s = s := by
  cases s with
  | nil => rfl
  | cons c s =>
    have hc : isWs c = false := by
      cases h' : isWs c
      · rfl
      · exact absurd ((isWs_iff c).mp h') (h c rfl)
    simp [skipWs, hc]

theorem skipWs_ws_append_of {w s : List UInt8} (hw : Ws w) (hs : NoWsHead s) :
    skipWs (w ++ s) = s := by
  rw [skipWs_ws_append hw, skipWs_of_noWsHead hs]

theorem skipWs_split (l : List UInt8) : ∃ w, Ws w ∧ l = w ++ skipWs l := by
  refine ⟨l.takeWhile isWs, fun c hc =>
    (isWs_iff c).mp (List.all_eq_true.mp (List.all_takeWhile (p := isWs)) c hc), ?_⟩
  exact (List.takeWhile_append_dropWhile).symm

theorem noWsHead_skipWs (l : List UInt8) : NoWsHead (skipWs l) := by
  intro c hc hw
  have := List.head?_dropWhile_not isWs l
  simp only [skipWs, Option.mem_def] at hc
  rw [hc] at this
  simp only at this
  rw [(isWs_iff c).mpr hw] at this
  exact Bool.noConfusion this

theorem skipWs_eq_nil_iff (l : List UInt8) : skipWs l = [] ↔ Ws l := by
  constructor
  · intro h c hc
    obtain ⟨w, hw, hl⟩ := skipWs_split l
    rw [h, List.append_nil] at hl
    exact hw c (hl ▸ hc)
  · intro h
    have := skipWs_ws_append h []
    rw [List.append_nil] at this
    rw [this]; rfl

/-! ## Literals -/

theorem literal_append (lit r : List UInt8) : literal lit (lit ++ r) = some r := by
  simp [literal, List.isPrefixOf_iff_prefix]

theorem literal_eq_some {lit l r : List UInt8} (h : literal lit l = some r) : l = lit ++ r := by
  unfold literal at h
  split at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    obtain ⟨t, rfl⟩ := (List.isPrefixOf_iff_prefix.mp hp)
    rw [← h]; simp
  · simp at h

/-! ## Numbers -/

/-- Byte arithmetic, read on the bytes' values. -/
macro "u8omega" : tactic => `(tactic| (
  (try simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ne_eq, ← UInt8.toNat_inj] at *)
  (try simp at *)
  omega))

theorem noDigitHead_dropWhile (l : List UInt8) : NoDigitHead (l.dropWhile isDigit) := by
  intro c hc hd
  have := List.head?_dropWhile_not isDigit l
  rw [Option.mem_def.mp hc] at this
  simp only at this
  rw [(isDigit_iff c).mpr hd] at this
  exact Bool.noConfusion this

theorem parseInt_sound {l r : List UInt8} {n : Nat} (h : parseInt l = some (n, r)) :
    ∃ s, l = s ++ r ∧ IntText s n ∧ NoDigitHead r := by
  unfold parseInt at h
  simp only at h
  split at h
  · simp at h
  · rename_i hne
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨l.takeWhile isDigit, List.takeWhile_append_dropWhile.symm, ?_,
      noDigitHead_dropWhile l⟩
    have hall : ∀ c ∈ l.takeWhile isDigit, IsDigit c := fun c hc =>
      (isDigit_iff c).mp (List.all_eq_true.mp (List.all_takeWhile (p := isDigit)) c hc)
    revert hne hall
    generalize l.takeWhile isDigit = ds
    intro hne hall
    cases ds with
    | nil => simp at hne
    | cons d ds =>
      by_cases hd0 : d = 0x30
      · subst hd0
        have : ds = [] := by
          cases ds with
          | nil => rfl
          | cons _ _ => simp at hne
        subst this
        exact IntText.zero
      · have hd := hall d List.mem_cons_self
        unfold IsDigit at hd
        exact IntText.digits (by u8omega) hd.2 (fun c hc => hall c (List.mem_cons_of_mem _ hc))

theorem intText_digits {s : List UInt8} {n : Nat} (hs : IntText s n) : ∀ c ∈ s, IsDigit c := by
  cases hs with
  | zero => intro c hc; simp at hc; subst hc; unfold IsDigit; decide
  | digits h1 h2 hds =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨by u8omega, h2⟩
    · exact hds c hc

theorem parseInt_complete {s r : List UInt8} {n : Nat} (hs : IntText s n) (hr : NoDigitHead r) :
    parseInt (s ++ r) = some (n, r) := by
  have hall := intText_digits hs
  have hr' : ∀ c ∈ r.head?, isDigit c = false := fun c hc => by
    cases h : isDigit c
    · rfl
    · exact absurd ((isDigit_iff c).mp h) (hr c hc)
  have ht : (s ++ r).takeWhile isDigit = s := by
    rw [List.takeWhile_append_of_pos (fun a ha => (isDigit_iff a).mpr (hall a ha))]
    cases r with
    | nil => simp
    | cons c r => simp [hr' c rfl]
  have hd : (s ++ r).dropWhile isDigit = r := by
    rw [List.dropWhile_append_of_pos (fun a ha => (isDigit_iff a).mpr (hall a ha))]
    cases r with
    | nil => simp
    | cons c r => simp [hr' c rfl]
  unfold parseInt
  simp only [ht, hd]
  cases hs with
  | zero => rfl
  | digits h1 _ _ =>
    simp only [List.isEmpty_cons, List.head?_cons, Bool.false_or]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at h
      rw [h.1] at h1; exact absurd h1 (by decide)
    · rfl

theorem parseNumber_sound {l r : List UInt8} {n : Int} (h : parseNumber l = some (n, r)) :
    ∃ s, l = s ++ r ∧ NumberText s n ∧ NoDigitHead r := by
  unfold parseNumber at h
  split at h
  · rename_i t
    cases hi : parseInt t with
    | none => simp [hi] at h
    | some p =>
      obtain ⟨m, r'⟩ := p
      simp only [hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨s, rfl, hs, hr⟩ := parseInt_sound hi
      exact ⟨0x2D :: s, rfl, .neg hs, hr⟩
  · cases hi : parseInt l with
    | none => simp [hi] at h
    | some p =>
      obtain ⟨m, r'⟩ := p
      simp only [hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨s, rfl, hs, hr⟩ := parseInt_sound hi
      exact ⟨s, rfl, .nonneg hs, hr⟩

theorem parseNumber_complete {s r : List UInt8} {n : Int} (hs : NumberText s n)
    (hr : NoDigitHead r) : parseNumber (s ++ r) = some (n, r) := by
  cases hs with
  | neg hi =>
    simp only [parseNumber, List.cons_append, parseInt_complete hi hr, Option.map_some]
  | nonneg hi =>
    have hd := intText_digits hi
    unfold parseNumber
    split
    · rename_i t heq
      exfalso
      cases s with
      | nil => cases hi
      | cons c s =>
        simp only [List.cons_append, List.cons.injEq] at heq
        have := hd c List.mem_cons_self
        unfold IsDigit at this; rw [heq.1] at this; revert this; decide
    · simp only [parseInt_complete hi hr, Option.map_some]

/-! ## UTF-8 -/

theorem charOfNat_toNat {u : Nat} (h : u.IsValidChar) : (Char.ofNat u).toNat = u := by
  simp only [Char.ofNat, h, ↓reduceDIte, Char.ofNatAux, Char.toNat]
  simp

theorem char_isValid (c : Char) : c.toNat.IsValidChar := c.isValidChar_val

/-- `String.fromUTF8?` on a byte list: the bytes are the encoding of the
string's characters. -/
theorem fromUTF8_eq_some_iff (bs : List UInt8) (s : String) :
    String.fromUTF8? ⟨⟨bs⟩⟩ = some s ↔ bs = s.toList.flatMap String.utf8EncodeChar := by
  have key : ∀ (t : String), t.toByteArray.data.toList = t.toList.flatMap String.utf8EncodeChar := by
    intro t
    rw [← String.utf8Encode_toList, List.utf8Encode]
  unfold String.fromUTF8?
  constructor
  · intro h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      rw [← key]; rfl
    · simp at h
  · intro h
    have hb : (⟨⟨bs⟩⟩ : ByteArray) = s.toByteArray := by
      apply ByteArray.ext; apply Array.ext'; rw [key]; exact h
    simp only [hb ▸ s.isValidUTF8, ↓reduceDIte]
    simp only [String.fromUTF8, Option.some.injEq]
    apply String.toByteArray_inj.mp
    exact hb

theorem fromUTF8_flatMap (cs : List Char) :
    String.fromUTF8? ⟨⟨cs.flatMap String.utf8EncodeChar⟩⟩ = some (String.ofList cs) := by
  rw [fromUTF8_eq_some_iff, String.toList_ofList]

theorem le_or_of_le {x m : UInt8} (h : 0x80 ≤ m) : 0x80 ≤ x ||| m := by
  rw [UInt8.le_iff_toNat_le] at *
  simp only [UInt8.toNat_or]
  exact Nat.le_trans h Nat.right_le_or

/-- A character below `0x80` is its own byte; every byte of a longer
encoding is at least `0x80`. -/
theorem utf8EncodeChar_bytes (c : Char) :
    (c.toNat < 0x80 ∧ String.utf8EncodeChar c = [c.val.toUInt8]) ∨
    (0x80 ≤ c.toNat ∧ ∀ b ∈ String.utf8EncodeChar c, 0x80 ≤ b) := by
  rcases Char.utf8Size_eq c with h | h | h | h
  · left
    refine ⟨?_, String.utf8EncodeChar_eq_singleton h⟩
    have := Char.utf8Size_eq_one_iff.mp h
    rw [UInt32.le_iff_toNat_le] at this; simp at this; omega
  · right
    have := (Char.utf8Size_eq_two_iff.mp h).1
    rw [UInt32.lt_iff_toNat_lt] at this; simp at this
    refine ⟨by omega, ?_⟩
    rw [String.utf8EncodeChar_eq_cons_cons h]
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact le_or_of_le (by decide)
  · right
    have := (Char.utf8Size_eq_three_iff.mp h).1
    rw [UInt32.lt_iff_toNat_lt] at this; simp at this
    refine ⟨by omega, ?_⟩
    rw [String.utf8EncodeChar_eq_cons_cons_cons h]
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> exact le_or_of_le (by decide)
  · right
    have := Char.utf8Size_eq_four_iff.mp h
    rw [UInt32.lt_iff_toNat_lt] at this; simp at this
    refine ⟨by omega, ?_⟩
    rw [String.utf8EncodeChar_eq_cons_cons_cons_cons h]
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact le_or_of_le (by decide)

/-! ## Unescaped bytes and characters -/

/-- A byte that may stand unescaped in a string. -/
def IsPlain (b : UInt8) : Prop := 0x20 ≤ b ∧ b ≠ 0x22 ∧ b ≠ 0x5C

/-- A character that may stand unescaped in a string. -/
def PlainChar (c : Char) : Prop := 0x20 ≤ c.val ∧ c ≠ '"' ∧ c ≠ '\\'

theorem plainChar_iff (c : Char) :
    PlainChar c ↔ ∀ b ∈ String.utf8EncodeChar c, IsPlain b := by
  have hq : c ≠ '"' ↔ c.toNat ≠ 0x22 := by
    rw [ne_eq, ← Char.toNat_inj]; rfl
  have hb : c ≠ '\\' ↔ c.toNat ≠ 0x5C := by
    rw [ne_eq, ← Char.toNat_inj]; rfl
  have h20 : 0x20 ≤ c.val ↔ 0x20 ≤ c.toNat := by
    rw [UInt32.le_iff_toNat_le]; rfl
  unfold PlainChar
  rw [hq, hb, h20]
  rcases utf8EncodeChar_bytes c with ⟨hlt, he⟩ | ⟨hge, hall⟩
  · rw [he]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, IsPlain]
    have : (c.val.toUInt8).toNat = c.toNat := by
      rw [UInt32.toNat_toUInt8]
      show c.val.toNat % 256 = c.val.toNat
      have : c.toNat = c.val.toNat := rfl
      omega
    simp only [UInt8.le_iff_toNat_le, ne_eq, ← UInt8.toNat_inj, this]
    simp
  · constructor
    · intro _ b hbm
      have := hall b hbm
      unfold IsPlain
      refine ⟨?_, ?_, ?_⟩
      · exact UInt8.le_trans (by decide) this
      · intro h; subst h; exact absurd this (by decide)
      · intro h; subst h; exact absurd this (by decide)
    · intro _; omega

/-- A run of plain characters is their encodings, one after the other. -/
theorem strChars_flatMap : ∀ (cs : List Char), (∀ c ∈ cs, PlainChar c) →
    StrChars (cs.flatMap String.utf8EncodeChar) cs
  | [], _ => .nil
  | c :: cs, h => by
    rw [List.flatMap_cons]
    have hc := h c List.mem_cons_self
    exact .cons (.unescaped hc.1 hc.2.1 hc.2.2)
      (strChars_flatMap cs (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem strChars_append {a b : List UInt8} {xs ys : List Char}
    (ha : StrChars a xs) (hb : StrChars b ys) : StrChars (a ++ b) (xs ++ ys) := by
  induction ha with
  | nil => exact hb
  | cons hs _ ih => rw [List.append_assoc]; exact .cons hs ih

/-! ## Hexadecimal digits and escapes -/

theorem hexValue?_lt {a : UInt8} {v : Nat} (h : hexValue? a = some v) : v < 16 := by
  unfold hexValue? at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; u8omega
  split at h
  · simp only [Option.some.injEq] at h; subst h; u8omega
  split at h
  · simp only [Option.some.injEq] at h; subst h; u8omega
  · simp at h

theorem hexValue?_plain {a : UInt8} {v : Nat} (h : hexValue? a = some v) : IsPlain a := by
  unfold hexValue? at h
  unfold IsPlain
  split at h
  · u8omega
  split at h
  · u8omega
  split at h
  · u8omega
  · simp at h

theorem hex4_some {l : List UInt8} {u : Nat} (h : hex4 l = some u) :
    ∃ hx t, l = hx ++ t ∧ Hex4 hx u := by
  match l, h with
  | a :: b :: c :: d :: t, h =>
    simp only [hex4] at h
    split at h
    · next va vb vc vd ha hb hc hd =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨[a, b, c, d], t, rfl, .mk ha hb hc hd⟩
    · simp at h
  | [], h | [_], h | [_, _], h | [_, _, _], h => simp [hex4] at h

theorem hex4_append {hx : List UInt8} {u : Nat} (h : Hex4 hx u) (t : List UInt8) :
    hex4 (hx ++ t) = some u := by
  cases h with
  | mk ha hb hc hd => simp only [List.cons_append, List.nil_append, hex4, ha, hb, hc, hd]

theorem Hex4.lt {hx : List UInt8} {u : Nat} (h : Hex4 hx u) : u < 0x10000 := by
  cases h with
  | mk ha hb hc hd =>
    have := hexValue?_lt ha; have := hexValue?_lt hb
    have := hexValue?_lt hc; have := hexValue?_lt hd
    omega

theorem Hex4.length {hx : List UInt8} {u : Nat} (h : Hex4 hx u) : hx.length = 4 := by
  cases h; rfl

theorem Hex4.plain {hx : List UInt8} {u : Nat} (h : Hex4 hx u) : ∀ b ∈ hx, IsPlain b := by
  cases h with
  | mk ha hb hc hd =>
    intro b hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hexValue?_plain ha
    · exact hexValue?_plain hb
    · exact hexValue?_plain hc
    · exact hexValue?_plain hd

theorem shortEscape?_iff (e : UInt8) (c : Char) : shortEscape? e = some c ↔ ShortEscape e c := by
  constructor
  · intro h
    unfold shortEscape? at h
    split at h
    · cases h; rename_i he; rw [beq_iff_eq.mp he]; exact .quote
    split at h
    · cases h; rename_i he; rw [beq_iff_eq.mp he]; exact .backslash
    split at h
    · cases h; rename_i he; rw [beq_iff_eq.mp he]; exact .slash
    split at h
    · cases h; rename_i he; rw [beq_iff_eq.mp he]; exact .backspace
    split at h
    · cases h; rename_i he; rw [beq_iff_eq.mp he]; exact .formfeed
    split at h
    · cases h; rename_i he; rw [beq_iff_eq.mp he]; exact .linefeed
    split at h
    · cases h; rename_i he; rw [beq_iff_eq.mp he]; exact .carriageReturn
    split at h
    · cases h; rename_i he; rw [beq_iff_eq.mp he]; exact .tab
    · simp at h
  · intro h; cases h <;> rfl

theorem ShortEscape.facts {e : UInt8} {c : Char} (h : ShortEscape e c) :
    0x20 ≤ e ∧ e ≠ 0x75 := by
  cases h <;> decide

/-! ## String contents -/

/-- The contents of a string as `strBody` delimits them: plain bytes and
backslash pairs whose second byte is no control byte. -/
inductive BodyOk : List UInt8 → Prop
  | nil : BodyOk []
  | plain {c : UInt8} {l : List UInt8} : IsPlain c → BodyOk l → BodyOk (c :: l)
  | escape {d : UInt8} {l : List UInt8} : 0x20 ≤ d → BodyOk l → BodyOk (0x5C :: d :: l)

theorem BodyOk.append {a b : List UInt8} (ha : BodyOk a) (hb : BodyOk b) : BodyOk (a ++ b) := by
  induction ha with
  | nil => exact hb
  | plain hc _ ih => exact .plain hc ih
  | escape hd _ ih => exact .escape hd ih

theorem BodyOk.of_plain : ∀ {p : List UInt8}, (∀ b ∈ p, IsPlain b) → BodyOk p
  | [], _ => .nil
  | c :: _, h => .plain (h c List.mem_cons_self) (BodyOk.of_plain fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem BodyOk.tail_of_plain {c : UInt8} {l : List UInt8} (h : BodyOk (c :: l))
    (hc : IsPlain c) : BodyOk l := by
  generalize hx : c :: l = x at h
  cases h with
  | nil => cases hx
  | plain _ h' => cases hx; exact h'
  | escape _ _ => cases hx; exact absurd rfl hc.2.2

theorem BodyOk.drop_plain : ∀ {p t : List UInt8}, (∀ b ∈ p, IsPlain b) → BodyOk (p ++ t) → BodyOk t
  | [], _, _, h => h
  | c :: _, _, hp, h =>
    BodyOk.drop_plain (fun b hb => hp b (List.mem_cons_of_mem _ hb))
      (BodyOk.tail_of_plain h (hp c List.mem_cons_self))

/-- Up to its first backslash, a body is plain bytes, and the rest from
the backslash is a body again. -/
theorem BodyOk.run {l : List UInt8} (h : BodyOk l) :
    (∀ b ∈ l.takeWhile (· != 0x5C), IsPlain b) ∧ BodyOk (l.dropWhile (· != 0x5C)) := by
  induction h with
  | nil => simp; exact .nil
  | @plain c l hc _ ih =>
    have : (c != 0x5C) = true := by simpa using hc.2.2
    simp only [List.takeWhile_cons, List.dropWhile_cons, this, ↓reduceIte, List.mem_cons]
    refine ⟨?_, ih.2⟩
    rintro b (rfl | hb)
    · exact hc
    · exact ih.1 b hb
  | escape hd h' _ =>
    simp only [List.takeWhile_cons, List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, List.not_mem_nil, false_imp_iff, implies_true, true_and]
    exact .escape hd h'

theorem strBody_complete {body : List UInt8} (h : BodyOk body) (r : List UInt8) :
    strBody (body ++ 0x22 :: r) = some (body, r) := by
  induction h with
  | nil => rw [List.nil_append, strBody.eq_def]; simp
  | @plain c l hc _ ih =>
    have h1 : (c == 0x22) = false := by simpa using hc.2.1
    have h2 : (c == 0x5C) = false := by simpa using hc.2.2
    have h3 : ¬ c < 0x20 := by have := hc.1; u8omega
    rw [List.cons_append, strBody.eq_def]
    simp [h1, h2, h3, ih]
  | @escape d l hd _ ih =>
    have h3 : ¬ d < 0x20 := by u8omega
    rw [List.cons_append, List.cons_append, strBody.eq_def]
    simp [h3, ih]

theorem strBody_sound {l body r : List UInt8} (h : strBody l = some (body, r)) :
    l = body ++ 0x22 :: r ∧ BodyOk body := by
  revert body r
  fun_induction strBody l with
  | case2 c l hc =>
    intro body r h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [beq_iff_eq] at hc; subst hc
    exact ⟨rfl, .nil⟩
  | case5 c hc h5 d l' hd ih =>
    intro body r h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', r'⟩, hs, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, hok⟩ := ih hs
    simp only [beq_iff_eq] at h5; subst h5
    exact ⟨rfl, .escape (by u8omega) hok⟩
  | case7 c l hc h5 hlt ih =>
    intro body r h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', r'⟩, hs, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, hok⟩ := ih hs
    refine ⟨rfl, .plain ⟨by u8omega, by simpa using hc, by simpa using h5⟩ hok⟩
  | _ => intro body r h; simp_all

/-! ### Characters to body -/

theorem StrChar.bodyOk {s : List UInt8} {c : Char} (h : StrChar s c) {t : List UInt8}
    (ht : BodyOk t) : BodyOk (s ++ t) := by
  cases h with
  | unescaped h1 h2 h3 =>
    exact (BodyOk.of_plain ((plainChar_iff _).mp ⟨h1, h2, h3⟩)).append ht
  | escaped he => exact .escape he.facts.1 ht
  | unicode hx =>
    exact .escape (by decide) ((BodyOk.of_plain hx.plain).append ht)
  | surrogatePair h₁ h₂ =>
    rw [List.cons_append, List.cons_append, List.append_assoc]
    exact .escape (by decide) ((BodyOk.of_plain h₁.plain).append
      (.escape (by decide) ((BodyOk.of_plain h₂.plain).append ht)))

theorem StrChars.bodyOk {s : List UInt8} {cs : List Char} (h : StrChars s cs) : BodyOk s := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact hc.bodyOk ih

theorem BodyOk.tail_of_escape {d : UInt8} {l : List UInt8} (h : BodyOk (0x5C :: d :: l)) :
    BodyOk l := by
  generalize hx : 0x5C :: d :: l = x at h
  cases h with
  | nil => cases hx
  | plain hc _ => cases hx; exact absurd rfl hc.2.2
  | escape _ h' => cases hx; exact h'

theorem ofList_cons (c : Char) (cs : List Char) :
    String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
  rw [← String.toList_inj]; simp

/-- **`unescape` reads characters**: on a body, a decoded text is the
text of a derivation. -/
theorem unescape_sound (body : List UInt8) : ∀ str, BodyOk body → unescape body = some str →
    ∃ cs, StrChars body cs ∧ str = String.ofList cs := by
  fun_induction unescape body
  case case1 =>
    intro str _ h
    simp only [Option.some.injEq] at h
    exact ⟨[], .nil, by rw [← h, String.ofList_nil]⟩
  case case4 c hc d l' hd u hu hns ih =>
    intro str hb h
    simp only [beq_iff_eq] at hc hd; subst hc hd
    obtain ⟨hx, t, rfl, hhex⟩ := hex4_some hu
    have hlen := hhex.length
    have hdrop : (hx ++ t).drop 4 = t := by rw [List.drop_append_of_le_length (by omega)]; simp [hlen]
    rw [hdrop] at ih h
    have hbt : BodyOk t := BodyOk.drop_plain hhex.plain hb.tail_of_escape
    cases hrest : unescape t with
    | none => rw [hrest] at h; simp at h
    | some str' =>
      rw [hrest] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      obtain ⟨cs, hcs, rfl⟩ := ih str' hbt hrest
      have hlt := hhex.lt
      have hvalid : u.IsValidChar := by
        simp only [Nat.IsValidChar]; simp only [Bool.or_eq_true, decide_eq_true_eq] at hns; omega
      refine ⟨Char.ofNat u :: cs, ?_, by rw [← h, ofList_cons]⟩
      have hch : StrChar (0x5C :: 0x75 :: hx) (Char.ofNat u) := by
        apply StrChar.unicode
        have : (Char.ofNat u).val.toNat = u := charOfNat_toNat hvalid
        rw [this]; exact hhex
      exact (StrChars.cons hch hcs) |> fun h' => by simpa using h'
  case case7 c hc d l' hd u hu hns hlo h92 u2 hu2 hlo2 ih =>
    intro str hb h
    simp only [beq_iff_eq] at hc hd; subst hc hd
    obtain ⟨hx₁, t₁, rfl, hhex₁⟩ := hex4_some hu
    have hlen₁ := hhex₁.length
    have hd4 : (hx₁ ++ t₁).drop 4 = t₁ := by
      rw [List.drop_append_of_le_length (by omega)]; simp [hlen₁]
    rw [hd4] at h92
    have hd6 : (hx₁ ++ t₁).drop 6 = t₁.drop 2 := by
      rw [show 6 = 4 + 2 from rfl, ← List.drop_drop, hd4]
    have hd10 : (hx₁ ++ t₁).drop 10 = t₁.drop 6 := by
      rw [show 10 = 4 + 6 from rfl, ← List.drop_drop, hd4]
    rw [hd6] at hu2
    rw [hd10] at ih h
    obtain ⟨t₂, rfl⟩ : ∃ t₂, t₁ = 0x5C :: 0x75 :: t₂ := by
      match t₁, h92 with
      | a :: b :: t₂, h92 =>
        simp only [List.take_succ_cons, List.take_zero, beq_iff_eq, List.cons.injEq,
          and_true] at h92
        obtain ⟨rfl, rfl⟩ := h92
        exact ⟨t₂, rfl⟩
      | [], h92 | [_], h92 => simp at h92
    simp only [List.drop_succ_cons, List.drop_zero] at hu2 ih h
    obtain ⟨hx₂, t, rfl, hhex₂⟩ := hex4_some hu2
    have hlen₂ := hhex₂.length
    have hd4' : (hx₂ ++ t).drop 4 = t := by
      rw [List.drop_append_of_le_length (by omega)]; simp [hlen₂]
    rw [hd4'] at ih h
    have hbt : BodyOk t :=
      BodyOk.drop_plain hhex₂.plain (BodyOk.drop_plain hhex₁.plain hb.tail_of_escape).tail_of_escape
    cases hrest : unescape t with
    | none => rw [hrest] at h; simp at h
    | some str' =>
      rw [hrest] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      obtain ⟨cs, hcs, rfl⟩ := ih str' hbt hrest
      have hlt₁ := hhex₁.lt
      have hlt₂ := hhex₂.lt
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, Nat.not_lt] at hns hlo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo2
      have hvalid : (0x10000 + (u - 0xD800) * 0x400 + (u2 - 0xDC00)).IsValidChar := by
        simp only [Nat.IsValidChar]; omega
      refine ⟨Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (u2 - 0xDC00)) :: cs, ?_,
        by rw [← h, ofList_cons]⟩
      have hch : StrChar (0x5C :: 0x75 :: hx₁ ++ 0x5C :: 0x75 :: hx₂)
          (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (u2 - 0xDC00))) :=
        .surrogatePair hhex₁ hhex₂ (by omega) (by omega) hlo2.1 hlo2.2 (charOfNat_toNat hvalid)
      exact (StrChars.cons hch hcs) |> fun h' => by simpa using h'
  case case10 c hc d l' hd e he ih =>
    intro str hb h
    simp only [beq_iff_eq] at hc; subst hc
    cases hrest : unescape l' with
    | none => rw [hrest] at h; simp at h
    | some str' =>
      rw [hrest] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      obtain ⟨cs, hcs, rfl⟩ := ih str' hb.tail_of_escape hrest
      refine ⟨e :: cs, ?_, by rw [← h, ofList_cons]⟩
      have hch : StrChar [0x5C, d] e := .escaped ((shortEscape?_iff d e).mp he)
      exact (StrChars.cons hch hcs) |> fun h' => by simpa using h'
  case case13 c l' hc s hs ih =>
    intro str hb h
    obtain ⟨hrun, hrestOk⟩ := hb.run
    cases hrest : unescape ((c :: l').dropWhile (· != 0x5C)) with
    | none => rw [hrest] at h; simp at h
    | some str' =>
      rw [hrest] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      obtain ⟨cs, hcs, rfl⟩ := ih str' hrestOk hrest
      have henc := (fromUTF8_eq_some_iff _ s).mp hs
      have hplain : ∀ ch ∈ s.toList, PlainChar ch := by
        intro ch hch
        apply (plainChar_iff ch).mpr
        intro b hbm
        apply hrun b
        rw [henc]
        exact List.mem_flatMap.mpr ⟨ch, hch, hbm⟩
      have hrunc := strChars_flatMap s.toList hplain
      rw [← henc] at hrunc
      refine ⟨s.toList ++ cs, ?_, ?_⟩
      · have := strChars_append hrunc hcs
        rwa [List.takeWhile_append_dropWhile] at this
      · rw [← h, String.ofList_append, String.ofList_toList]
  all_goals intro _ _ h; simp at h

/-! ### Characters to text -/

theorem unescape_run {p t : List UInt8} (hp : p ≠ []) (hp5 : ∀ b ∈ p, b ≠ 0x5C)
    (ht : ∀ b ∈ t.head?, b = 0x5C) :
    unescape (p ++ t) =
      (String.fromUTF8? ⟨⟨p⟩⟩).bind (fun s => (s ++ ·) <$> unescape t) := by
  obtain ⟨c, p', rfl⟩ := List.exists_cons_of_ne_nil hp
  have hall : ∀ b ∈ c :: p', (b != 0x5C) = true := fun b hb => by simpa using hp5 b hb
  have htw : (c :: p' ++ t).takeWhile (· != 0x5C) = c :: p' := by
    rw [List.takeWhile_append_of_pos hall]
    cases t with
    | nil => simp
    | cons d t => simp [ht d rfl]
  have hdw : (c :: p' ++ t).dropWhile (· != 0x5C) = t := by
    rw [List.dropWhile_append_of_pos hall]
    cases t with
    | nil => simp
    | cons d t => simp [ht d rfl]
  have hc : (c == 0x5C) = false := by simpa using hp5 c List.mem_cons_self
  rw [List.cons_append, unescape.eq_def]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  rw [← List.cons_append, htw, hdw]
  cases String.fromUTF8? ⟨⟨c :: p'⟩⟩ <;> rfl

theorem unescape_escaped {e : UInt8} {c : Char} (h : ShortEscape e c) (t : List UInt8) :
    unescape (0x5C :: e :: t) = (String.singleton c ++ ·) <$> unescape t := by
  have h75 : (e == 0x75) = false := by simpa using h.facts.2
  rw [unescape.eq_def]
  simp only [BEq.rfl, ↓reduceIte, h75, Bool.false_eq_true, (shortEscape?_iff e c).mpr h]

theorem unescape_unicode {hx : List UInt8} {c : Char} (h : Hex4 hx c.val.toNat)
    (t : List UInt8) :
    unescape (0x5C :: 0x75 :: (hx ++ t)) = (String.singleton c ++ ·) <$> unescape t := by
  have hv := char_isValid c
  have hlt := h.lt
  have hc : c.val.toNat = c.toNat := rfl
  rw [hc] at h hlt
  have hns : (decide (c.toNat < 0xD800) || decide (0xE000 ≤ c.toNat)) = true := by
    simp only [Nat.IsValidChar] at hv
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hdrop : (hx ++ t).drop 4 = t := by
    rw [List.drop_append_of_le_length (by rw [h.length]; exact Nat.le_refl _)]; simp [h.length]
  rw [unescape.eq_def]
  simp only [BEq.rfl, ↓reduceIte, hex4_append h, hns, hdrop, Char.ofNat_toNat]

theorem unescape_pair {h₁ h₂ : List UInt8} {hi lo : Nat} {c : Char}
    (hh₁ : Hex4 h₁ hi) (hh₂ : Hex4 h₂ lo) (a1 : 0xD800 ≤ hi) (a2 : hi < 0xDC00)
    (a3 : 0xDC00 ≤ lo) (a4 : lo < 0xE000)
    (hc : c.val.toNat = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) (t : List UInt8) :
    unescape (0x5C :: 0x75 :: (h₁ ++ 0x5C :: 0x75 :: (h₂ ++ t))) =
      (String.singleton c ++ ·) <$> unescape t := by
  have hns : (decide (hi < 0xD800) || decide (0xE000 ≤ hi)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hlo : ¬ 0xDC00 ≤ hi := by omega
  have hd4 : (h₁ ++ 0x5C :: 0x75 :: (h₂ ++ t)).drop 4 = 0x5C :: 0x75 :: (h₂ ++ t) := by
    rw [List.drop_append_of_le_length (by rw [hh₁.length]; exact Nat.le_refl _)]; simp [hh₁.length]
  have hd6 : (h₁ ++ 0x5C :: 0x75 :: (h₂ ++ t)).drop 6 = h₂ ++ t := by
    rw [show 6 = 4 + 2 from rfl, ← List.drop_drop, hd4]; rfl
  have hd10 : (h₁ ++ 0x5C :: 0x75 :: (h₂ ++ t)).drop 10 = t := by
    rw [show 10 = 6 + 4 from rfl, ← List.drop_drop, hd6,
      List.drop_append_of_le_length (by rw [hh₂.length]; exact Nat.le_refl _)]
    simp [hh₂.length]
  have hlo2 : (decide (0xDC00 ≤ lo) && decide (lo < 0xE000)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hch : Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) = c := by
    rw [← hc]; exact Char.ofNat_toNat c
  rw [unescape.eq_def]
  simp only [BEq.rfl, ↓reduceIte, hex4_append hh₁, hns, Bool.false_eq_true, hlo, hd4,
    List.take_succ_cons, List.take_zero, hd6, hex4_append hh₂, hlo2, hd10, hch]

theorem flatMap_plain_ne {p : List Char} (hp : ∀ c ∈ p, PlainChar c) :
    ∀ b ∈ p.flatMap String.utf8EncodeChar, b ≠ 0x5C := by
  intro b hb
  obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb
  exact ((plainChar_iff c).mp (hp c hc) b hbc).2.2

/-- An escape form starts with a backslash. -/
theorem StrChar.escape_cases {s : List UInt8} {c : Char} (h : StrChar s c) :
    (s = String.utf8EncodeChar c ∧ PlainChar c) ∨ ∃ s', s = 0x5C :: s' := by
  cases h with
  | unescaped h1 h2 h3 => exact .inl ⟨rfl, h1, h2, h3⟩
  | escaped _ => exact .inr ⟨_, rfl⟩
  | unicode _ => exact .inr ⟨_, rfl⟩
  | surrogatePair => exact .inr ⟨_, rfl⟩

/-- An escape form, then the rest: one character, then the rest's text. -/
theorem StrChar.unescape_escape {s : List UInt8} {c : Char} (h : StrChar s c) (hs : ∃ s', s = 0x5C :: s')
    (t : List UInt8) : unescape (s ++ t) = (String.singleton c ++ ·) <$> unescape t := by
  cases h with
  | unescaped h1 h2 h3 =>
    obtain ⟨s', hs'⟩ := hs
    have := ((plainChar_iff c).mp ⟨h1, h2, h3⟩ 0x5C (by rw [hs']; exact List.mem_cons_self)).2.2
    exact absurd rfl this
  | escaped he => exact unescape_escaped he t
  | unicode hx => simpa using unescape_unicode hx t
  | surrogatePair hh₁ hh₂ a1 a2 a3 a4 hc => simpa using unescape_pair hh₁ hh₂ a1 a2 a3 a4 hc t

theorem unescape_complete_aux {body : List UInt8} {cs : List Char} (h : StrChars body cs) :
    ∀ p : List Char, (∀ c ∈ p, PlainChar c) →
      unescape (p.flatMap String.utf8EncodeChar ++ body) = some (String.ofList (p ++ cs)) := by
  induction h with
  | nil =>
    intro p hp
    rw [List.append_nil, List.append_nil]
    cases p with
    | nil => rw [unescape.eq_def]; rfl
    | cons c p =>
      have hne : (c :: p).flatMap String.utf8EncodeChar ≠ [] := by
        simp [List.flatMap_cons, String.utf8EncodeChar_ne_nil]
      have := unescape_run (t := []) hne (flatMap_plain_ne hp) (by simp)
      rw [List.append_nil] at this
      rw [this, fromUTF8_flatMap]
      simp only [Option.bind_some]
      rw [unescape.eq_def]
      simp [Functor.map]
  | @cons s t c cs hc _ ih =>
    intro p hp
    rcases hc.escape_cases with ⟨rfl, hpc⟩ | hesc
    · have := ih (p ++ [c]) (by
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hp d hd
        · simp at hd; subst hd; exact hpc)
      simpa [List.flatMap_append, List.append_assoc] using this
    · have hst := hc.unescape_escape hesc t
      have iht := ih [] (by simp)
      simp only [List.flatMap_nil, List.nil_append] at iht
      rw [iht] at hst
      simp only [Option.map_eq_map, Option.map_some] at hst
      cases p with
      | nil =>
        simpa [ofList_cons] using hst
      | cons d p =>
        have hne : (d :: p).flatMap String.utf8EncodeChar ≠ [] := by
          simp [List.flatMap_cons, String.utf8EncodeChar_ne_nil]
        obtain ⟨s', rfl⟩ := hesc
        rw [unescape_run hne (flatMap_plain_ne hp) (by simp), fromUTF8_flatMap]
        simp only [Option.bind_some, hst, Functor.map, Option.map_some]
        congr 1
        rw [← String.toList_inj]; simp

/-- **A derivation's contents decode to its text.** -/
theorem unescape_complete {body : List UInt8} {cs : List Char} (h : StrChars body cs) :
    unescape body = some (String.ofList cs) := by
  simpa using unescape_complete_aux h [] (by simp)

/-! ### Strings -/

theorem parseStringRest_sound {l r : List UInt8} {str : String}
    (h : parseStringRest l = some (str, r)) :
    ∃ s, l = s ++ r ∧ StringText (0x22 :: s) str := by
  unfold parseStringRest at h
  split at h
  · simp at h
  · rename_i body r' hb
    cases hu : unescape body with
    | none => simp [hu] at h
    | some str' =>
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, hok⟩ := strBody_sound hb
      obtain ⟨cs, hcs, rfl⟩ := unescape_sound body _ hok hu
      exact ⟨body ++ [0x22], by simp, by simpa using StringText.mk hcs⟩

theorem parseStringRest_complete {body : List UInt8} {cs : List Char} (h : StrChars body cs)
    (r : List UInt8) :
    parseStringRest (body ++ 0x22 :: r) = some (String.ofList cs, r) := by
  unfold parseStringRest
  rw [strBody_complete h.bodyOk r]
  simp [unescape_complete h]

/-! ## The readers, one step at a time -/

theorem parseArrayRest_close {l r : List UInt8} (h : skipWs l = 0x5D :: r) :
    parseArrayRest l = some ([], r) := by
  rw [parseArrayRest.eq_def]; split <;> simp_all

theorem parseArrayRest_open {l : List UInt8} (h : ∀ r, skipWs l ≠ 0x5D :: r) :
    parseArrayRest l = parseElements (skipWs l) := by
  rw [parseArrayRest.eq_def]; split
  · rename_i r h'; exact absurd h' (h r)
  · rfl

theorem parseObjectRest_close {l r : List UInt8} (h : skipWs l = 0x7D :: r) :
    parseObjectRest l = some ([], r) := by
  rw [parseObjectRest.eq_def]; split <;> simp_all

theorem parseObjectRest_open {l : List UInt8} (h : ∀ r, skipWs l ≠ 0x7D :: r) :
    parseObjectRest l = parseMembers (skipWs l) := by
  rw [parseObjectRest.eq_def]; split
  · rename_i r h'; exact absurd h' (h r)
  · rfl

theorem parseElements_eq (l : List UInt8) :
    parseElements l = match parseValue l with
      | none => none
      | some (v, r) =>
        if r.length < l.length then (parseAfterElement r).map fun (vs, r) => (v :: vs, r)
        else none := by
  rw [parseElements.eq_def]
  split <;> simp_all

theorem parseAfterElement_comma {l r : List UInt8} (h : skipWs l = 0x2C :: r) :
    parseAfterElement l = parseElements (skipWs r) := by
  rw [parseAfterElement.eq_def]; split <;> simp_all

theorem parseAfterElement_close {l r : List UInt8} (h : skipWs l = 0x5D :: r) :
    parseAfterElement l = some ([], r) := by
  rw [parseAfterElement.eq_def]; split <;> simp_all

theorem parseAfterMember_comma {l r : List UInt8} (h : skipWs l = 0x2C :: r) :
    parseAfterMember l = parseMembers (skipWs r) := by
  rw [parseAfterMember.eq_def]; split <;> simp_all

theorem parseAfterMember_close {l r : List UInt8} (h : skipWs l = 0x7D :: r) :
    parseAfterMember l = some ([], r) := by
  rw [parseAfterMember.eq_def]; split <;> simp_all

theorem parseMembers_eq (l₁ : List UInt8) :
    parseMembers (0x22 :: l₁) = match parseStringRest l₁ with
      | none => none
      | some (k, r₁) =>
        match skipWs r₁ with
        | 0x3A :: r₂ =>
          match parseValue (skipWs r₂) with
          | none => none
          | some (v, r₃) =>
            if _h : r₃.length < l₁.length then
              (parseAfterMember r₃).map fun (kvs, r) => ((k, v) :: kvs, r)
            else none
        | _ => none := by
  rw [parseMembers.eq_def]
  simp only
  split
  · rename_i h; rw [h]
  · rename_i k r₁ h
    rw [h]
    simp only
    split
    · next r₂ h2 => rw [h2]; split <;> simp_all
    · next h2 =>
      split
      · next r₂ h3 => exact absurd h3 (h2 r₂)
      · rfl

theorem parseMembers_member {l₁ r₁ r₂ r₃ : List UInt8} {k : String} {v : Json}
    (h1 : parseStringRest l₁ = some (k, r₁)) (h2 : skipWs r₁ = 0x3A :: r₂)
    (h3 : parseValue (skipWs r₂) = some (v, r₃)) (h4 : r₃.length < l₁.length) :
    parseMembers (0x22 :: l₁) = (parseAfterMember r₃).map fun (kvs, r) => ((k, v) :: kvs, r) := by
  rw [parseMembers_eq, h1]
  simp [h2, h3, h4]

/-! ## Completeness -/

theorem NumberText.head {s : List UInt8} {n : Int} (h : NumberText s n) :
    ∃ c t, s = c :: t ∧ (c = 0x2D ∨ IsDigit c) := by
  cases h with
  | neg _ => exact ⟨_, _, rfl, .inl rfl⟩
  | nonneg hi =>
    cases hi with
    | zero => exact ⟨_, _, rfl, .inr (by unfold IsDigit; decide)⟩
    | digits h1 h2 _ => exact ⟨_, _, rfl, .inr ⟨by u8omega, h2⟩⟩

/-- A value's text is not empty, and its first byte is no whitespace and
no closing byte. -/
theorem ValueText.head {s : List UInt8} {v : Json} (h : ValueText s v) :
    ∃ c t, s = c :: t ∧ ¬ IsWs c ∧ c ≠ 0x5D ∧ c ≠ 0x7D ∧ c ≠ 0x2C := by
  cases h with
  | null | true | false => exact ⟨_, _, rfl, by unfold IsWs; decide, by decide, by decide, by decide⟩
  | num hn =>
    obtain ⟨c, t, rfl, hc⟩ := hn.head
    refine ⟨c, t, rfl, ?_⟩
    unfold IsWs
    rcases hc with rfl | hc
    · decide
    · unfold IsDigit at hc
      refine ⟨?_, ?_, ?_, ?_⟩ <;> u8omega
  | str hs => cases hs; exact ⟨_, _, rfl, by unfold IsWs; decide, by decide, by decide, by decide⟩
  | emptyArr _ | arr _ _ _ | emptyObj _ | obj _ _ _ =>
    exact ⟨_, _, rfl, by unfold IsWs; decide, by decide, by decide, by decide⟩

theorem ElementsText.head {s : List UInt8} {xs : List Json} (h : ElementsText s xs) :
    ∃ c t, s = c :: t ∧ ¬ IsWs c ∧ c ≠ 0x5D ∧ c ≠ 0x7D ∧ c ≠ 0x2C := by
  cases h with
  | one hv => exact hv.head
  | @cons s w₁ w₂ t' v vs hv _ _ _ =>
    obtain ⟨c, t, rfl, hc⟩ := hv.head
    exact ⟨c, t ++ w₁ ++ 0x2C :: w₂ ++ t', by simp, hc⟩

theorem MembersText.head {s : List UInt8} {kvs : List (String × Json)} (h : MembersText s kvs) :
    ∃ t, s = 0x22 :: t := by
  cases h with
  | one hm =>
    cases hm with
    | @mk k w₁ w₂ s key v hk _ _ _ =>
      cases hk with
      | @mk body cs _ => exact ⟨body ++ 0x22 :: (w₁ ++ 0x3A :: (w₂ ++ s)), by simp⟩
  | @cons sm w₃ w₄ t kv kvs hm _ _ _ =>
    cases hm with
    | @mk k w₁ w₂ s key v hk _ _ _ =>
      cases hk with
      | @mk body cs _ =>
        exact ⟨body ++ 0x22 :: (w₁ ++ 0x3A :: (w₂ ++ (s ++ (w₃ ++ 0x2C :: (w₄ ++ t))))), by simp⟩

theorem noWsHead_cons {c : UInt8} {t : List UInt8} (h : ¬ IsWs c) : NoWsHead (c :: t) := by
  intro d hd; simp at hd; subst hd; exact h

theorem noDigitHead_ws {w : List UInt8} (hw : Ws w) {c : UInt8} (hc : ¬ IsDigit c)
    (r : List UInt8) : NoDigitHead (w ++ c :: r) := by
  intro d hd
  cases w with
  | nil => simp at hd; subst hd; exact hc
  | cons e w =>
    simp at hd; subst hd
    have := hw _ List.mem_cons_self
    unfold IsWs at this; unfold IsDigit
    rcases this with rfl | rfl | rfl | rfl <;> decide

theorem not_isDigit_close : ¬ IsDigit 0x5D ∧ ¬ IsDigit 0x7D ∧ ¬ IsDigit 0x2C := by
  unfold IsDigit; decide

theorem ValueText.length_pos {s : List UInt8} {v : Json} (h : ValueText s v) : 0 < s.length := by
  obtain ⟨c, t, rfl, _⟩ := h.head; simp

theorem complete_step (n : Nat)
    (ih : ∀ s : List UInt8, s.length < n →
      (∀ v r, ValueText s v → NoDigitHead r → parseValue (s ++ r) = some (v, r)) ∧
      (∀ xs w r, ElementsText s xs → Ws w → parseElements (s ++ w ++ 0x5D :: r) = some (xs, r)) ∧
      (∀ kvs w r, MembersText s kvs → Ws w → parseMembers (s ++ w ++ 0x7D :: r) = some (kvs, r)))
    (s : List UInt8) (hs : s.length < n + 1) :
      (∀ v r, ValueText s v → NoDigitHead r → parseValue (s ++ r) = some (v, r)) ∧
      (∀ xs w r, ElementsText s xs → Ws w → parseElements (s ++ w ++ 0x5D :: r) = some (xs, r)) ∧
      (∀ kvs w r, MembersText s kvs → Ws w → parseMembers (s ++ w ++ 0x7D :: r) = some (kvs, r)) := by
  have hV : ∀ v r, ValueText s v → NoDigitHead r → parseValue (s ++ r) = some (v, r) := by
    intro v r hv hr
    cases hv with
    | null => rw [parseValue.eq_def]; simp [literal]
    | true => rw [parseValue.eq_def]; simp [literal]
    | false => rw [parseValue.eq_def]; simp [literal]
    | num hn =>
      obtain ⟨c, t, rfl, hc⟩ := hn.head
      have hne : c ≠ 0x22 ∧ c ≠ 0x5B ∧ c ≠ 0x7B ∧ c ≠ 0x6E ∧ c ≠ 0x74 ∧ c ≠ 0x66 := by
        rcases hc with rfl | hc
        · decide
        · unfold IsDigit at hc; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> u8omega
      rw [List.cons_append, parseValue.eq_def]
      simp only [hne, beq_iff_eq, ↓reduceIte]
      rw [← List.cons_append, parseNumber_complete hn hr]
      rfl
    | str hst =>
      cases hst with
      | mk hcs =>
        rw [parseValue.eq_def]
        simp only [List.cons_append, List.append_assoc, BEq.rfl, ↓reduceIte]
        rw [parseStringRest_complete hcs]; rfl
    | emptyArr hw =>
      rw [parseValue.eq_def]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      simp only [show ((0x5B : UInt8) == 0x22) = false from rfl, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
      rw [parseArrayRest_close (skipWs_ws_append_of hw (noWsHead_cons (by unfold IsWs; decide)))]
      rfl
    | @arr w₁ s' w₂ xs hw₁ hes hw₂ =>
      obtain ⟨c, t, hct, hc⟩ := hes.head
      have hlen : s'.length < n := by simp at hs; omega
      rw [parseValue.eq_def]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      simp only [show ((0x5B : UInt8) == 0x22) = false from rfl, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
      have hsk : skipWs (w₁ ++ (s' ++ (w₂ ++ 0x5D :: r))) = s' ++ (w₂ ++ 0x5D :: r) := by
        apply skipWs_ws_append_of hw₁; rw [hct]; exact noWsHead_cons hc.1
      rw [parseArrayRest_open (by rw [hsk, hct]; intro r' h; simp at h; exact hc.2.1 h.1), hsk,
        ← List.append_assoc, (ih s' hlen).2.1 xs w₂ r hes hw₂]
      rfl
    | emptyObj hw =>
      rw [parseValue.eq_def]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      simp only [show ((0x7B : UInt8) == 0x22) = false from rfl,
        show ((0x7B : UInt8) == 0x5B) = false from rfl, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
      rw [parseObjectRest_close (skipWs_ws_append_of hw (noWsHead_cons (by unfold IsWs; decide)))]
      rfl
    | @obj w₁ s' w₂ kvs hw₁ hms hw₂ =>
      obtain ⟨t, hct⟩ := hms.head
      have hlen : s'.length < n := by simp at hs; omega
      rw [parseValue.eq_def]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      simp only [show ((0x7B : UInt8) == 0x22) = false from rfl,
        show ((0x7B : UInt8) == 0x5B) = false from rfl, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
      have hsk : skipWs (w₁ ++ (s' ++ (w₂ ++ 0x7D :: r))) = s' ++ (w₂ ++ 0x7D :: r) := by
        apply skipWs_ws_append_of hw₁; rw [hct]; exact noWsHead_cons (by unfold IsWs; decide)
      rw [parseObjectRest_open (by rw [hsk, hct]; intro r' h; simp at h), hsk,
        ← List.append_assoc, (ih s' hlen).2.2 kvs w₂ r hms hw₂]
      rfl
  refine ⟨hV, ?_, ?_⟩
  · intro xs w r hes hw
    cases hes with
    | one hv =>
      rw [parseElements_eq, List.append_assoc, hV _ _ hv (noDigitHead_ws hw not_isDigit_close.1 r)]
      have := hv.length_pos
      simp only [List.length_append, List.length_cons]
      rw [ite_eq_left (by omega), parseAfterElement_close
        (skipWs_ws_append_of hw (noWsHead_cons (by unfold IsWs; decide)))]
      rfl
    | @cons s₁ w₁ w₂ t v vs hv hw₁ hw₂ ht =>
      have hl₁ : s₁.length < n := by simp at hs; omega
      have hlt : t.length < n := by simp at hs; omega
      obtain ⟨c, t', htc, hc⟩ := ht.head
      have e : s₁ ++ w₁ ++ 0x2C :: w₂ ++ t ++ w ++ 0x5D :: r =
          s₁ ++ (w₁ ++ 0x2C :: (w₂ ++ (t ++ w ++ 0x5D :: r))) := by simp
      rw [e, parseElements_eq,
        (ih s₁ hl₁).1 v _ hv (noDigitHead_ws hw₁ not_isDigit_close.2.2 _)]
      have := hv.length_pos
      simp only [List.length_append, List.length_cons]
      rw [ite_eq_left (by omega), parseAfterElement_comma
        (skipWs_ws_append_of hw₁ (noWsHead_cons (by unfold IsWs; decide))),
        skipWs_ws_append_of hw₂ (by rw [htc]; exact noWsHead_cons hc.1),
        (ih t hlt).2.1 vs w r ht hw]
      rfl
  · intro kvs w r hms hw
    have member : ∀ {sm : List UInt8} {kv : String × Json} {rest : List UInt8},
        MemberText sm kv → sm.length < n + 1 → NoDigitHead rest →
        (∀ c ∈ rest.head?, ¬ IsDigit c) →
        parseMembers (sm ++ rest) = (parseAfterMember rest).map fun (kvs, r) => (kv :: kvs, r) := by
      intro sm kv rest hm hsm hrest _
      cases hm with
      | @mk k w₁ w₂ sv key v hk hw₁ hw₂ hv =>
        cases hk with
        | @mk body cs hcs =>
          have hlv : sv.length < n := by simp at hsm; omega
          obtain ⟨c, t, hsv, hc⟩ := hv.head
          have e : 0x22 :: body ++ [0x22] ++ w₁ ++ 0x3A :: w₂ ++ sv ++ rest =
              0x22 :: (body ++ 0x22 :: (w₁ ++ 0x3A :: (w₂ ++ (sv ++ rest)))) := by simp
          rw [e]
          apply parseMembers_member (parseStringRest_complete hcs _)
            (skipWs_ws_append_of hw₁ (noWsHead_cons (by unfold IsWs; decide)))
          · rw [skipWs_ws_append_of hw₂ (by rw [hsv]; exact noWsHead_cons hc.1)]
            exact (ih sv hlv).1 v rest hv hrest
          · have := hv.length_pos; simp; omega
    cases hms with
    | one hm =>
      rw [List.append_assoc, member hm hs (noDigitHead_ws hw not_isDigit_close.2.1 r)
        (noDigitHead_ws hw not_isDigit_close.2.1 r),
        parseAfterMember_close (skipWs_ws_append_of hw (noWsHead_cons (by unfold IsWs; decide)))]
      rfl
    | @cons sm w₁ w₂ t kv kvs hm hw₁ hw₂ ht =>
      have hpos : 0 < sm.length := by cases hm with | mk hk _ _ _ => cases hk; simp
      have hlt : t.length < n := by simp at hs; omega
      have hsm : sm.length < n + 1 := by simp at hs; omega
      obtain ⟨t', htc⟩ := ht.head
      have e : sm ++ w₁ ++ 0x2C :: w₂ ++ t ++ w ++ 0x7D :: r =
          sm ++ (w₁ ++ 0x2C :: (w₂ ++ (t ++ w ++ 0x7D :: r))) := by simp
      rw [e, member hm hsm (noDigitHead_ws hw₁ not_isDigit_close.2.2 _)
        (noDigitHead_ws hw₁ not_isDigit_close.2.2 _),
        parseAfterMember_comma (skipWs_ws_append_of hw₁ (noWsHead_cons (by unfold IsWs; decide))),
        skipWs_ws_append_of hw₂ (by rw [htc]; exact noWsHead_cons (by unfold IsWs; decide)),
        (ih t hlt).2.2 kvs w r ht hw]
      rfl

/-- **Completeness**: a derivation, followed by a rest that does not
continue it, is read whole. -/
theorem parse_complete (s : List UInt8) :
    (∀ v r, ValueText s v → NoDigitHead r → parseValue (s ++ r) = some (v, r)) ∧
    (∀ xs w r, ElementsText s xs → Ws w → parseElements (s ++ w ++ 0x5D :: r) = some (xs, r)) ∧
    (∀ kvs w r, MembersText s kvs → Ws w → parseMembers (s ++ w ++ 0x7D :: r) = some (kvs, r)) := by
  suffices ∀ n (s : List UInt8), s.length < n →
      (∀ v r, ValueText s v → NoDigitHead r → parseValue (s ++ r) = some (v, r)) ∧
      (∀ xs w r, ElementsText s xs → Ws w → parseElements (s ++ w ++ 0x5D :: r) = some (xs, r)) ∧
      (∀ kvs w r, MembersText s kvs → Ws w → parseMembers (s ++ w ++ 0x7D :: r) = some (kvs, r))
    from this (s.length + 1) s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih => exact complete_step n ih

theorem parseValue_complete {s r : List UInt8} {v : Json} (h : ValueText s v) (hr : NoDigitHead r) :
    parseValue (s ++ r) = some (v, r) := (parse_complete s).1 v r h hr

/-! ## Soundness -/

/-- What each reader's success says, by the grammar. -/
structure Sound (l : List UInt8) : Prop where
  value : ∀ v r, parseValue l = some (v, r) → ∃ s, l = s ++ r ∧ ValueText s v
  arrayRest : ∀ xs r, parseArrayRest l = some (xs, r) →
    ∃ s, l = s ++ r ∧ ValueText (0x5B :: s) (.arr xs)
  elements : ∀ xs r, parseElements l = some (xs, r) →
    ∃ s w, l = s ++ w ++ 0x5D :: r ∧ ElementsText s xs ∧ Ws w
  afterElement : ∀ xs r, parseAfterElement l = some (xs, r) →
    (xs = [] ∧ ∃ w, Ws w ∧ l = w ++ 0x5D :: r) ∨
    (∃ w₁ w₂ s w, l = w₁ ++ 0x2C :: w₂ ++ s ++ w ++ 0x5D :: r ∧ Ws w₁ ∧ Ws w₂ ∧
      ElementsText s xs ∧ Ws w)
  objectRest : ∀ kvs r, parseObjectRest l = some (kvs, r) →
    ∃ s, l = s ++ r ∧ ValueText (0x7B :: s) (.obj kvs)
  members : ∀ kvs r, parseMembers l = some (kvs, r) →
    ∃ s w, l = s ++ w ++ 0x7D :: r ∧ MembersText s kvs ∧ Ws w
  afterMember : ∀ kvs r, parseAfterMember l = some (kvs, r) →
    (kvs = [] ∧ ∃ w, Ws w ∧ l = w ++ 0x7D :: r) ∨
    (∃ w₁ w₂ s w, l = w₁ ++ 0x2C :: w₂ ++ s ++ w ++ 0x7D :: r ∧ Ws w₁ ∧ Ws w₂ ∧
      MembersText s kvs ∧ Ws w)

theorem skipWs_eq_cons {l r : List UInt8} {c : UInt8} (h : skipWs l = c :: r) :
    ∃ w, Ws w ∧ l = w ++ c :: r := by
  obtain ⟨w, hw, hl⟩ := skipWs_split l
  exact ⟨w, hw, by rw [hl, h]⟩

theorem skipWs_length (l : List UInt8) : (skipWs l).length ≤ l.length :=
  (List.dropWhile_suffix _).length_le

theorem sound_step (n : Nat) (ih : ∀ l : List UInt8, l.length < n → Sound l) :
    ∀ l : List UInt8, l.length < n + 1 → Sound l := by
  have hV : ∀ l : List UInt8, l.length < n + 1 →
      ∀ v r, parseValue l = some (v, r) → ∃ s, l = s ++ r ∧ ValueText s v := by
    intro l hl v r h
    match l with
    | [] => rw [parseValue.eq_def] at h; simp at h
    | c :: t =>
      have hlt : t.length < n := by simp at hl; omega
      rw [parseValue.eq_def] at h
      simp only at h
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        cases hs : parseStringRest t with
        | none => rw [hs] at h; simp at h
        | some p =>
          obtain ⟨str, r'⟩ := p
          rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s, rfl, hst⟩ := parseStringRest_sound hs
          exact ⟨0x22 :: s, rfl, .str hst⟩
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        cases hs : parseArrayRest t with
        | none => rw [hs] at h; simp at h
        | some p =>
          obtain ⟨xs, r'⟩ := p
          rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s, rfl, hst⟩ := (ih t hlt).arrayRest xs r' hs
          exact ⟨0x5B :: s, rfl, hst⟩
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        cases hs : parseObjectRest t with
        | none => rw [hs] at h; simp at h
        | some p =>
          obtain ⟨kvs, r'⟩ := p
          rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s, rfl, hst⟩ := (ih t hlt).objectRest kvs r' hs
          exact ⟨0x7B :: s, rfl, hst⟩
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        cases hs : literal [0x75, 0x6C, 0x6C] t with
        | none => rw [hs] at h; simp at h
        | some r' =>
          rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [literal_eq_some hs]
          exact ⟨_, rfl, .null⟩
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        cases hs : literal [0x72, 0x75, 0x65] t with
        | none => rw [hs] at h; simp at h
        | some r' =>
          rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [literal_eq_some hs]
          exact ⟨_, rfl, .true⟩
      split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
        cases hs : literal [0x61, 0x6C, 0x73, 0x65] t with
        | none => rw [hs] at h; simp at h
        | some r' =>
          rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [literal_eq_some hs]
          exact ⟨_, rfl, .false⟩
      · cases hs : parseNumber (c :: t) with
        | none => rw [hs] at h; simp at h
        | some p =>
          obtain ⟨m, r'⟩ := p
          rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s, hst, hn, _⟩ := parseNumber_sound hs
          exact ⟨s, hst, .num hn⟩
  have hE : ∀ l : List UInt8, l.length < n + 1 → ∀ xs r, parseElements l = some (xs, r) →
      ∃ s w, l = s ++ w ++ 0x5D :: r ∧ ElementsText s xs ∧ Ws w := by
    intro l hl xs r h
    rw [parseElements_eq] at h
    cases hv : parseValue l with
    | none => rw [hv] at h; simp at h
    | some p =>
      obtain ⟨v, r₁⟩ := p
      rw [hv] at h
      simp only at h
      split at h
      · rename_i hlt
        cases ha : parseAfterElement r₁ with
        | none => rw [ha] at h; simp at h
        | some q =>
          obtain ⟨vs, r₂⟩ := q
          rw [ha] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s₁, rfl, hs₁⟩ := hV l hl v r₁ hv
          rcases (ih r₁ (by simp at hl hlt; omega)).afterElement vs r₂ ha with
            ⟨rfl, w, hw, rfl⟩ | ⟨w₁, w₂, s, w, rfl, hw₁, hw₂, hes, hw⟩
          · exact ⟨s₁, w, by simp, .one hs₁, hw⟩
          · exact ⟨s₁ ++ w₁ ++ 0x2C :: w₂ ++ s, w, by simp, .cons hs₁ hw₁ hw₂ hes, hw⟩
      · simp at h
  have hM : ∀ l : List UInt8, l.length < n + 1 → ∀ kvs r, parseMembers l = some (kvs, r) →
      ∃ s w, l = s ++ w ++ 0x7D :: r ∧ MembersText s kvs ∧ Ws w := by
    intro l hl kvs r h
    match l with
    | [] => rw [parseMembers.eq_def] at h; simp at h
    | c :: l₁ =>
      by_cases hc : c = 0x22
      · subst hc
        rw [parseMembers_eq] at h
        cases hk : parseStringRest l₁ with
        | none => rw [hk] at h; simp at h
        | some p =>
          obtain ⟨k, r₁⟩ := p
          rw [hk] at h
          simp only at h
          split at h
          · rename_i r₂ hcol
            cases hv : parseValue (skipWs r₂) with
            | none => rw [hv] at h; simp at h
            | some q =>
              obtain ⟨v, r₃⟩ := q
              rw [hv] at h
              simp only at h
              split at h
              · rename_i hlt
                cases ha : parseAfterMember r₃ with
                | none => rw [ha] at h; simp at h
                | some q' =>
                  obtain ⟨kvs', r₄⟩ := q'
                  rw [ha] at h
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨sk, rfl, hsk⟩ := parseStringRest_sound hk
                  obtain ⟨w₁, hw₁, hr₁⟩ := skipWs_eq_cons hcol
                  obtain ⟨w₂, hw₂, hr₂⟩ := skipWs_split r₂
                  have hl₃ : (skipWs r₂).length < n := by
                    have e1 : r₂.length < r₁.length := by rw [hr₁]; simp; omega
                    have := skipWs_length r₂
                    simp only [List.length_cons, List.length_append] at hl
                    omega
                  obtain ⟨sv, hsv, hvt⟩ := (ih _ hl₃).value v r₃ hv
                  have hmem : MemberText (0x22 :: sk ++ w₁ ++ 0x3A :: w₂ ++ sv) (k, v) :=
                    .mk hsk hw₁ hw₂ hvt
                  have hr₂' : r₂ = w₂ ++ sv ++ r₃ := by rw [hr₂, hsv, List.append_assoc]
                  rcases (ih r₃ (by
                      simp only [List.length_cons, List.length_append] at hl hlt; omega)).afterMember
                      kvs' r₄ ha with
                    ⟨rfl, w, hw, rfl⟩ | ⟨w₃, w₄, s, w, rfl, hw₃, hw₄, hms, hw⟩
                  · refine ⟨_, w, ?_, .one hmem, hw⟩
                    rw [hr₁, hr₂']; simp
                  · refine ⟨_, w, ?_, .cons hmem hw₃ hw₄ hms, hw⟩
                    rw [hr₁, hr₂']; simp
              · simp at h
          · simp at h
      · rw [parseMembers.eq_def] at h
        split at h
        · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hc
        · simp at h
  intro l hl
  refine ⟨hV l hl, ?_, hE l hl, ?_, ?_, hM l hl, ?_⟩
  · intro xs r h
    by_cases hc : ∃ r', skipWs l = 0x5D :: r'
    · obtain ⟨r', hr'⟩ := hc
      rw [parseArrayRest_close hr'] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨w, hw, rfl⟩ := skipWs_eq_cons hr'
      exact ⟨w ++ [0x5D], by simp, by simpa using ValueText.emptyArr hw⟩
    · rw [parseArrayRest_open (fun r' h' => hc ⟨r', h'⟩)] at h
      obtain ⟨s, w, hs, hes, hw⟩ := hE (skipWs l) (Nat.lt_of_le_of_lt (skipWs_length l) hl) xs r h
      obtain ⟨w₁, hw₁, hl'⟩ := skipWs_split l
      refine ⟨w₁ ++ s ++ w ++ [0x5D], ?_, ?_⟩
      · rw [hl', hs]; simp
      · simpa using ValueText.arr hw₁ hes hw
  · intro xs r h
    by_cases hc : ∃ r', skipWs l = 0x2C :: r'
    · obtain ⟨r', hr'⟩ := hc
      rw [parseAfterElement_comma hr'] at h
      obtain ⟨w₁, hw₁, rfl⟩ := skipWs_eq_cons hr'
      have hlt : (skipWs r').length < n := by
        have := skipWs_length r'; simp at hl; omega
      obtain ⟨s, w, hs, hes, hw⟩ := (ih _ hlt).elements xs r h
      obtain ⟨w₂, hw₂, hr''⟩ := skipWs_split r'
      right
      exact ⟨w₁, w₂, s, w, by rw [hr'', hs]; simp, hw₁, hw₂, hes, hw⟩
    · by_cases hd : ∃ r', skipWs l = 0x5D :: r'
      · obtain ⟨r', hr'⟩ := hd
        rw [parseAfterElement_close hr'] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w, hw, rfl⟩ := skipWs_eq_cons hr'
        exact .inl ⟨rfl, w, hw, rfl⟩
      · rw [parseAfterElement.eq_def] at h
        split at h
        · rename_i r' h'; exact absurd ⟨r', h'⟩ hc
        · rename_i r' h'; exact absurd ⟨r', h'⟩ hd
        · simp at h
  · intro kvs r h
    by_cases hc : ∃ r', skipWs l = 0x7D :: r'
    · obtain ⟨r', hr'⟩ := hc
      rw [parseObjectRest_close hr'] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨w, hw, rfl⟩ := skipWs_eq_cons hr'
      exact ⟨w ++ [0x7D], by simp, by simpa using ValueText.emptyObj hw⟩
    · rw [parseObjectRest_open (fun r' h' => hc ⟨r', h'⟩)] at h
      obtain ⟨s, w, hs, hms, hw⟩ := hM (skipWs l) (Nat.lt_of_le_of_lt (skipWs_length l) hl) kvs r h
      obtain ⟨w₁, hw₁, hl'⟩ := skipWs_split l
      refine ⟨w₁ ++ s ++ w ++ [0x7D], ?_, ?_⟩
      · rw [hl', hs]; simp
      · simpa using ValueText.obj hw₁ hms hw
  · intro kvs r h
    by_cases hc : ∃ r', skipWs l = 0x2C :: r'
    · obtain ⟨r', hr'⟩ := hc
      rw [parseAfterMember_comma hr'] at h
      obtain ⟨w₁, hw₁, rfl⟩ := skipWs_eq_cons hr'
      have hlt : (skipWs r').length < n := by
        have := skipWs_length r'; simp at hl; omega
      obtain ⟨s, w, hs, hms, hw⟩ := (ih _ hlt).members kvs r h
      obtain ⟨w₂, hw₂, hr''⟩ := skipWs_split r'
      right
      exact ⟨w₁, w₂, s, w, by rw [hr'', hs]; simp, hw₁, hw₂, hms, hw⟩
    · by_cases hd : ∃ r', skipWs l = 0x7D :: r'
      · obtain ⟨r', hr'⟩ := hd
        rw [parseAfterMember_close hr'] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w, hw, rfl⟩ := skipWs_eq_cons hr'
        exact .inl ⟨rfl, w, hw, rfl⟩
      · rw [parseAfterMember.eq_def] at h
        split at h
        · rename_i r' h'; exact absurd ⟨r', h'⟩ hc
        · rename_i r' h'; exact absurd ⟨r', h'⟩ hd
        · simp at h

theorem parse_sound (l : List UInt8) : Sound l := by
  suffices ∀ n (l : List UInt8), l.length < n → Sound l from this (l.length + 1) l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro l h; omega
  | succ n ih => exact sound_step n ih

theorem parseValue_sound {l r : List UInt8} {v : Json} (h : parseValue l = some (v, r)) :
    ∃ s, l = s ++ r ∧ ValueText s v := (parse_sound l).value v r h

/-! ## Texts -/

theorem parseText_sound {l : List UInt8} {v : Json} (h : parseText l = some v) : TextBytes l v := by
  unfold parseText at h
  split at h
  · simp at h
  · rename_i v' r hv
    split at h
    · rename_i hr
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨s, hs, hvt⟩ := parseValue_sound hv
      obtain ⟨w₁, hw₁, hl⟩ := skipWs_split l
      have hw₂ := (skipWs_eq_nil_iff r).mp hr
      rw [hl, hs, ← List.append_assoc]
      exact .mk hw₁ hvt hw₂
    · simp at h

theorem ws_noDigitHead {w : List UInt8} (hw : Ws w) : NoDigitHead w := by
  intro c hc
  cases w with
  | nil => simp at hc
  | cons e w =>
    simp at hc; subst hc
    have := hw _ List.mem_cons_self
    unfold IsWs at this; unfold IsDigit
    rcases this with rfl | rfl | rfl | rfl <;> decide

theorem parseText_complete {l : List UInt8} {v : Json} (h : TextBytes l v) : parseText l = some v := by
  cases h with
  | mk hw₁ hv hw₂ =>
    obtain ⟨c, t, hct, hc⟩ := hv.head
    unfold parseText
    rw [List.append_assoc, skipWs_ws_append_of hw₁ (by rw [hct]; exact noWsHead_cons hc.1),
      parseValue_complete hv (ws_noDigitHead hw₂)]
    simp [(skipWs_eq_nil_iff _).mpr hw₂]

/-- **The parser reads exactly the grammar.** -/
theorem parseJson_eq_some_iff (b : ByteArray) (v : Json) : parseJson b = some v ↔ JsonText b v :=
  ⟨parseText_sound, parseText_complete⟩

namespace Proof

/-- **The grammar is unambiguous**: a JSON text denotes one value. -/
theorem jsonText_det {b : ByteArray} {v₁ v₂ : Json} (h₁ : JsonText b v₁) (h₂ : JsonText b v₂) :
    v₁ = v₂ := by
  have := (parseJson_eq_some_iff b v₁).mpr h₁
  rw [(parseJson_eq_some_iff b v₂).mpr h₂] at this
  exact Option.some.inj this |>.symm

end Proof

end LeanExport.Spec.Json
