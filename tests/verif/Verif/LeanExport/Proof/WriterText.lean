module

public import LeanExport.Scan.Writer
import all LeanExport.Scan.Writer
public import Verif.LeanExport.Proof.Kit
import all Verif.LeanExport.Proof.Kit
public import Verif.LeanExport.Proof.JsonParseCorrect
import all Verif.LeanExport.Proof.JsonParseCorrect
import all Verif.LeanExport.Spec.JsonText

/-!
# Compact JSON text

`render v` is the compact JSON text of a value: no whitespace, numbers in decimal, strings escaped
byte by byte as `LeanExport.Scan.pushEscaped` does (`escByte`). `render_valueText` shows that it is a
derivation of `v` in the grammar of `Verif.LeanExport.Spec.JsonText`, and `nl_not_mem_render` that it
contains no newline.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)
open LeanExport.Spec.Json

/-! ## Escaping and digits -/

/-- The bytes `pushEscaped` writes for one byte of a string. -/
def escByte (c : UInt8) : List UInt8 :=
  if c = 34 then [92, 34]
  else if c = 92 then [92, 92]
  else if c < 32 then
    if c = 10 then [92, 110]
    else if c = 13 then [92, 114]
    else [92, 117, 48, 48, hexDigit (c / 16), hexDigit (c % 16)]
  else [c]

/-- The decimal digits of `n`, most significant first. -/
def natBytes (n : Nat) : List UInt8 :=
  if n < 10 then [48 + n.toUInt8] else natBytes (n / 10) ++ [48 + (n % 10).toUInt8]

/-- A string's JSON text: its bytes escaped, between quotes. -/
def strBytes (s : String) : List UInt8 := 34 :: (lit s).flatMap escByte ++ [34]

/-! ## The printer -/

mutual

/-- The compact JSON text of a value. -/
def render : Json → List UInt8
  | .null => [110, 117, 108, 108]
  | .bool true => [116, 114, 117, 101]
  | .bool false => [102, 97, 108, 115, 101]
  | .num n => if 0 ≤ n then natBytes n.toNat else 45 :: natBytes n.natAbs
  | .str s => strBytes s
  | .arr [] => [91, 93]
  | .arr (x :: xs) => 91 :: render x ++ renderElems xs ++ [93]
  | .obj [] => [123, 125]
  | .obj ((k, v) :: kvs) => 123 :: strBytes k ++ 58 :: render v ++ renderMembers kvs ++ [125]

/-- The array elements after the first, each after its comma. -/
def renderElems : List Json → List UInt8
  | [] => []
  | x :: xs => 44 :: render x ++ renderElems xs

/-- The object members after the first, each after its comma. -/
def renderMembers : List (String × Json) → List UInt8
  | [] => []
  | (k, v) :: kvs => 44 :: strBytes k ++ 58 :: render v ++ renderMembers kvs

end

/-! ## Numbers -/

theorem digit_toNat {k : Nat} (h : k < 10) : (48 + k.toUInt8).toNat = 48 + k := by
  simp [UInt8.toNat_add, Nat.toUInt8, UInt8.toNat_ofNat]; omega

theorem natBytes_digits (n : Nat) : ∀ d ∈ natBytes n, IsDigit d := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold natBytes
    split
    · simp only [List.mem_singleton, forall_eq, IsDigit]
      constructor <;> u8omega
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact ih (n / 10) (by omega) d hd
      · have := digit_toNat (k := n % 10) (by omega)
        constructor <;> u8omega

theorem digitsValue_natBytes (n : Nat) : digitsValue (natBytes n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold natBytes
    split
    · have := digit_toNat (k := n) (by omega)
      simp [digitsValue, this]
    · have := digit_toNat (k := n % 10) (by omega)
      have h := ih (n / 10) (by omega)
      unfold digitsValue at h ⊢
      simp only [List.foldl_append, h, List.foldl_cons, List.foldl_nil, this]
      omega

theorem natBytes_cons {n : Nat} (hn : 1 ≤ n) : ∃ d ds, natBytes n = d :: ds ∧ 0x31 ≤ d := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold natBytes
    split
    · have := digit_toNat (k := n) (by omega)
      exact ⟨_, _, rfl, by u8omega⟩
    · obtain ⟨d, ds, h, hd⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨d, ds ++ _, by rw [h]; rfl, hd⟩

theorem intText_natBytes (n : Nat) : IntText (natBytes n) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : natBytes 0 = [48] := by unfold natBytes; rfl
    rw [this]; exact IntText.zero
  · obtain ⟨d, ds, h, hd⟩ := natBytes_cons hn
    have hall := natBytes_digits n
    rw [h] at hall
    have := IntText.digits (ds := ds) hd (hall d List.mem_cons_self).2
      (fun c hc => hall c (List.mem_cons_of_mem _ hc))
    rwa [← h, digitsValue_natBytes] at this

/-! ## Strings -/

theorem escByte_plain {b : UInt8} (h : IsPlain b) : escByte b = [b] := by
  obtain ⟨h1, h2, h3⟩ := h
  have : ¬ b < 32 := by u8omega
  simp [escByte, h2, h3, this]

theorem flatMap_escByte_plain : ∀ {l : List UInt8}, (∀ b ∈ l, IsPlain b) → l.flatMap escByte = l
  | [], _ => rfl
  | b :: l, h => by
    rw [List.flatMap_cons, escByte_plain (h b List.mem_cons_self),
      flatMap_escByte_plain (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

theorem hexValue?_hexDigit : ∀ d : UInt8, d < 16 → Json.hexValue? (hexDigit d) = some d.toNat :=
  uint8_forall (by decide +kernel)

theorem isPlain_of_ge {b : UInt8} (h : 0x80 ≤ b) : IsPlain b := by
  refine ⟨?_, ?_, ?_⟩ <;> u8omega

/-- A character's escaped encoding is a derivation of it. -/
theorem strChar_esc (c : Char) : StrChar ((String.utf8EncodeChar c).flatMap escByte) c := by
  rcases utf8EncodeChar_bytes c with ⟨hlt, he⟩ | ⟨hge, hall⟩
  · have hx : (c.val.toUInt8).toNat = c.toNat := by
      rw [UInt32.toNat_toUInt8]
      show c.val.toNat % 256 = c.val.toNat
      have : c.toNat = c.val.toNat := rfl
      omega
    rw [he, List.flatMap_singleton]
    unfold escByte
    split
    · rename_i h
      have : c = '"' := Char.toNat_inj.mp (by rw [← hx, h]; rfl)
      subst this; exact .escaped .quote
    split
    · rename_i h
      have : c = '\\' := Char.toNat_inj.mp (by rw [← hx, h]; rfl)
      subst this; exact .escaped .backslash
    split
    · split
      · rename_i h
        have : c = '\n' := Char.toNat_inj.mp (by rw [← hx, h]; rfl)
        subst this; exact .escaped .linefeed
      split
      · rename_i h
        have : c = '\r' := Char.toNat_inj.mp (by rw [← hx, h]; rfl)
        subst this; exact .escaped .carriageReturn
      rename_i h3 _ _
      have h48 : Json.hexValue? 48 = some 0 := by decide
      have := Hex4.mk h48 h48 (hexValue?_hexDigit (c.val.toUInt8 / 16) (by u8omega))
        (hexValue?_hexDigit (c.val.toUInt8 % 16) (by u8omega))
      apply StrChar.unicode
      have e : c.val.toNat = ((0 * 16 + 0) * 16 + (c.val.toUInt8 / 16).toNat) * 16 +
          (c.val.toUInt8 % 16).toNat := by
        simp only [UInt8.toNat_div, UInt8.toNat_mod, hx]
        have : c.toNat = c.val.toNat := rfl
        simp only [UInt8.reduceToNat]
        omega
      rw [e]; exact this
    · rename_i h1 h2 h3
      rw [← he]
      have hp := (plainChar_iff c).mpr (fun b hb => by
        rw [he, List.mem_singleton] at hb
        subst hb
        exact ⟨by u8omega, h1, h2⟩)
      exact .unescaped hp.1 hp.2.1 hp.2.2
  · rw [flatMap_escByte_plain (fun b hb => isPlain_of_ge (hall b hb))]
    have hp := (plainChar_iff c).mpr (fun b hb => isPlain_of_ge (hall b hb))
    exact .unescaped hp.1 hp.2.1 hp.2.2

theorem strChars_esc : ∀ cs : List Char,
    StrChars ((cs.flatMap String.utf8EncodeChar).flatMap escByte) cs
  | [] => .nil
  | c :: cs => by
    rw [List.flatMap_cons, List.flatMap_append]
    exact .cons (strChar_esc c) (strChars_esc cs)

theorem lit_toList (s : String) : lit s = s.toList.flatMap String.utf8EncodeChar := by
  rw [lit_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode]

theorem stringText_strBytes (s : String) : StringText (strBytes s) s := by
  have := StringText.mk (strChars_esc s.toList)
  rw [String.ofList_toList] at this
  rw [strBytes, lit_toList]
  exact this

/-! ## No newline -/

theorem nl_not_mem_escByte (b : UInt8) : 10 ∉ escByte b := by
  unfold escByte
  split; · decide
  split; · decide
  split
  · split; · decide
    split; · decide
    rename_i h1 h2 h3 h4 h5
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
      (intro h; have := congrArg UInt8.toNat h; simp [hexDigit] at this; split at this <;> u8omega)
  · rename_i h
    simp only [List.mem_singleton]
    intro e; subst e; exact h (by decide)

theorem nl_not_mem_strBytes (s : String) : 10 ∉ strBytes s := by
  intro h
  simp only [strBytes, List.mem_cons, List.mem_append, List.mem_flatMap] at h
  rcases h with (h | ⟨b, _, h⟩) | h
  · exact absurd h (by decide)
  · exact nl_not_mem_escByte b h
  · simp at h

theorem nl_not_mem_natBytes (n : Nat) : 10 ∉ natBytes n := fun h => by
  have := (natBytes_digits n 10 h).1
  exact absurd this (by decide)

/-! ## The printer is correct -/

/-- What `render` guarantees of a value's text. -/
def Rendered (v : Json) : Prop := ValueText (render v) v ∧ 10 ∉ render v

theorem ws_nil : Ws [] := fun _ h => nomatch h

theorem elems_of : ∀ (x : Json) (xs : List Json), (∀ y ∈ x :: xs, Rendered y) →
    ElementsText (render x ++ renderElems xs) (x :: xs) ∧ 10 ∉ render x ++ renderElems xs
  | x, [], h => by
    simp only [renderElems, List.append_nil]
    exact ⟨.one (h x List.mem_cons_self).1, (h x List.mem_cons_self).2⟩
  | x, y :: ys, h => by
    have ih := elems_of y ys (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hx := h x List.mem_cons_self
    have := ElementsText.cons hx.1 ws_nil ws_nil ih.1
    refine ⟨by simpa [renderElems] using this, ?_⟩
    have := hx.2
    simp_all [renderElems]

theorem members_of : ∀ (k : String) (v : Json) (kvs : List (String × Json)),
    (∀ p ∈ (k, v) :: kvs, Rendered p.2) →
    MembersText (strBytes k ++ 58 :: render v ++ renderMembers kvs) ((k, v) :: kvs) ∧
      10 ∉ strBytes k ++ 58 :: render v ++ renderMembers kvs
  | k, v, [], h => by
    have hv := h (k, v) List.mem_cons_self
    have hm := MemberText.mk (stringText_strBytes k) ws_nil ws_nil hv.1
    have := nl_not_mem_strBytes k
    have := hv.2
    refine ⟨.one (by simpa [renderMembers] using hm), ?_⟩
    simp_all [renderMembers]
  | k, v, (k', v') :: kvs, h => by
    have ih := members_of k' v' kvs (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hv := h (k, v) List.mem_cons_self
    have hm := MemberText.mk (stringText_strBytes k) ws_nil ws_nil hv.1
    have := MembersText.cons hm ws_nil ws_nil ih.1
    refine ⟨by simpa [renderMembers] using this, ?_⟩
    have := nl_not_mem_strBytes k
    have := hv.2
    simp_all [renderMembers]

mutual

theorem rendered : ∀ v : Json, Rendered v
  | .null => ⟨.null, by decide⟩
  | .bool true => ⟨.true, by decide⟩
  | .bool false => ⟨.false, by decide⟩
  | .num n => by
    unfold Rendered render
    split
    · rename_i h
      have := NumberText.nonneg (intText_natBytes n.toNat)
      rw [Int.toNat_of_nonneg h] at this
      exact ⟨.num this, nl_not_mem_natBytes _⟩
    · rename_i h
      have := NumberText.neg (intText_natBytes n.natAbs)
      rw [show -(n.natAbs : Int) = n by omega] at this
      refine ⟨.num this, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by decide, nl_not_mem_natBytes _⟩
  | .str s => ⟨.str (stringText_strBytes s), nl_not_mem_strBytes s⟩
  | .arr [] => ⟨.emptyArr ws_nil, by decide⟩
  | .arr (x :: xs) => by
    have h := elems_of x xs (renderedAll (x :: xs))
    have := ValueText.arr ws_nil h.1 ws_nil
    unfold Rendered render
    refine ⟨by simpa using this, ?_⟩
    have := h.2
    simp_all
  | .obj [] => ⟨.emptyObj ws_nil, by decide⟩
  | .obj ((k, v) :: kvs) => by
    have h := members_of k v kvs (renderedAllM ((k, v) :: kvs))
    have := ValueText.obj ws_nil h.1 ws_nil
    unfold Rendered render
    refine ⟨by simpa using this, ?_⟩
    have := h.2
    simp_all

theorem renderedAll : ∀ xs : List Json, ∀ y ∈ xs, Rendered y
  | [] => fun _ h => nomatch h
  | x :: xs => fun y hy => by
    rcases List.mem_cons.mp hy with e | hy
    · rw [e]; exact rendered x
    · exact renderedAll xs y hy

theorem renderedAllM : ∀ kvs : List (String × Json), ∀ p ∈ kvs, Rendered p.2
  | [] => fun _ h => nomatch h
  | (k, v) :: kvs => fun p hp => by
    rcases List.mem_cons.mp hp with e | hp
    · rw [e]; exact rendered v
    · exact renderedAllM kvs p hp

end

end LeanExport.Scan
