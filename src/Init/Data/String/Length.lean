/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia Markus Himmel
-/
module

prelude
public import Init.Data.String.Basic
import Init.Data.Char.Lemmas
import Init.Data.Array.Count
import Init.Data.List.Count

public section

namespace String

/--
Returns the length of a string in Unicode code points.

Examples:
* `"".length = 0`
* `"abc".length = 3`
* `"L∃∀N".length = 4`
-/
@[extern "lean_string_length", expose, tagged_return]
def length (b : @& String) : Nat :=
  b.toList.length

@[simp]
theorem Internal.size_toArray {b : String} : (String.Internal.toArray b).size = b.length := by
  rw [Array.size_eq_length_toList, Internal.toList_toArray]; rfl

theorem length_toList {s : String} : s.toList.length = s.length := (rfl)

@[simp]
theorem length_ofList {l : List Char} : (String.ofList l).length = l.length := by
  rw [← String.length_toList, String.toList_ofList]

@[deprecated String.length_ofList (since := "2025-10-30")]
theorem _root_.List.length_asString {l : List Char} : (String.ofList l).length = l.length :=
  String.length_ofList

@[simp] theorem length_empty : "".length = 0 := by simp [← length_toList, toList_empty]

@[simp]
theorem length_singleton {c : Char} : (String.singleton c).length = 1 := by
  simp [← length_toList]

@[simp] theorem length_push (c : Char) : (String.push s c).length = s.length + 1 := by
  simp [← length_toList]

@[simp] theorem length_pushn (c : Char) (n : Nat) : (pushn s c n).length = s.length + n := by
  rw [pushn_eq_iterate_push]; induction n <;> simp [Nat.iterate, Nat.add_assoc, *]

@[simp] theorem length_append (s t : String) : (s ++ t).length = s.length + t.length := by
  simp [← length_toList]

/-- The UTF-8 encoding of a character contains exactly one byte that is not a continuation byte. -/
@[simp]
theorem countP_not_isUTF8ContinuationByte_utf8EncodeChar {c : Char} :
    (String.utf8EncodeChar c).countP (fun b => !b.isUTF8ContinuationByte) = 1 := by
  have h := @UInt8.isUTF8ContinuationByte_getElem_utf8EncodeChar c
  have hne := @String.utf8EncodeChar_ne_nil c
  generalize String.utf8EncodeChar c = l at h hne
  match l, hne with
  | b :: l, _ =>
    rw [List.countP_cons, List.countP_eq_zero.2]
    · have h₀ := @h 0 (by simp)
      rw [List.getElem_cons_zero] at h₀
      simpa using h₀
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' := @h (i + 1) (by simpa)
      rw [List.getElem_cons_succ] at hi'
      simpa using hi'

/--
The length of a string is the number of bytes of its UTF-8 encoding that are not continuation
bytes, that is, that do not have the form `0b10xxxxxx`.
-/
theorem length_eq_countP_not_isUTF8ContinuationByte {s : String} :
    s.length = s.toByteArray.data.countP (fun b => !b.isUTF8ContinuationByte) := by
  rw [← utf8Encode_toList, ← length_toList]
  show _ = (s.toList.flatMap String.utf8EncodeChar).toArray.countP _
  rw [List.countP_toArray]
  induction s.toList with
  | nil => simp
  | cons c l ih => simp [List.flatMap_cons, List.countP_append, ih, Nat.add_comm]

end String

namespace Char

@[deprecated String.length_singleton +typeChanged (since := "2026-02-12")]
theorem length_toString (c : Char) : c.toString.length = 1 := by
  simp

end Char
