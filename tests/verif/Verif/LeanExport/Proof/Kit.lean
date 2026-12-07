module

public import LeanExport.Scan.Scanner
import all LeanExport.Scan.Scanner
import all LeanExport.Scan.Records

/-!
# The bridge between the line scanner and the JSON reading of a line

The scanner (`LeanExport.Scan.Scanner`) reads a
`ByteArray` at `USize` positions; the JSON parser
(`Verif.LeanExport.Proof.JsonParse`) reads a byte list and returns the unread
rest.  This module is the dictionary between the two.

`bytes b` is the list the scanner can reach (the array cut at
`b.usize`, the whole array whenever it fits in memory), `tailAt b i`
its suffix from `i`, and `lineRest b i` the part of that suffix up to
the first newline: what is left of the LINE at `i`.  The scanner never
reads past a newline, and the parser is run on `lineRest`.

`Agrees b i res spec` is the shape of every bridge theorem: the
scanner's result `res` at `i` and the parser-and-schema result `spec`
on `lineRest b i` both fail, or both succeed with the same value, and
the scanner's position is that of the parser's rest (`posOf`).  The
scanner's error tags and positions are not compared.
-/

@[expose] public section

namespace LeanExport.Scan

/-- A fact about every byte, from one about every number below 256 (which `decide` can check). -/
theorem uint8_forall {P : UInt8 → Prop} (h : ∀ n (h : n < 256), P (UInt8.ofNatLT n h)) :
    ∀ c, P c :=
  fun c => by simpa using h c.toNat c.toNat_lt

/-! ## The bytes a `USize` position reaches -/

/-- The list of the array's bytes, cut at `b.usize` — the whole array
for every array that fits in memory (`bytes_eq_of_size_lt`), and what
a recogniser indexing with machine words sees of one that does not.
`b.data.toList` rather than `b.toList`: the latter is a loop the
kernel cannot unfold on a literal. -/
def bytes (b : ByteArray) : List UInt8 := b.data.toList.take b.usize.toNat

/-- The unread input at position `i`. -/
def tailAt (b : ByteArray) (i : USize) : List UInt8 := (bytes b).drop i.toNat

theorem toNat_usize (b : ByteArray) : b.usize.toNat = b.size % USize.size := by
  simp [ByteArray.usize, Nat.toUSize, USize.size]

theorem toNat_usize_le (b : ByteArray) : b.usize.toNat ≤ b.size := by
  rw [toNat_usize]; exact Nat.mod_le _ _

@[simp] theorem length_bytes (b : ByteArray) : (bytes b).length = b.usize.toNat := by
  simp only [bytes, List.length_take, Array.length_toList]
  exact Nat.min_eq_left (toNat_usize_le b)

theorem bytes_eq_of_size_lt {b : ByteArray} (h : b.size < USize.size) :
    bytes b = b.data.toList := by
  unfold bytes
  rw [toNat_usize, Nat.mod_eq_of_lt h]
  exact List.take_of_length_le (by simp only [Array.length_toList]; exact Nat.le_refl _)

@[simp] theorem length_tailAt (b : ByteArray) (i : USize) :
    (tailAt b i).length = b.usize.toNat - i.toNat := by
  simp [tailAt]

theorem tailAt_of_not_lt {b : ByteArray} {i : USize} (h : ¬ i < b.usize) : tailAt b i = [] := by
  apply List.drop_eq_nil_of_le
  simp only [length_bytes]
  exact Nat.le_of_not_lt (fun h' => h (USize.lt_iff_toNat_lt.mpr h'))

theorem getElem_bytes {b : ByteArray} {k : Nat} (h : k < (bytes b).length) :
    (bytes b)[k] = b.data.toList[k]'(by
      simp only [length_bytes] at h; exact Nat.lt_of_lt_of_le h (toNat_usize_le b)) := by
  simp [bytes]

/-- The step every loop takes: the tail at `i` is the byte at `i`
followed by the tail at `i + 1`. -/
theorem tailAt_of_lt {b : ByteArray} {i : USize} (h : i < b.usize) :
    tailAt b i = b.uget i (usizeInBounds b i h) :: tailAt b (i + 1) := by
  have hi : i.toNat < (bytes b).length := by
    simp only [length_bytes]; exact USize.lt_iff_toNat_lt.mp h
  unfold tailAt
  rw [List.drop_eq_getElem_cons hi, getElem_bytes hi, usizeStep b i h]
  congr 1

theorem byteAt_eq (b : ByteArray) (i : USize) : byteAt b i = (tailAt b i).headD 0 := by
  unfold byteAt
  split
  · next h => rw [tailAt_of_lt h]; rfl
  · next h => rw [tailAt_of_not_lt h]; rfl

theorem toNat_tailAt_lt {b : ByteArray} {i : USize} (h : i < b.usize) :
    i.toNat < (bytes b).length := by
  simp only [length_bytes]; exact USize.lt_iff_toNat_lt.mp h

theorem toNat_lt_size_of_le {b : ByteArray} {n : Nat} (h : n ≤ (bytes b).length) :
    n < USize.size := by
  simp only [length_bytes] at h
  exact Nat.lt_of_le_of_lt h (USize.toNat_lt_size _)

/-- The bytes of a string literal. -/
def lit (s : String) : List UInt8 := s.toUTF8.data.toList

/-- `String.toUTF8` is not exposed to a `module`, but it is `rfl`-equal
to the representation projection `String.toByteArray`, which is; a
literal's bytes are computed by `rw [lit_eq_toByteArray]; rfl` (and
`… ; decide` for a fact about them). -/
theorem lit_eq_toByteArray (s : String) : lit s = s.toByteArray.data.toList := by
  unfold lit; rw [String.toUTF8_eq_toByteArray]

theorem lit_append (a b : String) : lit (a ++ b) = lit a ++ lit b := by
  simp only [lit, String.toUTF8_eq_toByteArray, String.toByteArray_append, ByteArray.data_append,
    Array.toList_append]

/-- A literal that fits in a machine word is its own `bytes`. -/
theorem tailAt_zero_of_size_lt {lit : ByteArray} (h : lit.size < USize.size) :
    tailAt lit 0 = lit.data.toList := by
  simp [tailAt, bytes_eq_of_size_lt h]

/-! ## The rest of a line -/

/-- What is left of the line at `i`: the bytes up to the first newline. -/
def lineRest (b : ByteArray) (i : USize) : List UInt8 := (tailAt b i).takeWhile (· != 10)

theorem lineRest_of_lt {b : ByteArray} {i : USize} (h : i < b.usize)
    (hc : b.uget i (usizeInBounds b i h) ≠ 10) :
    lineRest b i = b.uget i (usizeInBounds b i h) :: lineRest b (i + 1) := by
  unfold lineRest
  rw [tailAt_of_lt h, List.takeWhile_cons]
  simp [hc]

theorem lineRest_nl {b : ByteArray} {i : USize} (h : i < b.usize)
    (hc : b.uget i (usizeInBounds b i h) = 10) : lineRest b i = [] := by
  unfold lineRest
  rw [tailAt_of_lt h, List.takeWhile_cons]
  simp [hc]

theorem lineRest_of_not_lt {b : ByteArray} {i : USize} (h : ¬ i < b.usize) : lineRest b i = [] := by
  unfold lineRest; rw [tailAt_of_not_lt h]; rfl

theorem not_nl_lineRest (b : ByteArray) (i : USize) : 10 ∉ lineRest b i := by
  intro h
  have := List.all_eq_true.mp (List.all_takeWhile (p := (· != (10 : UInt8))) (l := tailAt b i)) 10 h
  simp at this

theorem lineRest_length_le (b : ByteArray) (i : USize) :
    (lineRest b i).length ≤ b.usize.toNat - i.toNat := by
  have := (List.takeWhile_prefix (p := (· != (10 : UInt8))) (l := tailAt b i)).length_le
  simp only [lineRest] at *; rw [length_tailAt] at this; exact this

/-- The line at a later position inside it is a suffix. -/
theorem lt_of_lineRest_ne_nil {b : ByteArray} {i : USize} (h : lineRest b i ≠ []) :
    ∃ h' : i < b.usize, b.uget i (usizeInBounds b i h') ≠ 10 := by
  by_cases hi : i < b.usize
  · refine ⟨hi, fun hc => h (lineRest_nl hi hc)⟩
  · exact absurd (lineRest_of_not_lt hi) h

theorem lineRest_drop (b : ByteArray) (i : USize) (m : Nat) (hm : m ≤ (lineRest b i).length) :
    lineRest b (i.toNat + m).toUSize = (lineRest b i).drop m := by
  induction m generalizing i with
  | zero => simp [Nat.toUSize]
  | succ m ih =>
    have hne : lineRest b i ≠ [] := by intro h; rw [h] at hm; simp at hm
    obtain ⟨hi, hc⟩ := lt_of_lineRest_ne_nil hne
    rw [lineRest_of_lt hi hc] at hm ⊢
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hm
    rw [List.drop_succ_cons, ← ih (i + 1) hm, usizeStep b i hi, Nat.add_assoc, Nat.add_comm 1 m]

/-! ## Positions of rests -/

/-- The position at which the rest `r` of the line at `i` stands. -/
def posOf (b : ByteArray) (i : USize) (r : List UInt8) : USize :=
  (i.toNat + ((lineRest b i).length - r.length)).toUSize

theorem lineRest_add_lt (b : ByteArray) (i : USize) (m : Nat) :
    i.toNat + m ≤ i.toNat + (lineRest b i).length → i.toNat + m < USize.size := by
  intro h
  have h1 := lineRest_length_le b i
  have h2 := USize.toNat_lt_size b.usize
  by_cases hi : i.toNat ≤ b.usize.toNat
  · omega
  · have : lineRest b i = [] := lineRest_of_not_lt (fun h' => hi (Nat.le_of_lt (USize.lt_iff_toNat_lt.mp h')))
    rw [this] at h; simp at h
    have := USize.toNat_lt_size i; omega

theorem toNat_posOf {b : ByteArray} {i : USize} {r : List UInt8} (_hr : r <:+ lineRest b i) :
    (posOf b i r).toNat = i.toNat + ((lineRest b i).length - r.length) := by
  have := lineRest_add_lt b i ((lineRest b i).length - r.length) (by omega)
  simp [posOf, Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt this]

theorem lineRest_posOf {b : ByteArray} {i : USize} {r : List UInt8} (hr : r <:+ lineRest b i) :
    lineRest b (posOf b i r) = r := by
  unfold posOf
  rw [lineRest_drop b i _ (by omega)]
  obtain ⟨t, ht⟩ := hr
  have := congrArg List.length ht
  simp only [List.length_append] at this
  rw [← ht, show (t ++ r).length - r.length = t.length by simp, List.drop_left]

/-- Positions chain: a rest of the line at a later position `j` stands
where it stands as a rest of the line at `i`. -/
theorem posOf_shift {b : ByteArray} {i : USize} {r' r : List UInt8} (hr' : r' <:+ lineRest b i)
    (hr : r <:+ r') : posOf b (posOf b i r') r = posOf b i r := by
  have h1 := toNat_posOf hr'
  have h2 := hr.length_le
  have h3 := hr'.length_le
  have h4 := lineRest_posOf hr'
  show ((posOf b i r').toNat + ((lineRest b (posOf b i r')).length - r.length)).toUSize = _
  rw [h4, h1]
  unfold posOf
  congr 1
  omega

/-! ## Agreement -/

/-- The scanner's result at `i` and the specification's on the line at
`i` agree: both fail, or both give the same value, the scanner's
position being where the specification's rest stands. -/
def Agrees (b : ByteArray) (i : USize) : ScanRes α → Option (α × List UInt8) → Prop
  | .ok x e, some (y, r) => x = y ∧ r <:+ lineRest b i ∧ e = posOf b i r
  | .err _, none => True
  | _, _ => False

end LeanExport.Scan
