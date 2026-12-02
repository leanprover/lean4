module

public import Verif.LeanExport.Scan.Kit
import all Verif.LeanExport.Scan.Kit
import all Verif.LeanExport.Scan.LineLoop
import all Verif.LeanExport.Json.ParseCorrect
public import Verif.LeanExport.Json.Parse
import all Verif.LeanExport.Json.Parse
public import Verif.LeanExport.Scan.Schema
import all Verif.LeanExport.Scan.Schema

/-!
# The line scanner reads standard JSON, then the schema

`scanLineFwd b i` (`LeanExport.Scan.Scanner`) reads the
line that starts at `i`.  **`scanLineFwd_ok_iff`**: it returns the
record `r` exactly when the line's bytes are a JSON text
(`Verif.LeanExport.Json.Text`) whose value the format schema decodes to
`r` (`decodeLine`, `Verif.LeanExport.Scan.Schema`), and then the
position it returns is where the next line begins (`0` when no newline
ends the line).  **`scanLineFwd_err_iff`**: it fails exactly when the
line is no such text.  How it reports a failure is not specified.

The line is `lineAt b i`: the bytes from `i` up to the first newline,
or to the end of the array.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)
open LeanExport.Spec.Json (JsonText TextBytes)

/-- The bytes of the line at `i`: up to its newline, or to the end. -/
def lineAt (b : ByteArray) (i : USize) : ByteArray := ⟨⟨lineRest b i⟩⟩

/-- Where the line after the one at `i` begins: past the newline that
ends it, or `0` when no newline does. -/
def nextLine (b : ByteArray) (i : USize) : USize :=
  if (lineRest b i).length < (tailAt b i).length then
    (i.toNat + (lineRest b i).length + 1).toUSize
  else 0

/-- The record of a line by the specification: its bytes are a JSON
text, and the schema decodes the text's value. -/
def lineRecord (line : List UInt8) : Option LineRec :=
  (Json.parseText line).bind fun v => (decodeLine v).toOption

theorem lineRecord_eq_some_iff (line : List UInt8) (r : LineRec) :
    lineRecord line = some r ↔ ∃ v, TextBytes line v ∧ decodeLine v = .ok r := by
  unfold lineRecord
  constructor
  · intro h
    cases hp : Json.parseText line with
    | none => rw [hp] at h; simp at h
    | some v =>
      rw [hp] at h
      refine ⟨v, Json.parseText_sound hp, ?_⟩
      simp only [Option.bind_some] at h
      cases hd : decodeLine v with
      | error e => rw [hd] at h; simp [Except.toOption] at h
      | ok r' => rw [hd] at h; simp [Except.toOption] at h; rw [h]
  · rintro ⟨v, hv, hd⟩
    rw [Json.parseText_complete hv]
    simp [hd, Except.toOption]

/-- The record of a line, read from its first non-blank byte: a value,
decoded, and nothing but whitespace after it. -/
private theorem lineRecord_spec (b : ByteArray) (i : USize) :
    lineRecord (lineRest b i) =
      (valueSpec (fun j => (decodeLine j).toOption) (lineRest b (skipWs b i))).bind
        fun (r, rest) => if Json.skipWs rest = [] then some r else none := by
  unfold lineRecord Json.parseText valueSpec
  rw [lineRest_skipWs]
  cases Json.parseValue (Json.skipWs (lineRest b i)) with
  | none => rfl
  | some p =>
    obtain ⟨v, rest⟩ := p
    simp only [Option.bind_some]
    by_cases h : Json.skipWs rest = []
    · cases hd : (decodeLine v).toOption <;> simp [h, hd]
    · simp only [h, ↓reduceIte, Option.bind_none]
      cases (decodeLine v).toOption <;> simp [h]

private theorem lineSpec_open (t : List UInt8) :
    lineSpec true 0 (none, .absent) t = valueSpec (fun j => (decodeLine j).toOption) (0x7B :: t) := by
  unfold lineSpec objSpec objFrom valueSpec
  rw [parseValue_open_obj]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
  cases Json.parseObjectRest t with
  | none => rfl
  | some p =>
    obtain ⟨kvs, r⟩ := p
    simp only [Option.map_some, Option.bind_some, decodeLine_obj]
    cases decodeRest lineFields 0 lineFin kvs 0 (none, .absent) with
    | none => rfl
    | some o => cases o <;> rfl

private theorem lineObj_agrees (b : ByteArray) (s : USize) (h : byteAt b s = 123) :
    Agrees b s (scanLineLoop b (s + 1) true 0 0 .absent)
      (valueSpec (fun j => (decodeLine j).toOption) (lineRest b s)) := by
  obtain ⟨hv, hc⟩ := byteAt_eq_some h (by decide)
  have hc10 : b.uget s (usizeInBounds b s hv) ≠ 10 := by rw [hc]; decide
  rw [lineRest_of_lt hv hc10, hc, ← lineSpec_open]
  exact (scanLineLoop_agrees b (s + 1) true 0 0 .absent (fun h => absurd h (by decide))
    (by decide)).step hv hc10

private theorem lineObj_none (b : ByteArray) (s : USize) (h : byteAt b s ≠ 123) :
    valueSpec (fun j => (decodeLine j).toOption) (lineRest b s) = none := by
  unfold valueSpec
  cases hp : Json.parseValue (lineRest b s) with
  | none => rfl
  | some p =>
    obtain ⟨j, r⟩ := p
    cases j with
    | obj kvs =>
      obtain ⟨t, ht⟩ := (parseValue_head hp).2 kvs rfl
      exact absurd (byteAt_of_lineRest ht) h
    | _ => rfl

/-- **The scanner is the specification on the line**, list-level: the
record it returns is the line's record, and a failure is a line
without one. -/
theorem scanLineFwd_spec (b : ByteArray) (i : USize) :
    match scanLineFwd b i with
    | .ok r j => lineRecord (lineRest b i) = some r ∧ j = nextLine b i
    | .err _ => lineRecord (lineRest b i) = none := by
  have hL := lineRecord_spec b i
  have hs := skipWs_eq b i
  have hss := lineRest_skipWs b i
  have hsuf : lineRest b (skipWs b i) <:+ lineRest b i := hss ▸ skipWs_suffix b i
  have hsp : skipWs b i = posOf b i (lineRest b (skipWs b i)) := by rw [hss]; exact hs
  unfold scanLineFwd
  generalize skipWs b i = s at hL hsuf hsp ⊢
  by_cases h123 : byteAt b s = 123
  · have h123' : (byteAt b s != 123) = false := by simp [h123]
    simp only [h123', Bool.false_eq_true, ↓reduceIte]
    have hA := (lineObj_agrees b s h123).shift hsuf hsp
    cases hr : scanLineLoop b (s + 1) true 0 0 .absent with
    | err e =>
      rw [hr] at hA
      simp only
      rw [hL, hA.err_inv]; rfl
    | ok r j =>
      rw [hr] at hA
      simp only
      obtain ⟨rest, hspec, hrs, hj⟩ := hA.ok_inv
      have hjr : lineRest b j = rest := by rw [hj, lineRest_posOf hrs]
      have hp : skipWs b j = posOf b i (Json.skipWs rest) := by
        rw [skipWs_eq, hjr, hj]
        exact posOf_shift hrs (List.dropWhile_suffix _)
      have hpr : lineRest b (skipWs b j) = Json.skipWs rest := by rw [lineRest_skipWs, hjr]
      rw [hL, hspec]
      simp only [Option.bind_some]
      generalize skipWs b j = p at hp hpr ⊢
      have hlen : ∀ (hnil : Json.skipWs rest = []), p.toNat = i.toNat + (lineRest b i).length := by
        intro hnil
        rw [hp, toNat_posOf (by rw [hnil]; exact List.nil_suffix), hnil]; simp
      by_cases hpi : p < b.usize
      · by_cases h10 : b.uget p (usizeInBounds b p hpi) = 10
        · have hb : byteAt b p = 10 := by unfold byteAt; simp only [hpi, ↓reduceDIte, h10]
          simp only [hb, BEq.rfl, ↓reduceIte]
          have hnil : Json.skipWs rest = [] := by rw [← hpr, lineRest_nl hpi h10]
          simp only [hnil, ↓reduceIte]
          refine ⟨trivial, ?_⟩
          have h1 := hlen hnil
          have h2 := USize.lt_iff_toNat_lt.mp hpi
          unfold nextLine
          rw [length_tailAt]
          have : (lineRest b i).length < b.usize.toNat - i.toNat := by omega
          simp only [this, ↓reduceIte]
          rw [← h1, toUSize_add]; rfl
        · have hb : (byteAt b p == 10) = false := by
            unfold byteAt; simp only [hpi, ↓reduceDIte]; simpa using h10
          have hle : ¬ b.usize ≤ p := fun h => absurd (USize.lt_of_lt_of_le hpi h) (USize.lt_irrefl _)
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hle]
          have hne : Json.skipWs rest ≠ [] := by rw [← hpr, lineRest_of_lt hpi h10]; simp
          simp [hne]
      · have hb : byteAt b p = 0 := by unfold byteAt; simp only [hpi, ↓reduceDIte]
        have hle : b.usize ≤ p := by
          rw [USize.le_iff_toNat_le]; have := mt USize.lt_iff_toNat_lt.mpr hpi; omega
        simp only [hb, show ((0 : UInt8) == 10) = false from rfl, Bool.false_eq_true, ↓reduceIte, hle]
        have hnil : Json.skipWs rest = [] := by rw [← hpr, lineRest_of_not_lt hpi]
        simp only [hnil, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        have h1 := hlen hnil
        unfold nextLine
        rw [length_tailAt]
        have : ¬ (lineRest b i).length < b.usize.toNat - i.toNat := by
          have := USize.le_iff_toNat_le.mp hle; omega
        simp only [this, ↓reduceIte]
  · have h123' : (byteAt b s != 123) = true := by simpa using h123
    dsimp only
    simp only [h123', ↓reduceIte]
    rw [hL, lineObj_none b s h123]; rfl

/-- **The line scanner reads standard JSON, then the schema.** -/
theorem scanLineFwd_ok_iff (b : ByteArray) (i : USize) (r : LineRec) (j : USize) :
    scanLineFwd b i = .ok r j ↔
      (∃ v, JsonText (lineAt b i) v ∧ decodeLine v = .ok r) ∧ j = nextLine b i := by
  have h := scanLineFwd_spec b i
  have e1 : (∃ v, JsonText (lineAt b i) v ∧ decodeLine v = .ok r) ↔
      lineRecord (lineRest b i) = some r := (lineRecord_eq_some_iff _ r).symm
  rw [e1]
  cases hs : scanLineFwd b i with
  | ok r' j' =>
    rw [hs] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, h2]
    constructor
    · intro he; cases he; exact ⟨rfl, rfl⟩
    · rintro ⟨he, rfl⟩; cases he; rfl
  | err e =>
    rw [hs] at h
    rw [h]
    simp

/-- **A line the scanner refuses is no line of the format.** -/
theorem scanLineFwd_err_iff (b : ByteArray) (i : USize) :
    (∃ e, scanLineFwd b i = .err e) ↔ ¬ ∃ v r, JsonText (lineAt b i) v ∧ decodeLine v = .ok r := by
  have h := scanLineFwd_spec b i
  constructor
  · rintro ⟨e, he⟩ ⟨v, r, hv, hd⟩
    rw [he] at h
    have := (lineRecord_eq_some_iff (lineRest b i) r).mpr ⟨v, hv, hd⟩
    rw [h] at this; cases this
  · intro hn
    cases hs : scanLineFwd b i with
    | err e => exact ⟨e, rfl⟩
    | ok r j =>
      rw [hs] at h
      exact absurd ⟨_, _, ((lineRecord_eq_some_iff _ r).mp h.1).choose_spec⟩ hn

end LeanExport.Scan
