module

public import LeanExport.Scan.Writer
public import LeanExport.Scan.Scanner
import Verif.LeanExport.Proof.Line
import Verif.LeanExport.Proof.WriterBytes
import all Verif.LeanExport.Spec.Line
import all Verif.LeanExport.Spec.JsonText

/-!
# The scanner reads what the writer writes

`writeLine r b` appends the compact JSON text of `lineJson r` and a newline
(`Verif.LeanExport.Proof.WriterBytes`); that text is a JSON text of the value without a newline
(`Verif.LeanExport.Proof.WriterText`), and the schema decodes the value to `r`
(`Verif.LeanExport.Proof.WriterJson`). By `scanLineFwd_ok_iff`, the scanner then returns `r` and
the position after the newline.
-/

public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)
open LeanExport.Spec.Json

theorem takeWhile_append_nl {l : List UInt8} (h : 10 ∉ l) :
    (l ++ [10]).takeWhile (· != 10) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : x ≠ 10 := fun e => h (e ▸ List.mem_cons_self)
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using hx),
      ih (fun hl => h (List.mem_cons_of_mem _ hl))]

namespace Proof

/-- **The scanner reads back the line the writer writes.** -/
theorem scanLineFwd_writeLine (r : LineRec) (b : ByteArray) (h : (writeLine r b).size < USize.size) :
    scanLineFwd (writeLine r b) b.usize = .ok r (writeLine r b).usize := by
  have hd := writeLine_data r b
  have hnl := (rendered (lineJson r)).2
  generalize hL : render (lineJson r) = L at hd hnl
  generalize hw : writeLine r b = w at hd h ⊢
  have hsize : w.size = b.size + L.length + 1 := by
    have := congrArg List.length hd
    simp only [List.length_append, Array.length_toList, List.length_singleton] at this
    exact this
  have hb : b.usize.toNat = b.size := by rw [toNat_usize, Nat.mod_eq_of_lt (by omega)]
  have hw' : w.usize.toNat = w.size := by rw [toNat_usize, Nat.mod_eq_of_lt h]
  have hrest : (w.data.toList.take w.usize.toNat).drop b.usize.toNat = L ++ [10] := by
    rw [hw', hb, hd, List.take_of_length_le (by simp [hsize]; omega), List.append_assoc,
      List.drop_left' (by simp)]
  have hline : lineAt w b.usize = ⟨⟨L⟩⟩ := by
    simp only [lineAt, hrest, takeWhile_append_nl hnl]
  refine (scanLineFwd_ok_iff w b.usize r w.usize).mpr ⟨⟨lineJson r, ?_, ?_⟩, ?_⟩
  · rw [hline]
    show TextBytes L _
    have := TextBytes.mk ws_nil (hL ▸ (rendered (lineJson r)).1) ws_nil
    simpa using this
  · exact decodeLine_lineJson r
  · simp only [nextLine, hrest, takeWhile_append_nl hnl, List.length_append, List.length_singleton]
    simp only [Nat.lt_add_one, ↓reduceIte, hb, ← hsize]
    rfl

end Proof

end LeanExport.Scan
