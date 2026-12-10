module

public import Verif.LeanExport.Spec.Line
public import Verif.LeanExport.Spec.JsonText
public import Verif.LeanExport.Spec.Schema
public import LeanExport.Scan.Scanner
public import LeanExport.Scan.Writer
import Verif.LeanExport.Proof.Line
import Verif.LeanExport.Proof.JsonParseCorrect
import Verif.LeanExport.Proof.Writer

/-!
# The export line scanner and writer are correct

The main theorems about `LeanExport.Scan.scanLineFwd`, the scanner behind `LeanExport.parseStream`,
and `LeanExport.Scan.writeLine`, the writer behind the exporter. Their statements use only the
specification in `Verif/LeanExport/Spec/`:

* `Spec/Json.lean`: JSON values, with objects as lists of members;
* `Spec/JsonText.lean`: `JsonText`, the RFC 8259 grammar as a relation between bytes and values;
* `Spec/Schema.lean`: `decodeLine`, the export format's schema from a JSON value to a line record;
* `Spec/Line.lean`: `lineAt` and `nextLine`, how an export is cut into lines.

They also mention the scanner, the writer, and their records (`LineRec` and the records it contains,
in `src/LeanExport/Scan/Records.lean`).

This file and `Spec/` are the specification; changes to them need review. The proofs in
`Verif/LeanExport/Proof/` may change with the implementation.
-/

public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)
open LeanExport.Spec.Json (JsonText)

/-- The scanner returns a record exactly when the line is a JSON text whose value the schema
decodes to that record; it then returns where the next line starts. -/
theorem scanLineFwd_ok_iff (b : ByteArray) (i : USize) (r : LineRec) (j : USize) :
    scanLineFwd b i = .ok r j ↔
      (∃ v, JsonText (lineAt b i) v ∧ decodeLine v = some r) ∧ j = nextLine b i :=
  Proof.scanLineFwd_ok_iff b i r j

/-- The scanner fails exactly when the line is not a JSON text that the schema decodes. -/
theorem scanLineFwd_err_iff (b : ByteArray) (i : USize) :
    (∃ e, scanLineFwd b i = .err e) ↔ ¬ ∃ v r, JsonText (lineAt b i) v ∧ decodeLine v = some r :=
  Proof.scanLineFwd_err_iff b i

/-- The scanner reads back every line the writer writes, and continues after its newline. -/
theorem scanLineFwd_writeLine (r : LineRec) (b : ByteArray) (h : (writeLine r b).size < USize.size) :
    scanLineFwd (writeLine r b) b.usize = .ok r (writeLine r b).usize :=
  Proof.scanLineFwd_writeLine r b h

end LeanExport.Scan

namespace LeanExport.Spec.Json

/-- The grammar is unambiguous: a JSON text denotes one value. -/
theorem jsonText_det {b : ByteArray} {v₁ v₂ : Json} (h₁ : JsonText b v₁) (h₂ : JsonText b v₂) :
    v₁ = v₂ :=
  Proof.jsonText_det h₁ h₂

end LeanExport.Spec.Json
