module

import all Verif.LeanExport.Scan.Line
import all Verif.LeanExport.Json.ParseCorrect

/-!
The theorems about the export line scanner use only the standard axioms.
-/

@[expose] public section

/--
info: 'LeanExport.Scan.scanLineFwd_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanExport.Scan.scanLineFwd_ok_iff

/--
info: 'LeanExport.Scan.scanLineFwd_err_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanExport.Scan.scanLineFwd_err_iff

/--
info: 'LeanExport.Spec.Json.jsonText_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanExport.Spec.Json.jsonText_det
