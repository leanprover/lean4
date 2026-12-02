module


/-!
# JSON values

The value a JSON text denotes (RFC 8259 §3), as the grammar of
`Verif.LeanExport.Spec.JsonText` reads it.  Two deliberate choices:

* a number is an integer — the grammar has no fractions and no
  exponents (the lean4export format writes none), so `num` carries an
  `Int`, and `-0` is the integer `0`;
* an object is the LIST of its members, in the order they are written,
  duplicates kept: RFC 8259 leaves the meaning of a repeated name to the
  application, and what a repeated or unknown name means is the format
  schema's decision (`Verif.LeanExport.Spec.Schema`), not the
  grammar's.
-/

@[expose] public section

namespace LeanExport.Spec

/-- A JSON value. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))

end LeanExport.Spec
