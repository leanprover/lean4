prelude
import SyntheticMathlib

/-!
The document of the `completion` benchmark. It imports only the synthetic environment that
`Generate.lean` builds, and thus uses only syntax that is built into Lean. All declarations of the
environment are in the namespace `Syn`.
`Mathlib.lean` is the same document for the real Mathlib. Keep the scenarios of the two documents
the same. See `Client.lean` for the format of the annotations.
-/

-- scenario: id-1char term "a"
-- scenario: id-2char term "ad"
-- scenario: id-local term "h"
-- scenario: id-namespace term "Syn.Real."
-- scenario: namespace-name term "Syn.MeasureTheo"
-- scenario: id-prefix term "Syn.Nat.add_"
-- scenario: id-long term "Syn.List.map_eq"
-- scenario: id-1char-open open "a"
-- scenario: dot-structure term "hf."
-- scenario: dot-list term "l."
-- scenario: dot-real term "x."
-- scenario: dot-prefix term "l.ma"
-- scenario: dotid dotid "."
-- scenario: dotid-prefix dotid ".e"

def termSite {α : Type} (f : α → α) (hf : Syn.Continuous α α) (l : Syn.List α) (x : Syn.Real) :
    Syn.Option α :=
  /-@term-/

def dotIdSite {α : Type} : Syn.Option α :=
  /-@dotid-/

namespace Syn.MeasureTheory
open Syn.Set Syn.Finset Syn.Filter

def openSite {α : Type} (s : Syn.Set α) : Syn.List α :=
  /-@open-/

end Syn.MeasureTheory
