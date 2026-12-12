import Mathlib

/-!
The document of the `completion` benchmark for the real Mathlib. The test suite does not use it.
Use it to compare the synthetic environment with Mathlib, see `README.md`. Keep its scenarios the
same as the scenarios of `Synthetic.lean`, without the namespace `Syn`. See `Client.lean` for the
format of the annotations.
-/

-- scenario: id-1char term "a"
-- scenario: id-2char term "ad"
-- scenario: id-local term "h"
-- scenario: id-namespace term "Real."
-- scenario: namespace-name term "MeasureTheo"
-- scenario: id-prefix term "Nat.add_"
-- scenario: id-long term "List.map_eq"
-- scenario: id-1char-open open "a"
-- scenario: dot-structure term "hf."
-- scenario: dot-list term "l."
-- scenario: dot-real term "x."
-- scenario: dot-prefix term "l.ma"
-- scenario: dotid dotid "."
-- scenario: dotid-prefix dotid ".e"

def termSite {α : Type} [TopologicalSpace α] (f : α → α) (hf : Continuous f) (l : List α)
    (x : ℝ) : Option α :=
  /-@term-/

def dotIdSite {α : Type} : Option α :=
  /-@dotid-/

namespace MeasureTheory
open Set Finset Filter

def openSite {α : Type} (s : Set α) : List α :=
  /-@open-/

end MeasureTheory
