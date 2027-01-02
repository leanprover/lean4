module

public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
Simp sets that unfold the semantic judgments by one rule: `impureWp_unfold` for `Impure.Code.Wp` and
`heapWp_unfold` for `Heap.Code.Wp`. Each lemma states that the judgment for a code constructor
amounts to the premises of its rules. The simp sets are registered here since lemmas of both levels
use them.
-/

register_simp_attr impureWp_unfold

register_simp_attr heapWp_unfold
