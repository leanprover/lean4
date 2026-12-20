/-! Interactive features (goal state, hover) inside the tactics of raw term `?(tac)` holes. -/

example (p : Prop) (h : p) : p ∧ True := raw⟦ (@And.intro p @True (?(exact h) : p) (?(trivial) : @True)) ⟧
                                                                   --^ $/lean/plainGoal
example (p : Prop) (h : p) : p ∧ True := raw⟦ (@And.intro p @True (?(exact h) : p) (?(trivial) : @True)) ⟧
                                                                         --^ textDocument/hover

example : True ∧ True := raw⟦ (?(constructor
                                 · trivial
                                 · trivial) : (@And @True @True)) ⟧
                                 --^ $/lean/plainGoal
