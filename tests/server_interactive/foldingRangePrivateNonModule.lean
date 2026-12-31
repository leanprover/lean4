--^ textDocument/foldingRange
--^ $/lean/extraFoldingRanges
/-!
Folding ranges of kind `private` outside of the module system, where all values are exposed and
only declarations with `private` are private.
-/

def publicDef : Nat :=
  1

private def privateDef : Nat :=
  2

private theorem privateThm : True := by
  trivial

theorem publicThm : True := by
  trivial

#check publicDef
