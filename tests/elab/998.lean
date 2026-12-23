module

import Lean
import all Init.NotationExtra
import all Lean.ResolveName

/-! Regression test for #998. Register nested recursive functions as simp lemmas. -/

set_option maxHeartbeats 100000
attribute [simp] Array.findIdx?Impl.loop
attribute [simp] Lean.resolveLocalNameCore.loop

-- Mathlib
-- attribute [simp] BinaryHeap.heapifyDown
-- attribute [simp] ByteSlice.forIn.loop
-- attribute [simp] Lean.Export.exportName   -- Fixed see 998Export.lean
-- attribute [simp] Lean.Export.exportLevel  -- Fixed see 998Export.lean
-- attribute [simp] Array.heapSort.loop
