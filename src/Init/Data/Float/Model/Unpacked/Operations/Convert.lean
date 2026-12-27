/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Float.Model.Unpacked.Round

-- This file is part of the logical model for floats which authors of float libraries
-- need to rely on.
@[expose] public section

namespace Float.Model.UnpackedFloat

/--
Converts a float to the given specification, rounding finite floats to nearest with ties to even.
`NaN`, infinities and zeroes are kept, including their sign.

Applied to a float unpacked from another format, this is the IEEE 754 `convertFormat` operation.
-/
def convert (spec : Format) : UnpackedFloat → UnpackedFloat
  | .notANumber => .notANumber
  | .infinity s => .infinity s
  | .zero s => .zero s
  | .finite s m e _ => round spec s m e

end Float.Model.UnpackedFloat
