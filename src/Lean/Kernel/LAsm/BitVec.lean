/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
@[expose] public section

namespace Lean.Kernel.LAsm
open Lean.Kernel.LAsm

protected abbrev BitVec.unsigned {n : Nat} (x : BitVec n) : Int := x.toNat

end Lean.Kernel.LAsm
