/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Unavailable

/-! A branch that cannot be compiled produces a stuck value if reached.
This also covers the impossible cases in dependent pattern matches. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def lowerArm {env : Decls} (next : Lower env)
    (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) : Output env Γ e ds :=
  match next Γ e ds with
  | some arm => arm
  | none => blockedCall Γ e ds .bottom

-- A closure containing an impossible elimination can still be passed around.
-- Give it the expected result layout. Calling it reaches a stuck instruction.
def impossible {env : Decls} (Γ : List Slot) (e ty : Expr) (ds : DeclBuffer env) :
    Output env Γ e ds :=
  (blockedCall Γ e ds .bottom).initial ty

end Lean.Kernel.VM.Core
