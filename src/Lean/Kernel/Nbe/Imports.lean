/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Environment
import all Lean.Environment
import all Lean.ConstMap

namespace Lean.Kernel.Nbe

public theorem find_eq_of_imports {env env' : Environment} {n : Name}
    (base : env.constants.map₁ = env'.constants.map₁)
    (local₁ : env.constants.map₂.find? n = none)
    (local₂ : env'.constants.map₂.find? n = none) :
    env.find? n = env'.find? n := by
  simp only [Environment.find?, ConstMap.find?, local₁, local₂, base]

end Lean.Kernel.Nbe
