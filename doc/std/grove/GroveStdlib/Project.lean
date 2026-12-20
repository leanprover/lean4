/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import GroveStdlib.Std
import GroveStdlib.Generated

namespace GroveStdlib

def config : Grove.Framework.Project.Configuration where
  projectNamespace := `GroveStdlib

def project : Grove.Framework.Project where
  config := config
  rootNode := GroveStdlib.std
  restoreState := GroveStdlib.Generated.restoreState
  renamings := #[]

def imports : Array Lean.Name := #[`Init, `Std, `Lean]

end GroveStdlib
