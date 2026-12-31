/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Spec

/-! The VM stores terms in compiler frames. Only the refinement proofs need their representation. -/

namespace Lean.Kernel.VM.Refinement

public def SourceTerm : Type := Lean.Kernel.VM.Spec.Term

end Lean.Kernel.VM.Refinement
