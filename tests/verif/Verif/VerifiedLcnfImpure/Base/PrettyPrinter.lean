/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public import Verif.VerifiedLcnfImpure.Base.CompilerM

/-!
The subset of `Lean.Compiler.LCNF.PrettyPrinter` used by the translated passes (for trace and error
messages), over the replacement `CompilerM`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

namespace PP

abbrev M := ReaderT LocalContext CompilerM

def ppFVar (fvarId : FVarId) : M Format :=
  try
    return format (← getBinderName fvarId)
  catch _ =>
    return format fvarId.name

def run (x : M α) : CompilerM α :=
  withOptions (pp.sanitizeNames.set · false) do
    x |>.run ((← get).lctx.toLocalContext (← getPurity))

end PP

end Lean.Compiler.LCNF
