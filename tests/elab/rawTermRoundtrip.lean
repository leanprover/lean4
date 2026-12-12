import Lean
import Std.Data.DHashMap.Lemmas
import Std.Http.Protocol.H1
import Std.Internal.Sat.AIG.CNF

/-!
Prints the type and value of every constant of a few representative modules as raw terms
(`raw⟦ … ⟧`), parses them again, and checks that the result is the original term. The modules
cover structures and classes (`Init.Core`), structural recursion, matchers and `grind` proofs
(`Init.Data.List.Basic`), well-founded recursion and abstracted proofs (`Init.Data.Array.Basic`,
`Init.Data.Nat.Fold`), string literals (`Init.Data.String.Extra`), `grind`-heavy lemmas
(`Std.Data.DHashMap.Lemmas`), mutual definitions (`Std.Http.Protocol.H1`) and executable `Std`
code (`Std.Internal.Sat.AIG.CNF`).
-/

open Lean Meta Elab.RawTerm

def modules : List Name :=
  [`Init.Core, `Init.Data.List.Basic, `Init.Data.Array.Basic, `Init.Data.Nat.Fold,
   `Init.Data.String.Extra, `Std.Data.DHashMap.Lemmas, `Std.Http.Protocol.H1,
   `Std.Internal.Sat.AIG.CNF]

/-- The constants of module `m`, in a deterministic order. -/
def constantsOf (m : Name) : MetaM (Array ConstantInfo) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwError "module `{m}` is not imported"
  let names := env.header.moduleData[idx.toNat]!.constNames
  return names.filterMap env.find?

#eval show MetaM Unit from do
  for m in modules do
    let cs ← constantsOf m
    if cs.isEmpty then throwError "module `{m}` has no constants"
    for ci in cs do
      for e in [some ci.type, ci.value? (allowOpaque := true)].filterMap id do
        if let some err ← roundtrip e then
          logError m!"{ci.name}: {err}"
