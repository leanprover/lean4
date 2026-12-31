module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Check unboxed vector construction, conversion, replication and indexing. -/

namespace Lean.Kernel.VM.Core
open Lean Meta Elab Command

def readEnds (read : Fin 3 → Nat) := read 0 + read 2

def partialRead {α : Type} {n : Nat} (v : Vector α n) := v.get

def withOffset (offset : Nat) : Fin 3 → Nat :=
  (#v[offset, 1, offset+3] : Vector Nat 3).get

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected, reads) in [
      (← `((#v[3,5,7]).get ⟨1,by decide⟩ = 5), LBool.true, 1),
      (← `(readEnds (#v[1, 2, 4]).get = 5), .true, 2),
      (← `(readEnds (partialRead #v[1, 2, 4]) = 5), .true, 2),
      (← `(readEnds (withOffset 7) = 17), .true, 2),
      (← `(readEnds (withOffset 8) = 17), .false, 2),
      (← `((#v[3,5,7])[2] = 8), .false, 1),
      (← `((#v[3,5,7]).toArray[2] = 7), .true, 0),
      (← `((#[3,5,7].toVector)[0] = 3), .true, 1),
      (← `((Vector.replicate 8 true)[3] = true), .true, 1),
      (← `((Vector.replicate 0 true).size = 0), .true, 0),
      (← `((#v[#v[3,5],#v[8,9]])[1][0] = 8), .true, 2),
      (← `((#v[#v[3#8,5#8],#v[8#8,9#8]])[0][1] = 8#8), .false, 2)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    let result := run p.val defaultFuel true
    let mut actual := 0
    for d in p.val.decls, count in result.calls do
      if let .prim (.read ..) ``Vector.get _ := d.op then actual := actual + count
    unless reads == actual do logError m!"expected {reads} vector reads for {e}, got {actual}"
    unless evaluate env e == expected do logError m!"wrong result at {e}"
end Lean.Kernel.VM.Core
