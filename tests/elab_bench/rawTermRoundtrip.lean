import Lean
import Std.Data.DHashMap.Lemmas
import Std.Data.DTreeMap.Internal.Balancing
import Std.Http.Protocol.H1
import Std.Internal.Sat.AIG.CNF

/-!
Prints the type and value of every constant of some modules as raw terms (`raw⟦ … ⟧`) and parses
them again, measuring printing and parsing separately. The modules are those of
`tests/elab/rawTermRoundtrip.lean` plus some with large proofs (`Init.Data.BitVec.Lemmas`,
`Std.Data.DTreeMap.Internal.Balancing`, `Init.Data.Vector.Extract`).
-/

open Lean Meta Elab.RawTerm

def modules (bench : Bool) : List Name :=
  if bench then
    [`Init.Core, `Init.Data.List.Basic, `Init.Data.Array.Basic, `Init.Data.Nat.Fold,
     `Init.Data.String.Extra, `Std.Data.DHashMap.Lemmas, `Std.Http.Protocol.H1,
     `Std.Internal.Sat.AIG.CNF, `Init.Data.BitVec.Lemmas, `Std.Data.DTreeMap.Internal.Balancing,
     `Init.Data.Vector.Extract]
  else
    [`Init.Data.String.Extra]

#eval show MetaM Unit from do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let env ← getEnv
  let mut delabNs := 0
  let mut parseNs := 0
  let mut bytes := 0
  for m in modules bench do
    let some idx := env.getModuleIdx? m | throwError "module `{m}` is not imported"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? n | continue
      for e in [some ci.type, ci.value? (allowOpaque := true)].filterMap id do
        let t0 ← IO.monoNanosNow
        let s ← Delab.exprToRaw e
        let t1 ← IO.monoNanosNow
        let r ← parse s (allowHoles := false)
        let t2 ← IO.monoNanosNow
        unless r.expr == stripMData e do throwError "{n}: roundtrip mismatch"
        delabNs := delabNs + (t1 - t0)
        parseNs := parseNs + (t2 - t1)
        bytes := bytes + s.utf8ByteSize
  IO.println s!"measurement: raw_roundtrip_print {delabNs.toFloat / 1e9} s"
  IO.println s!"measurement: raw_roundtrip_parse {parseNs.toFloat / 1e9} s"
  IO.println s!"measurement: raw_roundtrip_parse_throughput {bytes.toFloat / (parseNs.toFloat / 1e9) / 1e6} MB/s"
  IO.println s!"measurement: raw_roundtrip_size {bytes} B"
