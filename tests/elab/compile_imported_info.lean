module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil
public import Lean.ConstMap
import all Lean.ConstMap
meta import Lean.Environment

/-! Check direct retrieval of imported declarations together with entry and index lookups. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def infoFor (t : @& ImportedConsts ConstantInfo) (n : @& Name) :=
  t.findConstCached? n

public def importedName? (t : @& ImportedConsts ConstantInfo) (n : @& Name) : Bool :=
  (t.findConstCached? n).isSome

run_meta do
  let t := (← getEnv).toKernelEnv.constants.map₁
  for root in [t, ← t.withCache, ImportedConsts.empty, ← ImportedConsts.empty.withCache] do
    for n in [``Nat.succ, ``Nat.add, ``Lean.Expr, ``List.map, `missingCachedDecl] do
      let entry := root.findEntry? n
      let expected := entry.map fun (info, _) => info.name
      let before := infoFor root n
      let full := root.findConstEntryCached? n
      let after := infoFor root n
      unless importedName? root n == entry.isSome && before.map (·.name) == expected && after.map (·.name) == expected &&
          full.map (·.1.name) == expected && root.findConstModIdxCached? n == entry.map (·.2) do
        throwError "lookup mismatch for {n}"
  let (decls, _) ← collectUsedDecls #[``infoFor]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  unless c.contains "lean_imported_consts_find_info_raw(" do
    throwError "missing direct declaration lookup"
  let (decls, _) ← collectUsedDecls #[``importedName?]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  unless c.contains "lean_imported_consts_find_info_raw(" && !c.contains "lean_mk_ctor_1_1_0(" do
    throwError "unexpected allocation in lookup"
  unless c.contains "lean_internal_is_stage0(" && !c.contains "lean_uint8_once(" do
    throwError "the bootstrap check is cached on the lookup path"

example (t : ImportedConsts ConstantInfo) (n : Name) :
    t.findConstCached? n = (t.findConstEntryCached? n).map Prod.fst := rfl
