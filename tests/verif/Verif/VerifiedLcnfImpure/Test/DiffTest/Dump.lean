import Lean
import Verif.VerifiedLcnfImpure.Test.Util.Serialize

/-!
Runs the real Lean compiler's impure LCNF pipeline on the mono declarations of
`Verif.VerifiedLcnfImpure.Test.Util.Samples` and records every pass invocation (inputs, outputs,
initial state, attributes, auxiliary declaration cache, and `detectSimpleGround` changes) as JSON.

Usage: `lake env lean --run Verif/VerifiedLcnfImpure/Test/DiffTest/Dump.lean <out.json>`
-/

open Lean Compiler LCNF Ser

namespace VerifDump

def samplesModule : Name := `Verif.VerifiedLcnfImpure.Test.Util.Samples

def mkLCtx (decls : Array (Decl pu)) : LCtx :=
  let b := Binders.ofDecls decls
  let lctx := b.params.foldl (·.addParam ·) {}
  let lctx := b.letDecls.foldl (·.addLetDecl ·) lctx
  b.funDecls.foldl (·.addFunDecl ·) lctx

def liftEnc (x : Except String α) : CoreM α :=
  match x with
  | .ok a => return a
  | .error e => throwError e

def castDecls (decls : Array (Decl pu)) (pu' : Purity) : CoreM (Array (Decl pu')) :=
  if h : pu = pu' then return h ▸ decls else throwError "unexpected purity {pu}, expected {pu'}"

/--
Runs `pass` with fresh `ngen`, `nextIdx := 1`, and the local context built from the binders of
`decls`. Returns the output declarations together with the resulting `ngen` and `nextIdx`.
-/
def runPass (pass : Pass) (decls : Array (Decl pass.phase.toPurity)) (ngen : NameGenerator) :
    CoreM (Array (Decl pass.phaseOut.toPurity) × NameGenerator × Nat) := do
  setNGen ngen
  let s : CompilerM.State := { lctx := mkLCtx decls, nextIdx := 1 }
  let (out, s) ← (pass.run decls { phase := pass.phase, config := {} }).run s
  return (out, ← getNGen, s.nextIdx)

def sigsOf (decls : Array (Decl .impure)) : CoreM (Array Json) := do
  let mut sigs := #[]
  for name in referencedDecls decls do
    if let some sig ← getImpureSignature? name then
      sigs := sigs.push (← liftEnc <| encSignature sig)
  return sigs

def resultLayoutsOf (decls : Array (Decl .impure)) : CoreM (Array Json) := do
  let mut rls := #[]
  for name in referencedDecls decls do
    if let some rl ← getResultLayout? name then
      rls := rls.push (encResultLayout name rl.ctors rl.numObjs)
  return rls

/--
Encodes the impure entries of `auxDeclCacheExt` (newest first). Pure entries never match the impure
keys queried by the impure passes.
-/
def auxDeclCacheOf : CoreM Json := do
  let (keys, m) := auxDeclCacheExt.toEnvExtension.getState (← getEnv)
  let mut entries := #[]
  for key in keys do
    if h : key.pu = .impure then
      let some name := m.find? key | throwError "auxiliary declaration cache key without value"
      let decl : Decl .impure := h ▸ key.decl
      entries := entries.push (json% { decl: $(← liftEnc <| encDecl decl), name: $(encName name) })
  return Json.arr entries

/-- Encodes `@[extern]` attribute data for declarations referenced by `decls`. -/
def externsOf (decls : Array (Decl .impure)) : CoreM (Array Json) := do
  let env ← getEnv
  let mut externs := #[]
  for name in referencedDecls decls do
    if let some data := getExternAttrData? env name then
      externs := externs.push (json% {
        name: $(encName name),
        entries: $(Json.arr (data.entries.toArray.map encExternEntry))
      })
  return externs

def encSimpleGroundArg : SimpleGroundArg → Json
  | .tagged val => tagged "tagged" #[toJson val]
  | .reference n => tagged "reference" #[encName n]
  | .rawReference s => tagged "rawReference" #[.str s]

/-- Must agree with `VerifDiffCheck.encSimpleGroundExpr`. -/
def encSimpleGroundExpr : SimpleGroundExpr → Json
  | .ctor cidx objArgs usizeArgs scalarArgs =>
    tagged "ctor" #[toJson cidx, .arr (objArgs.map encSimpleGroundArg),
      toJson (usizeArgs.map (·.toNat)), toJson (scalarArgs.map (·.toNat))]
  | .string data => tagged "string" #[.str data]
  | .pap func args => tagged "pap" #[encName func, .arr (args.map encSimpleGroundArg)]
  | .nameMkStr args => tagged "nameMkStr" #[.arr (args.map fun (n, h) => .arr #[encName n, toJson h.toNat])]
  | .reference n => tagged "reference" #[encName n]
  | .array elems => tagged "array" #[.arr (elems.map encSimpleGroundArg)]
  | .byteArray data => tagged "byteArray" #[toJson (data.map (·.toNat))]

def simpleGroundArgRefs : SimpleGroundArg → Array Name
  | .reference n => #[n]
  | _ => #[]

def simpleGroundExprRefs : SimpleGroundExpr → Array Name
  | .ctor _ objArgs .. | .array objArgs => objArgs.flatMap simpleGroundArgRefs
  | .pap func args => #[func] ++ args.flatMap simpleGroundArgRefs
  | .nameMkStr args => args.map (·.1)
  | .reference n => #[n]
  | .string .. | .byteArray .. => #[]

def encSimpleGroundEntry (name : Name) (expr : SimpleGroundExpr) : Json :=
  json% { name: $(encName name), expr: $(encSimpleGroundExpr expr) }

/--
Encodes `simpleGroundDeclExt` entries transitively reachable from `decls`.
-/
def simpleGroundOf (decls : Array (Decl .impure)) : CoreM Json := do
  let env ← getEnv
  let mut todo := (referencedDecls decls).toList
  let mut seen : NameSet := {}
  let mut entries := #[]
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some expr := getSimpleGroundExpr env n then
      entries := entries.push (encSimpleGroundEntry n expr)
      todo := (simpleGroundExprRefs expr).toList ++ todo
  return Json.arr entries

/--
Encodes changes to `simpleGroundDeclExt` between `env` and `env'` for declarations referenced by
`decls`.
-/
def simpleGroundChanges (decls : Array (Decl .impure)) (env env' : Environment) : Json :=
  Json.arr <| (referencedDecls decls).filterMap fun n =>
    let expr? := (getSimpleGroundExpr env n).map encSimpleGroundExpr
    let expr'? := (getSimpleGroundExpr env' n).map encSimpleGroundExpr
    if expr?.map (·.compress) == expr'?.map (·.compress) then none
    else some (json% { name: $(encName n), expr: $(expr'?) })

structure Recorder where
  invocations : Array Json := #[]
  counter : Nat := 0

def processScc (sccIdx : Nat) (scc : Array (Decl .pure)) : StateT Recorder CoreM Unit := do
  let (decls, _, _) ← runPass toImpure (← castDecls scc toImpure.phase.toPurity)
    { namePrefix := `_dt_toImpure ++ .mkNum .anonymous sccIdx }
  let mut decls ← castDecls decls .impure
  -- Check `ToImpureDeclsOk.unsavedResultLayouts` and no boxed result layouts on the live environment.
  for name in referencedDecls decls do
    if (← getResultLayout? (mkBoxedName name)).isSome then
      throwError "boxed version {mkBoxedName name} unexpectedly has a result layout"
  for decl in decls do
    if (← getResultLayout? (mkBoxedName decl.name)).isSome then
      throwError "unsaved boxed version {mkBoxedName decl.name} unexpectedly has a result layout"
    let env ← getEnv
    let localRls := resultLayoutExt.getState env
    localRls.forM fun n _ => do
      if let .str p s := n then
        if p == decl.name && s.startsWith "_boxed_const" then
          throwError "unsaved boxed constant {n} unexpectedly has a result layout"
  for pass in builtinPassManager.impurePasses do
    let k := (← get).counter
    modify fun r => { r with counter := r.counter + 1 }
    let ngen : NameGenerator := { namePrefix := .mkNum `_dt k }
    let input ← liftEnc <| encDecls decls
    let lctx := (Binders.ofDecls decls).encode
    let sigs ← sigsOf decls
    let resultLayouts ← resultLayoutsOf decls
    let env ← getEnv
    let exports := decls.filterMap fun decl =>
      if isExport env decl.name then some (encName decl.name) else none
    let externs ← externsOf decls
    let auxDeclCache ← auxDeclCacheOf
    let simpleGround ← simpleGroundOf decls
    let inputDecls := decls
    let (out, ngen', nextIdx') ← runPass pass (← castDecls decls pass.phase.toPurity) ngen
    let outAuxDeclCache ← auxDeclCacheOf
    let env' ← getEnv
    decls ← castDecls out .impure
    let outSigs ← sigsOf decls
    let outResultLayouts ← resultLayoutsOf decls
    let inv := json% {
      index: $(k),
      scc: $(sccIdx),
      pass: $(encName pass.name),
      occurrence: $(pass.occurrence),
      ngen: $(encNameGenerator ngen),
      nextIdx: 1,
      lctx: $(lctx),
      sigs: $(Json.arr sigs),
      resultLayouts: $(Json.arr resultLayouts),
      exports: $(Json.arr exports),
      externs: $(Json.arr externs),
      auxDeclCache: $(auxDeclCache),
      isModule: $(env.header.isModule),
      simpleGround: $(simpleGround),
      input: $(input),
      output: $(← liftEnc <| encDecls decls),
      outSigs: $(Json.arr outSigs),
      outResultLayouts: $(Json.arr outResultLayouts),
      outNgen: $(encNameGenerator ngen'),
      outNextIdx: $(nextIdx'),
      outAuxDeclCache: $(outAuxDeclCache),
      outSimpleGround: $(simpleGroundChanges (inputDecls ++ decls) env env')
    }
    modify fun r => { r with invocations := r.invocations.push inv }

/-- Built-ins assumed `@[extern]` by `Sem.BuiltinsExtern`. -/
def builtinNames : List Name :=
  [``Array.getInternal, ``Array.getInternalBorrowed, ``Array.get!Internal,
   ``Array.get!InternalBorrowed, ``Array.uget, ``Array.ugetBorrowed,
   ``Array.set, ``Array.uset, ``Array.ensureExclusive,
   ``Array.setExclusiveNoDec, ``Array.usetExclusiveNoDec,
   ``ST.Prim.Ref.get, ``ST.Prim.Ref.getField]

def dump : StateT Recorder CoreM Unit := do
  let env ← getEnv
  for f in builtinNames do
    unless isExtern env f do throwError "builtin {f} is not extern"
  let some modIdx := env.getModuleIdx? samplesModule | throwError "module {samplesModule} not imported"
  let monoDecls := monoExt.getModuleEntries env modIdx
  if monoDecls.isEmpty then
    throwError "no mono declarations found in {samplesModule}"
  let sccs ← (splitScc monoDecls).run (phase := .mono)
  let mut i := 0
  for scc in sccs do
    processScc i scc
    i := i + 1

def main (args : List String) : IO UInt32 := do
  let [outPath] := args | IO.eprintln "usage: Dump <out.json>"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := samplesModule }] {}
  let ((_, r), _) ← (dump.run {}).toIO { fileName := "<Dump>", fileMap := default, maxHeartbeats := 0 } { env }
  IO.FS.writeFile outPath (json% { invocations: $(Json.arr r.invocations) }).compress
  IO.println s!"recorded {r.invocations.size} pass invocations"
  return 0

end VerifDump

def main (args : List String) : IO UInt32 := VerifDump.main args
