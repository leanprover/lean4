import Verif.VerifiedLcnfImpure.Test.Util.Serialize
import Verif.VerifiedLcnfImpure.Passes.UnboxResults
import Verif.VerifiedLcnfImpure.Passes.SimpCase
import Verif.VerifiedLcnfImpure.Passes.ElimDead
import Verif.VerifiedLcnfImpure.Passes.PushProj
import Verif.VerifiedLcnfImpure.Passes.ResetReuse
import Verif.VerifiedLcnfImpure.Passes.InferBorrow
import Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import Verif.VerifiedLcnfImpure.Passes.Toposort
import Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import Verif.VerifiedLcnfImpure.Passes.ExpandResetReuse
import Verif.VerifiedLcnfImpure.Passes.CoalesceRC
import Verif.VerifiedLcnfImpure.Passes.SimpleGroundExpr
import Verif.VerifiedLcnfImpure.Passes.Visibility

/-!
Replays the pass invocations recorded by `Test/DiffTest/Dump.lean` against the verified pass
translations in `Passes/` and asserts that each pass produces the exact same output declarations,
name generator state, auxiliary declaration cache, and simple-ground annotations as the real
compiler.
-/

open Lean Compiler LCNF Ser

namespace VerifDiffCheck

/-- Verified pass translations, looked up by name and occurrence. -/
def registry : Array Pass := #[
  unboxResults,
  elimDeadVars (phase := .impure) (occurrence := 0),
  simpCase,
  pushProj (occurrence := 0),
  pushProj (occurrence := 1),
  insertResetReuse,
  inferBorrow,
  explicitBoxing,
  toposortPass,
  explicitRc,
  expandResetReuse,
  coalesceRC,
  detectSimpleGround,
  inferVisibility (phase := .impure)
]

/-- Passes proved to return their input declarations unchanged. -/
def identityPasses : Array Name := #[`detectSimpleGround, `inferVisibility]

def findPass? (name : Name) (occurrence : Nat) : Option Pass :=
  registry.find? fun p => p.name == name && p.occurrence == occurrence

def mkLCtx (decls : Array (Decl pu)) : LCtx :=
  let b := Binders.ofDecls decls
  let lctx := b.params.foldl (·.addParam ·) {}
  let lctx := b.letDecls.foldl (·.addLetDecl ·) lctx
  b.funDecls.foldl (·.addFunDecl ·) lctx

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

def castDecls (decls : Array (Decl pu)) (pu' : Purity) : Except String (Array (Decl pu')) :=
  if h : pu = pu' then return h ▸ decls else throw s!"unexpected purity {pu}, expected {pu'}"

def encSimpleGroundArg : SimpleGroundArg → Json
  | .tagged val => tagged "tagged" #[toJson val]
  | .reference n => tagged "reference" #[encName n]
  | .rawReference s => tagged "rawReference" #[.str s]

/-- Must agree with `VerifDump.encSimpleGroundExpr`. -/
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

def decSimpleGroundArg (j : Json) : DecodeM SimpleGroundArg := do
  let (tag, args) ← getTagged "SimpleGroundArg" j
  match tag with
  | "tagged" => return .tagged (← getNat (← arg! tag args 0))
  | "reference" => return .reference (← decName (← arg! tag args 0))
  | "rawReference" => return .rawReference (← getStr (← arg! tag args 0))
  | _ => fail "SimpleGroundArg" j

def decSimpleGroundArgs (j : Json) : DecodeM (Array SimpleGroundArg) := do
  (← getArr "SimpleGroundArgs" j).mapM decSimpleGroundArg

def decNats (j : Json) : DecodeM (Array Nat) := do (← getArr "Nats" j).mapM getNat

def decSimpleGroundExpr (j : Json) : DecodeM SimpleGroundExpr := do
  let (tag, args) ← getTagged "SimpleGroundExpr" j
  match tag with
  | "ctor" =>
    return .ctor (← getNat (← arg! tag args 0)) (← decSimpleGroundArgs (← arg! tag args 1))
      ((← decNats (← arg! tag args 2)).map UInt64.ofNat) ((← decNats (← arg! tag args 3)).map UInt8.ofNat)
  | "string" => return .string (← getStr (← arg! tag args 0))
  | "pap" => return .pap (← decName (← arg! tag args 0)) (← decSimpleGroundArgs (← arg! tag args 1))
  | "nameMkStr" =>
    return .nameMkStr (← (← getArr tag (← arg! tag args 0)).mapM fun a => do
      return (← decName (← arg! tag (← getArr tag a) 0), UInt64.ofNat (← getNat (← arg! tag (← getArr tag a) 1))))
  | "reference" => return .reference (← decName (← arg! tag args 0))
  | "array" => return .array (← decSimpleGroundArgs (← arg! tag args 0))
  | "byteArray" => return .byteArray ((← decNats (← arg! tag args 0)).map UInt8.ofNat)
  | _ => fail "SimpleGroundExpr" j

/-- Encodes `simpleGroundDeclExt` changes between `env` and `env'` on `decls`. -/
def simpleGroundChanges (decls : Array (Decl .impure)) (env env' : Environment) : Json :=
  Json.arr <| (referencedDecls decls).filterMap fun n =>
    let expr? := (getSimpleGroundExpr env n).map encSimpleGroundExpr
    let expr'? := (getSimpleGroundExpr env' n).map encSimpleGroundExpr
    if expr?.map (·.compress) == expr'?.map (·.compress) then none
    else some (json% { name: $(encName n), expr: $(expr'?) })

/-- Whether `ds₁` and `ds₂` agree up to alpha-renaming of parameters and binders. -/
def declsAlphaEqv (ds₁ ds₂ : Array (Decl .impure)) : Bool :=
  ds₁.size == ds₂.size && (ds₁.zip ds₂).all fun (d₁, d₂) =>
    match d₁.value, d₂.value with
    | .code c₁, .code c₂ => (AlphaEqv.withParams d₁.params d₂.params (AlphaEqv.eqv c₁ c₂)).run {}
    | .extern .., .extern .. => true
    | _, _ => false

def decAuxDeclCache (j : Json) : DecodeM (List (AuxDeclCacheKey × Name)) := do
  let entries ← (← getArr "auxDeclCache" j).mapM fun e => do
    return ((⟨.impure, ← decDecl (← field e "decl")⟩ : AuxDeclCacheKey), ← decName (← field e "name"))
  return entries.toList

/-- Encodes impure entries of `cache` in the same format as `Test/DiffTest/Dump.lean`. -/
def encAuxDeclCache (cache : List (AuxDeclCacheKey × Name)) : Except String Json := do
  let mut entries := #[]
  for (key, name) in cache do
    if h : key.pu = .impure then
      let decl : Decl .impure := h ▸ key.decl
      entries := entries.push (json% { decl: $(← encDecl decl), name: $(encName name) })
  return Json.arr entries

inductive Outcome where
  | skipped
  | ok
  | mismatch (msg : String)

def checkInvocation (env : Environment) (inv : Json) : IO Outcome := do
  let name ← liftDec <| decName (← liftDec <| field inv "pass")
  let occurrence ← liftDec <| getNat (← liftDec <| field inv "occurrence")
  if identityPasses.contains name &&
      (← liftDec <| field inv "input").compress != (← liftDec <| field inv "output").compress then
    return .mismatch "output differs from the input"
  let some pass := findPass? name occurrence | return .skipped
  if (← liftDec <| getBool (← liftDec <| field inv "isModule")) then
    return .mismatch "recorded in a module environment, which the replay does not model"
  let input ← liftDec <| decDecls (← liftDec <| field inv "input")
  let ngen ← liftDec <| decNameGenerator (← liftDec <| field inv "ngen")
  let nextIdx ← liftDec <| getNat (← liftDec <| field inv "nextIdx")
  let sigs ← liftDec <| (← liftDec <| getArr "sigs" (← liftDec <| field inv "sigs")).mapM decSignature
  let rls ← liftDec <| (← liftDec <| getArr "resultLayouts" (← liftDec <| field inv "resultLayouts")).mapM decResultLayout
  let exports ← liftDec <| (← liftDec <| getArr "exports" (← liftDec <| field inv "exports")).mapM decName
  let env ← IO.ofExcept <| exports.foldlM (init := env) fun env n => exportAttr.setParam env n n
  let externs ← liftDec <| (← liftDec <| getArr "externs" (← liftDec <| field inv "externs")).mapM
    fun j => return (← decName (← field j "name"),
      { entries := (← (← getArr "entries" (← field j "entries")).mapM decExternEntry).toList : ExternAttrData })
  let env ← IO.ofExcept <| externs.foldlM (init := env) fun env (n, d) => externAttr.setParam env n d
  let simpleGround ← liftDec <| (← liftDec <| getArr "simpleGround" (← liftDec <| field inv "simpleGround")).mapM
    fun j => return (← decName (← field j "name"), ← decSimpleGroundExpr (← field j "expr"))
  let env := simpleGround.foldl (init := env) fun env (n, e) => addSimpleGroundDecl env n e
  let auxDeclCache ← liftDec <| decAuxDeclCache (← liftDec <| field inv "auxDeclCache")
  let lctxExpected ← liftDec <| field inv "lctx"
  if (Binders.ofDecls input).encode.compress != lctxExpected.compress then
    return .mismatch "local context differs from the recorded one"
  let s : CompilerM.State := {
    lctx := mkLCtx input
    nextIdx
    ngen
    env
    impureSigs := sigs.foldl (fun m sig => m.insert sig.name sig) {}
    resultLayouts := rls.foldl (fun m (n, rl) => m.insert n { ctors := rl.ctors, numObjs := rl.numObjs }) {}
    auxDeclCache
  }
  let x : CompilerM (Array (Decl .impure)) := do
    let .ok decls := castDecls input pass.phase.toPurity | throwError "unexpected input phase"
    let out ← pass.run decls
    let .ok out := castDecls out .impure | throwError "unexpected output phase"
    return out
  match (x { phase := pass.phase, config := {} }).run s with
  | .error e => return .mismatch s!"translated pass failed: {← e.toMessageData.toString}"
  | .ok (out, s') =>
    let some outJson := (encDecls out).toOption | return .mismatch "cannot encode output"
    let expected ← liftDec <| field inv "output"
    if outJson.compress != expected.compress then
      return .mismatch s!"output differs\nexpected: {expected.compress}\nactual:   {outJson.compress}"
    let outNgen ← liftDec <| field inv "outNgen"
    if (encNameGenerator s'.ngen).compress != outNgen.compress then
      return .mismatch s!"final name generator differs: expected {outNgen.compress}, actual {(encNameGenerator s'.ngen).compress}"
    let outNextIdx ← liftDec <| getNat (← liftDec <| field inv "outNextIdx")
    if s'.nextIdx != outNextIdx then
      return .mismatch s!"final nextIdx differs: expected {outNextIdx}, actual {s'.nextIdx}"
    let some cacheJson := (encAuxDeclCache s'.auxDeclCache).toOption
      | return .mismatch "cannot encode final auxiliary declaration cache"
    let outCache ← liftDec <| field inv "outAuxDeclCache"
    if cacheJson.compress != outCache.compress then
      return .mismatch s!"final auxiliary declaration cache differs\nexpected: {outCache.compress}\nactual:   {cacheJson.compress}"
    let sgJson := simpleGroundChanges (input ++ out) env s'.env
    let outSg ← liftDec <| field inv "outSimpleGround"
    if sgJson.compress != outSg.compress then
      return .mismatch s!"simple ground declarations differ\nexpected: {outSg.compress}\nactual:   {sgJson.compress}"
    return .ok

/-- Replays all pass invocations recorded in `path` and reports any mismatches. -/
def run (path : String) : IO UInt32 := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let invocations ← liftDec <| getArr "invocations" (← liftDec <| field json "invocations")
  let env ← mkEmptyEnvironment
  let mut checked : Std.HashMap (Name × Nat) Nat := {}
  let mut changed : Std.HashMap (Name × Nat) Nat := {}
  let mut changedAlpha : Std.HashMap (Name × Nat) Nat := {}
  let mut groundMarked := 0
  let mut groundSeeded := 0
  let mut skipped := 0
  let mut failures := 0
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    let input ← liftDec <| decDecls (← liftDec <| field inv "input")
    match ← checkInvocation env inv with
    | .skipped => skipped := skipped + 1
    | .ok =>
      let key := (name, ← liftDec <| getNat (← liftDec <| field inv "occurrence"))
      checked := checked.alter key (some <| ·.getD 0 + 1)
      if (← liftDec <| field inv "input").compress != (← liftDec <| field inv "output").compress then
        changed := changed.alter key (some <| ·.getD 0 + 1)
      let output ← liftDec <| decDecls (← liftDec <| field inv "output")
      if !declsAlphaEqv input output then
        changedAlpha := changedAlpha.alter key (some <| ·.getD 0 + 1)
      if name == `detectSimpleGround then
        let entries (k : String) : IO Nat := do
          return (← liftDec <| getArr k (← liftDec <| field inv k)).size
        groundMarked := groundMarked + (← entries "outSimpleGround")
        groundSeeded := groundSeeded + (← entries "simpleGround")
    | .mismatch msg =>
      failures := failures + 1
      let idx := (field inv "index").toOption.map (·.compress) |>.getD "?"
      let pass := (field inv "pass").toOption.map (·.compress) |>.getD "?"
      IO.eprintln s!"MISMATCH in invocation {idx} of pass {pass}: {msg}"
  for p in registry do
    let key := (p.name, p.occurrence)
    IO.println s!"{p.name} (occurrence {p.occurrence}): {checked.getD key 0} invocations matched, {changed.getD key 0} of which changed the code, {changedAlpha.getD key 0} of which not up to renaming"
  for name in identityPasses do
    IO.println s!"{name}: {checked.getD (name, 0) 0} invocations returned their input"
  IO.println s!"detectSimpleGround: {groundMarked} declarations marked as simple ground by matched invocations, which read {groundSeeded} recorded marks of referenced declarations"
  IO.println s!"inferVisibility: {checked.getD (`inferVisibility, 0) 0} matched invocations, all outside a module environment, where the pass changes no state"
  IO.println s!"{skipped} invocations of passes without translation skipped, {failures} mismatches"
  return if failures == 0 then 0 else 1

end VerifDiffCheck
