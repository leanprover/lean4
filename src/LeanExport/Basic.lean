/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean
public import Std.Data.HashMap.Basic
public import LeanExport.Scan.Writer
public import LeanExport.IndexSet

/-!
# Writer for the Lean 4 NDJSON export format

Serializes an `Environment`'s constants as newline-delimited JSON. See `doc/dev/export_format.md`
for the format itself.
-/

open Lean
open Std (HashMap)
open LeanExport.Scan

instance : Inhabited NameRec := ⟨.num 0 0⟩
instance : Inhabited LevelRec := ⟨.succ 0⟩
instance : Inhabited ExprRec := ⟨.bvar 0⟩

def Lean.BinderInfo.toRec : BinderInfo → BinderInfoRec
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

def Lean.ReducibilityHints.toRec : ReducibilityHints → HintsRec
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular n => .regular n.toNat

def Lean.QuotKind.spelling : QuotKind → String
  | type => "type"
  | ctor => "ctor"
  | lift => "lift"
  | ind => "ind"

def Lean.DefinitionSafety.spelling : DefinitionSafety → String
  | «unsafe» => "unsafe"
  | safe => "safe"
  | «partial» => "partial"

def Lean.KVMap.toJson (kvs: Lean.KVMap) : Json :=
  .mkObj <| kvs.entries.map (fun (k, v) => (k.toString, reprStr v))

namespace LeanExport

public structure Context where
  env : Environment
  /-- The output not yet written to stdout. -/
  out : IO.Ref ByteArray

/--
An expression compared with `Expr.equal`, so that expressions that differ only in binder names or
binder information get separate export nodes. The kernel tells nested inductive occurrences apart
by binder information.
-/
public structure ExprKey where
  expr : Expr
deriving Inhabited

public instance : BEq ExprKey := ⟨fun a b => a.expr.equal b.expr⟩
public instance : Hashable ExprKey := ⟨fun a => a.expr.hash⟩

public structure State where
  visitedNames : IndexSet Name := IndexSet.empty.push .anonymous
  visitedLevels : IndexSet Level := IndexSet.empty.push .zero
  visitedExprs : IndexSet ExprKey := {}
  visitedConstants : NameHashSet := {}
  noMDataExprs : HashMap ExprKey Expr := HashMap.emptyWithCapacity 100000
  exportMData : Bool := false
  exportUnsafe : Bool := false
  ignoreMissing : Bool := false
  /-- Maps the name of an inductive type to a list of names of corresponding recursors.
  This is used to facilitate exporting of related inductives, constructors, and recursors as a unit. -/
  recursorMap : NameMap NameSet := {}

public abbrev M := ReaderT Context <| StateT State IO

/-- Output is written to stdout in chunks of about this many bytes. -/
def chunkSize : Nat := 1 <<< 20

/-- Writes the buffered output to stdout. -/
def flushOut (out : IO.Ref ByteArray) : IO Unit := do
  let b ← out.modifyGet fun b => (b, ByteArray.emptyWithCapacity (chunkSize + chunkSize / 4))
  (← IO.getStdout).write b

/-- Appends to the output buffer, writing it out once it holds a chunk. -/
@[inline] def emit (f : ByteArray → ByteArray) : M Unit := do
  let out := (← read).out
  out.modify f
  if (← out.get).size ≥ chunkSize then
    flushOut out

public def M.run (env : Environment) (act : M α) : IO α := do
  let out ← IO.mkRef (ByteArray.emptyWithCapacity (chunkSize + chunkSize / 4))
  let a ← StateT.run' (s := {}) do
    ReaderT.run (r := { env, out }) do
      act
  flushOut out
  (← IO.getStdout).flush
  return a

/--
Initialize the exporter state from an environment and cli options.
The `recursorMap` maps each inductive declaration's name to the list
of relevant recursors, which is used to ensure that for any inductive
declaration, the inductives, constructors, and recursors are exported
together in that order.
-/
public def initState (env : Environment) (cliOptions : List String := []) : M Unit := do
  let mut recursorMap : NameMap NameSet := {}
  for (_, constInfo) in env.constants do
    if let .recInfo recVal := constInfo then
      for indName in recVal.all do
        recursorMap := recursorMap.alter indName <|
          fun
          | none => some <| NameSet.empty.insert recVal.name
          | some recNames => some <| recNames.insert recVal.name
  modify fun st => { st with
    exportMData   := cliOptions.any (· == "--export-mdata")
    exportUnsafe  := cliOptions.any (· == "--export-unsafe")
    ignoreMissing := cliOptions.any (· == "--ignore-missing")
    recursorMap
  }

/--
For a given primitive (name, level, expr) to be exported:
IFF it's been seen before, return its index within the export file
IFF it has not been seen before, add it to the cache, write its line with `write` into the export, and return its cache index.
-/
@[inline]
def getIdx [Hashable α] [BEq α] [Inhabited α] (x : α) (getM : State → IndexSet α) (setM : State → IndexSet α → State) (rec : M σ) (write : Nat → σ → ByteArray → ByteArray) : M Nat := do
  let m ← getM <$> get
  if let some idx := m.find? x then
    return idx
  let s ← rec
  let m ← getM <$> get
  let idx := m.size
  if idx ≥ IndexSet.maxSize then
    throw <| .userError s!"cannot export more than {IndexSet.maxSize} distinct objects of one kind"
  emit (write idx s)
  modify fun st => setM st ((getM st).push x)
  return idx

def dumpName (n : Name) : M Nat :=
  getIdx n (·.visitedNames) ({ · with visitedNames := · })
    (write := fun i r => writeLine (.name i r)) do
  match n with
  | .anonymous => unreachable!
  | .str n s => return .str (← dumpName n) s
  | .num n i => return .num (← dumpName n) i

def dumpLevel (l : Level) : M Nat :=
  getIdx l (·.visitedLevels) ({ · with visitedLevels := · })
    (write := fun i r => writeLine (.level i r)) do
  match l with
  | .zero | .mvar _ => unreachable!
  | .succ l => return .succ (← dumpLevel l)
  | .max l1 l2 => return .max (← dumpLevel l1) (← dumpLevel l2)
  | .imax l1 l2 => return .imax (← dumpLevel l1) (← dumpLevel l2)
  | .param n => return .param (← dumpName n)

def dumpUparams (uparams : List Name) : M (List Nat) := do
  let nameIdxs ← uparams.mapM dumpName
  let _ ← (uparams.map (Level.param)).mapM dumpLevel
  pure nameIdxs

def dumpNames (uparams : List Name) : M (List Nat) :=
  uparams.mapM dumpName

def removeMData (e : Expr) : M Expr := do
  if let some x := (← get).noMDataExprs[ExprKey.mk e]? then
    return x
  let e' ← match e with
  | .mdata _ e' => removeMData e'
  | .fvar .. | .mvar ..=> unreachable!
  | .bvar .. | .sort .. | .const .. | .lit _ => pure e
  | .app f a =>
    pure <| e.updateApp! (← removeMData f) (← removeMData a)
  | .lam _ d b _ =>
    pure <| e.updateLambdaE! (← removeMData d) (← removeMData b)
  | .letE _ d v b nondep =>
    -- `nondep` is kept: the kernel tells apart nested inductive occurrences that differ in it.
    pure <| e.updateLet! (← removeMData d) (← removeMData v) (← removeMData b) nondep
  | .forallE _ d b _ =>
    pure <| e.updateForallE! (← removeMData d) (← removeMData b)
  | .proj _ _ e2 =>
    pure <| e.updateProj! (← removeMData e2)
  modify (fun st => { st with noMDataExprs := st.noMDataExprs.insert ⟨e⟩ e' })
  pure e'

mutual

public partial def dumpExprAux (e : Expr) : M Nat := do
  match e with
  | .mdata a e' =>
    -- the record type drops the annotation, so this line is written from its rendered data
    getIdx (ExprKey.mk e) (·.visitedExprs) ({ · with visitedExprs := · })
      (write := fun i (d, e) => writeMdataLine i d e) do
      return (a.toJson.compress, ← dumpExprAux e')
  | _ =>
  getIdx (ExprKey.mk e) (·.visitedExprs) ({ · with visitedExprs := · })
    (write := fun i r => writeLine (.expr i r)) do
    match e with
    | .fvar .. | .mvar .. => panic! "cannot export free variables or metavariables"
    | .mdata .. => unreachable!
    | .bvar i => return .bvar i
    | .lit (.natVal i) => dumpNatDeps; return .natVal i
    | .lit (.strVal s) => dumpStrDeps; return .strVal s
    | .lit (.byteArrayVal b) => dumpByteArrayDeps; return .byteArrayVal b
    | .sort l => return .sort (← dumpLevel l)
    | .const n us =>
      let name ← dumpName n
      return .const name (← us.mapM dumpLevel)
    | .app f a =>
      let fn ← dumpExprAux f
      return .app fn (← dumpExprAux a)
    | .lam n d b bi =>
      let name ← dumpName n
      let type ← dumpExprAux d
      return .lam name bi.toRec type (← dumpExprAux b)
    | .forallE n d b bi =>
      let name ← dumpName n
      let type ← dumpExprAux d
      return .forallE name bi.toRec type (← dumpExprAux b)
    | .letE n d v b nondep =>
      let name ← dumpName n
      let type ← dumpExprAux d
      let value ← dumpExprAux v
      return .letE name type value (← dumpExprAux b) nondep
    | .proj s i e =>
      let typeName ← dumpName s
      return .proj typeName i (← dumpExprAux e)
where
  dumpNatDeps : M Unit := do
    let nat := ``Nat
    if (!(← get).visitedConstants.contains nat) && ((← read).env.find? nat).isSome
    then dumpConstant nat
  dumpDeps (names : List Name) : M Unit := do
    for n in names do
      if (!(← get).visitedConstants.contains n) && ((← read).env.find? n).isSome
      then dumpConstant n
  dumpStrDeps : M Unit := do
    dumpDeps [``Char.ofNat, ``String.ofList, ``String]
    -- `s.1` reduces to a byte array literal
    dumpByteArrayDeps
  dumpByteArrayDeps : M Unit :=
    -- `b.1` reduces to `Array.mk [UInt8.ofNat …]`
    dumpDeps [``ByteArray, ``UInt8.ofNat]

public partial def dumpExpr (e : Expr) : M Nat := do
    let aux (e : Expr) : M Expr := do
      modify (fun st => { st with noMDataExprs := HashMap.emptyWithCapacity })
      removeMData e
    dumpExprAux <| ← if (← get).exportMData then pure e else aux e

public partial def dumpConstant (c : Name) : M Unit := do
  let some declar := (← read).env.find? c
    | if (← get).ignoreMissing then return else throw <| .userError s!"Constant {c} not found in environment."
  if ((declar.isUnsafe || declar.isPartial) && !(← get).exportUnsafe) || (← get).visitedConstants.contains c then
    return
  modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
  match declar with
  | .axiomInfo val => do
    dumpDeps val.type
    let cv ← dumpCV val.toConstantVal
    dumpObj <| .ax cv val.isUnsafe
  | .defnInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    let cv ← dumpCV val.toConstantVal
    let value ← dumpExpr val.value
    dumpObj <| .defn cv value val.hints.toRec val.safety.spelling (← dumpNames val.all)
  | .opaqueInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    let cv ← dumpCV val.toConstantVal
    let value ← dumpExpr val.value
    dumpObj <| .opaq cv value val.isUnsafe (← dumpNames val.all)
  | .thmInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    let cv ← dumpCV val.toConstantVal
    let value ← dumpExpr val.value
    dumpObj <| .thm cv value (← dumpNames val.all)
  | .quotInfo _ =>
    -- Always dump full Quot package in the sensible order
    dumpConstant ``Eq
    for c in [`Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
      let some (.quotInfo val) := (← read).env.find? c
        | if (← get).ignoreMissing then return else throw <| .userError s!"Constant {c} not found in environment."
      modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
      dumpObj <| .quot (← dumpCV val.toConstantVal) val.kind.spelling
  | .inductInfo baseIndVal => do
    let mut indVals := #[]
    let mut ctorVals := #[]
    let mut recursorNames := NameSet.empty
    for indName in baseIndVal.all do
      let val := ((← read).env.find? indName |>.get!).inductiveVal!
      assert! ((!val.isUnsafe) || (← get).exportUnsafe)
      indVals := indVals.push val
      for ctor in val.ctors do
        match ((← read).env.find? ctor |>.get!) with
        | .ctorInfo ctorVal =>
          assert! ((!ctorVal.isUnsafe) || (← get).exportUnsafe)
          ctorVals := ctorVals.push ctorVal
        | _ => panic! "Expected a `ConstantInfo.ctorInfo`."
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert indName }
      dumpDeps val.type
      if let .some names := (← get).recursorMap.get? baseIndVal.name
      then recursorNames := recursorNames.union names
      else assert! ctorVals.size == 0

    /- We dump the constructor dependencies (which will not include the inductives in this block since we've
    added the names to `visitedConstants`) before actually outputting anything in this inductive block to
    ensure e.g. the `LT` in `Fin.mk` is dumped before this inductive block appears in the export file. -/
    for ctorVal in ctorVals do
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert ctorVal.name }
      dumpDeps ctorVal.type

    let mut recursorVals := #[]
    for recursorName in recursorNames do
      match ((← read).env.find? recursorName |>.get!) with
      | .recInfo recVal =>
        assert! ((!recVal.isUnsafe) || (← get).exportUnsafe)
        recursorVals := recursorVals.push recVal
      | _ => panic! "expected a `constantinfo.recinfo`."
    for recursorVal in recursorVals do
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert recursorVal.name }
      dumpDeps recursorVal.type

    /- We only dump these after we've already dumped the `recursorVal` type and added the name
    to `visitedConstants` so that `dumpDeps` does not retry dumping the appearance of `Foo.rec` -/
    for recursorVal in recursorVals do
      for rule in recursorVal.rules do
        dumpDeps rule.rhs

    let types ← indVals.toList.mapM fun indVal => do
      let cv ← dumpCV indVal.toConstantVal
      let all ← dumpNames indVal.all
      let ctors ← dumpNames indVal.ctors
      pure {
        cv, all, ctors
        numParams := indVal.numParams
        numIndices := indVal.numIndices
        numNested := indVal.numNested
        isRec := indVal.isRec
        isUnsafe := indVal.isUnsafe
        isImpredicative := indVal.isImpredicative
        isK := indVal.isK
        hasProjections := indVal.hasProjections
        hasEta := indVal.hasEta
        hasLargeElim := indVal.hasLargeElim
        : IndTypeRec }
    let ctors ← ctorVals.toList.mapM fun ctorVal => do
      let cv ← dumpCV ctorVal.toConstantVal
      let induct ← dumpName ctorVal.induct
      pure {
        cv, induct
        cidx := ctorVal.cidx
        numParams := ctorVal.numParams
        numFields := ctorVal.numFields
        isUnsafe := ctorVal.isUnsafe
        : IndCtorRec }
    let recs ← recursorVals.toList.mapM fun recursorVal => do
      let cv ← dumpCV recursorVal.toConstantVal
      let all ← dumpNames recursorVal.all
      let rules ← recursorVal.rules.mapM dumpRecRule
      pure {
        cv, all, rules
        numParams := recursorVal.numParams
        numIndices := recursorVal.numIndices
        numMotives := recursorVal.numMotives
        numMinors := recursorVal.numMinors
        k := recursorVal.k
        isUnsafe := recursorVal.isUnsafe
        : IndRecRec }
    dumpObj <| .ind types ctors recs
  | .ctorInfo val => dumpConstant val.induct
  | .recInfo val =>
    for indName in val.all do
      dumpConstant indName
where
  dumpDeps e := do
    for c in e.getUsedConstants do
      dumpConstant c
  /-- The name, level parameters and type, dumped in this order. -/
  dumpCV (cv : ConstantVal) : M CVRec := do
    let name ← dumpName cv.name
    let levelParams ← dumpUparams cv.levelParams
    return { name, levelParams, type := ← dumpExpr cv.type }
  /- Return these for inclusion inline with the exported `recInfo`. -/
  dumpRecRule (rule : RecursorRule) : M RuleRec := do
    let ctor ← dumpName rule.ctor
    return { ctor, nfields := rule.nfields, rhs := ← dumpExpr rule.rhs }
  dumpObj (d : DeclRec) : M Unit :=
    emit (writeLine (.decl d))

end

def exportMetadata : Json :=
  let leanMeta := Json.mkObj [
    ("version", versionString),
    ("githash", githash)
  ]
  let exporterMeta := Json.mkObj [
    ("name", "lean4export"),
    ("version", "3.2.0")
  ]
  let formatMeta := Json.mkObj [
    ("version", "3.2.0")
  ]

  Json.mkObj [
    ("meta", Json.mkObj [
      ("exporter", exporterMeta),
      ("lean", leanMeta),
      ("format", formatMeta)
    ])
  ]

public def dumpMetadata : M Unit := do
  let some m := exportMetadata.getObjVal? "meta" |>.toOption | unreachable!
  emit (writeHeaderLine m.compress)


/--
Exports `constants?` from `env`, or every non-internal constant in scope if none are given.

Each constant is dumped with its dependencies, so the export is closed under them either way.
-/
public def dumpEnv
    (env : Environment) (constants? : Option (List Name) := none) (cliOptions : List String := [])
: IO Unit :=
  let constants := constants?.getD (env.constants.toList.map Prod.fst)
  M.run env do
    let _ ← initState env cliOptions
    dumpMetadata
    for c in constants do
      modify fun st => { st with noMDataExprs := {} }
      dumpConstant c

end LeanExport
