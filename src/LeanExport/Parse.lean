/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving, Joachim Breitner
-/
module

prelude
public import Std.Data.HashMap
public import Lean.Declaration
import LeanExport.Scan.Scanner
import Init.System.IO
import Init.Data.ToString.Macro

/-!
# Reader for the Lean 4 NDJSON export format

Reconstructs a constant map from an export produced by `LeanExport.Basic`. The result is a plain
`Std.HashMap`, not an `Environment`: nothing here is trusted, and nothing is added to the
environment of the process doing the reading.

Each line is read by the byte scanner `LeanExport.Scan.scanLineFwd` into a record in stream indices;
this module resolves the indices and builds the `Name`, `Level`, `Expr` and `ConstantInfo` values.
That the scanner accepts exactly the lines that are standard JSON texts whose value the format's
schema decodes is proved in `tests/verif/Verif/LeanExport`.
-/

namespace LeanExport

public structure ExportedEnv where
  constMap : Std.HashMap Lean.Name Lean.ConstantInfo
  constOrder : Array Lean.Name
  deriving Inhabited

namespace Parse

open Lean Scan

/--
A table indexed by the export's indices. `LeanExport.Basic` numbers names, levels and expressions
densely from 0, in order, so the common insertion is a push onto `dense`; an index that does not
extend the dense prefix goes to `sparse`.
-/
structure IdTable (α : Type) where
  dense : Array α := #[]
  sparse : Std.HashMap Nat α := {}

namespace IdTable

@[inline] def get? (t : IdTable α) (i : Nat) : Option α :=
  if h : i < t.dense.size then some t.dense[i] else t.sparse[i]?

@[inline] def contains (t : IdTable α) (i : Nat) : Bool :=
  i < t.dense.size || (!t.sparse.isEmpty && t.sparse.contains i)

/-- Binds an index that is not yet bound. -/
@[inline] def insert (t : IdTable α) (i : Nat) (x : α) : IdTable α :=
  if i == t.dense.size then { t with dense := t.dense.push x }
  else { t with sparse := t.sparse.insert i x }

end IdTable

structure State where
  nameMap : IdTable Name := { dense := #[.anonymous] }
  levelMap : IdTable Level := { dense := #[.zero] }
  exprMap : IdTable Expr := {}
  constMap : Std.HashMap Name ConstantInfo := {}
  constOrder : Array Name := #[]
  /-- The number of the line being read, counting from 1. -/
  lineNo : Nat := 0

abbrev M := StateT State IO

def fail (msg : String) : M α := do
  throw (.userError s!"line {(← get).lineNo}: {msg}")

@[inline]
def getName (nidx : Nat) : M Name := do
  let some n := (← get).nameMap.get? nidx | fail s!"Name not found {nidx}"
  return n

@[inline]
def addName (nidx : Nat) (n : Name) : M Unit := do
  if (← get).nameMap.contains nidx then
    fail s!"Name index {nidx} bound twice"
  modify fun s => { s with nameMap := s.nameMap.insert nidx n }

@[inline]
def getLevel (uidx : Nat) : M Level := do
  let some l := (← get).levelMap.get? uidx | fail s!"Level not found {uidx}"
  return l

@[inline]
def addLevel (uidx : Nat) (l : Level) : M Unit := do
  if (← get).levelMap.contains uidx then
    fail s!"Level index {uidx} bound twice"
  modify fun s => { s with levelMap := s.levelMap.insert uidx l }

@[inline]
def getExpr (eidx : Nat) : M Expr := do
  let some e := (← get).exprMap.get? eidx | fail s!"Expr not found {eidx}"
  return e

@[inline]
def addExpr (eidx : Nat) (e : Expr) : M Unit := do
  if (← get).exprMap.contains eidx then
    fail s!"Expr index {eidx} bound twice"
  modify fun s => { s with exprMap := s.exprMap.insert eidx e }

@[inline]
def addConst (name : Name) (d : ConstantInfo) : M Unit := do
  if (← get).constMap.contains name then
    fail s!"Duplicate declaration: {name}"
  modify fun s => {
    s with
      constMap := s.constMap.insert name d
      constOrder := s.constOrder.push name
    }

def getNames (idxs : List Nat) : M (List Name) :=
  idxs.mapM getName

def _root_.LeanExport.Scan.BinderInfoRec.toBinderInfo : BinderInfoRec → BinderInfo
  | .default => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

def nameOf : NameRec → M Name
  | .str pre s => return .str (← getName pre) s
  | .num pre i => return .num (← getName pre) i

def levelOf : LevelRec → M Level
  | .succ u => return .succ (← getLevel u)
  | .max u v => return .max (← getLevel u) (← getLevel v)
  | .imax u v => return .imax (← getLevel u) (← getLevel v)
  | .param n => return .param (← getName n)

def exprOf : ExprRec → M Expr
  | .bvar k => return .bvar k
  | .sort u => return .sort (← getLevel u)
  | .const n us => return .const (← getName n) (← us.mapM getLevel)
  | .app f a => return .app (← getExpr f) (← getExpr a)
  | .lam n bi t b =>
    return .lam (← getName n) (← getExpr t) (← getExpr b) bi.toBinderInfo
  | .forallE n bi t b =>
    return .forallE (← getName n) (← getExpr t) (← getExpr b) bi.toBinderInfo
  | .letE n t v b nondep =>
    return .letE (← getName n) (← getExpr t) (← getExpr v) (← getExpr b) nondep
  | .proj t i s => return .proj (← getName t) i (← getExpr s)
  | .natVal n => return .lit (.natVal n)
  | .strVal s => return .lit (.strVal s)
  -- The export format does not carry the metadata's values in a form that can be read back.
  | .mdata e => return .mdata {} (← getExpr e)

def constantVal (cv : CVRec) : M ConstantVal := do
  return { name := ← getName cv.name, levelParams := ← getNames cv.levelParams, type := ← getExpr cv.type }

def addInductType (r : IndTypeRec) : M Unit := do
  let cv ← constantVal r.cv
  addConst cv.name <| .inductInfo {
    cv with
    numParams := r.numParams
    numIndices := r.numIndices
    all := ← getNames r.all
    ctors := ← getNames r.ctors
    numNested := r.numNested
    isRec := r.isRec
    isUnsafe := r.isUnsafe
    isReflexive := r.isReflexive
  }

def addInductCtor (r : IndCtorRec) : M Unit := do
  let cv ← constantVal r.cv
  addConst cv.name <| .ctorInfo {
    cv with
    induct := ← getName r.induct
    cidx := r.cidx
    numParams := r.numParams
    numFields := r.numFields
    isUnsafe := r.isUnsafe
  }

def addInductRec (r : IndRecRec) : M Unit := do
  let cv ← constantVal r.cv
  let rules ← r.rules.mapM fun rule => do
    return { ctor := ← getName rule.ctor, nfields := rule.nfields, rhs := ← getExpr rule.rhs }
  addConst cv.name <| .recInfo {
    cv with
    all := ← getNames r.all
    numParams := r.numParams
    numIndices := r.numIndices
    numMotives := r.numMotives
    numMinors := r.numMinors
    rules
    k := r.k
    isUnsafe := r.isUnsafe
  }

def addDecl : DeclRec → M Unit
  | .ax cv isUnsafe => do
    let cv ← constantVal cv
    addConst cv.name <| .axiomInfo { cv with isUnsafe }
  | .defn cv value hints safety all => do
    let cv ← constantVal cv
    let hints : ReducibilityHints := match hints with
      | .opaque => .opaque
      | .abbrev => .abbrev
      | .regular n => .regular n.toUInt32
    let safety ← match safety with
      | "unsafe" => pure .unsafe
      | "safe" => pure .safe
      | "partial" => pure .partial
      | _ => fail s!"Unknown safety parameter: {safety}"
    addConst cv.name <| .defnInfo { cv with value := ← getExpr value, hints, safety, all := ← getNames all }
  | .thm cv value all => do
    let cv ← constantVal cv
    addConst cv.name <| .thmInfo { cv with value := ← getExpr value, all := ← getNames all }
  | .opaq cv value isUnsafe all => do
    let cv ← constantVal cv
    addConst cv.name <| .opaqueInfo { cv with value := ← getExpr value, isUnsafe, all := ← getNames all }
  | .quot cv kind => do
    let cv ← constantVal cv
    let kind ← match kind with
      | "type" => pure .type
      | "ctor" => pure .ctor
      | "lift" => pure .lift
      | "ind" => pure .ind
      | _ => fail s!"unknown quot kind: {kind}"
    addConst cv.name <| .quotInfo { cv with kind }
  | .ind types ctors recs => do
    types.forM addInductType
    ctors.forM addInductCtor
    recs.forM addInductRec

/-- Applies the record of the next line. -/
def applyLine (r : LineRec) : M Unit := do
  modify fun s => { s with lineNo := s.lineNo + 1 }
  let first := (← get).lineNo == 1
  match r with
  | .header => unless first do fail "the `meta` header may only be the first line"
  | r =>
    if first then fail "the first line must be the `meta` header"
    match r with
    | .name i r => addName i (← nameOf r)
    | .level i r => addLevel i (← levelOf r)
    | .expr i r => addExpr i (← exprOf r)
    | .decl d => addDecl d
    | .header => pure ()

/-- Fails with the scanner's error `e` in the line starting at `lineStart`. -/
def scanFail (e : ScanErr) (lineStart : USize) : M α := do
  modify fun s => { s with lineNo := s.lineNo + 1 }
  fail (ScanErr.render { e with offset := e.offset - lineStart.toNat })

/--
Applies every complete line of `b` from `i` on and returns the position where the incomplete tail
starts. A line that fails to scan is an error if a newline follows it in `b`; otherwise it may be
cut off by the end of the buffer and is left for the next read.
-/
partial def feed (b : ByteArray) (i : USize) : M USize := do
  if i < b.usize then
    match scanLineFwd b i with
    | .err e => if newlineFrom b i then scanFail e i else return i
    | .ok r j =>
      if j == 0 then return i
      applyLine r
      feed b j
  else
    return i

/-- How many bytes to read at a time. -/
def chunkSize : USize := 1024 * 1024

partial def parseLoop (stream : IO.FS.Stream) (carry : ByteArray) : M Unit := do
  let chunk ← stream.read chunkSize
  if chunk.isEmpty then
    -- the last line, which no newline ends
    unless carry.isEmpty do
      match scanLineFwd carry 0 with
      | .err e => scanFail e 0
      | .ok r _ => applyLine r
  else
    let b := if carry.isEmpty then chunk else carry ++ chunk
    let tail ← feed b 0
    parseLoop stream (b.extract tail.toNat b.size)

end Parse

public def parseStream (stream : IO.FS.Stream) : IO ExportedEnv := do
  let (_, state) ← (Parse.parseLoop stream .empty).run {}
  let { constMap, constOrder, .. } := state
  return {
    constMap,
    constOrder,
  }

end LeanExport
