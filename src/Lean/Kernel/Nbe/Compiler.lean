/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.Stream
import all Lean.Kernel.Nbe.Materialize
import all Lean.Kernel.Nbe.ByteFold
import all Lean.Kernel.Nbe.Formula
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Numeric
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Plan
import all Lean.Kernel.Nbe.Machine

/-!
Compile constants on demand and cache the code by name and universe arity.
A definition can have a precomputed constructor, a projection, or a specialized
case distinction. `Lean.Kernel.Nbe.CompilerProofs` proves that these shortcuts
preserve the behavior of the abstract machine.
-/

namespace Lean.Kernel.Nbe.Fast

open Machine
attribute [local csimp] bindRule_eq

-- Recognize a projection by its body, independently of names and instance arguments.
structure Projection where
  skip : Nat
  typeName : Name
  index : Nat

def projection? : Nat → Expr → Option Projection
  | n+1, .lam _ _ body _ =>
    match body with
    | .proj s i (.bvar 0) => some ⟨0, s, i⟩
    | _ => (projection? n body).map fun p => {p with skip := p.skip + 1}
  | _, _ => none

structure KnownCtor (ctx : Context) (s : Name) where
  name : Name
  ok : ∃ info, ctx.env.find? name = some (.ctorInfo info) ∧ info.induct = s

def knownCtor (ctx : Context) (s : Name) : Option (KnownCtor ctx s) := do
  let some (.inductInfo ind) := ctx.env.find? s | none
  let [name] := ind.ctors | none
  match h : ctx.env.find? name with
  | some (.ctorInfo info) =>
    if hi : info.induct = s then some ⟨name, info, h, hi⟩ else none
  | _ => none

def KnownCtor.project {ctx : Context} {s : Name} (c : KnownCtor ctx s)
    (i : Nat) (args : Args) (v : Value) : Action :=
  match v with
  | .ctor name fields =>
    if c.name == name then
      match fields[i]? with
      | some x => applyClosure x args
      | none => .stuck
    else Machine.project ctx s i args v
  | _ => Machine.project ctx s i args v

@[inline] def Projection.apply (p : Projection) (ctx : Context) (args : Args)
    (c : KnownCtor ctx p.typeName) : Action :=
  match args.drop p.skip with
  | [] => .stuck
  | x :: xs => projectWith p.typeName p.index xs x (c.project p.index xs)

def telescope (e : @& Expr) (arity : Nat) : Nat × Expr :=
  match e with
  | .lam _ _ body _ => telescope body (arity+1)
  | _ => (arity, e)

inductive Code (ctx : Context) where
  | formula (e : Expr) (plan : Formula.Plan)
  | body (e : Expr)
  | byteFold (plan : ByteFold.Plan) (fallback : Args → Action)
  | word (plans : Word.Plans) (fallback : Args → Action)
  | listRec
  | compareNat (plans : Word.Plans)
  | strictNat (plans : Word.Plans) (fallback : Args → Action)
  | search (s : Derive.Search) (fallback : Args → Action)
  | sortLoop (pairs : Bool) (fallback : Args → Action)
  | merge (pairs : Bool) (fallback : Args → Action)
  | sum (fallback : Args → Action)
  | decideList (fallback : Args → Action)
  | byteLex (checked : Thunk Bool) (fallback : Args → Action)
  | text (fallback : Args → Action)
  | elem (ok : Thunk Bool) (fallback : Args → Action)
  | equal (ok : Thunk Bool) (packed : Bool) (fallback : Args → Action)
  | order (checked keys : Bool) (bytes keyValid : Thunk Bool) (fallback : Args → Action)
  | numeric (plan : Numeric.Plan) (fallback : Args → Action)
  | method (m : Method) (fallback : Args → Action)
  | loop (run : Args → Action)
  | builtin (e : Expr) (plan : Builtin.Plan)
  | projection (e : Expr) (p : Projection) (c : KnownCtor ctx p.typeName)
      (ok : projection? 16 e = some p)
  | ctor (name : Name) (params fields : Nat)
  | lambda (e : Expr) (arity : Nat) (body : Expr) (ok : telescope e 0 = (arity, body))
  | binary (checked : Bool) (op : Number → Number → Action)
  | apply (f : Args → Action)
  | recursor (r : RecursorVal) (ind : InductiveVal) (idx : Nat)
      (rules : Builtin.Index RecursorRule)
  | ready (e : Expr) (v : Value) (ok : enter ctx e #[] [] = .done v)

@[inline] def Code.run {ctx : Context} (code : Code ctx) (args : Args) : Action :=
  match code with
  | .formula e plan => plan.run ctx e args
  | .builtin e plan => plan.run e args
  | .byteFold plan fallback => plan.run ctx fallback args
  | .word ps fallback => Word.apply ctx ps fallback args
  | .listRec => Machine.listRec args
  | .compareNat plans => Scalar.test ctx plans args
  | .strictNat plans fallback => Strict.apply ctx plans fallback args
  | .search s fallback => Search.apply ctx s fallback args
  | .sortLoop pairs fallback => Sorted.apply ctx pairs fallback args
  | .merge pairs fallback => Machine.merge ctx pairs fallback args
  | .sum fallback => Machine.sum ctx fallback args
  | .decideList fallback => Machine.decideList fallback args
  | .byteLex checked fallback => ByteLex.apply checked fallback args
  | .text fallback => Text.apply fallback args
  | .elem ok fallback => Machine.elem ctx ok fallback args
  | .equal ok packed fallback => Machine.equal ctx ok packed fallback args
  | .order checked keys bytes keyValid fallback => Order.apply ctx checked keys bytes keyValid fallback args
  | .numeric plan fallback => plan.run ctx fallback args
  | .method m fallback => m.run fallback args
  | .loop run => run args
  | .lambda e .. | .body e | .ready e .. | .projection e .. => .eval (.mk e #[]) args
  | .ctor name params fields =>
    if args.length != params + fields then .stuck else .done (.ctor name (args.drop params))
  | .binary checked op => Machine.binary ctx checked args op
  | .apply f => f args
  | .recursor r ind idx rules =>
    match args.drop idx with
    | major :: extra => .force major (selectWith (rules.get? RecursorRule.ctor) ind fun e fields =>
      bindRule e r.getFirstIndexIdx args fields extra)
    | [] => .stuck

-- Keep the checked inductive and major index in the table across calls.
def compileRec (ctx : Context) (r : RecursorVal) : Code ctx :=
  match recInduct? ctx r with
  | some ind => .recursor r ind r.getMajorIdx (Builtin.index RecursorRule.ctor r.rules)
  | none => .apply fun _ => .stuck

def constructorApp (ctx : Context) (e : Expr) : Bool :=
  if !e.isApp || e.approxDepth > 16 then false else
  match e.getAppFn with
  | .const name _ => (ctx.env.find? name).any (·.isCtor)
  | _ => false

-- A constant instance often reduces to a small constructor in one step.
def compileBody (ctx : Context) (e : Expr) : Code ctx :=
  if constructorApp ctx e then
    match h : enter ctx e #[] [] with
    | .done v => .ready e v h
    | _ => .body e
  else match h : projection? 16 e with
    | some p =>
      match knownCtor ctx p.typeName with
      | some c => .projection e p c h
      | none => .body e
    | none =>
      match h : telescope e 0 with
      | (0, _) => .body e
      | (n+1, body) => .lambda e (n+1) body h

def compileOrdinary (ctx : Context) (name : Name) (arity : Nat) : Code ctx :=
  match decode ctx name arity with
  | .binary op => .binary (checkedNatLiteral ctx) op
  | .other op => .apply op
  | .absent =>
    match ctx.env.find? name with
    | none => .apply fun _ => .stuck
    | some info =>
      if info.levelParams.length != arity then .apply fun _ => .stuck
      else match info with
      | .defnInfo d =>
        if d.safety != .safe then .apply fun _ => .stuck
        else match Builtin.compile? ctx d.value with
          | some plan => .builtin d.value plan
          | none =>
            match Formula.compile? ctx d.value with
            | some p => .formula d.value p
            | none => compileBody ctx d.value
      | .ctorInfo c => .ctor name c.numParams c.numFields
      | .recInfo r => compileRec ctx r
      | _ => .apply (ordinary ctx name arity)

def compileBase (ctx : Context) (name : Name) (arity : Nat) : Code ctx :=
  if let some op := specialized? ctx name arity then .apply op else
  if let some s := Derive.TreeRec.detect? ctx.env ctx.maxBytes name arity then .apply (treeRec s) else
  if DecideNat.check ctx name arity then
    let slow := Thunk.mk fun _ => compileOrdinary ctx name arity
    .apply (DecideNat.apply ctx (Thunk.mk fun _ => Character.checkDecision ctx) fun args => slow.get.run args)
  else
  if Update.detect ctx name arity then .apply (Update.apply ctx (ordinary ctx name arity)) else
  if Derive.Lookup.check ctx.env ctx.maxBytes name arity then .apply (indexList ctx) else
  if Derive.ListRec.check ctx.env ctx.maxBytes name arity then .listRec else
  if name == ``Nat.beq && arity == 0 && checkedNatLiteral ctx then .compareNat (Word.plans ctx)
  else if name == ``BitVec.toNat && arity == 0 then
    .word (Word.plans ctx) (compileOrdinary ctx name arity).run
  else if Strict.detect ctx name arity then .strictNat (Word.plans ctx) (compileOrdinary ctx name arity).run
  else
  if let some s := Derive.Search.detect? ctx.env ctx.maxBytes name arity then
    .search s (ordinary ctx name arity)
  else
  if let some pairs := Derive.SortLoop.detect? ctx.env ctx.maxBytes name arity then
    .sortLoop pairs (ordinary ctx name arity)
  else
  if let some pairs := Derive.Merge.detect? ctx.env ctx.maxBytes name arity then
    .merge pairs (ordinary ctx name arity)
  else
  if Derive.NatSum.check ctx.env ctx.maxBytes name arity then .sum (ordinary ctx name arity) else
  if Derive.DecideList.check ctx.env ctx.maxBytes name arity then .decideList (ordinary ctx name arity) else
  if name == ``List.compareLex && arity == 1 then
    .byteLex (Thunk.mk fun _ => ByteLex.check ctx) (compileOrdinary ctx name arity).run
  else
  if Text.check ctx name arity then .text (compileOrdinary ctx name arity).run else
  if Derive.Elem.check ctx.env ctx.maxBytes name arity then
    .elem (charCheck ctx) (ordinary ctx name arity)
  else
  if ListCmp.check ctx name arity then
    .apply (ListCmp.apply ctx (charCheck ctx) name (ordinary ctx name arity))
  else
  if Derive.Equal.check ctx.env ctx.maxBytes name arity then
    .equal (charCheck ctx) (ByteData.reflexive ctx) (ordinary ctx name arity)
  else
  match Derive.Loop.detect? ctx.env ctx.maxBytes name arity with
  | some op =>
    let generic := startLoop ctx op (ordinary ctx name arity)
    if op = .foldl then
      .loop (Character.Maximum.start ctx (Character.Maximum.checks ctx) op generic)
    else if op = .map ∨ op = .take then .loop (Materialize.start ctx op generic)
    else if op = .filterMap then
      .loop (Filter.start ctx op (Thunk.mk fun _ => Filter.check ctx)
        (Thunk.mk fun _ => Character.Boolean.checkPrefix ctx) generic)
    else .loop generic
  | none =>
    match method? ctx name arity with
    | some m => .method m (compileOrdinary ctx name arity).run
    | none =>
      if Order.check ctx name arity then
        .order (checkedNatLiteral ctx) (name == ``compareOn) (Thunk.mk fun _ => Order.checkByte ctx)
          (Thunk.mk fun _ => Order.checkKey ctx) (compileOrdinary ctx name arity).run
      else
      if let some plan := ByteFold.compile? ctx name arity then .byteFold plan (ordinary ctx name arity) else
      match Numeric.compile? ctx name arity with
      | some code => .numeric code (ordinary ctx name arity)
      | none => compileOrdinary ctx name arity

def compile (ctx : Context) (name : Name) (arity : Nat) : Code ctx :=
  let code := compileBase ctx name arity
  match Machine.shortcut? ctx name arity with
  | some op => .apply (op code.run)
  | none => code

-- The environment is fixed for the lifetime of the table.
inductive Entry (ctx : Context) where
  | empty
  | entry (name : Name) (arity : Nat) (code : Code ctx) (ok : code = compile ctx name arity)

abbrev Table (ctx : Context) := Array (Entry ctx)

-- Double collisions grow both banks from 64 to 512 to 4096 slots. At the
-- limit preserve the first occupant to protect expensive selectors.
def tableSize : UInt64 := 4096
def initialSize : UInt64 := 64

def emptyTable (ctx : Context) : Table ctx := Array.replicate (2 * initialSize.toNat) .empty

-- A first-bank slot cannot collide with another first-bank slot on growth.
-- Visit it before the alternate bank to keep the more expensive plans resident.
def grow {ctx : Context} (table : Table ctx) (size : UInt64) : Table ctx := Id.run do
  let mut out : Table ctx := Array.replicate (2 * size.toNat) .empty
  for entry in table do
    if let .entry name .. := entry then
      let i := (name.hash &&& (size - 1)).toNat
      if let some .empty := out[i]? then
        out := out.setIfInBounds i entry
      else
        let j := size.toNat + ((name.hash >>> 32) &&& (size - 1)).toNat
        out := out.setIfInBounds j entry
  return out

@[inline] def resolve {ctx : Context} (table : Table ctx) (name : Name) (arity : Nat) :
    Code ctx × Table ctx :=
  let size := table.size.toUInt64 >>> 1
  let slot := (name.hash &&& (size - 1)).toNat
  match table[slot]? with
  | some (.entry key n code _) =>
    if key == name && n == arity then (code, table)
    else
      let alt := size.toNat + ((name.hash >>> 32) &&& (size - 1)).toNat
      match table[alt]? with
      | some (.entry key n code _) =>
        if key == name && n == arity then (code, table)
        else if size < tableSize then
          let larger := if size == initialSize then 512 else tableSize
          let table := grow table larger
          let i := (name.hash &&& (larger - 1)).toNat
          let j := larger.toNat + ((name.hash >>> 32) &&& (larger - 1)).toNat
          insert table (if let some .empty := table[i]? then i else j)
        else insert table alt
      | _ => insert table alt
  | _ => insert table slot
where
  insert (table : Table ctx) (slot : Nat) :=
    let code := compile ctx name arity
    (code, table.setIfInBounds slot (.entry name arity code rfl))

end Lean.Kernel.Nbe.Fast
