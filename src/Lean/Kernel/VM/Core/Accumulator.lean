/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Reads
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Core.HistoryRun
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecHead
import all Lean.Kernel.VM.Spec

import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Fix
import all Lean.Kernel.VM.Core.AccumulatorSource
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Core.AccumulatorProofs
import all Lean.Kernel.VM.Core.Below
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Unavailable
import all Lean.Kernel.VM.Core.Join

/-! Compile a structurally recursive function with changing arguments. -/

namespace Lean.Kernel.VM.Core.Accumulator
open Lean Refinement Derive
open History (Kind bindResult)

variable {env : Decls} {p : Program} {Γ : List Slot} {ds : DeclBuffer env}
  {e a b m f n step : Expr} {id : Nat} {k : Kind} {go : Pattern} {acc : FieldTypes} {out : ScalarType}
  {x y major : Code}

-- Deferred blocks have separate expression caches. The selected body of a
-- list recursion does not depend on its element layout or the caller's slots.
def prepareList (env : Decls) (name : Name) (full : Bool) (rules : Rules env) :
    Rules env := Id.run do
  let some (.defnInfo d) := env.find? name | return rules
  let target := d.value.getLambdaBody
  let k := Kind.list (.sort .zero) (.data .erased) false
  let some m := prepareRule env k full target | return rules
  return rules.insert (mixHash target.hash m.ctor.hash) ((opened m).getD m)

abbrev CommonLists (env : Decls) :=
  NameMap (Thunk (Rules env) × Thunk (Rules env))

def commonLists (env : Decls) : CommonLists env :=
  [`List.forIn'.loop._f, `List.zipIdx._f, `List.zipWith._f].foldl (fun m name =>
    let nil := Thunk.mk fun _ => prepareList env name false {}
    let both := Thunk.mk fun _ => prepareList env name true nil.get
    m.insert name (nil,both)) {}

-- The recursion equations depend only on the scheme and number of
-- accumulators. Share the common arities across calls, including retries.
structure Checks (env : Decls) (scheme : BRec.Scheme) where
  one : Thunk (Option {go // BRec.Accumulator.Laws (context env) go 1 scheme}) :=
    Thunk.mk fun _ => BRec.Accumulator.check (context env) 1 scheme
  two : Thunk (Option {go // BRec.Accumulator.Laws (context env) go 2 scheme}) :=
    Thunk.mk fun _ => BRec.Accumulator.check (context env) 2 scheme
  methods : Thunk (CommonLists env) := Thunk.mk fun _ => commonLists env

def Checks.withRules (checks : Checks env BRec.list) (f : Expr) (rules : Rules env)
    (empty := false) : Rules env := Id.run do
  let .const n _ := f.getAppFn | return rules
  unless n.getRoot == `List do return rules
  let some (nil,both) := checks.methods.get.find? n | return rules
  return rules ∪ (if empty then nil.get else both.get)

def Checks.get {scheme : BRec.Scheme} (checks : Checks env scheme) :
    (n : Nat) → Option {go // BRec.Accumulator.Laws (context env) go n scheme}
  | 1 => checks.one.get
  | 2 => checks.two.get
  | n => BRec.Accumulator.check (context env) n scheme

theorem sound {again : Nat} {target : Code} (nz : Cases.count acc ≠ 0) (view : HasFields p)
    (link : Loop.Link p id Γ (.lam (Cases.count acc) target))
    (sat : Saturated p Γ (Cases.count acc) (loop k Γ again (Cases.count acc) x y) target)
    (can : History.Supported env p Γ k id go again)
    (laws : BRec.Accumulator.Laws (context env) go (Cases.count acc) k.scheme)
    (meth : Step env k f (Cases.count acc))
    (shape : ∀ ρ : Locals, ρ.read e = BRec.task k.scheme.root (ρ.read m) (ρ.read f) (ρ.read n) (k.param ρ))
    (red : ∀ σ : Locals, Reduces (context env) (σ.read meth.body) ((σ.bind (.bvar (Cases.count acc+k.index))).read step))
    (arg : NatCode (contextAt env p) p Γ major n k.type)
    (base : NatCode (contextAt env p) p (frame Γ acc) x meth.start out)
    (rhs : NatCode (contextAt env p) p (delayed acc out :: args Γ acc k) y step out) :
    Parameter (contextAt env p) p Γ (.letE major (.lam (Cases.count acc) target)) e (slot acc out) := by
  refine ⟨rfl,?_⟩
  intro xs ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE,shape]
    apply Realizes.tick
    refine Realizes.bind (arg.sound limit slots d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
    intro v u h
    exact (run (m := m) nz view limit slots link sat can laws meth red base rhs true (ρ.read_closed n) h.1).1 d _ h.2

-- If the complete signature is unavailable, infer the fields independently.
-- One nested recursive field should not prevent widening its siblings.
def recordFields? (env : Decls) (dom : Expr) (n : Name) :
    Option Expr := do
  let some (.ctorInfo ctor) := env.find? n | none
  guard (dom.isAppOf ctor.induct)
  let mut type := ctor.type
  for x in dom.getAppArgs[:ctor.numParams] do
    let .forallE _ _ b _ := type | none
    type := b.instantiate1 x
  return type

-- Infer an open structure one field at a time. Synthesizing the whole
-- signature first can repeat the same failed search at every nesting level.
def openRecord (env : Decls) (dom : Expr) : Bool :=
  dom.hasLooseBVars &&
    match dom.getAppFn.constName?.bind env.find? with
    | some (.inductInfo val) => !val.isRec && val.ctors.length == 1
    | _ => false

open FixedPoint (cached)

-- Within one traversal the context only grows by prepending ignored slots.
abbrev Infer (env : Decls) :=
  StateT (Std.HashMap (Nat × Expr × ScalarType) ScalarType) (StateM (Layouts env))

-- A recursive call can retain a packed suffix inside a record or list.
-- The initial argument may be empty, so also consider the declared type.
def inferDomains (env : Decls) (Γ : List Slot) :
    FieldTypes → Expr → Infer env FieldTypes
  | .cons ty rest, .forallE _ dom body _ => do
    let arg ← show Infer env ScalarType from do
      let input := match ty with
        | .emptyList elem | .list elem => ScalarType.chunk elem
        | other => other
      unless input matches .record .. | .chunk .. do return input
      unless (ty matches .record ..) && openRecord env dom do
        let (layouts,layout) := cachedSignature env Γ dom (← getThe (Layouts env))
        set layouts
        if let some (.data target) := layout then
          if let some ⟨joined,_,_⟩ := Widen.common target input then return joined
      let .record n tag fields := ty | return input
      cached (Γ.length,dom,ty) fun _ => do
        let some type := recordFields? env dom n | return input
        return .record n tag (← inferDomains env Γ fields type)
    return .cons arg (← inferDomains env (.ignored :: Γ) rest body)
  | actual, _ => pure actual

def domains (env : Decls) (Γ : List Slot) (xs : FieldTypes) (e : Expr) :=
  (inferDomains env Γ xs e).run' {}

-- Widening the recursive inputs invalidates the step. The declarations
-- it emitted are still valid for calls with their original layouts.
structure Retry (ds : DeclBuffer env) where
  fields : FieldTypes
  decls : DeclBuffer env
  grows : Extends ds decls

def update (next : Lower env) (Γ : List Slot) (acc : FieldTypes)
    (k : Kind) (e : Expr) (ds : DeclBuffer env) (initial : ScalarType) :
    Option (Retry ds ⊕ LoopStep env (fun t => delayed acc t :: args Γ acc k) e ds initial) := do
  let ctx := fun t => delayed acc t :: args Γ acc k
  let step := lowerArm next (ctx initial) e ds
  -- A changed input layout invalidates this entire step. Recompute the
  -- result layout only after compiling the step with the new inputs.
  if let .collect _ wider _ := step.decls.inputs then
    if wider != acc then return .inl ⟨wider,step.decls,step.grows⟩
  return .inr (← checkLoopStep next ctx initial step)

def nested (env : Decls) (elem : ScalarType) : Option Name := do
  let ind ← FixedPoint.inductiveOf env elem
  let some (.inductInfo val) := env.find? ind | none
  guard (val.numNested != 0)
  return ind

-- Reuse unchanged subtrees, including the layouts of nested choice fields.
@[inline] def rebuild (mk : α → β → γ) (x : @& α) (y : @& β) :
    Option α → Option β → Option γ
  | none,none => none
  | a,b => some (mk (a.getD x) (b.getD y))

abbrev Pack := StateM (Std.HashMap ScalarType (Option ScalarType))

-- A branch can forward any list to the next iteration. Even a packed
-- list may need sibling layouts if it contains a nested inductive.
mutual
def packData (env : Decls) : ScalarType → Pack (Option ScalarType)
  | ty@(.emptyList x) | ty@(.list x) | ty@(.chunk x) => cached ty fun _ => do
    let child ← packData env x
    let elem := child.getD x
    if let some ind := nested env elem then
      return some (.chunk (FixedPoint.collect env ind elem))
    if child.isNone && (ty matches .chunk _) then return none
    return some (.chunk elem)
  | ty@(.record name tag fs) => cached ty fun _ => do
    return (← pack env fs).map (.record name tag)
  | ty@(.choice a b) => cached ty fun _ => do
    return rebuild .choice a b (← packData env a) (← packData env b)
  | _ => pure none

def pack (env : Decls) : FieldTypes → Pack (Option FieldTypes)
  | .cons t ts => do return rebuild .cons t ts (← packData env t) (← pack env ts)
  | .method a o ts => do return (← pack env ts).map (.method a o)
  | .saturated a o ts => do return (← pack env ts).map (.saturated a o)
  | .nil => pure none
end

def packFields (env : Decls) (fs : FieldTypes) : Option FieldTypes :=
  (pack env fs).run' {}

-- A nested task can move between an active list and a stack of saved
-- lists. Keep the layouts of the enclosing record's lists in scope.
def scopes (env : Decls) (ctx : NameMap ScalarType) :
    FieldTypes → NameMap ScalarType
  | .cons (.chunk elem) rest => Id.run do
    let ctx := scopes env ctx rest
    let some ind := FixedPoint.inductiveOf env elem | return ctx
    let some (.inductInfo val) := env.find? ind | return ctx
    unless val.numNested > 0 && val.numParams == 0 && val.numIndices == 0 do return ctx
    let some prev := ctx.find? ind | return ctx.insert ind elem
    let some ⟨ty,_,_⟩ := Widen.common prev elem | return ctx
    return ctx.insert ind ty
  | .cons _ ts | .method _ _ ts | .saturated _ _ ts => scopes env ctx ts
  | .nil => ctx

def fieldList (env : Decls) (ctx : NameMap ScalarType) (ctor : Name)
    (idx : Nat) : Option ScalarType := do
  guard (!ctx.isEmpty)
  let some (.ctorInfo info) := env.find? ctor | none
  let .forallE _ dom _ _ := info.type.getForallBodyMaxDepth (info.numParams+idx) | none
  let dom := match dom with
    | .const n _ => match env.find? n with
      | some (.defnInfo d) => d.value
      | _ => dom
    | _ => dom
  let .app (.const ``List _) (.const ind _) := dom | none
  guard (info.induct != ind)
  return .chunk (← ctx.find? ind)

-- An enclosing record can supply the layout of a saved list.
abbrev Fill := StateM (Std.HashMap (List (Name × ScalarType) × ScalarType) (Option ScalarType))

mutual
def fillData (env : Decls) (ctx : NameMap ScalarType) :
    ScalarType → Fill (Option ScalarType)
  | t@(.record name tag fs) => cached (ctx.toList,t) fun _ => do
    return (← fill env (scopes env ctx fs) name 0 fs).map (.record name tag)
  | t@(.chunk elem) => cached (ctx.toList,t) fun _ => do
    return (← fillData env ctx elem).map .chunk
  | t@(.choice a b) => cached (ctx.toList,t) fun _ => do
    return rebuild .choice a b (← fillData env ctx a) (← fillData env ctx b)
  | _ => pure none

def fill (env : Decls) (ctx : NameMap ScalarType) (ctor : Name)
    (i : Nat) : FieldTypes → Fill (Option FieldTypes)
  | .cons ty rest => do
    let sibling := if ty matches .chunk _ then fieldList env ctx ctor i else none
    let t ← if sibling.isSome then pure sibling else fillData env ctx ty
    return rebuild .cons ty rest t (← fill env ctx ctor (i+1) rest)
  | .method a o ts => do return (← fill env ctx ctor (i+1) ts).map (.method a o)
  | .saturated a o ts => do return (← fill env ctx ctor (i+1) ts).map (.saturated a o)
  | .nil => pure none
end

def fillFields (env : Decls) (ctx : NameMap ScalarType) (ctor : Name)
    (i : Nat) (fs : FieldTypes) : Option FieldTypes :=
  (fill env ctx ctor i fs).run' {}

def prepare (env : Decls) (fs : FieldTypes) : FieldTypes :=
  match packFields env fs with
  | some packed => (fillFields env {} .anonymous 0 packed).getD packed
  | none => fs

-- Direct indices can select another stack. A second kind of work permits
-- one layer of child lists, each containing only scalar work items.
abbrev Finite := StateM (Std.HashMap (Bool × Bool × ScalarType) Bool)

mutual
def finite (indices child : Bool) : ScalarType → Finite Bool
  | t@(.choice a b) => cached (indices,child,t) fun _ => do
    unless ← finite indices child a do return false
    finite indices child b
  | t@(.record _ _ fs) => cached (indices,child,t) fun _ => finiteFields indices child fs
  | .wrap layer t => if layer.ind == ``Fin then pure true else finite indices child t
  | .list t | .chunk t => if child then finite true false t else pure false
  | .emptyList _ => pure child
  | .bool | .enum .. => pure true
  | _ => pure false

def finiteFields (indices child : Bool) : FieldTypes → Finite Bool
  | .nil => pure true
  | .cons t ts => do
    unless indices && t matches .nat do
      unless ← finite false child t do return false
    finiteFields indices child ts
  | _ => pure false
end

def finiteData (indices child : Bool) (x : ScalarType) : Bool :=
  (finite indices child x).run' {}

def shallow (env : Decls) (fields : FieldTypes)
    (indices := false) (child := false) : Bool :=
  let rec check (seen : Bool) : FieldTypes → Bool
    | .cons (.chunk ty) ts | .cons (.list ty) ts =>
      if (nested env ty).isSome then finiteData indices child ty && check true ts
      else check seen ts
    | .cons _ ts => check seen ts
    | .nil => seen
    | _ => false
  check false fields

-- An empty stack can also occur inside a second stack's saved state.
-- Match the whole element layout so different instances of one record
-- cannot contribute an unrelated hint.
def emptyRecords : FieldTypes → FieldTypes → NameMap ScalarType
  | .cons (.emptyList _) xs,.cons (.chunk (ty@(.record n ..))) ts => (emptyRecords xs ts).insert n ty
  | .cons _ xs,.cons _ ts => emptyRecords xs ts
  | _,_ => {}

def childStacks (ctx acc : NameMap ScalarType) : FieldTypes → NameMap ScalarType
  | .cons (.chunk (ty@(.record n ..))) ts =>
    childStacks ctx (if ctx.find? n == some ty then acc.insert n ty else acc) ts
  | .cons _ ts => childStacks ctx acc ts
  | _ => acc

-- Try the nullary alternatives of a saved frame's leading tag. The first
-- recursive call that pushes a payload requests a wider layout.
def nullary : ScalarType → Pack (Option ScalarType)
  | t@(.choice a b) => cached t fun _ => do
    match ← nullary a, ← nullary b with
    | some x,some y => return some (.choice x y)
    | x,none | none,x => return x
  | t@(.record _ _ .nil) => pure (some t)
  | _ => pure none

def tags (t : ScalarType) : Option ScalarType := (nullary t).run' {}

def savedFrame (leaf : Bool) (x empty : ScalarType) : ScalarType :=
  if leaf then empty else
  match x with
  | .record name tag (.cons (ty@(.choice ..)) ts) =>
    match tags ty with
    | some t => .chunk (.record name tag (.cons t ts))
    | _ => .chunk x
  | _ => .chunk x

def saved (leaf : Bool) (ctx : NameMap ScalarType) (actual : Option FieldTypes) :
    FieldTypes → FieldTypes
  | .cons ty ts =>
    let tail := match actual with
      | some (.cons _ rest) => some rest
      | _ => none
    let x := match ty,actual with
      | .chunk (t@(.record n tag fs)),some (.cons (empty@(.emptyList _)) _) =>
        if ctx.find? n == some t then savedFrame leaf t empty
        else .chunk (.record n tag (saved leaf ctx none fs))
      | .chunk (t@(.record n ..)),none =>
        if ctx.find? n == some t then savedFrame leaf t (.emptyList t) else ty
      | _,_ => ty
    .cons x (saved leaf ctx tail ts)
  | ts => ts

-- A callback with one known result constructor can rule out the arms
-- that grow a stack. Recursive calls still check the candidate layout.
def fixedResult : MethodResult → Bool
  | .more _ out => fixedResult out
  | .data (.record ..) => true
  | _ => false

-- A callback supplied in a list may produce new stack entries.
def stored (inList : Bool) : FieldTypes → StateM (Std.HashMap ScalarType Bool) Bool
  | .cons (x@(.record _ _ fs)) xs | .cons (x@(.array (.record _ _ fs))) xs => do
    unless inList do
      if ← cached x fun _ => stored false fs then return true
    stored inList xs
  | .cons (x@(.list (.record _ _ fs))) xs | .cons (x@(.chunk (.record _ _ fs))) xs => do
    unless inList do
      if ← cached x fun _ => stored true fs then return true
    stored inList xs
  | .cons _ xs => stored inList xs
  | .method _ out xs => if inList && !fixedResult out then pure true else stored inList xs
  | .saturated _ t xs => if inList && !fixedResult (.data t) then pure true else stored inList xs
  | .nil => pure false

def storedMethods (inList : Bool) (fs : FieldTypes) : Bool :=
  (stored inList fs).run' {}

def nestedEmpty (allow : Thunk Bool) (env : Decls)
    (xs fs : FieldTypes) : FieldTypes := Id.run do
  let leaf := shallow env fs (indices := true)
  let names := emptyRecords xs fs
  let mut ctx := {}
  for (_,ty) in names do
    if let .record _ _ fields := ty then ctx := childStacks names ctx fields
  if ctx.isEmpty || !allow.get then return fs
  unless leaf || shallow env xs (indices := true) (child := true) do return fs
  return saved leaf ctx (some xs) fs

abbrev Keep := StateM (Std.HashMap (Bool × ScalarType × ScalarType) ScalarType)

-- Keep empty stacks of nested work precise when the pending tasks are leaves.
-- The first recursive call that adds an element requests a wider layout.
mutual
def keepEmpty (allow : Thunk Bool) (env : Decls) (leaf : Bool)
    (x : ScalarType) : ScalarType → Keep ScalarType
  | t@(.chunk y) => cached (leaf,x,t) fun _ =>
    pure (if leaf && (x matches .emptyList _) && ((packData env y).run' {}).isSome then x else t)
  | t@(.record name tag fs) => cached (leaf,x,t) fun _ => do
    let .record n _ xs := x | return t
    if name != n then return t
    let leaf := shallow env fs
    let result ← keep allow env leaf xs fs false
    return .record name tag (if leaf then result else nestedEmpty allow env xs result)
  | t@(.choice a b) => cached (leaf,x,t) fun _ => do
    unless x matches .record .. do return t
    return .choice (← keepEmpty allow env leaf x a) (← keepEmpty allow env leaf x b)
  | t => pure t

def keep (allow : Thunk Bool) (env : Decls) (leaf : Bool)
    (xs : FieldTypes) : FieldTypes → Bool → Keep FieldTypes
  | .cons t ts, direct => do
    let .cons x rest := xs | return .cons t ts
    -- A list argument can be forwarded unchanged. Lists inside records
    -- must also accept replacements made by updates to the record.
    let ty ← if direct && (x matches .chunk _) then pure x else keepEmpty allow env leaf x t
    return .cons ty (← keep allow env leaf rest ts direct)
  | ts, _ => pure ts
end

def keepFields (allow : Thunk Bool) (env : Decls) (leaf : Bool)
    (xs fs : FieldTypes) (direct := false) : FieldTypes :=
  (keep allow env leaf xs fs direct).run' {}

-- A nested loop can pop frames or push an entry of its own. Check its
-- recursive calls before retaining the outer loop's tag restriction.
-- Only a record accumulator can start this trial, so it cannot nest.
def taggedStack (outer : LoopPass) (inputs fields : FieldTypes) : Option FieldTypes := do
  let .collect _ (.cons (.record ..) _) true := outer | none
  let .cons (t@(.chunk (.record _ _ (.cons (ty@(.choice ..)) _)))) _ := inputs | none
  let .cons candidate rest := fields | none
  guard (t != candidate && tags ty == some ty)
  return .cons t rest

def arguments : MethodResult → FieldTypes
  | .data _ => .nil
  | .more args out => (joinSignature args (arguments out)).val

def lower {fn : Expr} (next : Lower env) (name : Name) (k : Kind)
    (checks : Checks env k.scheme) (m f : Expr)
    (arg : Output env Γ n ds) (value : arg.data? = some k.type)
    (method : (size : Nat) → Rules env → Option (Step env k f size))
    (shape : ∀ ρ : Locals, ρ.read fn = BRec.task k.scheme.root (ρ.read m) (ρ.read f) (ρ.read n) (k.param ρ))
    (as : List Expr) (source : ∀ ρ : Locals, ρ.read e = apps (ρ.read fn) (as.map ρ.read))
    (pending : FieldTypes := .nil) (mask : Nat := 0) :
    Option (Output env Γ e ds) := do
  let values ← items next Γ 0 (some mask) as arg.decls
  let (acc,layouts) := if let .lam _ _ body _ := m then
    (domains env (.ignored :: Γ) values.types body).run values.decls.layouts
  else (values.types,values.decls.layouts)
  let values := { values with decls := { values.decls with layouts } }
  let attempt := fun (values : Items env Γ as arg.decls) (acc : FieldTypes) (mode : LoopPass) =>
      show Option (Retry values.decls ⊕ Output env Γ e ds) from do
    let values := { values with decls := { values.decls with inputs := mode } }
    let size := Cases.count acc
    if nz : size ≠ 0 then
      let ⟨go,laws⟩ ← checks.get size
      let meth ← method size values.decls.layouts.minors
      let layouts := { values.decls.layouts with minors := meth.rules }
      let values := { values with decls := { values.decls with layouts } }
      let ⟨stepExpr,red⟩ ← bindResult env (size+k.index) meth.body
      let base := lowerArm next (frame Γ acc) meth.start values.decls
      let init := base.withMotive m size
      match result : init.result with
      | .more .. =>
        -- A type synonym can hide trailing parameters in the motive.
        let full := (joinSignature acc (arguments init.result)).val
        return .inl ⟨full,init.decls,init.grows⟩
      | .data initial =>
        match ← update next Γ acc k stepExpr init.decls initial with
        | .inl wider => return .inl ⟨wider.fields,wider.decls,init.grows.trans wider.grows⟩
        | .inr ⟨out,step,_,ok,start,cast⟩ =>
          let seek ← History.lookup Γ k go step.decls
          let raw := loop k Γ seek.index size init.code step.code
          -- The recursive hypothesis follows the major, accumulators and constructor fields.
          let slot := Γ.length+1+size+k.index
          let share := History.repeated step.decls slot size step.code stepExpr
          let id := seek.table.size+1
          let target := if share then Code.jump id #[] else raw
          let code := Code.lam size target
          let decl : Decl := ⟨name,Γ.length+1,0,0,.body code,false⟩
          let cached : Decl := ⟨.anonymous,Γ.length+1+size,0,0,.body (.memo id raw),false⟩
          let ds' := seek.table.push decl
          let table := if share then ds'.push cached else ds'
          have grow : Extends ds' table := by unfold table; split <;> first | exact .push _ | exact .refl
          let keep := ((init.grows.trans step.grows).trans seek.grows).trans ((Extends.push decl).trans grow)
          let fn : Output env Γ fn ds := ⟨table,.letE arg.code code,
            .more acc (.data out),(arg.grows.trans values.grows).trans keep,fun p view h => by
              obtain ⟨bound,index⟩ := (grow.trans h).last
              have valid := (Extends.push decl).trans (grow.trans h)
              have tail := seek.grows.trans valid
              have sat : Saturated p Γ size raw target := by
                unfold target
                split
                · rename_i yes
                  unfold table at h
                  rw [ite_eq_left yes] at h
                  obtain ⟨lt,atIndex⟩ := h.last
                  change p.decls[id]! = cached at atIndex
                  exact .memo ⟨lt,by rw [atIndex],by rw [atIndex]⟩
                · exact .direct
              exact sound (acc := acc) (id := seek.table.size) (again := seek.index) nz view
                ⟨bound,by rw [index],by rw [index]⟩ sat (seek.valid p valid)
                laws meth shape red (arg.data value p view (values.grows.trans (keep.trans h)))
                (start.code (init.raw result p view (step.grows.trans tail))) (cast.code (step.data ok p view tail))⟩
          if empty : as = [] then
            return .inr (fn.expand fun ρ => by rw [source ρ, empty]; exact .refl)
          return .inr (← invoke source fn values fn.decls fn.grows .refl keep)
    else none

  if as.isEmpty then
    let .inr x ← attempt values pending .fixed | none
    return { x with decls := { x.decls with inputs := values.decls.inputs } }
  let collect := fun ts narrowed =>
    LoopPass.collect (Γ.length+1+Cases.count ts+k.index) ts narrowed
  let .idle := values.decls.inputs | do
    if let some ts := taggedStack values.decls.inputs values.types acc then
      if let some (.inr x) := attempt values ts (collect ts true) then
        if let .collect _ actual _ := x.decls.inputs then
          if actual == ts then
            return { x with decls := { x.decls with inputs := values.decls.inputs } }
    let .inr x ← attempt values acc .fixed | none
    return { x with decls := { x.decls with inputs := values.decls.inputs } }
  let packed := prepare env acc
  let allow := Thunk.mk fun _ => !storedMethods false values.types
  let acc := keepFields allow env false values.types packed (direct := true)
  let narrowed := acc != packed
  let first ← attempt values acc (collect acc narrowed) <|>
    if narrowed then attempt values packed .fixed else none
  let retry := fun (r : Retry values.decls) => do
    let inputs : Items env Γ as arg.decls :=
      ⟨r.decls,values.types,values.codes,values.grows.trans r.grows,
        fun p view keep => values.valid p view (r.grows.trans keep)⟩
    let wider := prepare env r.fields
    -- Restore the saved stack layout too if a new tag widened its active copy.
    let wider := if !narrowed then wider else
      (Widen.commonFields packed wider).map Subtype.val |>.getD wider
    let .inr x ← attempt inputs wider .fixed | none
    return x
  let result ← match first with
    | .inl wider => retry wider
    | .inr result =>
      match result.decls.inputs with
      | .collect _ wider _ => if wider == acc then some result else retry ⟨wider,values.decls,.refl⟩
      | _ => some result
  return { result with decls := { result.decls with inputs := .idle } }

def nilList (selectMinor : Bool) (checks : Checks env BRec.list) (next : Lower env)
    (v u : Level) (α m f : Expr) {elem : ScalarType}
    (arg : Output env Γ n ds) (empty : arg.result = .data (.emptyList elem))
    (as : List Expr) (source : ∀ ρ : Locals, ρ.read e = apps
      (ρ.read (.app (.app (.app (.app (.const ``List.brecOn [v,u]) α) m) n) f)) (as.map ρ.read)) (mask : Nat) :
    Option (Output env Γ e ds) := do
  let values ← items next Γ 0 (some mask) as arg.decls
  let acc := values.types
  let size := Cases.count acc
  if nz : size ≠ 0 then
    let ⟨go,laws⟩ ← checks.get size
    let rules := values.decls.layouts.minors
    let meth ← listStart env α f (.data elem) false u size
      (if selectMinor then checks.withRules f rules true else rules) selectMinor
    let layouts := { values.decls.layouts with minors := meth.rules }
    let base := lowerArm next (frame Γ acc) meth.start { values.decls with layouts }
    let init := if base.result matches .data (.emptyList _) then base else base.withMotive m size
    match result : init.result with
    | .more .. => none
    | .data out =>
      let fn : Output env Γ (.app (.app (.app (.app (.const ``List.brecOn [v,u]) α) m) n) f) ds :=
        ⟨init.decls,.letE arg.code (.lam size (nilBody Γ init.code)),.more acc (.data out),
         arg.grows.trans (values.grows.trans init.grows),fun p view h => by
          refine ⟨rfl,?_⟩
          intro xs ρ limit slots d s valid
          cases d with
          | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
          | succ d =>
            rw [eval_letE]
            apply Realizes.tick
            have src := arg.raw empty p view (values.grows.trans (init.grows.trans h))
            refine Realizes.bind (src.sound limit slots d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
            intro w r hw
            exact lambda nz (nilReady (m := m) view limit slots laws meth (init.raw result p view h)
              (ρ.read_closed n) hw.1) hw.2⟩
      invoke source fn values fn.decls fn.grows .refl init.grows
  else none

-- A loop uses one layout per argument. A proof depending on the major
-- premise has a fixed erased layout. For dependent data or partial
-- applications, infer the closure from the seed instead.
def directMask (env : Decls) (m : Expr) (args : List Expr) : Option Nat :=
  if args.isEmpty then some 0 else
  match m with
  | .lam _ _ ty _ => go 0 ty args
  | _ => none
where
  go : Nat → Expr → List Expr → Option Nat
    | _, .forallE .., [] => none
    | _, _, [] => some 0
    | i, .forallE _ dom b _, _ :: rest => do
      let depends := dom.hasLooseBVar i
      guard (!depends || isProofType env dom)
      let mask ← go (i+1) b rest
      return if depends then 2 * mask else 2 * mask + 1
    | _, _, _ => none

def emit (selectMinor : Bool) (nat : Checks env BRec.natural) (list : Checks env BRec.list)
    (next : Lower env) : Lower env := fun Γ e ds => do
  let ⟨fn,args,source⟩ := site e []
  match (dependent := true) fn,args with
  | .const ``Nat.brecOn [v], m :: n :: f :: as => do
    let some mask := directMask env m as | do
      let g ← next Γ (.app (.app (.app (.const ``Nat.brecOn [v]) m) n) f) ds
      return ← applyAfter next g as source
    let arg ← next Γ n ds
    if value : arg.data? = some .nat then
      lower (fn := .app (.app (.app (.const ``Nat.brecOn [v]) m) n) f)
        next ``Nat.brecOn .nat nat m f arg value (fun size cache => natMethod env f size cache selectMinor)
        (fun _ => rfl) as source (mask := mask)
    else none
  | .const ``List.brecOn [v,u], α :: m :: n :: f :: as => do
    let some mask := directMask env m as | do
      let g ← next Γ (.app (.app (.app (.app (.const ``List.brecOn [v,u]) α) m) n) f) ds
      return ← applyAfter next g as source
    let arg ← next Γ n ds
    match empty : arg.result with
    | .data (.emptyList _) => return ← nilList selectMinor list next v u α m f arg empty as source mask
    | _ => pure ()
    let ⟨ty,h⟩ ← evidence arg.data?
    let ⟨⟨elem,packed⟩,eq⟩ ← History.asList ty
    lower (fn := .app (.app (.app (.app (.const ``List.brecOn [v,u]) α) m) n) f)
      next ``List.brecOn (.list α elem packed) list m f arg (h.trans (congrArg some eq))
      (fun size cache => listMethod env α f elem packed u size
        (if selectMinor then list.withRules f cache else cache) selectMinor)
      (fun _ => rfl) as source (mask := mask)
  | _,_ => none

end Lean.Kernel.VM.Core.Accumulator
