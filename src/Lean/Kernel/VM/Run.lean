/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Memo
public import Lean.Kernel.VM.InputSlot
public import Lean.Kernel.VM.Compare
public import Lean.Kernel.VM.Scalar
public import Lean.Kernel.VM.Arrays
public import Lean.Kernel.VM.ListOps
public import Lean.Kernel.VM.ListSum
public import Lean.Kernel.VM.DivisionBasic
import Std.Data.HashMap.Lemmas

/-! Eager evaluation with local sharing of suspended recursive calls. -/

@[expose] public section
namespace Lean.Kernel.VM
open Lean

def builtin? (n : Name) : Option Prim := scalar? n <|> array? n

abbrev Formula.View := Name → Value → Option (Name × Array Value)

-- A callback uses at most two inputs, but can inspect a record and
-- select one of several constructor branches.
inductive Formula.Node where
  | erased
  | unary (n : Name) (f : Value → Value) (ok : builtin? n = some (.unary f))
  | ternary (n : Name) (m : Nat) (f : Value → Value → Value → Value)
      (ok : builtin? n = some (.ternary m f))
  | apply
  | ctor (name : Name) (tag : Nat)
  | proj (view : Formula.View) (name : Name) (idx : Nat)
  | cases (view : Formula.View) (ind : Name) (ctors : Array Name) (bindField : Bool)
  | field (view : Formula.View) (ind ctor : Name) (tag idx : Nat)

-- A fused call carries the expression that produced its native function.
inductive Formula where
  | arg (second : Bool)
  | nat (n : Nat)
  | binary (key : Name) (f : Value → Value → Value) (link : builtin? key = some (.binary f))
      (x y : Formula)
  | node (op : Formula.Node) (args : List Formula)

def joinBinary (f x y : Value → Value → Value) : Value → Value → Value :=
  fun a b => f (x a b) (y a b)

-- Keep the function behind a constructor so that eta expansion does not
-- move the traversal into the generated function.
structure Formula.Closure where
  run : Value → Value → Value

@[inline] def Formula.project (view : Formula.View) (s : Name) (i : Nat) (x : Value) : Value :=
  match x with
  | .ctor _ _ fs => fs[i]?.getD (.stuck s)
  | .stuck why => .stuck why
  | _ => match view s x with
    | some (_, fs) => fs[i]?.getD (.stuck s)
    | none => .stuck s

-- A constructor value may be viewed at a wrapper type. In that case the
-- arm receives fields from the wrapper view, just as in `eval`.
def Formula.field (view : Formula.View) (ind ctor : Name) (k i : Nat) (x : Value) : Value := Id.run do
  if let .stuck why := x then return .stuck why
  if let .ctor n tag fs := x then
    if tag == k && n == ctor then return fs[i]?.getD (.stuck ind)
  let some (_, fs) := view ind x | return .stuck ind
  return fs[i]?.getD (.stuck ind)

instance : Inhabited Formula.Closure := ⟨⟨fun _ _ => .stuck `formula⟩⟩

def Formula.select (view : View) (ind : Name) (ctors : Array Name) (arms : Array Closure)
    (bindField : Bool) (x a b : Value) : Value := Id.run do
  let head := x.consView
  if let .stuck why := head then return .stuck why
  if let .ctor n i fields := head then
    if h : i < ctors.size then
      if ctors[i] == n then
        return arms[i]!.run a (if bindField then fields.getD 0 .erased else b)
  let some (name, fields) := (if ind == ``Int then scalarFields? ind x else view ind x)
    | return .stuck ind
  let some i := ctors.idxOf? name | return .stuck ind
  return arms[i]!.run a (if bindField then fields.getD 0 .erased else b)

def Formula.Node.build (op : Node) (args : List Closure) : Closure := Id.run do
  match op, args with
  | .erased, _ => return ⟨fun _ _ => .erased⟩
  | .unary _ f _, [x] => return ⟨fun a b => f (x.run a b)⟩
  | .ternary _ _ f _, [x,y,z] => return ⟨fun a b => f (x.run a b) (y.run a b) (z.run a b)⟩
  | .apply, [f,x,y] => return ⟨joinBinary f.run x.run y.run⟩
  | .proj view s i, [x] => return ⟨fun a b => Formula.project view s i (x.run a b)⟩
  | .field view ind cn k i, [x] => return ⟨fun a b => Formula.field view ind cn k i (x.run a b)⟩
  | .cases view ind cs bindField, x::arms =>
    let fs := arms.toArray
    if cs.size != fs.size then return default
    return ⟨fun a b => Formula.select view ind cs fs bindField (x.run a b) a b⟩
  | .ctor n tag, [] => return ⟨fun _ _ => .ctor n tag #[]⟩
  | .ctor n tag, items =>
    let fs := items.toArray
    return ⟨fun a b => .ctor n tag (fs.map fun f => f.run a b)⟩
  | _, _ => return default

mutual
noncomputable def Formula.build (e : Formula) : Closure := match e with
  | .arg false => ⟨fun a _ => a⟩
  | .arg true => ⟨fun _ b => b⟩
  | .nat n => let v := Value.nat n; ⟨fun _ _ => v⟩
  | .binary _ f _ x y => ⟨joinBinary f x.build.run y.build.run⟩
  | .node op xs => op.build (buildAll xs)
termination_by structural e

noncomputable def Formula.buildAll (xs : List Formula) : List Closure := match xs with
  | [] => []
  | x :: xs => x.build :: buildAll xs
termination_by structural xs
end

-- Avoid dynamic calls for projections and literal operands in a fused formula.
def Formula.join (f : Value → Value → Value) (x y : Formula)
    (u v : Closure) : Closure :=
  match x, y with
  | .arg false, .arg true => ⟨f⟩
  | .arg true, .arg false => ⟨fun a b => f b a⟩
  | .arg false, .arg false => ⟨fun a _ => f a a⟩
  | .arg true, .arg true => ⟨fun _ b => f b b⟩
  | .nat n, _ => let c := Value.nat n; ⟨fun a b => f c (v.run a b)⟩
  | _, .nat n => let c := Value.nat n; ⟨fun a b => f (u.run a b) c⟩
  | _, _ => ⟨joinBinary f u.run v.run⟩

-- The outer constructor match already checked the tag and name.
def Formula.directArm (ind : Name) (cs : Array Name) (i : Nat) (arm : Formula) :
    Option (Array Value → Value) :=
  match arm with
  | .nat n => let x := Value.nat n; some (fun _ => x)
  | .node (.field _ s n tag j) [.arg true] =>
    if i == tag && cs[i]? == some n && s == ind then some (fun fs => fs[j]?.getD (.stuck ind)) else none
  | _ => none

private theorem Formula.directArm_eq {ind n : Name} {cs : Array Name} {i : Nat}
    {j : Array Value → Value} {arm : Formula}
    (ctor : cs[i]? = some n) (h : directArm ind cs i arm = some j) (a : Value) (fs : Array Value) :
    arm.build.run a (.ctor n i fs) = j fs := by
  unfold directArm at h
  split at h <;> try contradiction
  · cases Option.some.inj h; rfl
  simp [ctor] at h
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  simp [Formula.build,buildAll,Node.build,field]

def Formula.Node.buildImpl (op : Node) (xs : List Formula) (args : List Closure) :
    Closure := Id.run do
  let fallback := op.build args
  let .cases _ ind cs false := op | return fallback
  let .arg true :: arms := xs | return fallback
  if cs.size != arms.length then return fallback
  let direct := arms.toArray.mapIdx (directArm ind cs)
  if direct.all Option.isNone then return fallback
  return ⟨fun a b => Id.run do
    let .ctor n i fs := b | return fallback.run a b
    let some (some j) := direct[i]? | return fallback.run a b
    if h : i < cs.size then
      if cs[i] == n then return j fs
    return fallback.run a b⟩

private theorem Formula.Node.buildImpl_eq (op : Node) (xs : List Formula) :
    op.build (buildAll xs) = op.buildImpl xs (buildAll xs) := by
  unfold buildImpl
  dsimp only [Id.run]
  iterate 4 split <;> try rfl
  have ext : ∀ a b : Formula.Closure, a.run = b.run → a = b := by rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl
  apply ext
  dsimp only [pure, Pure.pure]
  funext a b
  iterate 4 split <;> try rfl
  rename_i view ind cs _ arms sz _ _ n i fs _ j hit index eq
  have size : cs.size = arms.length := by simpa using sz
  replace eq := beq_iff_eq.mp eq
  have ctor := Array.getElem?_eq_some_iff.mpr ⟨index,eq⟩
  obtain ⟨bound,h⟩ := Array.getElem?_eq_some_iff.mp hit
  rw [Array.getElem_mapIdx,List.getElem_toArray] at h
  have bound' : i < arms.length := by simpa using bound
  rw [← directArm_eq ctor h a]
  have built : ∀ (as : List Formula), buildAll as = as.map Formula.build := by
    intro list; induction list <;> simp_all only [buildAll,List.map_nil,List.map_cons]
  simp [Formula.build,built,Formula.Node.build,Formula.select,Value.consView,eq,bound',size]

mutual
def Formula.buildImpl (e : Formula) : Closure := match e with
  | .arg false => ⟨fun a _ => a⟩
  | .arg true => ⟨fun _ b => b⟩
  | .nat n => let v := Value.nat n; ⟨fun _ _ => v⟩
  | .binary _ f _ x y => join f x y x.buildImpl y.buildImpl
  | .node op xs => op.buildImpl xs (buildAllImpl xs)
termination_by structural e

def Formula.buildAllImpl (xs : List Formula) : List Closure := match xs with
  | [] => []
  | x :: xs => x.buildImpl :: buildAllImpl xs
termination_by structural xs
end

mutual
private theorem Formula.build_point (e : Formula) : e.build = e.buildImpl := by
  cases e with
  | arg b => cases b <;> rfl
  | binary k f h x y =>
    rw [Formula.build, Formula.buildImpl, ← build_point x, ← build_point y]
    cases x <;> cases y <;> repeat' first | rfl | cases ‹Bool›
  | node op xs =>
    rw [Formula.build, Formula.buildImpl, ← build_list xs, Node.buildImpl_eq]
  | _ => rfl
termination_by structural e

private theorem Formula.build_list (xs : List Formula) : buildAll xs = buildAllImpl xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [buildAll, buildAllImpl, build_point x, build_list xs]
termination_by structural xs
end

@[csimp] theorem Formula.build_eq : Formula.build = Formula.buildImpl := funext Formula.build_point

@[inline] def Formula.compile (e : Formula) := e.build.run

@[inline] def Formula.close (e : Formula) : Value → Value :=
  let f := e.build.run
  fun x => f x .erased

-- Keep the selector behind a constructor so eta expansion does not move
-- Formula.build inside the scan.
structure Formula.Reader where
  run : Value → Value

@[noinline] def Formula.wrapKey (g : Formula.Closure) : Formula.Reader :=
  ⟨fun v => match v with
    | .stuck why => .stuck why
    | _ => g.run v .erased⟩

def Formula.key : Option Formula → Formula.Reader
  | none => ⟨id⟩
  | some e => Formula.wrapKey e.build

inductive Find.Probe where
  | self
  | proj (view : Formula.View) (name : Name) (idx : Nat)

def Find.Probe.key : Find.Probe → Value → Value
  | .self => id
  | .proj view n i => Formula.project view n i

-- Select the loop when compiling the callback. A scan should not dispatch
-- on the projection for every element.
def Find.Probe.prim : Find.Probe → Prim
  | .self => .general 2 3 fun args => Find.scan id args[0]! 1048576 args[1]!
  | .proj view n i => .general 2 3 fun args =>
    Find.scan (Formula.project view n i) args[0]! 1048576 args[1]!

inductive Origin : Name → Prim → Type where
  | named {n : Name} {op : Prim} (valid : builtin? n = some op) : Origin n op
  | transport {f : Array Value → Value} (source : {env // f = Lean.Kernel.VM.transport env}) :
      Origin .anonymous (.general 6 26 f)
  | search (choice : Find.Result) : Origin .anonymous choice.prim
  | projected (choice : Find.Result) (cmp : Name) (read needle : Option Formula) :
      Origin .anonymous (choice.withKeys (Formula.key read).run (Formula.key needle).run)
  | find (probe : Find.Probe) : Origin .anonymous probe.prim
  | sum : Origin .anonymous ListSum.prim
  | division (op : Division.Loop) (name : Name) (mask : Nat) :
      Origin .anonymous (op.prim name mask)
  | compare (op : Scalar.Comparison) : Origin .anonymous op.prim
  | ready : Origin .anonymous Traversal.ready
  | traversal (op : Traversal.Operation) (e : Formula) :
      Origin .anonymous (Traversal.prim op e.compile)
  | type {k mask : Nat} {f : Array Value → Value}
      (witness : ∀ vs, ∃ n, f #[] = .type (some n) #[] ∧ f vs = .type (some n) vs) :
      Origin .anonymous (.general k mask f)
  | arrow : Origin .anonymous (.binary fun x y => .type none #[x,y])
  | opaqueFn {op : Prim} : Origin .anonymous op
  | unary (e : Formula) : Origin .anonymous (.unary e.close)
  | binary (e : Formula) : Origin .anonymous (.binary e.compile)

theorem Origin.valid {n : Name} {op : Prim} (h : Origin n op) (ne : n ≠ .anonymous) :
    builtin? n = some op := by
  cases h with
  | named link => exact link
  | _ => exact False.elim (ne rfl)

instance {n : Name} {op : Prim} :
    CoeFun (Origin n op) (fun _ => n ≠ .anonymous → builtin? n = some op) :=
  ⟨Origin.valid⟩

inductive Op where
  | body (code : Code)
  | ctor (tag params : Nat)
  /-- A nonanonymous key certifies the primitive against the built-in table. -/
  | prim (op : Prim) (key : Name := .anonymous)
      (valid : Origin key op := by exact .opaqueFn)
  | pending (fuel : Nat) (expr : Expr) (input : Option Refinement.BlockInput := none)
  | unknown
  deriving Inhabited

def builtinOp? (n : Name) : Option Op :=
  match h : builtin? n with
  | some op => some (.prim op n (.named h))
  | none => none

structure Decl where
  name : Name
  arity : Nat
  mask : Nat
  lazyMask : Nat
  op : Op
  isRead : Bool := false
  deriving Inhabited

inductive RuleView where
  | minor (index : Nat) (fields : Array Expr) (forward : Bool)
  | other

structure RuleTable where
  ctors : Array Name
  fields : Array Nat
  views : Array RuleView

structure Table where
  ids : Std.HashMap Name Nat := {}
  specialized : Std.HashMap (Name × Array (Nat × Expr)) Nat := {}
  shared : Std.HashSet Name := {}
  closed : Std.HashMap UInt64 (Expr × Nat) := {}
  recursors : Std.HashMap Name RuleTable := {}
  wrappers : Std.HashMap Name (RecursorVal × Array Nat) := {}
  projections : Std.HashMap (Name × Nat × Expr) Expr := {}
  decls : Array Decl := #[]
  blocks : Std.HashMap Nat Code := {}
  bodies : Refinement.CallIndex := {}
  signatures : Refinement.LayoutCache := {}
  frozen : Bool := false

structure Program where
  decls : Array Decl
  main : Code
  fields? : Name → Value → Option (Name × Array Value)
  state : Table
  load : Nat → Nat → Expr → Nat → Table → Table

structure Result where
  answer : LBool
  steps : Nat
  reason : Name
  reads : Nat
  forces : Nat
  calls : Array Nat
  decls : Array Decl

structure Memory where
  state : Table
  constants : Std.HashMap Nat Value := {}
  heap : Array Value := #[]
  memo : Memo.Table := {}
  reads : Nat := 0
  forces : Nat := 0
  calls : Array Nat := #[]

-- Keep the hot fuel counter separate. Decrementing it should not touch
-- the reference counts of the heap, caches, or profiling arrays.
structure Store extends Memory where
  left : Nat

abbrev EvalM := StateM Store

-- A later load can assign a previously invalid index. Reject those references.
@[always_inline] def entry (p : @& Program) (s : @& Store) (id : Nat) : Option Decl :=
  if h : id < p.decls.size then some p.decls[id]
  else s.state.decls[id]?

@[simp] theorem entry_eq (p : Program) (s : Store) (id : Nat) (h : id < p.decls.size) :
    entry p s id = some p.decls[id]! := by
  simp [entry, h]

def realize (p : @& Program) (id fuel : Nat) (expr : Expr) : EvalM (Option Code) := fun s => Id.run do
  let ⟨⟨state, constants, heap, memo, reads, forces, calls⟩, left⟩ := s
  -- Passing the length separately keeps the declaration array unshared.
  let old := state.decls.size
  let state := p.load id fuel expr old state
  let mut calls := calls
  if !calls.isEmpty then
    for _ in [old:state.decls.size] do calls := calls.push 0
  return (state.blocks[id]?, Store.mk ⟨state, constants, heap, memo, reads, forces, calls⟩ left)

noncomputable abbrev lookupBlock (blocks : Std.HashMap Nat Code) (id : Nat) := blocks[id]?

-- Avoid allocating `some` on a cache hit. An erased body is also valid code.
@[always_inline] private def probeBlock (blocks : @& Std.HashMap Nat Code) (id : @& Nat) : Option Code :=
  match blocks.getD id .erased with
  | .erased => blocks[id]?
  | code => some code

@[local csimp] private theorem lookupBlock_eq : lookupBlock = probeBlock := by
  funext blocks id
  unfold lookupBlock probeBlock
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases blocks[id]? with
  | none => rfl
  | some code => cases code <;> rfl

@[inline] def readBlock (p : @& Program) (id : Nat) : EvalM (Option Code) := fun s =>
  if p.state.frozen then (lookupBlock p.state.blocks id, s)
  else if let some body := lookupBlock s.state.blocks id then (some body, s)
  else if h : id < s.state.decls.size then
    match s.state.decls[id].op with
    | .pending fuel e _ => realize p id fuel e s
    | _ => (none, {s with left := 0})
  else (none, {s with left := 0})

-- Keep the fuel update separate so the compiler can reuse the store without
-- retaining its memory field across the evaluator dispatch.
@[noinline] def stepStore (s : Store) : Store := { s with left := s.left - 1 }

@[always_inline] def tick : EvalM Bool := do
  if (← get).left == 0 then return false
  modify stepStore
  return true

@[always_inline] def suspend (env : Array Value) (body : Code) : EvalM Value := do
  let i := (← get).heap.size
  modify fun s => { s with heap := s.heap.push (.fn 0 body env) }
  return .thunk i

@[always_inline] def extend (env fields : Array Value) : Array Value :=
  match fields.size with
  | 0 => env
  | 1 => env.push fields[0]!
  | 2 => (env.push fields[0]!).push fields[1]!
  | _ => env ++ fields

@[always_inline] def stuck (v : Value) (why : Name) : Value :=
  match v with
  | .stuck .. => v
  | _ => .stuck why

@[always_inline] def exhausted (x : α) : EvalM α := fun s => (x, { s with left := 0 })

-- Project names only on the path that uses them. Otherwise the compiler
-- increments shared name references on every call, projection and case.
@[noinline] private def declName (d : @& Decl) := d.name

@[local csimp] private theorem declName_eq : Decl.name = declName := rfl

@[noinline] abbrev indName : (@& Code) → Name
  | .proj n .. | .cases n .. => n
  | _ => .anonymous

@[always_inline] def Value.ready (v : @& Value) := !(v matches .thunk ..)

-- A constructor with no suspended fields needs no calls to force.
@[always_inline] def readyFields? (start : Nat) (xs : @& Array Value) : Option (Array Value) :=
  let fields := if start == 0 then xs else xs.extract start xs.size
  if fields.all Value.ready then some fields else none

private theorem readyFields_eq (start : Nat) (xs : Array Value) :
    readyFields? start xs =
      let fields := xs.extract start xs.size
      if fields.all Value.ready then some fields else none := by
  unfold readyFields?
  have h : (if start == 0 then xs else xs.extract start xs.size) =
      xs.extract start xs.size := by
    split
    · rename_i h; simp [beq_iff_eq.mp h]
    · rfl
  rw [h]

@[always_inline] def packCtor (decl : @& Decl) (tag params depth : Nat) (vs : Array Value)
    (slow : EvalM Value) : EvalM Value := do
  if depth ≥ 3 && vs.size == decl.arity then
    if let some fields := readyFields? params vs then return .ctor decl.name tag fields
  slow

-- Evaluate small, saturated constructors directly into the field array.
-- Erased parameters are reconstructed only when forcing or profiling
-- requires the ordinary call. The csimp proof also covers exhausted fuel.
namespace PackedCtor

@[always_inline] abbrev one (visit : Code → EvalM Value) (env : @& Array Value) (x : @& Code) : EvalM Value :=
  match x with
  | .var i => pure env[i]!
  | .erased => pure Value.erased
  | .lit (.natVal n) => pure (.nat n)
  | _ => visit x

noncomputable abbrev inputs (depth : Nat) (env : @& Array Value) (args : @& Array Code)
    (visit : Code → EvalM Value) : EvalM (Array Value) := do
  let _+1 := depth | exhausted #[]
  -- Most frames bind one or two more fields after a case split.
  let mut vs := Array.emptyWithCapacity (args.size + 4)
  for x in args do vs := vs.push (← one visit env x)
  return vs

-- Read leading variables and literals without allocating StateM pairs.
-- Resume ordinary evaluation at the first argument that needs the store.
@[always_inline] private def read (env : @& Array Value) (x : @& Code)
    (vs : Array Value) : Id (ForInStep (Array Value)) :=
  match x with
  | .var i => .yield (vs.push env[i]!)
  | .lit (.natVal n) => .yield (vs.push (.nat n))
  | .erased => .yield (vs.push .erased)
  | _ => .done vs

@[always_inline] private def collect (depth : Nat) (env : @& Array Value) (args : @& Array Code)
    (visit : Code → EvalM Value) : EvalM (Array Value) := do
  let _+1 := depth | exhausted #[]
  let vs := Id.run (forIn args (Array.emptyWithCapacity (args.size + 4)) (read env))
  if vs.size == args.size then return vs
  args.foldlM (fun acc x => do return acc.push (← one visit env x)) vs vs.size

private abbrev step (visit : Code → EvalM Value) (env : Array Value) (vs : Array Value)
    (x : Code) : EvalM (Array Value) := do
  return vs.push (← one visit env x)

private theorem read_prefix (visit : Code → EvalM Value) (env : Array Value)
    (xs : List Code) (init : Array Value) :
    let vs := Id.run (forIn xs init (read env))
    init.size ≤ vs.size ∧ xs.foldlM (step visit env) init =
      (xs.drop (vs.size - init.size)).foldlM (step visit env) vs := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    have h : read env x init = .done init ∨
        ∃ v, read env x init = .yield (init.push v) ∧ one visit env x = pure v := by
      cases x <;> try exact .inl rfl
      case lit l => cases l <;> first | exact .inl rfl | exact .inr ⟨_, rfl, rfl⟩
      all_goals exact .inr ⟨_, rfl, rfl⟩
    rcases h with h | ⟨v, h, h'⟩
    · simp only [List.forIn_cons, show read env x init = pure (.done init) from h,
        pure_bind, Id.run_pure, Nat.sub_self, List.drop_zero]
      exact ⟨Nat.le_refl _, trivial⟩
    · simp only [List.forIn_cons, show read env x init = pure (.yield (init.push v)) from h,
        List.foldlM_cons, step, h', pure_bind]
      obtain ⟨le, eq⟩ := ih (init.push v)
      simp only [Array.size_push] at le eq
      generalize hd : (forIn xs (init.push v) (read env)).run = vs at *
      rw [show vs.size - init.size = (vs.size - (init.size + 1)) + 1 by omega,
        List.drop_succ_cons]
      exact ⟨by omega, eq⟩

private theorem fold (visit : Code → EvalM Value) (env : Array Value)
    (xs : List Code) (init : Array Value) :
    forIn xs init (fun x vs => do pure (.yield (vs.push (← one visit env x)))) =
      xs.foldlM (step visit env) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldlM_cons, bind_assoc, step, pure_bind, ih]

@[local csimp] private theorem inputs_eq : inputs = collect := by
  funext depth env args visit
  cases depth with
  | zero => rfl
  | succ n =>
    have h := (read_prefix visit env args.toList (Array.emptyWithCapacity (args.size + 4))).2
    simp only [inputs, collect, ← Array.forIn_toList]
    simp only [fold, bind_pure, h,
      show (Array.emptyWithCapacity (α := Value) (args.size + 4)).size = 0 by rfl, Nat.sub_zero]
    split
    · rename_i hsize
      simp only [beq_iff_eq] at hsize
      rw [hsize, List.drop_of_length_le (by simp)]
      rfl
    · simp only [Array.foldlM, dite_eq_left (Nat.le_refl _)]
      rw [Array.foldlM_toList.aux (by omega)]

@[always_inline] abbrev finish (decl : @& Decl) (depth : Nat) (args : @& Array Code)
    (submit : Array Value → EvalM Value) (body : Array Value → Code → EvalM Value)
    (vs : Array Value) : EvalM Value := do
  if !args.isEmpty && args.size == decl.arity && (← get).calls.isEmpty then
    if let .body code := decl.op then return ← body vs code
    if let .ctor tag params := decl.op then
      return ← packCtor decl tag params depth vs (submit vs)
  submit vs

@[always_inline] abbrev normal (decl : @& Decl) (depth : Nat) (env : @& Array Value)
    (args : @& Array Code) (visit : Code → EvalM Value) (submit : Array Value → EvalM Value)
    (body : Array Value → Code → EvalM Value) : EvalM Value := do
  let vs ← inputs depth env args visit
  finish decl depth args submit body vs

@[always_inline] def done1 (decl : @& Decl) (tag params : Nat) (x : Value)
    (submit : Array Value → EvalM Value) : EvalM Value := do
  if (← get).calls.isEmpty then
    if let some fields := (if x.ready then some #[x] else none) then
      return .ctor decl.name tag fields
  submit ((Array.replicate params .erased).push x)

@[always_inline] def done2 (decl : @& Decl) (tag params : Nat) (x y : Value)
    (submit : Array Value → EvalM Value) : EvalM Value := do
  if (← get).calls.isEmpty then
    if let some fields := (if x.ready && y.ready then some #[x,y] else none) then
      return .ctor decl.name tag fields
  submit (((Array.replicate params .erased).push x).push y)

@[always_inline] def fast (decl : @& Decl) (depth : Nat) (env : @& Array Value)
    (args : @& Array Code) (visit : Code → EvalM Value) (submit : Array Value → EvalM Value)
    (body : Array Value → Code → EvalM Value) : EvalM Value :=
  let slow := normal decl depth env args visit submit body
  match decl.op with
  | .ctor tag start =>
    if args.size == decl.arity && depth ≥ 3 then
      match start, args with
      | 0, #[x] => do done1 decl tag start (← one visit env x) submit
      | 0, #[x,y] => do done2 decl tag start (← one visit env x) (← one visit env y) submit
      | 1, #[.erased,x] => do done1 decl tag start (← one visit env x) submit
      | 1, #[.erased,x,y] => do done2 decl tag start (← one visit env x) (← one visit env y) submit
      | 2, #[.erased,.erased,x,y] => do done2 decl tag start (← one visit env x) (← one visit env y) submit
      | _, _ => slow
    else slow
  | _ => slow

variable {decl : Decl} {depth tag k : Nat} {args : Array Code}
  {submit : Array Value → EvalM Value} {body : Array Value → Code → EvalM Value}

private theorem done1_eq (hop : decl.op = .ctor tag k)
    (ok : args.size = decl.arity ∧ depth ≥ 3) (arity : args.size = k+1) (x : Value) :
    finish decl depth args submit body ((Array.replicate k .erased).push x) =
      done1 decl tag k x submit := by
  funext s
  simp [finish, done1, hop, packCtor, readyFields_eq, Array.isEmpty, ← ok.1, arity, ok.2,
    Array.extract_push, Nat.not_succ_le_self, -Array.all_eq_true]

private theorem done2_eq (hop : decl.op = .ctor tag k)
    (ok : args.size = decl.arity ∧ depth ≥ 3) (arity : args.size = k+2) (x y : Value) :
    finish decl depth args submit body (((Array.replicate k .erased).push x).push y) =
      done2 decl tag k x y submit := by
  funext s
  simp [finish, done2, hop, packCtor, readyFields_eq, Array.isEmpty, ← ok.1, arity, ok.2,
    Array.extract_push, Nat.not_succ_le_self, -Array.all_eq_true]

-- The fast path calls normal for constructors of other arities.
set_option linter.csimpNoncomputable false in
@[csimp] theorem normal_eq : normal = fast := by
  funext decl depth env args visit submit body
  delta fast
  dsimp only
  split
  · rename_i tag params hop
    split
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      cases depth with
      | zero => have := ok.2; omega
      | succ depth =>
        rcases params with (_|_|_|params) <;>
          rcases args with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩⟩ <;> try rfl
        · exact congrArg (fun f : Value → EvalM Value => do f (← one visit env a))
            (funext fun x => done1_eq (submit := submit) (body := body) hop ok rfl x)
        · exact congrArg (fun f : Value → Value → EvalM Value => do f (← one visit env a) (← one visit env b))
            (funext fun x => funext fun y => done2_eq (submit := submit) (body := body) hop ok rfl x y)
        · cases a <;> try rfl
          exact congrArg (fun f : Value → EvalM Value => do f (← one visit env b))
            (funext fun x => done1_eq (submit := submit) (body := body) hop ok rfl x)
        · cases a <;> try rfl
          exact congrArg (fun f : Value → Value → EvalM Value => do f (← one visit env b) (← one visit env c))
            (funext fun x => funext fun y => done2_eq (submit := submit) (body := body) hop ok rfl x y)
        · cases a <;> try rfl
          cases b <;> try rfl
          exact congrArg (fun f : Value → Value → EvalM Value => do f (← one visit env c) (← one visit env d))
            (funext fun x => funext fun y => done2_eq (submit := submit) (body := body) hop ok rfl x y)
    · rfl
  · rfl

-- A saturated closure can collect arguments directly into its captured frame.
@[always_inline] abbrev enter (env : @& Array Value) (args : @& Array Code)
    (visit : Code → EvalM Value) (init : Array Value) : EvalM (Array Value) := do
  let mut frame := init
  for x in args do frame := frame.push (← one visit env x)
  return frame

private theorem prepend (visit : Code → EvalM Value) (env : Array Value)
    (xs : List Code) (init ys : Array Value) :
    xs.foldlM (step visit env) (init ++ ys) =
      (do return init ++ (← xs.foldlM (step visit env) ys)) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons, step, bind_assoc, pure_bind, ← Array.append_push]
    exact congrArg (fun f => one visit env x >>= f) (funext fun v => ih (ys.push v))

theorem enter_eq (d : Nat) (env : Array Value) (args : Array Code)
    (visit : Code → EvalM Value) (init : Array Value) :
    enter env args visit init = (do return init ++ (← inputs (d+1) env args visit)) := by
  simp only [inputs, enter, ← Array.forIn_toList, fold, bind_pure]
  exact prepend visit env args.toList init #[]

@[always_inline] def fastEnter (env : @& Array Value) (args : @& Array Code)
    (visit : Code → EvalM Value) (init : Array Value) (finish : Array Value → EvalM Value) : EvalM Value := do
  if args.size == 1 then return ← finish (init.push (← one visit env args[0]!))
  finish (← enter env args visit init)

theorem fastEnter_eq (env : Array Value) (args : Array Code)
    (visit : Code → EvalM Value) (init : Array Value) (finish : Array Value → EvalM Value) :
    fastEnter env args visit init finish = (enter env args visit init >>= finish) := by
  rcases args with ⟨_ | ⟨a, _ | _⟩⟩ <;> rfl

theorem inputs_size (d : Nat) (env : Array Value) (args : Array Code)
    (visit : Code → EvalM Value) (s : Store) :
    ((inputs (d+1) env args visit) s).1.size = args.size := by
  have aux (xs : List Code) (init : Array Value) (s : Store) :
      (xs.foldlM (step visit env) init s).1.size = init.size + xs.length := by
    induction xs generalizing init s with
    | nil => rfl
    | cons x xs ih =>
      let v := one visit env x s
      change (xs.foldlM (step visit env) (init.push v.1) v.2).1.size = _
      rw [ih, Array.size_push, List.length_cons]
      omega
  simp only [inputs, ← Array.forIn_toList, fold, bind_pure, aux, Array.length_toList]
  simp

end PackedCtor

attribute [local csimp] PackedCtor.inputs_eq

-- Passing the continuation avoids allocating a pair for an already evaluated slot.
@[always_inline] def exposeSlot (depth : Nat) (env : @& Array Value) (c : @& Code)
    (slow : EvalM Value) (k : Value → EvalM Value) : EvalM Value := do
  if let .var i := c then
    let x := env[i]!
    if depth > 0 && !(x matches .thunk ..) then return ← k x
  k (← slow)

-- If the right operand is already a value, evaluation of the left operand
-- can return directly to the primitive without allocating a second pair.
@[always_inline] def readyArg? (d : @& Nat) (env : @& Array Value) (x : @& Code) :
    Option Value :=
  if d == 0 then none else
  match x with
  | .var i =>
    let v := env[i]!
    if let .thunk .. := v then none else some v
  | .lit (.natVal n) => some (.nat n)
  | .erased => some .erased
  | _ => none

-- A projected field is ready if neither reading the object nor reading the
-- field forces a thunk. It still costs one step to evaluate the projection.
@[always_inline] def readyField? (d : @& Nat) (env : @& Array Value) (x : @& Code) :
    Option Value :=
  match x with
  | .proj _ idx (.var i) =>
    if d ≤ 2 then none else
    match env[i]? with
    | some (.ctor _ _ fs) =>
      match fs[idx]? with
      | some v => if v matches .thunk .. then none else some v
      | none => none
    | _ => none
  | _ => none

-- Two ready projections consume two steps without allocating intermediate
-- value/store pairs. Use the ordinary demands when either step can exhaust fuel.
@[macro_inline] def exposePair (d : @& Nat) (env : @& Array Value) (a b : @& Code)
    (left right : EvalM Value) (k : Value → Value → EvalM Value) : EvalM Value := do
  if let some y := readyArg? d env b then
    if let some x := readyArg? d env a then return ← k x y
    return ← k (← left) y
  if let some x := readyArg? d env a then return ← k x (← right)
  if let some y := readyField? d env b then
    if let some x := readyField? d env a then
      if (← get).left ≥ 2 then
        modify fun s => { s with left := s.left - 2 }
        return ← k x y
  k (← left) (← right)

-- Unlike a demand, a let binding does not force a suspended local.
@[always_inline] def letValue? (env : @& Array Value) (x : @& Code) : Option Value :=
  match x with
  | .lam n body closed => some (.fn n body (if closed then #[] else env))
  | .var i => some env[i]!
  | .erased => some .erased
  | .lit (.natVal n) => some (.nat n)
  | _ => none

mutual

def force (p : @& Program) (depth : @& Nat) (v : Value) : EvalM Value := do
  let depth+1 := depth | exhausted (.stuck `fuel)
  let .thunk i := v | return v
  let .fn 0 body env := (← get).heap[i]! | return (← get).heap[i]!
  unless ← tick do return .stuck `fuel
  let r ← force p depth (← eval p depth env body)
  modify fun s => { s with heap := s.heap.set! i r, forces := s.forces+1 }
  return r

def apply (p : @& Program) (depth : @& Nat) (v : Value) (xs : Array Value) : EvalM Value := do
  let depth+1 := depth | exhausted (.stuck `fuel)
  if xs.isEmpty then return v
  match ← force p depth v with
  | .fn arity body env =>
    if xs.size < arity then return .fn (arity - xs.size) body (env ++ xs)
    if xs.size == arity then return ← eval p depth (env ++ xs) body
    apply p depth (← eval p depth (env ++ xs.extract 0 arity) body) (xs.extract arity xs.size)
  | .pap id args => call p depth id (args ++ xs)
  | other => return stuck other `apply

def invoke (p : @& Program) (depth : @& Nat) (id : Nat) (args : Array Value) : EvalM Value := do
  let depth+1 := depth | exhausted (.stuck `fuel)
  let some decl := entry p (← get) id | exhausted (.stuck `decl)
  if !(← get).calls.isEmpty then
    modify fun s => { s with calls := s.calls.modify id (· + 1) }
  match decl.op with
  | .body code => eval p depth args code
  | .ctor tag params =>
    let fields ← strictFields p depth decl.lazyMask args params
    return .ctor decl.name tag fields
  | .prim prim .. =>
    let args ← strictFields p depth decl.lazyMask args 0
    let r := prim.run args
    if r matches .stuck .. then
      for v in args do
        if let .stuck .. := v then return v
    else if decl.isRead then
      modify fun s => { s with reads := s.reads + 1 }
    return r
  | .unknown | .pending .. => return .stuck decl.name

-- A recursive result may arrive through a projection or a higher-order call.
-- Expose it here before placing it in an eager data field.
def strictFields (p : @& Program) (depth : @& Nat) (lazyMask : Nat) (args : Array Value) (start : Nat) :
    EvalM (Array Value) := do
  let depth+1 := depth | exhausted #[]
  let mut fields := if start == 0 then args else args.extract start args.size
  for i in [:fields.size] do
    let v := fields[i]!
    if v matches .thunk _ then
      if !lazyMask.testBit (start+i) then fields := fields.set! i (← force p depth v)
  return fields

def call (p : @& Program) (depth : @& Nat) (id : Nat) (args : Array Value) : EvalM Value := do
  let depth+1 := depth | exhausted (.stuck `fuel)
  let some decl := entry p (← get) id | exhausted (.stuck `decl)
  if args.size < decl.arity then return .pap id args
  if args.size > decl.arity then
    let v ← call p depth id (args.extract 0 decl.arity)
    return ← apply p depth v (args.extract decl.arity args.size)
  if decl.arity != 0 then return ← invoke p depth id args
  let cached := (← get).constants.getD id .erased
  unless cached matches .erased do return cached
  let v ← invoke p depth id args
  -- A delayed result points into the heap, where force already memoizes it.
  if v matches .thunk .. then return v
  modify fun s => { s with constants := s.constants.insert id v }
  return v

def evalArgs (p : @& Program) (depth : @& Nat) (env : @& Array Value) (args : @& Array Code) : EvalM (Array Value) :=
  PackedCtor.inputs depth env args fun a =>
    match depth with
    | 0 => pure .erased
    | d+1 => eval p d env a

def demand (p : @& Program) (depth : @& Nat) (env : @& Array Value) (c : @& Code) : EvalM Value := do
  let depth+1 := depth | exhausted (.stuck `fuel)
  match c with
  | .var slot =>
    let v := env[slot]!
    if let .thunk .. := v then force p depth v else return v
  | .erased => return .erased
  | .lit (.natVal n) => return .nat n
  | _ => fun s =>
    let r := eval p depth env c s
    if r.1 matches .thunk .. then force p depth r.1 r.2 else r

def eval (p : @& Program) (depth : @& Nat) (env : Array Value) (c : @& Code) : EvalM Value := do
  let depth+1 := depth | exhausted (.stuck `fuel)
  unless ← tick do return .stuck `fuel
  match c with
  | .erased => return .erased
  | .var slot => return env[slot]!
  | .lit (.natVal n) => return .nat n
  | .lit (.strVal s) => return .str s
  | .lit (.byteArrayVal b) => return .bytes b
  | .array elems => return .array (← evalArgs p depth env elems)
  | .list elems =>
    let vs ← evalArgs p depth env elems
    return vs.foldr (fun x xs => .ctor ``List.cons 1 #[x, xs]) (.ctor ``List.nil 0 #[])
  | .natLet rhs body =>
    let v ← demand p depth env rhs
    unless v matches .nat .. do return stuck v ``Nat
    eval p depth (env.push v) body
  | .letE rhs body =>
    if let some v := letValue? env rhs then
      if depth != 0 && (← get).left != 0 then
        modify stepStore
        return ← eval p depth (env.push v) body
    let v ← eval p depth env rhs
    eval p depth (env.push v) body
  | .lam arity body closed => return .fn arity body (if closed then #[] else env)
  | .delay body => suspend env body
  | .app fn args =>
    if let .var i := fn then
      if let .fn arity body keep := env[i]! then
        if let n+2 := depth then
          if arity == args.size && arity != 0 && (← get).left != 0 then
            modify stepStore
            return ← PackedCtor.fastEnter env args (eval p (n+1) env) keep fun frame =>
              eval p (n+1) frame body
    apply p depth (← eval p depth env fn) (← evalArgs p depth env args)
  | .all mode bound fn =>
    let bits := mode == .bitvec
    let nat := mode.natural
    let halt := mode == .natAny
    let k ← demand p depth env bound
    let .nat k := k | return stuck k `bound
    if bits && k > 1048576 then return .stuck `scalarLimit
    let n := if bits then 1 <<< k else k
    let f ← demand p depth env fn
    for i in [:n] do
      unless ← tick do return .stuck `fuel
      -- The Bool instance checks true first, from the most significant
      -- bit down. Fin checks the natural numbers in increasing order.
      let j := if bits then n-1-i else i
      let args := if nat then #[.nat j, .erased] else #[.nat j]
      let v ← force p depth (← apply p depth f args)
      let b ← if nat then pure v else
        match v with
        | .ctor ``Decidable.intro _ fields => force p depth fields[0]!
        | _ => pure (stuck v ``Decidable)
      match b with
      | .ctor ``Bool.true .. =>
        if halt then return .bool true
      | .ctor ``Bool.false .. =>
        unless halt do return if nat then .bool false else .dec false
      | other => return stuck other ``Bool
    return if nat then .bool (!halt) else .dec true
  | .fold reverse count fn init =>
    let n ← demand p depth env count
    let .nat n := n | return stuck n `fold
    let f ← demand p depth env fn
    let mut acc ← eval p depth env init
    for i in [:n] do
      unless ← tick do return .stuck `fuel
      let xs := if reverse then #[.nat (n-1-i), acc] else #[acc, .nat i]
      acc ← apply p depth f xs
    return acc
  | .memo id body =>
    let key := Memo.key id env
    let i := Memo.index id env key
    if let some (j,v) := Memo.find? (← get).memo i id env key then
      modify fun s => { s with memo := Memo.touch s.memo j }
      return v
    let v ← eval p depth env body
    modify fun s => { s with memo := Memo.insert s.memo i id env v key }
    return v
  | .block id _ =>
    let some body ← readBlock p id | exhausted (.stuck `block)
    eval p depth env body
  | .jump id moves =>
    let some d := entry p (← get) id | exhausted (.stuck `decl)
    let .body body := d.op | return .stuck d.name
    if !(← get).calls.isEmpty then
      modify fun s => { s with calls := s.calls.modify id (· + 1) }
    let frame := Id.run do
      let mut frame := env
      for (dst, src) in moves do
        frame := frame.set! dst frame[src]!
      return frame
    eval p depth (frame.shrink d.arity) body
  | .call id args =>
    let some decl := entry p (← get) id | exhausted (.stuck `decl)
    if args.isEmpty && decl.arity == 0 then
      let v := (← get).constants.getD id .erased
      unless v matches .erased do return v
    if let .prim (.binary f) .. := decl.op then
      if args.size == 2 then
        if !(← get).calls.isEmpty then
          modify fun s => { s with calls := s.calls.modify id (· + 1) }
        return ← exposePair depth env args[0]! args[1]! (demand p depth env args[0]!)
          (demand p depth env args[1]!) fun x y => do
            if let .stuck .. := x then return x
            if let .stuck .. := y then return y
            return f x y
    if let .prim (.unary f) .. := decl.op then
      if args.size == 1 then
        if !(← get).calls.isEmpty then
          modify fun s => { s with calls := s.calls.modify id (· + 1) }
        let x ← demand p depth env args[0]!
        if let .stuck .. := x then return x
        return f x
    if let .prim (.ternary _ f) .. := decl.op then
      if args.size == 3 then
        if !(← get).calls.isEmpty then
          modify fun s => { s with calls := s.calls.modify id (· + 1) }
        let x ← demand p depth env args[0]!
        let y ← demand p depth env args[1]!
        let z ← demand p depth env args[2]!
        if let .stuck .. := x then return x
        if let .stuck .. := y then return y
        if let .stuck .. := z then return z
        return f x y z
    if let .prim (.read n i f) .. := decl.op then
      if !args.isEmpty && args.size == n then
        if !(← get).calls.isEmpty then
          modify fun s => { s with calls := s.calls.modify id (· + 1) }
        return ← exposePair depth env args[i]! args[i+1]! (demand p depth env args[i]!)
          (demand p depth env args[i+1]!) fun x y => do
            if let .stuck .. := x then return x
            if let .stuck .. := y then return y
            let r := f x y
            unless r matches .stuck .. do modify fun s => { s with reads := s.reads + 1 }
            return r
    PackedCtor.normal decl depth env args (fun a =>
      match depth with
      | 0 => pure .erased
      | d+1 => eval p d env a) (call p depth id) (eval p depth)
  | .proj _ idx obj =>
    exposeSlot depth env obj (demand p depth env obj) fun v => do
      if let .ctor _ _ fs := v then return fs[idx]?.getD (.stuck (indName c))
      let s := indName c
      let some (_, fs) := p.fields? s v | return stuck v s
      return fs[idx]?.getD (.stuck s)
  | .cases _ major ctors alts =>
    exposeSlot depth env major (demand p depth env major) fun v => do
      -- The compiler proves that a direct constructor has the expected tag.
      if let .ctor _ tag fields := v then
        if tag < ctors.size then return ← eval p depth (extend env fields) alts[tag]!
      let ind := indName c
      let some (name, fields) := p.fields? ind v | return stuck v ind
      let some tag := ctors.idxOf? name | return .stuck name
      eval p depth (extend env fields) alts[tag]!

end

private theorem bind_store (m : EvalM α) (k : α → EvalM β) (s : Store) :
    (m >>= k) s = k (m s).1 (m s).2 := rfl

private theorem debit_tick (s : Store) (h : s.left ≠ 0) : tick s = (true, stepStore s) := by
  have get_bind_store (k : Store → EvalM Bool) : (get >>= k) s = k s s := rfl
  simp [tick, get_bind_store, h]
  rfl

private theorem enter_slot (p : Program) (d i : Nat) (env keep : Array Value)
    (args : Array Code) (body : Code) (s : Store)
    (slot : env[i]! = .fn args.size body keep) (ne : args.size ≠ 0) (live : s.left ≠ 0) :
    (do apply p (d+2) (← eval p (d+2) env (.var i)) (← evalArgs p (d+2) env args)) s =
    (do modify stepStore
        let frame ← PackedCtor.enter env args (eval p (d+1) env) keep
        eval p (d+1) frame body) s := by
  rw [PackedCtor.enter_eq (d+1), eval.eq_def]
  simp only [bind_store, debit_tick s live, ite_true, slot]
  simp only [evalArgs.eq_def]
  let xs := PackedCtor.inputs (d+2) env args (eval p (d+1) env) (stepStore s)
  change apply p (d+2) (.fn args.size body keep) xs.1 xs.2 = eval p (d+1) (keep ++ xs.1) body xs.2
  have h : xs.1.size = args.size := PackedCtor.inputs_size _ _ _ _ _
  rw [apply.eq_def]
  simp [Array.isEmpty, h, ne, force.eq_def]

theorem eval_app (p : Program) (d : Nat) (env : Array Value) (fn : Code) (args : Array Code) :
    eval p (d+1) env (.app fn args) = (do
      unless ← tick do return .stuck `fuel
      apply p d (← eval p d env fn) (← evalArgs p d env args)) := by
  rw [eval.eq_def]
  simp only [PackedCtor.fastEnter_eq]
  refine congrArg (fun k : Bool → EvalM Value => tick >>= k) ?_
  funext b
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  funext s
  rw [bind_store]
  split <;> try rfl
  rename_i h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨rfl,ne⟩,live⟩ := h
  exact (enter_slot p _ _ _ _ _ _ s ‹_› ne live).symm

private theorem eval_letValue (p : Program) (d : Nat) (env : Array Value) (x : Code)
    (s : Store) {v : Value} (h : letValue? env x = some v) (depth : d ≠ 0) (live : s.left ≠ 0) :
    eval p d env x s = (v,stepStore s) := by
  cases d
  · contradiction
  rw [eval.eq_def]
  simp only [bind_store, debit_tick s live, ite_true]
  cases x <;> simp [letValue?] at h <;> try (subst v; rfl)
  rename_i l
  cases l <;> simp at h
  subst v
  rfl

theorem eval_letE (p : Program) (d : Nat) (env : Array Value) (rhs body : Code) :
    eval p (d+1) env (.letE rhs body) = (do
      unless ← tick do return .stuck `fuel
      eval p d (env.push (← eval p d env rhs)) body) := by
  rw [eval.eq_def]
  refine congrArg (fun k : Bool → EvalM Value => tick >>= k) ?_
  funext b
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  split <;> try rfl
  rename_i v hv
  funext s
  rw [bind_store]
  split <;> try rfl
  rename_i h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  simp only [bind_store, eval_letValue p d env rhs s hv h.1 h.2]
  rfl

theorem demand_step (p : Program) (depth : Nat) (env : Array Value) (c : Code) :
    demand p depth env c = (do
      let depth+1 := depth | exhausted (.stuck `fuel)
      let v ← match c with
        | .var slot => pure env[slot]!
        | .erased => pure .erased
        | .lit (.natVal n) => pure (.nat n)
        | _ => eval p depth env c
      if let .thunk .. := v then force p depth v else return v) := by
  rw [demand.eq_def]
  funext s
  cases depth with
  | zero => rfl
  | succ d =>
    have same : ∀ r : Value × Store,
        (if r.1 matches .thunk .. then force p d r.1 r.2 else r) =
          (if let .thunk .. := r.1 then force p d r.1 else pure r.1) r.2 := by
      rintro ⟨v,u⟩
      cases v <;> rfl
    cases c <;> try first | rfl | exact same _
    rename_i l
    cases l <;> first | rfl | exact same _

theorem exposeSlot_demand (p : Program) (d : Nat) (env : Array Value) (x : Code)
    (k : Value → EvalM Value) :
    exposeSlot d env x (demand p d env x) k = (demand p d env x >>= k) := by
  unfold exposeSlot
  cases x <;> try rfl
  rename_i i
  cases d
  · rfl
  rename_i d
  rw [demand.eq_def]
  dsimp only
  cases env[i]! <;> rfl

private theorem ready_demand (p : Program) (d : Nat) (env : Array Value) (x : Code)
    {v : Value} (h : readyArg? d env x = some v) : demand p d env x = pure v := by
  cases d
  · simp [readyArg?] at h
  rw [demand.eq_def]
  cases x <;> try simp [readyArg?] at h
  case var i => cases he : env[i]! <;> simp [he] at h <;> subst v <;> simp [he]
  case erased => subst v; rfl
  case lit l => cases l <;> simp at h <;> subst v <;> rfl

private theorem readyField_demand (p : Program) (d : Nat) (env : Array Value) (x : Code)
    {v : Value} (h : readyField? d env x = some v) :
    demand p d env x = (do
      unless ← tick do return .stuck `fuel
      return v) := by
  unfold readyField? at h
  split at h <;> try contradiction
  rename_i s idx i
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i n tag fs ho
  split at h <;> try contradiction
  rename_i w hf
  split at h <;> try contradiction
  simp at h
  subst w
  have obj : env[i]! = Value.ctor n tag fs := by
    obtain ⟨le, eq⟩ := Array.getElem?_eq_some_iff.mp ho
    exact (getElem!_pos env i le).trans eq
  obtain ⟨d,rfl⟩ : ∃ k, d = k + 3 := ⟨d-3, by omega⟩
  rw [demand_step]
  simp only
  rw [eval.eq_def]
  simp only [exposeSlot_demand]
  rw [demand.eq_def]
  simp only [obj, pure_bind, hf, Option.getD_some, bind_assoc]
  congr 1
  funext b
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind] <;> try rfl

theorem exposePair_demand (p : Program) (d : Nat) (env : Array Value) (a b : Code)
    (k : Value → Value → EvalM Value) :
    exposePair d env a b (demand p d env a) (demand p d env b) k =
      (do k (← demand p d env a) (← demand p d env b)) := by
  simp only [exposePair]
  split
  · rename_i h
    simp only [ready_demand p _ _ _ h, pure_bind]
    split <;> try rfl
    rename_i hx
    simp only [ready_demand p _ _ _ hx, pure_bind]
  split
  · rename_i h
    simp only [ready_demand p _ _ _ h, pure_bind]
  split <;> try rfl
  split <;> try rfl
  rename_i y hy _ x hx
  simp only [readyField_demand p _ _ _ hx, readyField_demand p _ _ _ hy]
  funext s
  rcases s with ⟨mem, n⟩
  match n with
  | 0 | 1 | _+2 => rfl

def defaultFuel := 50000000

-- Total work and call depth are independent limits. A recursive call
-- consumes native stack even when the remaining step budget is large.
def executionDepth (fuel : Nat) : Nat :=
  min (4 * fuel) (if System.Platform.numBits == 32 then 8192 else 524288) + 1

def executeFrom (p : Program) (table : Table) (fuel : Nat) (profile : Bool) : Result × Table :=
  let init : Store := { left := fuel, state := table
                        calls := if profile then .replicate table.decls.size 0 else #[] }
  let depth := executionDepth fuel
  let (v, s) := (eval p depth #[] p.main >>= force p depth).run init
  let (answer, reason) : LBool × Name :=
    if s.left == 0 then (.undef, `fuel) else
    match v with
    | .ctor ``Bool.true .. => (.true, .anonymous)
    | .ctor ``Bool.false .. => (.false, .anonymous)
    | .stuck n => (.undef, n)
    | _ => (.undef, `result)
  (⟨answer, fuel - s.left, reason, s.reads, s.forces, s.calls, if profile then s.state.decls else #[]⟩, s.state)

def execute (p : Program) (fuel : Nat) (profile : Bool) : Result × Table :=
  executeFrom p {p.state with decls := p.decls} fuel profile

-- The linked loader preserves earlier declarations. Read them from the
-- live store so its first append does not copy the session prefix.
@[inline] def Program.live (p : Program) : Program :=
  {p with decls := #[], state := {}}

/-- Execute an unfrozen program with an append-only loader. Use `run` for frozen replay. -/
@[inline] def executeLive (p : Program) (fuel : Nat) : Result × Table :=
  executeFrom p.live {p.state with decls := p.decls} fuel false

def run (p : Program) (fuel : Nat := defaultFuel) (profile := false) : Result :=
  (execute p fuel profile).1

def freeze (p : Program) (final : Table) : Program :=
  {p with decls := final.decls, state := {final with frozen := true}}

end Lean.Kernel.VM
