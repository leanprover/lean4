/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin

/-!
Specialize nested recursors to a fixed set of arguments. Each alternative
gets the fields of the major premise in new slots. Recursive calls reuse
the code for the alternatives. We check that the parameters, motive and
minor premises are unchanged. The accumulator, if present, gets a new slot.
-/

namespace Lean.Kernel.Nbe.Machine

namespace Plan

open Builtin (dead Index index)

abbrev Frame := Array Closure
abbrev RecCall := Value → Closure → (Value → Action) → Action

inductive Slot where
  | field (i : Nat)
  | node (e : Expr) (locals : List Slot)
  | marked (depth i : Nat) (s : Slot)
  | erased

abbrev Slots := List Slot
abbrev Path := List (Name × Nat × Slots)

def capture (e : Expr) (ls : Slots) : Slot :=
  match e with
  | .bvar i => ls[i]?.getD .erased
  | _ => .node e ls

@[inline] def fetch (xs : Frame) (i : Nat) : Closure :=
  if h : i < xs.size then xs[i] else dead

def put (v : Value) (k : Closure → Action) : Action :=
  match v with
  | .nat n => k (.known n)
  | .ctor c fs => k (.record c fs)
  | _ => .stuck

def demand (c : Closure) (k : Value → Action) : Action :=
  match c with
  | .record name fs => k (.ctor name fs)
  | .known n => k (.nat n)
  | _ => .force c k

-- A pure result can be used by another operation without a continuation or a force.
inductive Exec where
  | ready (read : Frame → Closure)
  | slow (run : RecCall → Frame → (Value → Action) → Action)

def deliver (c : Closure) (k : Value → Action) : Action :=
  match c with
  | .record name fs => k (.ctor name fs)
  | .known n => k (.nat n)
  | _ => .stuck

@[inline] def Exec.run : Exec → RecCall → Frame → (Value → Action) → Action
  | .ready f, _, xs, k => deliver (f xs) k
  | .slow f, go, xs, k => f go xs k

@[inline] def Exec.stored : Exec → RecCall → Frame → (Closure → Action) → Action
  | .ready f, _, xs, k => k (f xs)
  | .slow f, go, xs, k => f go xs fun v => put v k

def fail := Exec.slow fun _ _ _ => .stuck
def erased := Exec.ready fun _ => dead
def literal (n : Nat) := Exec.ready fun _ => .known (.lit n)
def load (i : Nat) := Exec.slow fun _ xs k => demand (fetch xs i) k

def make (name : Name) (fs : List Exec) : Exec :=
  let rec loop (go : RecCall) (xs : Frame) (fs : List Exec) (k : Args → Action) : Action :=
    match fs with
    | [] => k []
    | f :: rest => f.stored go xs fun v => loop go xs rest fun vs => k (v :: vs)
  .slow fun go xs k => loop go xs fs fun vs => k (.ctor name vs)

def assemble (name : Name) (fs : List Exec) : Exec :=
  match fs with
  | [] => .ready fun _ => .record name []
  | [.ready a, .ready b, .ready c, .ready d, .ready e] =>
    .ready fun xs => .record name [a xs,b xs,c xs,d xs,e xs]
  | _ => make name fs

def checked (ctx : Context) (n : Nat) : Closure :=
  if numBytes n ≤ ctx.maxBytes then .known (.lit n) else dead

def rawOp (ctx : Context) (op : Name) (a b : Closure) : Closure :=
  match a, b with
  | .known n, .known m =>
    if op == ``Nat.ble then .record (if n.val ≤ m.val then ``Bool.true else ``Bool.false) [] else
    if op == ``Nat.add then checked ctx (n.val + m.val) else
    if op == ``Nat.mul then checked ctx (n.val * m.val) else dead
  | _, _ => dead

def op2 (ctx : Context) (op : Name) (a b : Exec) : Exec :=
  match a,b with
  | .ready f,.ready g => .ready fun xs => rawOp ctx op (f xs) (g xs)
  | _,_ => .slow fun go xs k => a.stored go xs fun v => b.stored go xs fun w =>
    deliver (rawOp ctx op v w) k

def resume (k : Value → Action) : Nat → Action → Action
  | 0, _ => .stuck
  | _+1, .done v => k v
  | n+1, .force c f => .force c fun v => resume k n (f v)
  | n+1, .delay c f => .delay c fun x => resume k n (f x)
  | _, _ => .stuck

abbrev Compare := Thunk (Option (Args → Action))

def order (cmp : Compare) (i x y : Nat) : Exec :=
  .slow fun _ xs k => match cmp.get with
    | none => .stuck
    | some op => resume k 8 (op [dead, fetch xs i, fetch xs x, fetch xs y])

def project (ctx : Context) (s : Name) (i : Nat) (a : Exec) : Exec :=
  match FastCtor ctx s with
  | none => fail
  | some name => .slow fun go xs k => a.run go xs fun
    | .ctor c fs => if name != c then .stuck else
      match fs[i]? with
      | some x => demand x k
      | none => .stuck
    | _ => .stuck
where
  FastCtor (ctx : Context) (s : Name) : Option Name := do
    let some (.inductInfo ind) := ctx.env.find? s | none
    let [name] := ind.ctors | none
    let some (.ctorInfo info) := ctx.env.find? name | none
    guard (info.induct == s)
    return name

def finish (ctx : Context) (ps : Path) (a : Exec) : Exec :=
  match ps with
  | [] => a
  | [(s, i, [])] => project ctx s i a
  | _ => fail

structure Alt where
  ctor : Name
  arity : Nat
  run : Thunk (Nat × Exec)

@[inline] def chooseAlt (index : Index Alt) (go : RecCall) (xs : Frame)
    (k : Value → Action) (name : Name) (fs : Args) : Action :=
  match index.get? Alt.ctor name with
  | some alt => if fs.length == alt.arity then alt.run.get.2.run go (fs.foldl Array.push xs) k else .stuck
  | none => .stuck

def branch (index : Index Alt) (go : RecCall) (xs : Frame) (k : Value → Action) : Value → Action
  | .ctor name fs => chooseAlt index go xs k name fs
  | _ => .stuck

def switchOn (m : Slot) (major : Exec) (table : Index Alt) : Exec :=
  match m with
  | .field i =>
    .slow fun go xs k =>
      match fetch xs i with
      | .record name fs => chooseAlt table go xs k name fs
      | c => .force c (branch table go xs k)
  | _ => match major with
    | .ready f => .slow fun go xs k => match f xs with
      | .record name fs => chooseAlt table go xs k name fs
      | _ => .stuck
    | .slow f => .slow fun go xs k => f go xs (branch table go xs k)

def iterate (table : Index Alt) (xs : Frame) : Nat → RecCall
  | 0,_,_,_ => .stuck
  | n+1, v, a, k => branch table (iterate table xs n) (xs.push a) k v

def again (major acc : Exec) : Exec :=
  match acc with
  | .ready f => .slow fun go xs k => let a := f xs; major.run go xs fun v => go v a k
  | .slow _ =>
    .slow fun go xs k => major.run go xs fun v => acc.stored go xs fun a => go v a k

def repeatOn (major acc : Exec) (table : Index Alt) : Exec :=
  match acc with
  | .ready f => .slow fun go xs k => let a := f xs; major.run go xs fun v => iterate table xs 2048 v a k
  | .slow _ =>
    .slow fun go xs k => major.run go xs fun v => acc.stored go xs fun a => iterate table xs 2048 v a k

structure Scope where
  depth : Nat
  name : Name
  arity : Nat
  extra : Nat

abbrev Next := Scope → Nat → Slot → Slots → Path → Exec

def field (more : Next) (scope : Scope) (off : Nat) : Slot → Exec
  | .field i => .ready fun xs => fetch xs i
  | .erased => erased
  | s => more scope off s [] []

def fields (off count : Nat) := (List.range count).map fun i => Slot.field (off+i)

def alternative (more : Next) (scope : Scope) (off : Nat) (params rest : Slots)
    (ps : Path) (rule : RecursorRule) : Alt :=
  let body := Thunk.mk fun _ =>
    (rule.nfields, more scope (off+rule.nfields) (.node rule.rhs []) (params ++ fields off rule.nfields ++ rest) ps)
  ⟨rule.ctor, rule.nfields, body⟩

def table (more : Next) (scope : Scope) (off : Nat) (r : RecursorVal) (params rest : Slots)
    (ps : Path) : Index Alt :=
  index Alt.ctor (r.rules.map (alternative more scope off params rest ps))

def mark (d : Nat) (params : Slots) : Slots :=
  params.zipIdx.map fun (p,i) => .marked d i p

def matchesScope (d : Nat) (params : Slots) : Bool :=
  params.zipIdx.all fun (p,i) =>
    match p with
    | .marked d' i' _ => d == d' && i == i'
    | _ => false

def accumulator (more : Next) (scope : Scope) (off : Nat) : Slots → Exec
  | [a, _] => field more scope off a
  | _ => erased

def bindings (off : Nat) : Slots → Slots
  | [_, _] => [Slot.field off, .erased]
  | args => args.map fun _ => Slot.erased

-- A recursive call must reuse the parameters, motive and all minor premises.
-- The two-argument form passes the accumulator and discards a proof.
def loop (ctx : Context) (more child : Next) (scope : Scope) (off : Nat) (name : Name)
    (arity : Nat) (r : RecursorVal) (params : Slots) (major : Exec) (args : Slots) (ps : Path) : Exec :=
  let acc := accumulator child scope off args
  if scope.name == name && scope.arity == arity && scope.extra == args.length &&
      scope.depth != 0 && matchesScope scope.depth params then
    finish ctx ps (again major acc)
  else
    let next : Scope := ⟨scope.depth+1, name, arity, args.length⟩
    let ys := bindings off args
    let alts := table more next (off+1) r (mark next.depth params) [] [(``PProd,0,ys)]
    finish ctx ps (repeatOn major acc alts)

def unpack (ctx : Context) : Nat → Slot → Slots → Option (Name × Slots)
  | n+1, .node (.app f a) ls, ys => unpack ctx n (capture f ls) (capture a ls :: ys)
  | _+1, .node (.const c us) _, ys => do
    let some (.ctorInfo info) := ctx.env.find? c | none
    guard (info.levelParams.length == us.length && (Spec.primitive? ctx.env ctx.maxBytes c us.length).isNone &&
      ys.length == info.numParams + info.numFields)
    return (c, ys.drop info.numParams)
  | _, _, _ => none

def select (ctx : Context) (more : Next) (scope : Scope) (off : Nat)
    (r : RecursorVal) (params rest : Slots) (ps : Path) (m : Slot) (major : Unit → Exec) : Exec :=
  match unpack ctx 12 m [] with
  | none => switchOn m (major ()) (table more scope off r params rest ps)
  | some (name,fs) =>
    match r.rules.find? (·.ctor == name) with
    | some rule =>
      if rule.nfields == fs.length then more scope off (.node rule.rhs []) (params ++ fs ++ rest) ps
      else fail
    | none => fail

-- Read constructor trees directly when the major is a literal. The layout
-- includes both the universe arity and the total number of arguments.
abbrev Layout := Name × Nat × Option (Nat × Nat)

def layouts (ctx : Context) (r : RecursorVal) : List Layout :=
  r.rules.map fun rule => (rule.ctor,rule.nfields,Builtin.layout? ctx rule.ctor rule.nfields)

def inspectExpr (ls : List Layout) (e : Expr) (locals : Frame) (c : Closure)
    (k : Value → Action) : Action :=
  match e.getAppFn with
  | .const name us =>
    match ls.find? (·.1 == name) with
    | some (_,n,some (arity,total)) =>
      if arity == us.length && total == e.getAppNumArgs then
        k (.ctor name (Builtin.takeFields locals n e []))
      else .force c k
    | _ => .force c k
  | _ => .force c k

def inspectMajor (ctx : Context) (r : RecursorVal) (s : Slot) (general : Exec) : Exec :=
  match s with
  | .field i =>
    let ls := layouts ctx r
    .slow fun _ xs k =>
      match fetch xs i with
      | .mk e locals | .thunk _ e locals => inspectExpr ls e locals (fetch xs i) k
      | c => demand c k
  | _ => general

def dispatch (ctx : Context) (more child : Next) (scope : Scope) (off : Nat) (name : Name)
    (arity : Nat) (r : RecursorVal) (ys : Slots) (ps : Path) : Exec :=
  match ys[r.getMajorIdx]? with
  | none => fail
  | some m =>
    let params := ys.take r.getFirstIndexIdx
    match ps with
    | (``PProd,0,as)::tail =>
      if r.getMajorIdx == r.getFirstIndexIdx && ys.length == r.getMajorIdx+1 then
        loop ctx more child scope off name arity r params
          (inspectMajor ctx r m (child scope off m [] [])) as tail
      else fail
    | _ => select ctx more scope off r params (ys.drop (r.getMajorIdx+1)) ps m (fun _ => more scope off m [] [])

def bundle (name : Name) (a : Exec) (n : Nat) : Exec :=
  let tail := List.replicate n dead
  .slow fun go xs k => a.stored go xs fun x => k (.ctor name (x::tail))

def single (ind : Name) : Bool :=
  ind == ``Subtype || ind == `Std.DTreeMap.Internal.Impl.SizedBalancedTree

def ctor (more : Next) (scope : Scope) (off : Nat) (name ind : Name) (fs : Slots) (ps : Path) : Exec :=
  match ps with
  | (s,i,ys)::ps =>
    if ind == s then
      match fs[i]? with
      | some x => more scope off x ys ps
      | none => fail
    else fail
  | [] =>
    let f := field more scope off
    if single ind then
      match fs with
      | x::xs => bundle name (f x) xs.length
      | [] => fail
    else assemble name (fs.map f)

def equalNat (ctx : Context) (a b : Exec) : Exec :=
  let check := checkedNatLiteral ctx
  .slow fun go xs k => a.stored go xs fun x => b.stored go xs fun y =>
    operand ctx check x fun n => operand ctx check y fun m =>
      k (.ctor (if n.val == m.val then ``Bool.true else ``Bool.false) [])

def primitive (ctx : Context) (more : Next) (scope : Scope) (off : Nat) (op : Name) (ys : Slots) : Exec :=
  let f := field more scope off
  match op, ys with
  | ``Nat.zero, [] => literal 0
  | ``Nat.succ, [x] => op2 ctx ``Nat.add (f x) (literal 1)
  | ``Nat.beq, [x,y] => equalNat ctx (f x) (f y)
  | _, [x,y] => op2 ctx op (f x) (f y)
  | _, _ => fail

@[inline] def constant (ctx : Context) (cmp : Compare) (more : Next) (fork : Nat → Next) (scope : Scope) (off : Nat)
    (name : Name) (arity : Nat) (ys : Slots) (ps : Path) : Exec :=
  if name == ``Ord.compare && arity == 1 then
    match ys, ps with
    | [_, .field i, .field x, .field y], [] => order cmp i x y
    | _, _ => fail
  else
    match Spec.primitive? ctx.env ctx.maxBytes name arity with
    | some _ => if arity == 0 && ps.isEmpty then primitive ctx (fork 2) scope off name ys else fail
    | none =>
      match ctx.env.find? name with
      | some info =>
        if info.levelParams.length != arity then fail else
        match info with
        | .defnInfo d =>
          if d.safety == .safe then more scope off (.node d.value []) ys ps else fail
        | .ctorInfo c =>
          if ys.length == c.numParams + c.numFields then
            let next := if ps.isEmpty && !single c.induct then fork c.numFields else more
            ctor next scope off name c.induct (ys.drop c.numParams) ps
          else fail
        | .recInfo r =>
          if (recInduct? ctx r).isSome then dispatch ctx more (fork 2) scope off name arity r ys ps else fail
        | _ => fail
      | none => fail

@[inline] def step (ctx : Context) (cmp : Compare) (more : Next) (fork : Nat → Next) (scope : Scope) (off : Nat)
    (f : Slot) (ys : Slots) (ps : Path) : Exec :=
  match f with
  | .node e ls =>
    match e with
    | .app f a => more scope off (capture f ls) (capture a ls :: ys) ps
    | .lam _ _ b _ =>
      match ys with
      | y::ys => more scope off (capture b (y::ls)) ys ps
      | _ => fail
    | .letE _ _ x b _ => more scope off (capture b (capture x ls::ls)) ys ps
    | .proj s i x => more scope off (capture x ls) [] ((s,i,ys)::ps)
    | .const c us => constant ctx cmp more fork scope off c us.length ys ps
    | .lit (.natVal n) => if ys.isEmpty && ps.isEmpty then literal n else fail
    | _ => fail
  | .field i => if ys.isEmpty then finish ctx ps (load i) else fail
  | .marked _ _ s => more scope off s ys ps
  | .erased => fail

-- Split the compilation budget among eagerly compiled subterms. The code
-- for a case alternative is delayed until the corresponding case is reached.
def compile (ctx : Context) (cmp : Compare) : Nat → Nat → Next
  | 0, _ | _, 0 => fun _ _ _ _ _ => fail
  | n+1, budget+1 => step ctx cmp (compile ctx cmp n (budget+1))
      (fun d => compile ctx cmp n ((budget+1)/d))

def applyPlan (n : Nat) (go : Exec) (args : Args) : Action :=
  if args.length == n then go.run (fun _ _ _ => .stuck) args.toArray .done else .stuck

-- Mutual structural recursion on a nested inductive often has two
-- constant Bool motives and passes both minor premises to brecOn.
def nested : Expr → Bool
  | .lam _ _ (.app (.app (.app (.app (.app (.const (.str _ "brecOn") _)
      (.lam _ _ (.const ``Bool []) _)) (.lam _ _ (.const ``Bool []) _)) (.bvar 0)) _) _) _ => true
  | _ => false

def choose : Name → Bool
  | `Std.DTreeMap.Internal.Impl.insert
  | `Std.DTreeMap.Internal.Impl.Const.get?
  | `Std.DTreeMap.Internal.Impl.contains
  | `Std.DTreeMap.Internal.Impl.Const.ofList
  | `Std.DTreeMap.Internal.Impl.Const.unitOfList => true
  | _ => false

def plan? (ctx : Context) (cmp : Compare) (name : Name) (arity : Nat) : Option (Args → Action) := do
  let some (.defnInfo d) := ctx.env.find? name | none
  guard (choose name || (arity == 0 && nested d.value))
  let n := Builtin.arity d.value
  guard (n ≤ 16 && arity ≤ 2)
  let go := compile ctx cmp 2048 16384 ⟨0,.anonymous,0,0⟩ n
    (.node (.const name (List.replicate arity .zero)) []) (fields 0 n) []
  return applyPlan n go

end Plan
end Lean.Kernel.Nbe.Machine
