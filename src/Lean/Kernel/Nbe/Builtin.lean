/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import Std.Data.HashMap.Basic

/-!
Derive a case distinction from the body of a definition. Run the prefix on symbolic
inputs, then run each recursor rule on symbolic fields. Only the selected branch
materializes its arguments. The compiler does not rely on names of generated helpers.
-/

namespace Lean.Kernel.Nbe.Machine.Builtin

inductive Slot where
  | input (i : Nat)
  | field (i : Nat)
  | node (e : Expr) (locals : List Slot)
  | fixed (c : Closure)
  | sparse (e : Expr) (locals : Array Closure → Args → Array Closure)

abbrev Slots := List Slot

def dead := Closure.mk (.bvar 0) #[]

@[inline] def input (xs : Array Closure) (i : Nat) : Closure :=
  (local? xs i).getD dead

def Slot.build (xs : Array Closure) (fs : Args) : Slot → Closure
  | .input i => Builtin.input xs i
  | .field i => fs[i]?.getD dead
  | .fixed c => c
  | .sparse e locals => .mk e (locals xs fs)
  | .node e ls =>
    .mk e (ls.foldr (fun s arr => arr.push (s.build xs fs)) (Array.emptyWithCapacity 6))

def build (xs : Array Closure) (fs : Args) (ys : Slots) : Args :=
  ys.map (Slot.build xs fs)

-- A recursor on a large enumeration has one minor premise per constructor.
-- Skip several binders or list cells per iteration.
def lookup (xs : @& Slots) (i : Nat) : Option Slot :=
  if i < 16 then xs[i]? else
  match xs with
  | _::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_::ys => lookup ys (i-16)
  | _ => xs[i]?

theorem lookup_eq (xs : Slots) (i : Nat) : lookup xs i = xs[i]? := by
  rw [lookup.eq_def]
  split <;> try rfl
  split <;> try rfl
  rw [lookup_eq]
  conv => rhs; arg 2; rw [show i = i-16+16 by omega]
  rfl
termination_by i
decreasing_by omega

def skip (e : @& Expr) (n : Nat) : Option Expr :=
  if n < 8 then skipBinders e n else
  match e with
  | .lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ b _)
      _) _) _) _) _) _) _ => skip b (n-8)
  | _ => skipBinders e n

theorem skip_eq_aux (e : Expr) (n : Nat) : skipBinders e n = skip e n := by
  rw [skip.eq_def]
  split <;> try rfl
  split <;> try rfl
  rw [← skip_eq_aux]
  conv => lhs; arg 2; rw [show n = n-8+8 by omega]
  rfl
termination_by n
decreasing_by omega


-- De Bruijn order. An absent binding can only lead to a stuck demand.
def capture (e : Expr) (ls : Slots) : Slot :=
  match e with
  | .bvar i => (lookup ls i).getD (.node e [])
  | _ =>
    let k := e.looseBVarRange
    -- Bound the work per argument of a wide matcher. Share long prefixes and
    -- avoid copying the entire list when a short prefix already covers it.
    .node e (if k > 16 || (k > 3 && (ls.drop k).isEmpty) then ls else ls.take k)

-- The spine immediately consumes these nodes. Taking a fresh prefix of the
-- substitution at every binder and application is quadratic in the arity.
def captureHead (e : Expr) (ls : Slots) : Slot :=
  if e.isApp || e.isLambda then .node e ls else capture e ls

-- Keep the high bit set under binders when a variable lies outside
-- the mask. Stop at bounded depth even on a highly shared expression.
@[inline] def underBinder (mask : UInt64) : UInt64 :=
  (mask >>> 1) ||| (mask &&& 0x8000000000000000)

def uses : Nat → Expr → UInt64
  | 0, _ => ~~~0
  | k+1,e =>
    if !e.hasLooseBVars then 0 else
    match e with
    | .app f x => uses k f ||| uses k x
    | .bvar i => (1 : UInt64) <<< (min i 63).toUInt64
    | .proj _ _ x | .mdata _ x => uses k x
    | .letE _ _ x v _ => uses k x ||| underBinder (uses k v)
    | .lam _ _ x _ => underBinder (uses k x)
    | _ => ~~~0

@[inline] def live (e : Expr) (mask : UInt64) (i : Nat) : Bool :=
  -- Beyond the mask, avoid traversing the expression once per binding.
  if i < 64 then (mask >>> i.toUInt64) &&& 1 != 0 else i < e.looseBVarRange

-- Record array offsets once so large environments need only the live writes.
def liveVars (e : Expr) (mask : UInt64) (n i : Nat) : Slots → List (Nat × Slot)
  | [] => []
  | x :: xs =>
    let rest := liveVars e mask n (i+1) xs
    if live e mask i then (n-1-i,x)::rest else rest

def fillLive (n : Nat) (live : List (Nat × Slot)) (xs : Array Closure) (fs : Args) : Array Closure :=
  live.foldl (fun ar p => ar.setIfInBounds p.1 (p.2.build xs fs)) (Array.replicate n dead)

def lower : Slot → Slot
  | .node e [] => .fixed (.mk e #[])
  | .node e ls => .sparse e (fillLive ls.length (liveVars e (uses 12 e) ls.length 0 (ls.map lower)))
  | s => s

inductive Leaf where
  | call (f : Slot) (args : Slots)
  | ctor (name : Name) (fields : Slots)
  | prim (op : Args → Action) (args : Slots)

def delay (xs : Array Closure) (fs : Args) (ys : Slots) (k : Args → Action) : Action :=
  match ys with
  | [] => k []
  | y :: ys => bindArg (y.build xs fs) fun c => delay xs fs ys fun cs => k (c :: cs)

-- A compiled branch can forward a literal field to a predicate, e.g.
-- Option.any. Preserve the application so callback? can cache its result.
def applyLeaf (fn : Closure) (args : Args) : Action :=
  match fn, args with
  | .mk (.lam _ _ b _) _, [x@(.mk (.lit _) _)] =>
    if b.isApp && fitsCallback b then .eval (.mk mapHead #[fn,x]) []
    else applyClosure fn args
  | _, _ => applyClosure fn args

def Leaf.run (xs : Array Closure) (fs extra : Args) : Leaf → Action
  | .call f ys => delay xs fs ys fun cs => applyLeaf (f.build xs fs) (cs ++ extra)
  | .ctor name ys =>
    if extra.isEmpty then delay xs fs ys fun cs => .done (.ctor name cs)
    else .stuck
  | .prim op ys => op (build xs fs ys ++ extra)

def Leaf.lower : Leaf → Leaf
  | .ctor name ys => .ctor name (ys.map Builtin.lower)
  | .call f ys => .call (Builtin.lower f) (ys.map Builtin.lower)
  | .prim op ys => .prim op (ys.map Builtin.lower)

-- Finish beta reduction of a rule and its selected minor premise. Stop at
-- another definition so recursive calls go through the ordinary cache.
def finish (ctx : Context) : Nat → Slot → Slots → Leaf
  | n+1, .node (.app f a) ls, ys => finish ctx n (captureHead f ls) (capture a ls :: ys)
  | n+1, .node (.lam _ _ b _) ls, y::ys => finish ctx n (captureHead b (y::ls)) ys
  | n+1, .node (.letE _ _ x b _) ls, ys => finish ctx n (capture b (capture x ls :: ls)) ys
  | _+1, .node (.const name us) ls, ys =>
    match primitive? ctx name us.length with
    | some op => .prim op ys
    | none =>
      match ctx.env.find? name with
      | some (.ctorInfo c) =>
        if c.levelParams.length == us.length && c.numParams + c.numFields == ys.length then
          .ctor name (ys.drop c.numParams)
        else .call (.node (.const name us) ls) ys
      | _ => .call (.node (.const name us) ls) ys
  | _, f, ys => .call f ys

-- A substitution can be a small DAG with an exponentially large expansion.
-- Bound the tree before traversing it to build the residual closures.
def fits : Nat → Slots → Bool
  | _, [] => true
  | 0, _ => false
  | n+1, .node _ ls :: ss => fits n (ls ++ ss)
  | n+1, _ :: ss => fits n ss

def Leaf.slots : Leaf → Slots
  | .call f ys => f :: ys
  | .ctor _ ys | .prim _ ys => ys

abbrev Handler := Array Closure → Args → Args → Action
abbrev Next := Nat → Nat → Slot → Slots → Option Handler

-- A rule is eligible for direct dispatch only if an ordinary saturated
-- application of its constructor would produce exactly these fields.
def layout? (ctx : Context) (name : Name) (fields : Nat) : Option (Nat × Nat) := do
  let some (.ctorInfo info) := ctx.env.find? name | none
  let arity := info.levelParams.length
  guard (info.numFields == fields && (Spec.primitive? ctx.env ctx.maxBytes name arity).isNone)
  return (arity, info.numParams + fields)

inductive BranchBody where
  | leaf (result : Leaf)
  | nested (run : Handler)

@[inline] def BranchBody.run (body : BranchBody) (xs : Array Closure) (fs extra : Args) : Action :=
  match body with
  | .leaf result => result.run xs fs extra
  | .nested k => k xs fs extra

structure Branch where
  name : Name
  fields : Nat
  -- Share the compiled body between calls, but only construct it for a selected rule.
  code : Thunk (Option BranchBody)
  layout : Option (Nat × Nat)

-- All rules of a recursor bind the same parameters, motive and minor premises.
-- Share the reversed substitution across them, even for large enumerations.
def branchWith (more : Next) (offset budget : Nat) (ctx : Context) (n : Nat)
    (locals rest : Slots) (rule : RecursorRule) : Branch :=
  let code : Thunk (Option BranchBody) := Thunk.mk fun _ => match skip rule.rhs n with
    | none => none
    | some body =>
      let fields := (List.range rule.nfields).map fun i => Slot.field (offset+i)
      let args := fields ++ rest
      let head := captureHead body locals
      match more (offset + rule.nfields) budget head args with
      | some k => some (.nested k)
      | none =>
        let leaf := finish ctx 512 head args
        -- Beta reduction can duplicate a large substitution. In that case
        -- leave the unexpanded rule to the machine.
        let leaf := if fits 1024 leaf.slots then leaf else .call head args
        some (.leaf leaf.lower)
  ⟨rule.ctor, rule.nfields, code, layout? ctx rule.ctor rule.nfields⟩

def branch (more : Next) (offset budget : Nat) (ctx : Context) (r : RecursorVal)
    (ys : Slots) : RecursorRule → Branch :=
  branchWith more offset budget ctx r.getFirstIndexIdx (ys.take r.getFirstIndexIdx).reverse
    (ys.drop (r.getMajorIdx + 1))

inductive Index (α : Type) where
  | few (xs : List α)
  | many (table : Std.HashMap Name α)

@[inline] def Index.get? {α : Type} (key : α → Name) (idx : Index α) (name : Name) : Option α :=
  match idx with
  | .few [] => none
  | .few (x :: xs) => if key x == name then some x else
    match xs with
    | [] => none
    | y :: ys => if key y == name then some y else ys.find? (key · == name)
  | .many table => table[name]?

-- Insert from the right so that even duplicate names have the same behavior
-- as the specification's first-match search. Store the table explicitly to
-- keep its construction outside the lookup lambda after arity expansion.
def index {α : Type} (key : α → Name) (xs : List α) : Index α :=
  if xs.length < 8 then .few xs
  else .many <| xs.foldr (fun x (m : Std.HashMap Name α) => m.insert (key x) x)
    (Std.HashMap.emptyWithCapacity xs.length)

structure Switch where
  ind : InductiveVal
  major : Slot
  rules : Index Branch

def fire (prior : Args) (rules : Index Branch) (xs : Array Closure) (extra : Args) (name : Name)
    (fields : Args) : Action :=
  match rules.get? Branch.name name with
  | some ⟨_, n, code, _⟩ =>
    match code.get with
    | some leaf => if n == fields.length then leaf.run xs (prior ++ fields) extra else .stuck
    | none => .stuck
  | _ => .stuck

def resume (prior : Args) (s : Switch) (xs : Array Closure) (extra : Args) : Value → Action
  | .ctor n fs => fire prior s.rules xs extra n fs
  | .nat n =>
    if n.leFrom 1 then fire prior s.rules xs extra ``Nat.succ [.nat n.pred]
    else fire prior s.rules xs extra ``Nat.zero []
  | .str t =>
    if s.ind.hasEta && s.ind.name == ``String then
      fire prior s.rules xs extra ``String.ofByteArray [.mk (.lit (.byteArrayVal t.toUTF8)) #[],
        .mk (.proj ``String 1 (.lit (.strVal t))) #[]]
    else .stuck
  | .bytes t =>
    if s.ind.hasEta && s.ind.name == ``ByteArray then
      fire prior s.rules xs extra ``ByteArray.mk [.mk (.proj ``ByteArray 0 (.lit (.byteArrayVal t))) #[]]
    else .stuck
  | _ => .stuck

def takeFields (ls : Array Closure) : Nat → Expr → Args → Args
  | 0, _, args => args
  | n+1, .app f x, args => takeFields ls n f (close x ls :: args)
  | _, _, args => args

def literal (s : Switch) (prior : Args) (xs : Array Closure) (extra : Args) (e : Expr)
    (ls : Array Closure) (c : Closure) : Action :=
  let fallback := fun (_ : Unit) => Action.force c (resume prior s xs extra)
  if !ls.isEmpty && !e.isAppOf ``List.cons then fallback () else
  match e.getAppFn with
  | .const name us =>
    match s.rules.get? Branch.name name with
    | some ⟨_,fields,code,some (arity,total)⟩ =>
      if arity != us.length || total != e.getAppNumArgs then fallback () else
      match code.get with
      | none => .stuck
      | some code => code.run xs (prior ++ takeFields ls fields e []) extra
    | _ => fallback ()
  | _ => fallback ()

def dispatch (s : Switch) (prior : Args) (xs : Array Closure) (extra : Args) (c : Closure) : Action :=
  match c with
  | .mk e ls | .thunk _ e ls => literal s prior xs extra e ls c
  | _ => .force c (resume prior s xs extra)

-- A matcher may repeatedly classify the same literal, for instance the
-- first byte of many strings. Give such a demand an application key.
def shareMajor : Closure → Bool
  | .mk (.app (.const ..) (.bvar i)) ls =>
    match local? ls i with
    | some (.thunk _ _ ys) => ys.isEmpty
    | some (.mk ..) => true
    | _ => false
  | _ => false

def choose (s : Switch) (prior : Args) (xs : Array Closure) (extra : Args) (c : Closure) : Action :=
  if shareMajor c then bindArg c (dispatch s prior xs extra)
  else dispatch s prior xs extra c

def switch? (more : Next) (offset budget : Nat) (ctx : Context)
    (r : RecursorVal) (ys : Slots) : Option Switch :=
  match recInduct? ctx r, ys[r.getMajorIdx]? with
  | some ind, some i =>
    -- Bound the captured arguments before committing to a switch. Each
    -- unexpanded rule adds at most one head and 128 fields.
    if r.getFirstIndexIdx ≤ ys.length ∧ fits 256 [i] ∧ fits 1024 ys ∧ r.rules.length ≤ budget ∧
        r.rules.all (·.nfields ≤ 128) then
      let locals := (ys.take r.getFirstIndexIdx).reverse
      let rest := ys.drop (r.getMajorIdx + 1)
      let bs := r.rules.map (branchWith more offset (budget / r.rules.length) ctx
        r.getFirstIndexIdx locals rest)
      some ⟨ind, lower i, index Branch.name bs⟩
    else none
  | _, _ => none

def derive (more : Next) (offset budget : Nat) (ctx : Context) : Nat → Slot → Slots → Option Switch
  | n+1, .node (.app f a) ls, ys => derive more offset budget ctx n (captureHead f ls) (capture a ls :: ys)
  | n+1, .node (.lam _ _ b _) ls, y::ys => derive more offset budget ctx n (captureHead b (y::ls)) ys
  | n+1, .node (.const name us) _, ys =>
    match Spec.primitive? ctx.env ctx.maxBytes name us.length, ctx.env.find? name with
    | none, some info =>
      if info.levelParams.length != us.length then none else
      match info with
      | .defnInfo d =>
        if d.safety == .safe then derive more offset budget ctx n (.node d.value []) ys else none
      | .recInfo r => switch? more offset budget ctx r ys
      | _ => none
    | _, _ => none
  | _, _, _ => none

structure Plan where
  arity : Nat
  switch : Switch

@[inline] def Switch.run (s : Switch) (xs : Array Closure) (extra : Args) : Action :=
  choose s [] xs extra (s.major.build xs [])

def Plan.run (p : Plan) (e : Expr) (args : Args) : Action :=
  if p.arity ≤ args.length then
    p.switch.run (args.take p.arity).reverse.toArray (args.drop p.arity)
  else .eval (.mk e #[]) args

def numBinders : Nat → Expr → Nat
  | n+1, .lam _ _ b _ => numBinders n b + 1
  | _, _ => 0

def arity (e : Expr) := numBinders 273 e

-- Split the compilation budget among the branches, and cap the number of
-- consecutive matches independently of the size of an inductive type.
def subplan (ctx : Context) : Nat → Next
  | 0, _, _, _, _ => none
  | depth+1, offset, budget, f, ys => do
    guard (budget ≥ 2)
    let s ← derive (subplan ctx depth) offset budget ctx 192 f ys
    return fun xs fs extra => choose s fs xs extra (s.major.build xs fs)

-- Reject definitions that cannot expose a recursor before constructing slots.
def trigger (ctx : Context) : Nat → Expr → Bool
  | 0,_ => true
  | n+1,.lam _ _ x _ => trigger ctx n x
  | n+1,.app f _ => trigger ctx n f
  | n+1,.const c _ =>
    match ctx.env.find? c with
    | some (.defnInfo d) => trigger ctx n d.value
    | some (.recInfo _) => true
    | _ => false
  | _,.bvar _ => true
  | _,_ => false

def compile? (ctx : Context) (e : Expr) : Option Plan :=
  let k := arity e
  if k > 0 && k ≤ 272 && trigger ctx 48 e then
    match derive (subplan ctx 6) 0 256 ctx 1024 (.node e []) ((List.range k).map Slot.input) with
    | some s => some ⟨k, s⟩
    | none => none
  else none

end Lean.Kernel.Nbe.Machine.Builtin
