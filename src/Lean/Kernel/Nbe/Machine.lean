/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Environment
public import Lean.Data.LBool
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Spec

/-!
Abstract machine for closed Boolean certificates. A closure captures
the substitution for its loose bound variables. Applications accumulate arguments in
left-to-right order, so a lambda extends the substitution without traversing its body.
We only observe constructors and literals. In particular there is no quotation phase.

`eval` evaluates demands recursively and caches results for demands with no
pending arguments. A key identifies either a dynamic binding or a small closed
application. A short chain of calls can be identified by the functions and the
argument they share. Dynamic bindings can be found in a recent window or in the main
table. Eviction can affect fuel exhaustion, so the cache size is explicit.

`Lean.Kernel.Nbe.MachineProofs` proves properties of cache lookup and fuel consumption.
`Lean.Kernel.Nbe.Soundness` relates definite answers to the substitution interpreter
in `Lean.Kernel.Nbe.Spec`. The latter's correspondence to kernel conversion is trusted.
-/

namespace Lean.Kernel.Nbe.Machine

-- Small closed applications can share a result across dynamic bindings. Their
-- keys carry a structural check excluding variables, binders and metadata.
def baseLevels : List Level → Bool
  | [] => true
  | .zero :: us => baseLevels us
  | _ => false

def small : Nat → Expr → Bool
  | 0, _ => false
  | n+1, .app f a => small n f && small n a
  | _+1, .const _ us => baseLevels us
  | _+1, .lit (.natVal _) => true
  | _, _ => false

def same : Expr → Expr → Bool
  | .app f a, .app g b => same f g && same a b
  | .const n us, .const m vs => n == m && us.length == vs.length
  | .lit (.natVal a), .lit (.natVal b) => a == b
  | _, _ => false

theorem same_refl {e : Expr} {n : Nat} (h : small n e) : same e e = true := by
  induction n generalizing e with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try contradiction
    case app =>
      simp only [small, Bool.and_eq_true] at h
      simp [same, ih h.1, ih h.2]
    case const => simp [same]
    case lit l => cases l <;> first | contradiction | simp [same]

@[inline] def matchesExpr (e f : Expr) (ok : small 6 e) : Bool :=
  withPtrEq e f (fun _ => same e f) fun h => h ▸ same_refl ok

inductive Key where
  | fresh (id : Nat)
  | recent (id : Nat)
  | fixed (e : Expr) (ok : small 6 e)
  | app (f : Expr) (ok : small 6 f) (arg : Key)

@[inline] def Key.sameBase : Key → Key → Bool
  | .fresh i, .fresh j | .recent i, .recent j => i == j
  | .fixed e ok, .fixed f _ => matchesExpr e f ok
  | _, _ => false

def Key.same : Key → Key → Bool
  | .app f ok x, .app g _ y => matchesExpr f g ok && x.same y
  | a, b => a.sameBase b

-- The hot dynamic probes can compare IDs without allocating keys.
@[inline] instance : BEq Key where
  beq
    | .app f ok x, .app g _ y => matchesExpr f g ok && x.same y
    | a, b => a.sameBase b

def Key.hash : Key → UInt64
  | .fresh i | .recent i => i.toUInt64
  | .fixed e _ => e.hash
  | .app f _ x => mixHash f.hash x.hash

@[inline] def keyFor (id : Nat) (e : Expr) (empty : Bool) : Key :=
  if empty && e.isApp then
    if h : small 6 e then .fixed e h else .fresh id
  else .fresh id

inductive Closure where
  | mk (e : Expr) (locals : Array Closure)
  | nat (n : Number)
  | byteList (b : ByteArray) (i : Nat)
  | thunk (key : Nat) (e : Expr) (locals : Array Closure)

-- Each byte has a fixed key even at depth zero in callKey. No fresh
-- binding is needed for the closed UInt8.ofNat application.
def byteTable : Array Closure :=
  Array.ofFn fun i : Fin 256 => .thunk 0 (mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit i.val)) #[]

def byteHead (x : UInt8) : Closure :=
  byteTable[x.toNat]'(by simp [byteTable]; exact x.toFin.isLt)

@[inline] def Closure.shared (key : Nat) (c : Closure) : Closure :=
  match c with
  | .mk e locals => .thunk key e locals
  | _ => c

abbrev Args := List Closure

inductive Value where
  | nat (n : Number)
  | str (s : String)
  | bytes (b : ByteArray)
  | quot (x : Closure)
  | ctor (name : Name) (fields : Args)
  -- Cache markers. A result fitting its own slot can be stored there directly.
  | empty
  | saved (id : Nat) (v : Value)
  | recent (id : Nat) (v : Value)
  | fixed (e : Expr) (ok : small 6 e) (v : Value)
  | app (f : Expr) (ok : small 6 f) (arg : Key) (v : Value)

inductive Action where
  | stuck
  | done (v : Value)
  | eval (c : Closure) (args : Args)
  | force (c : Closure) (k : Value → Action)
  | delay (c : Closure) (k : Closure → Action)

structure Context where
  env : Environment
  maxBytes : Nat

@[inline] def local? {α : Type} (locals : Array α) (i : Nat) : Option α :=
  if h : i < locals.size then some (getElem locals (locals.size - 1 - i) (by omega)) else none

-- Unary operations on a loop variable often have a new input every iteration.
-- Give partially applied functions a shorter wait before sharing their results.
@[inline] def shareCall (id : Nat) (f : Expr) (k : Nat) (xs : Array Closure) : Bool :=
  k < 1024 || id - k ≥ (if f.isConst then 16 else 6) || xs.isEmpty

-- Look through two delayed arguments at most. A repeated call such as f (g x)
-- can have fresh bindings for both applications and still share the binding of x.
def callKey (id : Nat) (e : Expr) (locals : Array Closure) : Nat → Key
  | 0 => keyFor id e locals.isEmpty
  | n+1 =>
    match e with
    | .app f (.bvar i) =>
      if h : small 6 f then
        match local? locals i with
        | some (.thunk k g xs) =>
          if shareCall id f k xs then .app f h (callKey k g xs n)
          else .fresh id
        | some (.mk g _) =>
          if hg : small 6 g then .app f h (.fixed g hg) else .fresh id
        | _ => .fresh id
      else .fresh id
    | _ => keyFor id e locals.isEmpty

-- Recover a small closed application from the current substitution.
-- Only inspect the syntax of a captured argument, never its environment.
def closeSmall? (xs : Array Closure) : Nat → Expr → Option Expr
  | 0, _ => none
  | n+1, e =>
    match e with
    | .app f x => do
      let x ← closeSmall? xs n x
      let f ← closeSmall? xs n f
      return .app f x
    | .bvar i =>
      match local? xs i with
      | some (.mk x _) | some (.thunk _ x _) =>
        if small 6 x then some x else none
      | _ => none
    | .const .. | .lit .. => some e
    | _ => none

-- Look for repeated multi-argument calls only when the last argument
-- is a thunk with no captures, e.g. a byte from a literal.
@[inline] def closedCallKey (id : Nat) (e : Expr) (locals : Array Closure) : Key :=
  if let .app (.app ..) (.bvar i) := e then
    match local? locals i with
    | some (.thunk _ _ xs) =>
      if !xs.isEmpty then .fresh id else
      match closeSmall? locals 6 e with
      | some f => keyFor id f true
      | none => .fresh id
    | _ => .fresh id
  else .fresh id

@[inline] def withBindingKey {α : Type} (id : Nat) (e : Expr) (locals : Array Closure)
    (k : Key → α) : α :=
  match e with
  | .app f (.bvar _) =>
    if f.hasLooseBVars then k (closedCallKey id e locals) else k (callKey id e locals 2)
  | _ => k (keyFor id e locals.isEmpty)

@[inline] def bindingKey (i : Nat) (e : Expr) (locals : Array Closure) : Key :=
  withBindingKey i e locals id

-- Keep the innermost binders in their original order. Share the array
-- when copying it would release only a few references.
@[inline] def trim (e : Expr) (locals : Array Closure) : Array Closure :=
  let n := e.looseBVarRange
  if n + 3 < locals.size then locals.extract (locals.size - n) locals.size else locals

@[inline] def close (e : Expr) (locals : Array Closure) : Closure :=
  match e with
  | .bvar i => (local? locals i).getD (.mk e locals)
  | _ => if e.hasLooseBVars then .mk e (trim e locals) else .mk e #[]

@[inline] def bool (b : Bool) : Action :=
  .done (.ctor (if b then ``Bool.true else ``Bool.false) [])

@[inline] def result (ctx : Context) (n : Number) : Action :=
  if n.fits ctx.maxBytes then .done (.nat n) else .stuck

@[inline] def numeral (ctx : Context) (n : Nat) : Action :=
  if numBytes n ≤ ctx.maxBytes then .done (.nat (.lit n)) else .stuck

@[inline] def forceNat (ctx : Context) (x : Closure) (k : Number → Action) : Action :=
  match x with
  | .nat n => k n
  | .mk (.lit (.natVal n)) _ => if numBytes n ≤ ctx.maxBytes then k (.lit n) else .stuck
  | _ => .force x fun
    | .nat n => k n
    | _ => .stuck

@[inline] def binary (ctx : Context) (args : Args) (op : Number → Number → Action) : Action :=
  match args with
  | [x, y] => forceNat ctx x fun a => forceNat ctx y fun b => op a b
  | _ => .stuck

-- Check the count and size before calling the runtime, as in type_checker::reduce_pow.
def pow (ctx : Context) (a b : Nat) : Action :=
  if b > 0xffffffff || (a > 1 && numBytes a * b > ctx.maxBytes) then .stuck
  else numeral ctx (a ^ b)

def shiftLeft (ctx : Context) (a : Number) (b : Nat) : Action :=
  if b > 0xffffffff || a.shiftTooBig b ctx.maxBytes then .stuck
  else result ctx (a.shiftLeft b)

-- A projected field or forwarded variable can be demanded along many paths.
-- Share the result only when no arguments remain to be applied.
@[inline] def applyClosure (c : Closure) (args : Args) : Action :=
  match c, args with
  | .thunk .., [] => .force c .done
  | _, _ => .eval c args

-- Bind the recursor parameters, motives, minor premises and fields before resuming the machine.
def beta (e : @& Expr) (locals : Array Closure) (args : Args) : Action :=
  match e with
  | .lam _ _ body _ => match args with
    | [] => .stuck
    | x :: xs => beta body (locals.push x) xs
  | .bvar i => match local? locals i with
    | some x => applyClosure x args
    | none => .stuck
  | _ => .eval (.mk e locals) args

noncomputable def bindRule (e : Expr) (n : Nat) (args fields extra : Args) : Action :=
  beta e #[] (args.take n ++ fields ++ extra)

-- Copy directly to the environment, without constructing the intermediate argument list.
def bindPrefix (e : @& Expr) (locals : Array Closure) (n : Nat)
    (args fields extra : Args) : Action :=
  match n, args, e with
  | 0, _, _ => beta e locals (if extra.isEmpty then fields else fields ++ extra)
  | n+1, x::xs, .lam _ _ body _ => bindPrefix body (locals.push x) n xs fields extra
  | _, _, _ => beta e locals (args.take n ++ fields ++ extra)
termination_by structural n

theorem bindPrefix_eq (e : Expr) (locals : Array Closure) (n : Nat) (args fields extra : Args) :
    bindPrefix e locals n args fields extra =
      beta e locals (args.take n ++ fields ++ extra) := by
  induction n generalizing e locals args with
  | zero => cases extra <;> simp [bindPrefix]
  | succ n ih =>
    cases args with
    | nil => rfl
    | cons x xs =>
      cases e <;> try rfl
      exact ih _ _ _

def bindRuleFast (e : Expr) (n : Nat) (args fields extra : Args) : Action :=
  bindPrefix e (Array.emptyWithCapacity 6) n args fields extra

@[local csimp] theorem bindRule_eq : bindRule = bindRuleFast := by
  funext e n args fields extra
  simp [bindRule, bindRuleFast, bindPrefix_eq]

def recInduct? (ctx : Context) (recVal : RecursorVal) : Option InductiveVal := do
  let some (.inductInfo ind) := ctx.env.find? recVal.getMajorInduct | none
  let .sort u := ind.type.getForallBody | none
  -- Only the separate Eq.rec primitive checks for K reduction.
  if recVal.k || !ind.hasLargeElim || !u.isNeverZero then none else some ind

@[inline] def selectRule (recVal : RecursorVal) (ind : InductiveVal)
    (bind : Expr → Args → Action) (v : Value) : Action := Id.run do
  let (ctor, fields) ← match v with
    | .ctor ctor fields => pure (ctor, fields)
    | .nat n =>
      if n.leFrom 1 then pure (``Nat.succ, [.nat n.pred]) else pure (``Nat.zero, [])
    | .str s =>
      unless ind.hasEta && ind.name == ``String do return .stuck
      let valid := Expr.proj ``String 1 (.lit (.strVal s))
      pure (``String.ofByteArray, [.mk (.lit (.byteArrayVal s.toUTF8)) #[], .mk valid #[]])
    | .bytes b =>
      unless ind.hasEta && ind.name == ``ByteArray do return .stuck
      pure (``ByteArray.mk, [.mk (.proj ``ByteArray 0 (.lit (.byteArrayVal b))) #[]])
    | _ => return .stuck
  let some rule := recVal.rules.find? (·.ctor == ctor) | return .stuck
  if rule.nfields != fields.length then return .stuck
  return bind rule.rhs fields

def applyRuleWith (recVal : RecursorVal) (ind : InductiveVal) (args extra : Args) (v : Value) :
    Action :=
  selectRule recVal ind (fun e fields => bindRule e recVal.getFirstIndexIdx args fields extra) v

def applyRule (r : RecursorVal) (ind : InductiveVal) (args : Args) : Value → Action :=
  applyRuleWith r ind args (args.drop (r.getMajorIdx + 1))

def reduceRec (ctx : Context) (r : RecursorVal) (args : Args) : Action := Id.run do
  let some major := args[r.getMajorIdx]? | return .stuck
  let some ind := recInduct? ctx r | return .stuck
  return .force major (applyRule r ind args)

def compareHead (ctx : Context) : Value → Value → Option (Args × Args)
  | .nat x, .nat y => if x.equal y then some ([], []) else none
  | .str x, .str y => if x == y then some ([], []) else none
  | .bytes x, .bytes y => if x == y then some ([], []) else none
  | .ctor c xs, .ctor d ys =>
    if c == d && xs.length == ys.length then
      let n := Spec.dataFields ctx.env c xs.length
      some (xs.take n, ys.take n)
    else none
  | _, _ => none

def checkData (ctx : Context) (ok : Action) : Nat → Args → Args → Action
  | _, [], [] => ok
  | n+1, x::xs, y::ys =>
    .force x fun a => .force y fun b =>
      match compareHead ctx a b with
      | some (as, bs) => checkData ctx ok n (as ++ xs) (bs ++ ys)
      | none => .stuck
  | _, _, _ => .stuck

def Closure.isAppOfArity : Closure → Name → Nat → Bool
  | .mk e _, name, k | .thunk _ e _, name, k => e.isAppOfArity name k
  | _, _, _ => false

def eqRec (ctx : Context) : Args → Action
  | ty::x::_::refl::y::pf::extra =>
    if pf.isAppOfArity ``Eq.refl 2 || ty.isAppOfArity ``Eq 3 then .eval refl extra
    else checkData ctx (.eval refl extra) Spec.maxDataChecks [x] [y]
  | _ => .stuck

def unfoldBytes (ctx : Context) (name : Name) (args : Args) : Action := Id.run do
  let some (.defnInfo d) := ctx.env.find? name | return .stuck
  unless d.safety == .safe && d.levelParams.isEmpty do return .stuck
  return .eval (.mk d.value #[]) args

def primitive? (ctx : Context) (n : Name) (arity : Nat) : Option (Args → Action) :=
  match n, arity with
  | ``Nat.zero, 0 => some fun args => if args.isEmpty then .done (.nat (.lit 0)) else .stuck
  | ``Nat.succ, 0 => some fun args => match args with
    | [a] => .force a fun
      | .nat a => result ctx a.succ
      | _ => .stuck
    | _ => .stuck
  | ``Nat.beq, 0 => some fun args => binary ctx args fun a b => bool (a.equal b)
  | ``Nat.ble, 0 => some fun args => binary ctx args fun a b => bool (a.ble b)
  | ``Nat.add, 0 => some fun args => binary ctx args fun a b => result ctx (a.add b)
  | ``Nat.sub, 0 => some fun args => binary ctx args fun a b => result ctx (a.sub b.val)
  | ``Nat.mul, 0 => some fun args => binary ctx args fun a b => result ctx (a.mul b)
  | ``Nat.div, 0 => some fun args => binary ctx args fun a b => result ctx (a.div b.val)
  | ``Nat.mod, 0 => some fun args => binary ctx args fun a b => numeral ctx (a.val % b.val)
  | ``Nat.gcd, 0 => some fun args => binary ctx args fun a b => numeral ctx (a.val.gcd b.val)
  | ``Nat.land, 0 => some fun args => binary ctx args fun a b => numeral ctx (a.val &&& b.val)
  | ``Nat.lor, 0 => some fun args => binary ctx args fun a b => numeral ctx (a.val ||| b.val)
  | ``Nat.xor, 0 => some fun args => binary ctx args fun a b => numeral ctx (a.val ^^^ b.val)
  | ``Nat.pow, 0 => some fun args => binary ctx args fun a b => pow ctx a.val b.val
  | ``Nat.shiftLeft, 0 => some fun args => binary ctx args fun a b => shiftLeft ctx a b.val
  | ``Nat.shiftRight, 0 =>
    some fun args => binary ctx args fun a b => result ctx (a.shiftRight b.val)
  | ``Eq.rec, 2 => if Spec.hasEqRec ctx.env then some (eqRec ctx) else none
  | ``ByteArray.size, 0 => some fun args => match args with
    | [a] => .force a fun
      | .bytes b => numeral ctx b.size
      | _ => unfoldBytes ctx n args
    | _ => .stuck
  | ``ByteArray.getAsNat!, 0 => some fun args => match args with
    | [a, i] => .force a fun
      | .bytes b => .force i fun
        | .nat j => numeral ctx (if h : j.val < b.size then b[j.val].toNat else 0)
        | _ => .stuck
      | _ => unfoldBytes ctx n args
    | _ => .stuck
  | _, _ => none

def constant (ctx : Context) (n : Name) (arity : Nat) (args : Args) : Action :=
  match primitive? ctx n arity with
  | some op => op args
  | none => Id.run do
    let some info := ctx.env.find? n | return .stuck
    if info.levelParams.length != arity then return .stuck
    -- The general recursor path requires data at every universe instantiation.
    match info with
    | .defnInfo d =>
      if d.safety != .safe then return .stuck
      return .eval (.mk d.value #[]) args
    | .ctorInfo c =>
      if args.length != c.numParams + c.numFields then return .stuck
      return .done (.ctor n (args.drop c.numParams))
    | .recInfo r => return reduceRec ctx r args
    | .quotInfo q =>
      match q.kind, args with
      | .ctor, [_, _, x] => return .done (.quot x)
      | .lift, _ :: _ :: _ :: f :: _ :: major :: extra =>
        return .force major fun
          | .quot x => .eval f (x :: extra)
          | _ => .stuck
      | _, _ => return .stuck
    | _ => return .stuck

@[inline] def delays : Closure → Bool
  | .mk (.app ..) _ | .mk (.proj ..) _ | .mk (.letE ..) _ => true
  | _ => false

@[inline] def bindArg (x : Closure) (k : Closure → Action) : Action :=
  if delays x then .delay x k else k x

def project (ctx : Context) (s : Name) (i : Nat) (args : Args) : Value → Action
  | .str t =>
    if s == ``String && i == 0 && args.isEmpty then .done (.bytes t.toUTF8) else .stuck
  | .bytes b =>
    if s == ``ByteArray && i == 0 && args.isEmpty then
      .done (.ctor ``Array.mk [.byteList b 0])
    else .stuck
  | .ctor ctor fields => Id.run do
    let some (.ctorInfo info) := ctx.env.find? ctor | return .stuck
    if info.induct != s then return .stuck
    let some field := fields[i]? | return .stuck
    return applyClosure field args
  | _ => .stuck

def enter (ctx : Context) (e : Expr) (locals : Array Closure) (args : Args) : Action :=
  match e with
  | .app f a => bindArg (close a locals) fun x => enter ctx f locals (x :: args)
  | .lam _ _ body _ => match args with
    | x :: xs => enter ctx body (locals.push x) xs
    | [] => .stuck
  | .letE _ _ v body _ => bindArg (close v locals) fun x => enter ctx body (locals.push x) args
  | .bvar i => match local? locals i with
    | some x => applyClosure x args
    | none => .stuck
  | .mdata _ e => enter ctx e locals args
  | .const n us => constant ctx n us.length args
  | .lit (.natVal n) => if args.isEmpty then numeral ctx n else .stuck
  | .lit (.strVal s) => if args.isEmpty then .done (.str s) else .stuck
  | .lit (.byteArrayVal b) => if args.isEmpty then .done (.bytes b) else .stuck
  | .proj s i e => .force (close e locals) (project ctx s i args)
  | _ => .stuck

abbrev Cache := Array Value

def capacity := 8192
structure Heap where
  cells : Cache
  next : Nat

def emptyHeap : Heap := ⟨Array.replicate capacity .empty, 1⟩

-- Keep closed applications separate from dynamically allocated bindings.
def fixedSlots : Nat := 4096

@[inline] def reservedSlots (size : Nat) := min fixedSlots (size / 4)

-- Keep the first bindings contiguous and directly addressable. Beyond this
-- prefix, a much smaller window gives transient results good cache locality.
def initialSlots := 131072
def recentSlots := 1024

@[inline] def window (size : Nat) :=
  if 4 * (initialSlots + fixedSlots) ≤ size then recentSlots else 0

@[inline] def dynamicSlots (size : Nat) := size - reservedSlots size - window size

inductive Hint where
  | projection
  | unary
  | other

@[inline] def hint : Expr → Hint
  | .proj .. | .app (.proj ..) _ => .projection
  | .app (.const ..) (.bvar _) => .unary
  | _ => .other

@[inline] def Closure.hint : Closure → Hint
  | .thunk _ e _ => Machine.hint e
  | _ => .other

-- Age counts bindings allocated since the thunk was created. Keep results
-- that span a traversal. Evicting a record can also lose the identities of
-- its delayed fields, so promote multi-field constructors sooner.
@[inline] def retain (h : Hint) (age : Nat) : Value → Bool
  | .ctor _ (_ :: _ :: _) =>
    match h with
    | .projection => true
    | _ => age ≥ 64
  | .nat _ => match h with
    | .unary => age ≥ 64
    | _ => age ≥ 1024
  | _ => age ≥ 1024

@[inline] def place (key : Key) (h : Hint) (next : Nat) (v : Value) : Key :=
  match key with
  | .fresh i =>
    if i < initialSlots || retain h (next - i) v then .fresh i else .recent i
  | k => k

@[inline] def probeKey (get : Key → Option Value) (key : Key) : Option Value :=
  match key with
  | .fresh i =>
    if i < initialSlots then get key else
      match get (.recent i) with
      | some v => some v
      | none => get key
  | _ => get key

@[inline] def slot (size : Nat) (key : Key) : Nat :=
  match key with
  | .fresh k =>
    let n := dynamicSlots size
    let j := if k < n then k else k % n
    reservedSlots size + j + (if j < initialSlots then 0 else window size)
  | .recent k =>
    if window size = 0 then reservedSlots size + k % (size - reservedSlots size)
    else reservedSlots size + initialSlots + (k.toUInt32 % UInt32.ofNat recentSlots).toNat
  -- The low word suffices for the small table and avoids allocating a large Nat.
  | .app f _ arg => (mixHash f.hash arg.hash).toUInt32.toNat % max 1 (reservedSlots size)
  | .fixed e _ => e.hash.toUInt32.toNat % max 1 (reservedSlots size)

@[inline] def direct (size : Nat) (key : Key) (v : Value) : Bool :=
  match v with
  | .app .. | .empty | .saved .. | .recent .. | .fixed .. => false
  | _ => match key with
    | .fresh i => i < dynamicSlots size
    | .app .. | .fixed .. | .recent .. => false

-- Store the payload of the key in the cache marker itself.
@[inline] def box (k : Key) (v : Value) :=
  match k with
  | .fresh i => Value.saved i v
  | .recent i => Value.recent i v
  | .app f h x => Value.app f h x v
  | .fixed e h => Value.fixed e h v

@[inline] def Value.entry (size : Nat) (key : Key) (v : Value) :=
  if direct size key v then v else box key v

@[inline] def Value.get (size : Nat) (k : Key) : Value → Option Value
  | .empty => none
  | .saved i v => if k == .fresh i && !direct size k v then some v else none
  | .recent i v => if k == .recent i then some v else none
  | .app f h x v => if k == .app f h x then some v else none
  | .fixed e h v => if k == .fixed e h then some v else none
  | v => if direct size k v then some v else none

@[inline] def lookup (cache : Cache) (key : Key) : Option Value := do
  Value.get cache.size key (← cache[slot cache.size key]?)

@[inline] def save (cache : Cache) (key : Key) (v : Value) : Cache :=
  if key == .fresh 0 then cache
  else cache.setIfInBounds (slot cache.size key) (.entry cache.size key v)

@[inline] def Closure.key : Closure → Key
  | .thunk key e locals => bindingKey key e locals
  | _ => .fresh 0

@[inline] def stepWith (ctx : Context) (get : Key → Option Value) (c : Closure)
    (args : Args) : Action :=
  match c with
  | .mk e locals => enter ctx e locals args
  | .nat n => if args.isEmpty then .done (.nat n) else .stuck
  | .thunk key e locals =>
    let body := Closure.mk e locals
    if args.isEmpty then
      if let some v := probeKey get (bindingKey key e locals) then .done v else .eval body []
    else .eval body args
  -- The kernel expands the data field into an array of UInt8.ofNat applications.
  | .byteList b i =>
    if !args.isEmpty then .stuck
    else if h : i < b.size then
      .done (.ctor ``List.cons [byteHead b[i], .byteList b (i+1)])
    else .done (.ctor ``List.nil [])

@[inline] def step (ctx : Context) (cache : Cache) (c : Closure) (args : Args) : Action :=
  stepWith ctx (lookup cache) c args

def Heap.advance (heap : Heap) : Heap := { heap with next := heap.next + 1 }

def Heap.write (heap : Heap) (key : Key) (v : Value) : Heap :=
  { heap with cells := save heap.cells key v }

abbrev Result := Option (Value × Nat × Heap)

/-- Pass unused fuel and the updated cache to the continuation of each demand. -/
def eval (ctx : Context) : Nat → Action → Heap → Result
  | 0, _, _ => none
  | fuel+1, a, cache => match a with
    | .stuck => none
    | .done v => some (v, fuel, cache)
    | .eval c args => eval ctx fuel (step ctx cache.cells c args) cache
    | .delay c k => eval ctx fuel (k (.shared cache.next c)) cache.advance
    | .force c k =>
      match eval ctx fuel (.eval c []) cache with
      | none => none
      | some (v, left, cache) =>
        if _h : left ≤ fuel then
          eval ctx left (k v) (cache.write (place c.key c.hint cache.next v) v)
        else none
termination_by fuel _ _ => fuel

def observe : Result → LBool
  | none => .undef
  | some (v, _) => match v with
    | .ctor ``Bool.true [] => .true
    | .ctor ``Bool.false [] => .false
    | _ => .undef

def closed (e : Expr) : Bool :=
  !e.hasLooseBVars && !e.hasFVar && !e.hasMVar

/-- Abstract machine for closed, well-typed Boolean expressions. -/
public def evalBool (env : Environment) (e : Expr) (fuel := 10000000)
    (maxBytes := 134217728) (cacheSize := 8192) : LBool :=
  if closed e then
    observe (eval ⟨env, maxBytes⟩ fuel (.eval (.mk e #[]) [])
      ⟨Array.replicate cacheSize .empty, 1⟩)
  else .undef

end Lean.Kernel.Nbe.Machine
