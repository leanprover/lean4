/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Environment
public import Lean.Data.LBool

/-!
A call-by-name specification for evaluating closed Booleans. Beta reduction substitutes
the argument directly into the body. There is no sharing, and fuel bounds recursion
depth. The interpreter is intended for reasoning and small examples. It bounds computed
numerals but accepts literal inputs and predecessors directly.
-/

namespace Lean.Kernel.Nbe.Spec

-- Keep only computational syntax. Byte lists represent the data of byte array literals.
inductive Term where
  | var (i : Nat)
  | app (f x : Term)
  | lam (body : Term)
  | const (name : Name) (arity : Nat)
  | lit (v : Literal)
  | proj (s : Name) (i : Nat) (e : Term)
  | byteList (b : ByteArray) (i : Nat)
  | stuck

def read (e : Expr) (depth : Nat) (free : Nat → Term) : Term :=
  match e with
  | .bvar i => if i < depth then .var i else free (i - depth)
  | .app f x => .app (read f depth free) (read x depth free)
  | .lam _ _ b _ => .lam (read b (depth+1) free)
  | .letE _ _ x b _ => .app (.lam (read b (depth+1) free)) (read x depth free)
  | .const n us => .const n us.length
  | .lit v => .lit v
  | .proj s i e => .proj s i (read e depth free)
  | .mdata _ e => read e depth free
  | _ => .stuck

def term (e : Expr) := read e 0 (fun _ => .stuck)

-- The argument is closed and the body has no free variables beyond the eliminated binder.
def subst (body : Term) (x : Term) (depth := 0) : Term :=
  match body with
  | .var i => if i == depth then x else .var i
  | .app f a => .app (subst f x depth) (subst a x depth)
  | .lam b => .lam (subst b x (depth+1))
  | .proj s i e => .proj s i (subst e x depth)
  | e => e

inductive Value where
  | nat (n : Nat)
  | str (s : String)
  | bytes (b : ByteArray)
  | quot (x : Term)
  | ctor (name : Name) (fields : List Term)

abbrev Eval := Term → List Term → Option Value

def bool (b : Bool) : Option Value :=
  some (.ctor (if b then ``Bool.true else ``Bool.false) [])

def numBytes (a : Nat) : Nat :=
  if a < 2^63 then 8 else (a.log2 / 64 + 1) * 8

def numeral (limit n : Nat) : Option Value :=
  if numBytes n ≤ limit then some (.nat n) else none

def binary (op : Nat → Nat → Option Value) (eval : Eval) (args : List Term) : Option Value := do
  let [x, y] := args | none
  let .nat a ← eval x [] | none
  let .nat b ← eval y [] | none
  op a b

-- Constructor parameters are fixed by the common type of the two endpoints.
-- A trailing proof (e.g. Fin.isLt) is irrelevant once the earlier fields agree.
def dataFields (env : Environment) (ctor : Name) (size : Nat) : Nat := Id.run do
  if size == 0 then return 0
  let some (.ctorInfo c) := env.find? ctor | return size
  let .forallE _ dom _ _ := c.type.getForallBodyMaxDepth (c.numParams + size - 1) | return size
  let .const n _ := dom.getAppFn | return size
  let some info := env.find? n | return size
  let .sort .zero := info.type.getForallBodyMaxDepth dom.getAppNumArgs | return size
  return size - 1

-- Compare fully evaluated data only. Erased terms have lost their types and
-- universe arguments, so equality of their syntax would not justify K.
def compareHead (env : Environment) : Value → Value → Option (List Term × List Term)
  | .nat x, .nat y => if x == y then some ([], []) else none
  | .str x, .str y => if x == y then some ([], []) else none
  | .bytes x, .bytes y => if x == y then some ([], []) else none
  | .ctor c xs, .ctor d ys =>
    if c == d && xs.length == ys.length then
      let n := dataFields env c xs.length
      some (xs.take n, ys.take n)
    else none
  | _, _ => none

def sameData (env : Environment) (eval : Eval) : Nat → List Term → List Term → Bool
  | _, [], [] => true
  | n+1, x::xs, y::ys =>
    match eval x [], eval y [] with
    | some a, some b =>
      match compareHead env a b with
      | some (as, bs) => sameData env eval n (as ++ xs) (bs ++ ys)
      | none => false
    | _, _ => false
  | _, _, _ => false

def Term.isAppOfArity : Term → Name → Nat → Bool
  | .const n _, name, 0 => n == name
  | .app f _, name, k+1 => f.isAppOfArity name k
  | _, _, _ => false

-- Limit the number of pairs inspected by a single K reduction.
def maxDataChecks := 65536

-- Adding Quot checks the types of Eq and its sole constructor (kernel/quot.cpp).
-- Also check the constructor name and argument layout used by the shortcut.
def hasEqRec (env : Environment) : Bool := Id.run do
  let some (.quotInfo _) := env.find? ``Quot | return false
  let some (.recInfo r) := env.find? ``Eq.rec | return false
  let [rule] := r.rules | return false
  return r.k && !r.isUnsafe && r.levelParams.length == 2 && r.numParams == 2 &&
    r.numMotives == 1 && r.numMinors == 1 && r.numIndices == 1 && rule.ctor == ``Eq.refl

-- Explicit reflexivity and equality between two proofs of the same equality
-- need no evaluation of the endpoints.
def eqRec (env : Environment) (eval : Eval) (args : List Term) : Option Value := do
  let ty::x::_::refl::y::pf::extra := args | none
  guard (pf.isAppOfArity ``Eq.refl 2 || ty.isAppOfArity ``Eq 3 ||
    sameData env eval maxDataChecks [x] [y])
  eval refl extra

-- Unfold the ordinary definition when the argument is a constructed byte array.
def unfoldBytes (env : Environment) (eval : Eval) (name : Name) (args : List Term) :
    Option Value := do
  let some (.defnInfo d) := env.find? name | none
  guard (d.safety == .safe && d.levelParams.isEmpty)
  eval (term d.value) args

def primitive? (env : Environment) (limit : Nat) (n : Name) (arity : Nat) :
    Option (Eval → List Term → Option Value) :=
  match n, arity with
  | ``Nat.zero, 0 => some fun _ args => if args.isEmpty then some (.nat 0) else none
  | ``Nat.succ, 0 => some fun eval args => do
    let [x] := args | none
    let .nat a ← eval x [] | none
    numeral limit (a + 1)
  | ``Nat.beq, 0 => some (binary fun a b => bool (a == b))
  | ``Nat.ble, 0 => some (binary fun a b => bool (a ≤ b))
  | ``Nat.add, 0 => some (binary fun a b => numeral limit (a + b))
  | ``Nat.sub, 0 => some (binary fun a b => numeral limit (a - b))
  | ``Nat.mul, 0 => some (binary fun a b => numeral limit (a * b))
  | ``Nat.div, 0 => some (binary fun a b => numeral limit (a / b))
  | ``Nat.mod, 0 => some (binary fun a b => numeral limit (a % b))
  | ``Nat.gcd, 0 => some (binary fun a b => numeral limit (a.gcd b))
  | ``Nat.land, 0 => some (binary fun a b => numeral limit (a &&& b))
  | ``Nat.lor, 0 => some (binary fun a b => numeral limit (a ||| b))
  | ``Nat.xor, 0 => some (binary fun a b => numeral limit (a ^^^ b))
  | ``Nat.pow, 0 => some (binary fun a b =>
    if b > 0xffffffff || (a > 1 && numBytes a * b > limit) then none else numeral limit (a ^ b))
  | ``Nat.shiftLeft, 0 => some (binary fun a b =>
    if b > 0xffffffff || numBytes a + b / 8 + 1 > limit then none else numeral limit (a <<< b))
  | ``Nat.shiftRight, 0 => some (binary fun a b => numeral limit (a >>> b))
  | ``Eq.rec, 2 => if hasEqRec env then some (eqRec env) else none
  | ``ByteArray.size, 0 => some fun eval args => do
    let [x] := args | none
    let .bytes b ← eval x [] | unfoldBytes env eval n args
    numeral limit b.size
  | ``ByteArray.getAsNat!, 0 => some fun eval args => do
    let [x, i] := args | none
    let .bytes b ← eval x [] | unfoldBytes env eval n args
    let .nat j ← eval i [] | none
    numeral limit (if h : j < b.size then b[j].toNat else 0)
  | _, _ => none

def unpack (ind : InductiveVal) : Value → Option (Name × List Term)
  | .ctor c fs => some (c, fs)
  | .nat 0 => some (``Nat.zero, [])
  | .nat (n+1) => some (``Nat.succ, [.lit (.natVal n)])
  | .str s =>
    if ind.hasEta && ind.name == ``String then
      some (``String.ofByteArray,
        [.lit (.byteArrayVal s.toUTF8), .proj ``String 1 (.lit (.strVal s))])
    else none
  | .bytes b =>
    if ind.hasEta && ind.name == ``ByteArray then
      some (``ByteArray.mk, [.proj ``ByteArray 0 (.lit (.byteArrayVal b))])
    else none
  | _ => none

def branch (eval : Eval) (r : RecursorVal) (args : List Term)
    (ctor : Name) (fields : List Term) : Option Value := do
  let rule ← r.rules.find? (·.ctor == ctor)
  guard (rule.nfields == fields.length)
  eval (term rule.rhs) (args.take r.getFirstIndexIdx ++ fields ++ args.drop (r.getMajorIdx + 1))

def recursor (env : Environment) (eval : Eval) (r : RecursorVal) (args : List Term) :
    Option Value := do
  let major ← args[r.getMajorIdx]?
  let some (.inductInfo ind) := env.find? r.getMajorInduct | none
  let .sort u := ind.type.getForallBody | none
  guard (!r.k && ind.hasLargeElim && u.isNeverZero)
  let (ctor, fields) ← unpack ind (← eval major [])
  branch eval r args ctor fields

def constant (env : Environment) (limit : Nat) (eval : Eval) (n : Name) (arity : Nat)
    (args : List Term) : Option Value := do
  if let some op := primitive? env limit n arity then return ← op eval args
  let info ← env.find? n
  guard (info.levelParams.length == arity)
  match info with
  | .defnInfo d =>
    guard (d.safety == .safe)
    eval (term d.value) args
  | .ctorInfo c =>
    guard (args.length == c.numParams + c.numFields)
    return .ctor n (args.drop c.numParams)
  | .recInfo r => recursor env eval r args
  | .quotInfo q =>
    match q.kind, args with
    | .ctor, [_, _, x] => return .quot x
    | .lift, _ :: _ :: _ :: f :: _ :: major :: extra =>
      let .quot x ← eval major [] | none
      eval f (x :: extra)
    | _, _ => none
  | _ => none

def project (env : Environment) (eval : Eval) (s : Name) (i : Nat) (args : List Term) :
    Value → Option Value
  | .str t =>
    if s == ``String && i == 0 && args.isEmpty then some (.bytes t.toUTF8) else none
  | .bytes b =>
    if s == ``ByteArray && i == 0 && args.isEmpty then
      some (.ctor ``Array.mk [.byteList b 0])
    else none
  | .ctor ctor fields => do
    let some (.ctorInfo info) := env.find? ctor | none
    guard (info.induct == s)
    eval (← fields[i]?) args
  | _ => none

def step (env : Environment) (limit : Nat) (eval : Eval) (e : Term) (args : List Term) :
    Option Value :=
  match e with
  | .app f x => eval f (x :: args)
  | .lam b => match args with
    | x :: xs => eval (subst b x) xs
    | [] => none
  | .const n arity => constant env limit eval n arity args
  | .proj s i e => (eval e []).bind (project env eval s i args)
  | .lit (.natVal n) => if args.isEmpty then some (.nat n) else none
  | .lit (.strVal s) => if args.isEmpty then some (.str s) else none
  | .lit (.byteArrayVal b) => if args.isEmpty then some (.bytes b) else none
  | .byteList b i =>
    if !args.isEmpty then none
    else if h : i < b.size then
      let x := Term.app (.const ``UInt8.ofNat 0) (.lit (.natVal b[i].toNat))
      some (.ctor ``List.cons [x, .byteList b (i+1)])
    else some (.ctor ``List.nil [])
  | _ => none

def eval (env : Environment) (limit : Nat) : Nat → Eval
  | 0 => fun _ _ => none
  | fuel+1 => step env limit (eval env limit fuel)

def observe : Option Value → LBool
  | some (.ctor ``Bool.true []) => .true
  | some (.ctor ``Bool.false []) => .false
  | _ => .undef

/-- Evaluate by direct substitution with a recursion depth bound. -/
public def evalBool (env : Environment) (e : Expr) (fuel : Nat)
    (maxBytes := 134217728) : LBool :=
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then .undef
  else observe (eval env maxBytes fuel (term e) [])

end Lean.Kernel.Nbe.Spec
