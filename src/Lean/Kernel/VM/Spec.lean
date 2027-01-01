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
# Specification for evaluating closed Booleans

For a closed, well-typed `e : Bool`, we trust that if `Spec.evalBool` returns
`.true` or `.false`, then `e` is definitionally equal to that Boolean. We assume
a kernel-checked environment with Lean's usual primitives. Lookup may omit
declarations but must agree with the environment on every hit.

The argument below is informal. `Core.evaluate_sound` in `Core.lean` proves
that if the VM returns a Boolean, this call-by-name interpreter returns
the same Boolean for some fuel.

## Reduction

`read` translates Lean expressions to `Term`. It drops metadata, which the
kernel ignores, and the binder types of lambdas and lets, which β- and
ζ-reduction never inspect. Universe instantiation affects only sorts and
constants. Since `read` maps sorts to `.stuck` and keeps only a constant's
name and universe arity, we can unfold safe definitions and use recursor
rules without instantiating their universe parameters.

We argue by induction on fuel. If `eval` succeeds, the original expression
applied to the pending arguments is definitionally equal to a term represented
by the result. For `.ctor c fs`, this means an application of `c` whose fields
are represented by `fs`. Its type determines the omitted parameters and universes.
`.quot` records the representative of a `Quot.mk` application. Literals
represent themselves. `.type` records an arrow or an applied inductive type.
`observe` accepts only `Bool.true` and `Bool.false`. Bounds on recursion
depth and computed numerals can cause `.undef` but cannot change a Boolean.

Moving an argument to the stack preserves the application. We never
evaluate under a binder. The argument of a lambda and the value of a
`letE` are therefore closed, and the body has no free variables beyond the
binder we eliminate. There is no need to lift the argument or decrement
indices referring to outer binders. Thus `subst` on the translated terms
gives the translation of the kernel's β- or ζ-reduct.

By induction we can replace a major premise by the constructor application
it evaluates to. A projection then selects the corresponding field, and a
recursor applies the ι-rule in the environment to the parameters, motives,
minor premises and fields. `Quot.lift f _ (Quot.mk _ a)` reduces to `f a`.

Like the kernel, we require large elimination. The kernel skips evaluation
of a major premise that is a proof. By typing, the recursor determines the
inductive type of the major premise. `canReduceRec` checks its declaration
to ensure it lives outside `Prop` at every universe instantiation or admits
structure η. In the η case the kernel can expand the major premise using
projections, each definitionally equal to the field we use.

For a theorem applied to all its arguments, the result type can already
identify the constructor. For example, `Range.forIn'` uses a theorem of
type `PSigma` to pass two proofs to the next iteration. If the result type
is a structure with η, the theorem application is definitionally equal to
the constructor applied to its projections. We can use `.stuck` for each
projection because evaluating `.stuck` always fails and no reduction rule
matches it. This suffices when the recursor ignores the fields.

Literal reductions follow `reduce_nat` and `reduce_proj_core` in `kernel/type_checker.cpp`.
Field zero of a string literal is its UTF-8 byte array. Field zero of a byte
array literal is `Array.mk [UInt8.ofNat b₁, …]`. `byteList b i` stands for
the suffix of this list starting at `i`.

## Equality elimination (K)

To reduce `Eq.rec` to its minor premise, we must justify replacing the
equality proof by reflexivity. If the endpoints are definitionally equal,
the two proofs have convertible types and proof irrelevance applies.
This holds for an explicit `Eq.refl` and when both endpoints are proofs of
the same proposition. For the transport in `Quot.rec`, we check that `q`
evaluates to `Quot.mk _ a`. Then `(Quot.lift (Quot.indep f) _ q).1` and `q`
both reduce to `Quot.mk _ a`.

Otherwise `sameData` compares the evaluated endpoints. Equality of erased
syntax would be insufficient. For matching constructors, the common type
fixes the universes and parameters by injectivity of the inductive type
former. We compare fields in order, so agreement on earlier fields makes
the types of later fields convertible. We can then skip trailing proofs by
proof irrelevance. For quotients the common type fixes the carrier and
relation, and we compare the representatives.

To compare a string or byte array literal with a constructor application,
`literalLayout` checks that structure η holds and all fields after the
first are proofs. It therefore suffices to compare the first projections.

Type comparison must work without assuming a common sort. Two arrows in
the same universe can have domains in different universes. We compare the
domains and codomains of nondependent arrows recursively. The only other
case is a fully applied monomorphic inductive type. Its declaration fixes
the type of each argument once the preceding arguments agree.
-/

namespace Lean.Kernel.VM

/--
The specification only needs declaration lookup. We keep the environment in
`.kernel` so `Derive.executeQuery` can reuse symbolic reduction results across
VM calls. Reuse requires the same imported declaration map and a check that
no local declaration shadows a dependency.

Elaboration uses `.custom` to restrict lookup to visible, transparent declarations
without waiting for unrelated asynchronous proofs. A lookup function alone
cannot support these cache checks, so we bypass the symbolic reduction cache.

The compiler can also inspect visible type synonyms to infer argument layouts.
The interpreter uses only `lookup` for reduction.
-/
public inductive Decls where
  | kernel (env : Environment)
  | custom (lookup : Name → Option ConstantInfo) (maxExponent maxShift : Nat)
      (layoutLookup : Name → Option ConstantInfo := lookup)

public instance : Coe Environment Decls := ⟨.kernel⟩

@[inline] def Decls.find? (decls : Decls) (n : Name) : Option ConstantInfo :=
  match decls with
  | .kernel env => env.find? n
  | .custom lookup .. => lookup n

@[inline] def Decls.layoutFind? (decls : Decls) (n : Name) : Option ConstantInfo :=
  match decls with
  | .kernel env => env.find? n
  | .custom _ _ _ lookup => lookup n

@[inline] def Decls.maxExponent? : Decls → Option Nat
  | .kernel _ => none
  | .custom _ maxExponent _ _ => some maxExponent

@[inline] def Decls.maxShift? : Decls → Option Nat
  | .kernel _ => none
  | .custom _ _ maxShift _ => some maxShift

structure Model where
  env : Decls
  maxBytes : Nat

namespace Spec

-- Keep only computational syntax. Byte lists represent the data of byte array literals.
inductive Term where
  | var (i : Nat)
  | app (f x : Term)
  | lam (body : Term)
  | letE (value body : Term)
  | pi (dependent : Bool) (dom body : Term)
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
  | .forallE _ d b _ => .pi (b.hasLooseBVar 0) (read d depth free) (read b (depth+1) free)
  | .letE _ _ x b _ => .letE (read x depth free) (read b (depth+1) free)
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
  | .letE a b => .letE (subst a x depth) (subst b x (depth+1))
  | .pi dep a b => .pi dep (subst a x depth) (subst b x (depth+1))
  | .proj s i e => .proj s i (subst e x depth)
  | e => e

inductive Value where
  | nat (n : Nat)
  | str (s : String)
  | bytes (b : ByteArray)
  | quot (x : Term)
  -- Only nondependent arrows (none) and monomorphic inductives retain enough
  -- information to compare types after erasure of universes.
  | type (head : Option Name) (args : List Term)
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

def returnsProp (type : Expr) (arity : Nat) : Bool :=
  type.getForallBodyMaxDepth arity matches .sort .zero

def propConst (env : Decls) (n : Name) (arity : Nat) : Bool :=
  (env.find? n).any fun info => returnsProp info.type arity

-- The predicate in a proof field such as Subtype.property can be a parameter
-- of the constructor. Its binder is counted from the current field, not the result.
def proofField (env : Decls) (type : Expr) (field : Nat) : Bool := Id.run do
  let .forallE _ dom _ _ := type.getForallBodyMaxDepth field | return false
  match dom.getAppFn with
  | .const n _ => return propConst env n dom.getAppNumArgs
  | .bvar i =>
    if i ≥ field then return false
    let .forallE _ pred _ _ := type.getForallBodyMaxDepth (field - i - 1) | return false
    return returnsProp pred dom.getAppNumArgs
  | _ => return false

-- Parameters are fixed by the common type. Once earlier fields agree, any
-- trailing proofs have convertible types and can be skipped by proof irrelevance.
def dataFields (env : Decls) (ctor : Name) (size : Nat) : Nat := Id.run do
  if size == 0 then return 0
  let some (.ctorInfo c) := env.find? ctor | return size
  return countData c size
where
  countData (c : ConstructorVal) : Nat → Nat
    | 0 => 0
    | i+1 => if proofField env c.type (c.numParams + i) then countData c i else i+1

-- The kernel computes field zero of string and byte-array literals.
-- Compare that field only when eta holds and all later fields are proofs.
def literalLayout (env : Decls) (name ctor : Name) (fields : Nat) : Bool := Id.run do
  let some (.inductInfo i) := env.find? name | return false
  let some (.ctorInfo c) := env.find? ctor | return false
  return i.hasEta && c.induct == name && i.ctors == [ctor] && c.numParams == 0 &&
    c.numFields == fields && dataFields env ctor fields == 1

-- Compare fully evaluated data only. Erased terms have lost their types and
-- universe arguments, so equality of their syntax would not justify K.
set_option backward.match.sparseCases false in
def compareHead (env : Decls) : Value → Value → Option (List Term × List Term)
  | .nat x, .nat y => if x == y then some ([], []) else none
  | .str x, .str y => if x == y then some ([], []) else none
  | .bytes x, .bytes y => if x == y then some ([], []) else none
  | .str text, .ctor c xs =>
    if xs.length == 2 && c == ``String.ofByteArray && literalLayout env ``String c 2 then
      some ([.lit (.byteArrayVal text.toUTF8)], xs.take 1)
    else none
  | .ctor c xs, .str text =>
    if xs.length == 2 && c == ``String.ofByteArray && literalLayout env ``String c 2 then
      some (xs.take 1, [.lit (.byteArrayVal text.toUTF8)])
    else none
  | .bytes bs, .ctor c xs =>
    if xs.length == 1 && c == ``ByteArray.mk && literalLayout env ``ByteArray c 1 then
      some ([.proj ``ByteArray 0 (.lit (.byteArrayVal bs))], xs.take 1)
    else none
  | .ctor c xs, .bytes bs =>
    if xs.length == 1 && c == ``ByteArray.mk && literalLayout env ``ByteArray c 1 then
      some (xs.take 1, [.proj ``ByteArray 0 (.lit (.byteArrayVal bs))])
    else none
  -- Compare representatives by conversion. The quotient relation alone does not suffice.
  | .quot x, .quot y => some ([x], [y])
  | .type n xs, .type m ys => if n == m then some (xs, ys) else none
  | .ctor c xs, .ctor d ys =>
    if c == d && xs.length == ys.length then
      let n := dataFields env c xs.length
      some (xs.take n, ys.take n)
    else none
  | _, _ => none

def sameData (env : Decls) (eval : Eval) : Nat → List Term → List Term → Bool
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
def maxDataChecks := 16777216

-- Adding Quot checks the types of Eq and its sole constructor (kernel/quot.cpp).
-- Also check the constructor name and argument layout used by the shortcut.
def hasEqRec (env : Decls) : Bool := Id.run do
  let some (.quotInfo _) := env.find? ``Quot | return false
  let some (.recInfo r) := env.find? ``Eq.rec | return false
  let [rule] := r.rules | return false
  return r.k && !r.isUnsafe && r.levelParams.length == 2 && r.numParams == 2 &&
    r.numMotives == 1 && r.numMinors == 1 && r.numIndices == 1 && rule.ctor == ``Eq.refl

def Term.isProp (env : Decls) : Term → Nat → Bool
  | .const n _, k => propConst env n k
  | .app f _, k => f.isProp env (k+1)
  | _, _ => false

-- Quot.rec transports along (Quot.lift (Quot.indep f) _ q).1 = q.
-- When q reduces to Quot.mk _ a, both sides reduce to Quot.mk _ a, even
-- for function-valued representatives. Check the equation and both definitions
-- in the supplied environment before using the computation rule.
def hasQuotTransport (env : Decls) : Bool := Id.run do
  let some thm := env.find? ``Quot.liftIndepPr1 | return false
  let eq := thm.type.getForallBodyMaxDepth 6
  unless eq.isAppOfArity ``Eq 3 && eq.appArg! == .bvar 0 do return false
  let lhs := eq.appFn!.appArg!
  unless lhs.isAppOfArity ``PSigma.fst 3 do return false
  let lift := lhs.appArg!
  unless lift.isAppOfArity ``Quot.lift 6 && lift.appArg! == .bvar 0 &&
    (lift.getArg! 3 6).isAppOfArity ``Quot.indep 4 do return false
  let some (.defnInfo fst) := env.find? ``PSigma.fst | return false
  unless fst.safety == .safe && fst.value.getNumHeadLambdas == 3 &&
    fst.value.getLambdaBody == .proj ``PSigma 0 (.bvar 0) do return false
  let some (.defnInfo f) := env.find? ``Quot.indep | return false
  let pair := f.value.getLambdaBody
  unless f.safety == .safe && f.value.getNumHeadLambdas == 5 &&
    pair.isAppOfArity ``PSigma.mk 4 do return false
  let some (.ctorInfo c) := env.find? ``PSigma.mk | return false
  let x := pair.appFn!.appArg!
  return c.induct == ``PSigma && c.numParams == 2 && c.numFields == 2 &&
    x.isAppOfArity ``Quot.mk 3 && x.appArg! == .bvar 0

def isQuot (eval : Eval) (y : Term) : Bool :=
  eval y [] matches some (.quot _)

-- Explicit reflexivity and equality between two proofs of the same proposition
-- need no evaluation of the endpoints.
def eqRec (env : Decls) (eval : Eval) (args : List Term) : Option Value := do
  let ty::x::_::refl::y::pf::extra := args | none
  guard (pf.isAppOfArity ``Eq.refl 2 || ty.isProp env 0 ||
    (pf.isAppOfArity ``Quot.liftIndepPr1 6 && hasQuotTransport env && isQuot eval y) ||
    sameData env eval maxDataChecks [x] [y])
  eval refl extra

-- Unfold the ordinary definition when the argument is a constructed byte array.
def unfoldBytes (env : Decls) (eval : Eval) (name : Name) (args : List Term) :
    Option Value := do
  let some (.defnInfo d) := env.find? name | none
  guard (d.safety == .safe && d.levelParams.isEmpty)
  eval (term d.value) args

def primitive? (env : Decls) (limit : Nat) (n : Name) (arity : Nat) :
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

-- For a structure with eta, the kernel can expand the major to its constructor
-- and project its fields even when the structure lives in Prop.
def canReduceRec (r : RecursorVal) (ind : InductiveVal) (u : Level) : Bool :=
  !r.k && ind.hasLargeElim && (u.isNeverZero || ind.hasEta)

def recursor (env : Decls) (eval : Eval) (r : RecursorVal) (args : List Term) :
    Option Value := do
  let major ← args[r.getMajorIdx]?
  let some (.inductInfo ind) := env.find? r.getMajorInduct | none
  let .sort u := ind.type.getForallBody | none
  guard (canReduceRec r ind u)
  let (ctor, fields) ← unpack ind (← eval major [])
  branch eval r args ctor fields

def proofConstructor? (env : Decls) (type : Expr) (numArgs : Nat) : Option ConstructorVal := do
  guard (type.getNumHeadForalls == numArgs)
  let result := type.getForallBody
  let .const name _ := result.getAppFn | none
  let some (.inductInfo ind) := env.find? name | none
  guard (ind.hasEta && result.getAppNumArgs == ind.numParams)
  let [ctor] := ind.ctors | none
  let some (.ctorInfo c) := env.find? ctor | none
  return c

def constant (env : Decls) (limit : Nat) (eval : Eval) (n : Name) (arity : Nat)
    (args : List Term) : Option Value := do
  if let some op := primitive? env limit n arity then return ← op eval args
  let info ← env.find? n
  guard (info.levelParams.length == arity)
  match info with
  | .defnInfo d =>
    guard (d.safety == .safe)
    eval (term d.value) args
  | .thmInfo t =>
    let c ← proofConstructor? env t.type args.length
    return .ctor c.name (List.replicate c.numFields .stuck)
  | .ctorInfo c =>
    guard (args.length == c.numParams + c.numFields)
    return .ctor n (args.drop c.numParams)
  | .inductInfo i =>
    guard (arity == 0 && args.length == i.numParams + i.numIndices)
    return .type (some n) args
  | .recInfo r => recursor env eval r args
  | .quotInfo q =>
    match q.kind, args with
    | .ctor, [_, _, x] => return .quot x
    | .lift, _ :: _ :: _ :: f :: _ :: major :: extra =>
      let .quot x ← eval major [] | none
      eval f (x :: extra)
    | _, _ => none
  | _ => none

def project (env : Decls) (eval : Eval) (s : Name) (i : Nat) (args : List Term) :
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

def step (env : Decls) (limit : Nat) (eval : Eval) (e : Term) (args : List Term) :
    Option Value :=
  match e with
  | .app f x => eval f (x :: args)
  | .lam b => match args with
    | x :: xs => eval (subst b x) xs
    | [] => none
  | .letE a b => eval (subst b a) args
  | .pi dep a b =>
    if dep || !args.isEmpty then none else some (.type none [a, subst b .stuck])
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

def eval (env : Decls) (limit : Nat) : Nat → Eval
  | 0 => fun _ _ => none
  | fuel+1 => step env limit (eval env limit fuel)

def observe : Option Value → LBool
  | some (.ctor ``Bool.true []) => .true
  | some (.ctor ``Bool.false []) => .false
  | _ => .undef

/-- Evaluate by direct substitution with a recursion depth bound. -/
public def evalBool (env : Decls) (e : Expr) (fuel : Nat)
    (maxBytes := 134217728) : LBool :=
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then .undef
  else observe (eval env maxBytes fuel (term e) [])

end Spec
end Lean.Kernel.VM
