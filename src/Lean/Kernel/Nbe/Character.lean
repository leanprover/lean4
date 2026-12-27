/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Spec

/-!
Derive character operations on the numeric field of a character. The
checks use the declarations in the current environment.
-/

namespace Lean.Kernel.Nbe.Machine.Character
open Derive

def input : Pattern := .app (.const ``Char.ofNat 0) (.hole 0)
def inc : Pattern := .app (.const ``Nat.succ 0) (.hole 0)
def valid (p : Pattern) : Case := [⟨.op ``Nat.ble [inc,p], ``Bool.true, []⟩]

-- Below the surrogate range, Char.ofNat stores its argument unchanged.
def checkOfNat (ctx : Context) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes
  let some (.test ``Nat.ble [x,y]) := eval [] input | return false
  let g := eval (valid y)
  let some (.ctor ``Char.mk [u,pf]) := g input | return false
  let some (.ctor ``UInt32.ofBitVec [b]) := g u | return false
  let some (.ctor ``BitVec.ofFin [f]) := g b | return false
  let some (.ctor ``Fin.mk [v,h]) := g f | return false
  return decide (x = inc) && decide (eval [] y = some (.num 55296)) &&
    decide (g v = some (.call 0 [])) && u.bounded 0 && b.bounded 0 &&
    f.bounded 0 && v.bounded 0 && h.bounded 0 && pf.bounded 0

def pack (n : Number) : Action :=
  let f := Closure.record ``Fin.mk [.known n,Builtin.dead]
  let b := Closure.record ``BitVec.ofFin [f]
  .done (.ctor ``Char.mk [.record ``UInt32.ofBitVec [b],Builtin.dead])

def ofNat (ctx : Context) (checked : Bool) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [x] => operand ctx checked x fun n =>
    if n.val < 55296 && numBytes (n.val+1) ≤ ctx.maxBytes then pack n else slow args
  | _ => slow args

def bits (p : Pattern) : Pattern := .proj ``Fin 0 (.proj ``BitVec 0 (.proj ``UInt32 0 (.proj ``Char 0 p)))

def fieldOK (ctx : Context) (name type : Name) : Bool :=
  match ctx.env.find? name with
  | some (.ctorInfo info) => info.induct == type
  | _ => false

def checkLiteral (ctx : Context) : Bool :=
  let g := run ctx.env ctx.maxBytes
  match g [] input with
  | some (.test ``Nat.ble [_,y]) =>
    decide (g [] y = some (.num 55296)) && decide (g (valid y) (bits input) = some (.call 0 []))
  | _ => false

def literal? (ctx : Context) : Closure → Option Nat
  | .mk (.app (.const ``Char.ofNat []) (.lit (.natVal n))) _
  | .thunk _ (.app (.const ``Char.ofNat []) (.lit (.natVal n))) _ =>
    if n < 55296 && ctx.maxBytes ≥ 8 then some n else none
  | _ => none

def fieldsOK (ctx : Context) : Bool :=
  fieldOK ctx ``Char.mk ``Char && fieldOK ctx ``UInt32.ofBitVec ``UInt32 &&
  fieldOK ctx ``BitVec.ofFin ``BitVec && fieldOK ctx ``Fin.mk ``Fin && checkLiteral ctx

@[inline] def field (name c : Name) (xs : Args) (k : Closure → Action) : Action :=
  match xs with
  | y::_ => if c == name then k y else .stuck
  | _ => .stuck

@[inline] def first (name : Name) (x : Closure) (k : Closure → Action) : Action :=
  match x with
  | .record c xs => field name c xs k
  | _ => .force x fun
    | .ctor c xs => field name c xs k
    | _ => .stuck

def read (ctx : Context) (x : Closure) (k : Number → Action) : Action :=
  if let some n := literal? ctx x then k (.lit n) else
  first ``Char.mk x fun u =>
    first ``UInt32.ofBitVec u fun b =>
      first ``BitVec.ofFin b fun f =>
        first ``Fin.mk f fun v =>
          match v with
          | .known n => k n
          | _ => forceNat ctx v k

def checkToNat (ctx : Context) : Bool :=
  decide (run ctx.env ctx.maxBytes [] (.app (.const ``Char.toNat 0) (.hole 0)) = some (.jump (bits (.hole 0))))

def toNat (ctx : Context) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [x] => read ctx x fun n => .done (.nat n)
  | _ => slow args

-- The caller must yield to the machine periodically when traversing a materialized list.
def readList (xs : Closure) (k : Value → Action) : Action :=
  match xs with
  | .nil => k (.ctor ``List.nil [])
  | .cell h t => k (.ctor ``List.cons [h,t])
  | _ => forceList xs k

def compare (ctx : Context) (x y : Closure) (k : Bool → Action) : Action :=
  read ctx x fun a => read ctx y fun b => k (a.val == b.val)

def eqTest (ctx : Context) (p : Pattern) : Bool :=
  let eval := run ctx.env ctx.maxBytes []
  match eval p with
  | some (.op ``Nat.beq [l,r]) =>
    decide (eval l = some (.jump (bits (.hole 0)))) &&
    decide (eval r = some (.jump (bits (.hole 1))))
  | _ => false

def eq : Pattern := .app (.app (.const ``instDecidableEqChar 0) (.hole 0)) (.hole 1)

def checkEq (ctx : Context) : Bool :=
  match run ctx.env ctx.maxBytes [] eq with
  | some (.ctor ``Decidable.intro [b,pf]) => eqTest ctx b && b.bounded 0 && pf.bounded 0
  | _ => false

-- The field need only reduce to this constructor. It need not be a literal.
def decision (b : Bool) : Action :=
  .done (.ctor ``Decidable.intro [.record (DecideList.boolName b) [],Builtin.dead])

def decEq (ctx : Context) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [x,y] => compare ctx x y decision
  | _ => slow args

def inst : Pattern :=
  .app (.app (.const `Std.PreorderPackage.toBEq 1) (.hole 4))
    (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage 1) (.hole 5))
      (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage 1) (.hole 6))
        (.const `Char.instLinearOrderPackage 0)))

def checkBEq (ctx : Context) : Bool :=
  eqTest ctx (.app (.app (.app (.app (.const ``BEq.beq 1) (.hole 2)) inst) (.hole 0)) (.hole 1))

def standard : Expr → Bool
  | .app (.app (.const `Std.PreorderPackage.toBEq [_]) _)
      (.app (.app (.const `Std.LinearPreorderPackage.toPreorderPackage [_]) _)
        (.app (.app (.const `Std.LinearOrderPackage.toLinearPreorderPackage [_]) _)
          (.const `Char.instLinearOrderPackage []))) => true
  | _ => false

def accepts : Closure → Bool
  | .mk e _ | .thunk _ e _ => standard e
  | _ => false

def beq (ctx : Context) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,inst,x,y] => if accepts inst then compare ctx x y bool else slow args
  | _ => slow args

namespace Prefix
open Derive.Equal

def input : Pattern :=
  .app (.app (.app (.app (.const ``List.isPrefixOf 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)

def step (ctx : Context) (p t : Pattern) : Bool :=
  let eval := run ctx.env ctx.maxBytes
  decide (eval [leftNil] p = some (.ctor ``Bool.true [])) &&
  decide (eval [leftCons,rightNil] p = some (.ctor ``Bool.false [])) &&
  decide (eval (both false) p = some (.ctor ``Bool.false [])) &&
  decide (eval (both true) p = some (.jump t))

def check (ctx : Context) : Bool :=
  match run ctx.env ctx.maxBytes (both true) input with
  | some (.jump t) =>
    let body := t.replace rename
    let tail := body.replace update
    step ctx input tail && step ctx body tail &&
      decide (run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
  | _ => false

def loop (ctx : Context) (k : Bool → Action) : Nat → Closure → Closure → Action
  | 0,_,_ => .stuck
  | n+1,xs,ys => forceList xs fun
    | .ctor ``List.nil [] => k true
    | .ctor ``List.cons [a,as] => forceList ys fun
      | .ctor ``List.nil [] => k false
      | .ctor ``List.cons [b,bs] =>
        Character.compare ctx a b fun e => if e then loop ctx k n as bs else k false
      | _ => .stuck
    | _ => .stuck

def apply (ctx : Context) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,inst,xs,ys] => if Character.accepts inst then loop ctx bool 10000000 xs ys else slow args
  | _ => slow args
end Prefix

def ground (ctx : Context) (p : Pattern) : Option Nat := do
  let (.num n,_) ← reduce ctx.env ctx.maxBytes [] true 256 ⟨2048,[]⟩ p [] | none
  return n

namespace Predicate

def arg (ctx : Context) (p : Pattern) : Option (Nat → Nat) :=
  match run ctx.env ctx.maxBytes [] p with
  | some (.num n) => some fun _ => n
  | some (.jump e) => if e = bits (.hole 0) then some id else none
  | some (.test ..) => (ground ctx p).map fun n _ => n
  | _ => none

def cmp (ctx : Context) (s : Name) (a b : Pattern) : Option (Nat → Bool) := do
  let l ← arg ctx a
  let r ← arg ctx b
  if s == ``Nat.ble then return fun n => l n ≤ r n
  if s == ``Nat.beq then return fun n => l n == r n
  none

def branch (cs : Case) (s : Name) (a b : Pattern) (v : Bool) : Case :=
  ⟨.op s [a,b],DecideList.boolName v,[]⟩ :: cs

-- Split on a comparison only when both branches can be compiled.
def derive (ctx : Context) (p : Pattern) : Nat → Case → Option (Nat → Bool)
  | 0,_ => none
  | k+1,cs =>
    match run ctx.env ctx.maxBytes cs p with
    | some (.ctor ``Bool.true []) => some fun _ => true
    | some (.ctor ``Bool.false []) => some fun _ => false
    | some (.op s [a,b]) => cmp ctx s a b
    | some (.test s [a,b]) => do
      let g ← cmp ctx s a b
      let yes ← derive ctx p k (branch cs s a b true)
      let no ← derive ctx p k (branch cs s a b false)
      return fun n => if g n then yes n else no n
    | _ => none

def eligible (ctx : Context) (name : Name) (binary : Bool) : Bool :=
  match ctx.env.find? name with
  | some (.defnInfo d) =>
    match binary, d.type with
    | false, .forallE _ (.const ``Char _) (.const ``Bool _) _ => true
    | true, .forallE _ (.app (.const ``Option _) (.const ``Char _))
        (.forallE _ (.const ``Char _) (.const ``Bool _) _) _ => true
    | _,_ => false
  | _ => false

def apply (ctx : Context) (binary : Bool) (f : Nat → Bool) (slow : Args → Action) (args : Args) : Action :=
  match binary,args with
  | false,[x] | true,[_,x] => read ctx x fun n => bool (f n.val)
  | _,_ => slow args

end Predicate

namespace Boolean

def condition : Pattern :=
  .app (.app (.const ``instDecidableEqBool 0) (.hole 0)) (.const ``Bool.true 0)

def test : Pattern := .app (.app (.const ``Decidable.decide 0) (.hole 1)) condition

def select : Pattern :=
  .app (.app (.app (.app (.app (.const ``ite 1) (.hole 1)) (.hole 2)) condition) (.hole 3)) (.hole 4)

def guard? : Closure → Option Closure
  | .mk (.app (.app (.const ``instDecidableEqBool []) x) (.const ``Bool.true [])) ls
  | .thunk _ (.app (.app (.const ``instDecidableEqBool []) x) (.const ``Bool.true [])) ls =>
    some (close x ls)
  | _ => none

def forward (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,inst] =>
    match guard? inst with
    | some x => applyClosure x []
    | _ => slow args
  | _ => slow args

def given (b : Bool) : Case := [⟨.call 0 [],DecideList.boolName b,[]⟩]

def checkSelect (ctx : Context) : Bool :=
  let g := run ctx.env ctx.maxBytes
  decide (g (given true) select = some (.call 3 [])) &&
  decide (g (given false) select = some (.call 4 []))

@[inline] def force (x : Closure) (k : Bool → Action) : Action :=
  .force x fun
    | .ctor ``Bool.true [] => k true
    | .ctor ``Bool.false [] => k false
    | _ => .stuck

def checkPrefix (ctx : Context) : Bool :=
  fieldsOK ctx && checkBEq ctx && Prefix.check ctx

def testGuard (ctx : Context) (ok : Thunk Bool) (x : Closure) (k : Bool → Action) : Action :=
  match x with
  | .mk (.app (.app (.app (.app (.const ``List.isPrefixOf [_]) _) inst) l) r) ls =>
    if ok.get && standard inst then Prefix.loop ctx k 10000000 (close l ls) (close r ls)
    else force x k
  | _ => force x k

def choose (ctx : Context) (ok : Thunk Bool) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,_,inst,x,y] =>
    match guard? inst with
    | some u => testGuard ctx ok u fun b => applyClosure (if b then x else y) []
    | none => slow args
  | _ => slow args

def check (ctx : Context) (name : Name) (b : Bool) : Bool :=
  let g := run ctx.env ctx.maxBytes
  let p := Pattern.app (.app (.const name 0) (.hole 0)) (.hole 1)
  decide (g (given b) p = some (.ctor (DecideList.boolName b) [])) &&
  decide (g (given (!b)) p = some (.call 1 []))

def short (b : Bool) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [x,y] => force x fun v => if v == b then bool b else applyClosure y []
  | _ => slow args

-- Consume the selected operand directly. The other branch stays unevaluated.
def guardedExpr (ctx : Context) (checked : Bool) (ok : Thunk Bool) (e : Expr)
    (ls : Array Closure) (slow : Unit → Action) (k : Number → Action) : Action :=
  match e with
  | .app (.app (.app (.app (.app (.const ``ite [_]) _) _)
      (.app (.app (.const ``instDecidableEqBool []) a) (.const ``Bool.true []))) x) y =>
    testGuard ctx ok (close a ls) fun b => operand ctx checked (close (if b then x else y) ls) k
  | _ => slow ()

def guardedNumber (ctx : Context) (checked : Bool) (ok : Thunk Bool) (x : Closure)
    (k : Number → Action) : Action :=
  match x with
  | .thunk _ (.mdata _ e) ls | .mk (.mdata _ e) ls
  | .thunk _ e ls | .mk e ls => guardedExpr ctx checked ok e ls (fun _ => operand ctx checked x k) k
  | _ => operand ctx checked x k

end Boolean

namespace Predicate

-- Compile both operands once. Splitting on every comparison duplicates the
-- remaining predicate at each leaf of the decision tree.
def compose (ctx : Context) : Nat → Pattern → Option (Nat → Bool)
  | 0,_ => none
  | n+1,p =>
    match reduceWith true ctx.env ctx.maxBytes [] false 256 ⟨256,[]⟩ p [] with
    | some (.apply s 0 [x,y],_) => do
      let b := s == ``Bool.or
      guard (x.bounded 0 && y.bounded 0 && Boolean.check ctx s b)
      let l ← compose ctx n x
      let r ← compose ctx n y
      return fun i => if l i == b then b else r i
    | _ => derive ctx p 5 []

def start (s : Name) (binary : Bool) : Pattern :=
  if binary then .app (.app (.const s 0) (.hole 1)) (.hole 0)
  else .app (.const s 0) (.hole 0)

end Predicate

namespace Maximum

def input : Pattern :=
  .app (.app (.app (.app (.const ``Max.max 1) (.hole 0)) (.const ``Nat.instMax 0)) (.hole 1)) (.hole 2)

def test (b : Bool) : Case := [⟨.op ``Nat.ble [.hole 1,.hole 2],DecideList.boolName b,[]⟩]

def check (ctx : Context) : Bool :=
  let g := run ctx.env ctx.maxBytes
  decide (g (test true) input = some (.call 2 [])) &&
  decide (g (test false) input = some (.call 1 []))

def apply (ctx : Context) (checked : Bool) (ok : Thunk Bool) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,inst,x,y] =>
    if baseInstance ``Nat.instMax inst then
      operand ctx checked x fun a => Boolean.guardedNumber ctx checked ok y fun b =>
        .done (.nat (if a.val ≤ b.val then b else a))
    else slow args
  | _ => slow args

end Maximum

namespace ByteLiteral

def input : Pattern :=
  .app (.const ``UInt8.toNat 0) (.app (.app (.app (.const ``OfNat.ofNat 1) (.hole 0)) (.hole 1))
    (.app (.const ``UInt8.instOfNat 0) (.hole 3)))

def apply (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [.mk (.app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``UInt8.instOfNat []) (.lit (.natVal n)))) _]
  | [.thunk _ (.app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``UInt8.instOfNat []) (.lit (.natVal n)))) _] =>
    .done (.nat (.lit (n % 256)))
  | _ => slow args

end ByteLiteral

namespace ByteLiteral

def num? : Closure → Option Nat
  | .mk (.app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``UInt8.instOfNat []) (.lit (.natVal n)))) _
  | .thunk _ (.app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``UInt8.instOfNat []) (.lit (.natVal n)))) _ =>
    some n
  | _ => none

def byte (i : Nat) : Pattern :=
  .app (.app (.app (.const ``OfNat.ofNat 1) (.hole i)) (.hole (i+1)))
    (.app (.const ``UInt8.instOfNat 0) (.hole (i+2)))

def lt : Pattern := .app (.app (.const ``UInt8.decLt 0) (byte 0)) (byte 3)

def checkLt (ctx : Context) : Bool := Id.run do
  let g := run ctx.env ctx.maxBytes []
  let some (.ctor ``Decidable.intro [b,pf]) := g lt | return false
  let some (.op ``Nat.ble [l,r]) := g b | return false
  let some (.op ``Nat.succ [x]) := g l | return false
  return b.bounded 0 && pf.bounded 0 && ByteData.byte ctx x 2 && ByteData.byte ctx r 5 && 8 ≤ ctx.maxBytes

def less (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [x,y] =>
    match num? x, num? y with
    | some a, some b => decision (a % 256 < b % 256)
    | _,_ => slow args
  | _ => slow args

end ByteLiteral

def checkDecision (ctx : Context) : Bool :=
  fieldsOK ctx && eqTest ctx (.app (.app (.const ``Decidable.decide 0) (.hole 2)) eq)

def direct (ctx : Context) (ok : Thunk Bool) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_, .mk (.app (.app (.const ``instDecidableEqChar []) x) y) ls]
  | [_, .thunk _ (.app (.app (.const ``instDecidableEqChar []) x) y) ls] =>
    if ok.get then compare ctx (close x ls) (close y ls) bool else slow args
  | _ => slow args

namespace Maximum

structure Plan where
  body : Expr
  locals : Array Closure

def plan? : Closure → Option Plan
  | .mk (.lam _ _ (.lam _ _ (.app (.app (.app (.app (.const ``Max.max [_]) _)
      (.const ``Nat.instMax [])) (.bvar 1)) e) _) _) ls
  | .thunk _ (.lam _ _ (.lam _ _ (.app (.app (.app (.app (.const ``Max.max [_]) _)
      (.const ``Nat.instMax [])) (.bvar 1)) e) _) _) ls => some ⟨e,ls⟩
  | _ => none

-- Evaluate the strict accumulator before moving on to the next element.
def fold (ctx : Context) (lit : Bool) (ok : Thunk Bool) (p : Plan) : Nat → Number → Closure → Action
  | 0,_,_ => .stuck
  | n+1,m,xs => forceList xs fun
    | .ctor ``List.nil [] => .done (.nat m)
    | .ctor ``List.cons [h,t] =>
      let y := Closure.mk p.body ((p.locals.push (.known m)).push h)
      Boolean.guardedNumber ctx lit ok y fun v =>
        fold ctx lit ok p n (if m.val ≤ v.val then v else m) t
    | _ => .stuck

structure Checks where
  lit : Bool
  enabled : Thunk Bool
  chars : Thunk Bool

def checks (ctx : Context) : Checks :=
  ⟨checkedNatLiteral ctx, Thunk.mk fun _ => check ctx && Boolean.checkSelect ctx,
    Thunk.mk fun _ => Boolean.checkPrefix ctx⟩

def start (ctx : Context) (ok : Checks) (op : Loop) (slow : Args → Action) (args : Args) : Action :=
  match op,args with
  | .foldl,[_,_,f,z,xs] =>
    if let some p := plan? f then
      if ok.enabled.get then operand ctx ok.lit z fun m => fold ctx ok.lit ok.chars p 10000000 m xs
      else slow args
    else slow args
  | _,_ => slow args

end Maximum

abbrev Shortcut := (Args → Action) → Args → Action

def compile? (ctx : Context) (name : Name) (arity : Nat) : Option Shortcut :=
  if name == ``Char.ofNat && arity == 0 && checkOfNat ctx then some (ofNat ctx (checkedNatLiteral ctx))
  else if name == ``Char.toNat && arity == 0 && fieldsOK ctx && checkToNat ctx then some (toNat ctx)
  else if name == ``instDecidableEqChar && arity == 0 && fieldsOK ctx && checkEq ctx then some (decEq ctx)
  else if name == ``BEq.beq && arity == 1 && fieldsOK ctx && checkBEq ctx then some (beq ctx)
  else if name == ``List.isPrefixOf && arity == 1 && fieldsOK ctx && checkBEq ctx && Prefix.check ctx then
    some (Prefix.apply ctx)
  else if name == ``ite && arity == 1 && Boolean.checkSelect ctx then
    some (Boolean.choose ctx (Thunk.mk fun _ => Boolean.checkPrefix ctx))
  else if arity == 0 && (name == ``Bool.or || name == ``Bool.and) &&
      Boolean.check ctx name (name == ``Bool.or) then some (Boolean.short (name == ``Bool.or))
  else if name == ``Max.max && arity == 1 && Maximum.check ctx && Boolean.checkSelect ctx then
    some (Maximum.apply ctx (checkedNatLiteral ctx) (Thunk.mk fun _ => Boolean.checkPrefix ctx))
  else if name == ``UInt8.toNat && arity == 0 && ByteData.byte ctx ByteLiteral.input 3 then some ByteLiteral.apply
  else if name == ``UInt8.decLt && arity == 0 && ByteLiteral.checkLt ctx then some ByteLiteral.less
  else if arity == 0 && Predicate.eligible ctx name false && fieldsOK ctx then
    (Predicate.compose ctx 8 (Predicate.start name false)).map (Predicate.apply ctx false)
  else if arity == 0 && Predicate.eligible ctx name true && fieldsOK ctx then
    (Predicate.compose ctx 8 (Predicate.start name true)).map (Predicate.apply ctx true)
  else none

end Lean.Kernel.Nbe.Machine.Character
