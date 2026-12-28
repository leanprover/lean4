/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Reduction
import all Lean.Kernel.Nbe.ByteEq
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.Stream
import all Lean.Kernel.Nbe.Materialize
import all Lean.Kernel.Nbe.ByteFold
import all Lean.Kernel.Nbe.Formula
public import Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Numeric
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Plan
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Derive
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

@[inline] def ordinaryWith (specialize : Bool) (ctx : Context) (n : Name) (arity : Nat)
    (args : Args) : Action :=
  match primitive? ctx n arity specialize with
  | some op => op args
  | none => Id.run do
    let some info := ctx.env.find? n | return .stuck
    if info.levelParams.length != arity then return .stuck
    match info with
    | .defnInfo d =>
      if d.safety != .safe then return .stuck
      unless specialize do return .eval (.mk d.value #[]) args
      match Builtin.compile? ctx d.value with
      | some code => return code.run d.value args
      | none =>
        match Formula.compile? ctx d.value with
        | some plan => return plan.run ctx d.value args
        | none => return .eval (.mk d.value #[]) args
    | .thmInfo t =>
      let some c := Spec.proofConstructor? ctx.env t.type args.length | return .stuck
      return .done (.ctor c.name (List.replicate c.numFields (.mk (.sort .zero) #[])))
    | .ctorInfo c =>
      if args.length != c.numParams + c.numFields then return .stuck
      return .done (.ctor n (args.drop c.numParams))
    | .inductInfo i =>
      if arity == 0 && args.length == i.numParams + i.numIndices then return .done (.type (some n) args)
      else return .stuck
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

def ordinary (ctx : Context) (n : Name) (arity : Nat) (args : Args) : Action :=
  ordinaryWith true ctx n arity args

def foldHead : Expr := .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)

def predicateResult (op : Derive.Loop) (h tail : Closure) (b : Bool) : Action :=
  match op, b with
  | .all, false | .any, true => bool b
  | .filter, true => .delay tail fun y => .done (.ctor ``List.cons [h,y])
  | _, _ => .delay tail fun y => .eval y []

-- Only a constant result is independent of every captured variable and field.
def selectTag (s : Builtin.Switch) (e : Expr) : Option Name := do
  let .input 0 := s.major | none
  let .const name us := e.getAppFn | none
  let some ⟨_,_,code,some (arity,total)⟩ :=
    s.rules.get? Builtin.Branch.name name | none
  let some (.leaf (.ctor n [])) := code.get | none
  if arity != us.length || total != e.getAppNumArgs then none else some n

def specializeTest (ctx : Context) (fn : Closure) : Closure :=
  match fn with
  | .mk e _ | .thunk _ e _ =>
    match Builtin.derive (Builtin.subplan ctx 1) 0 32 ctx 128 (.node e []) [.input 0] with
    | some s => .selector fn (selectTag s)
    | none => fn
  | _ => fn

-- Keep the argument separate so callKey can share a partial application
-- even when substituting the argument would exceed the fixed key size.
def testBody (b : Expr) (ls : Array Closure) (k : Value → Action) : Action :=
  if let .app f (.bvar _) := b then
    if !f.hasLooseBVars && fitsCallback f then
      .delay (.mk b ls) fun x => .force x k
    else .force (.mk b ls) k
  else .force (.mk b ls) k

def testLambda (fn h : Closure) (k : Value → Action) : Action :=
  let fallback := fun _ : Unit => Action.force (.mk mapHead #[fn,h]) k
  match fn with
  | .mk (.lam _ _ b _) ls | .thunk _ (.lam _ _ b _) ls =>
    if fitsCallback b then fallback () else testBody b (ls.push h) k
  | .mk e _ | .thunk _ e _ =>
    if e.isApp && small 6 e then testBody (.app e (.bvar 0)) #[h] k else fallback ()
  | _ => fallback ()

def testTag (f h : Closure) (k : Value → Action) : Action :=
  let fallback := fun (fn : Closure) => testLambda fn h k
  match f with
  | .selector fn test =>
    match h with
    | .mk e _ | .thunk _ e _ =>
      match test e with
      | some n => k (.ctor n [])
      | none => fallback fn
    | _ => fallback fn
  | _ => fallback f

-- Keep predicate continuations out of the allocation path for the other loops.
@[noinline] def testBool (op : Derive.Loop) (f h tail : Closure) : Action :=
  testLambda f h fun
    | .ctor ``Bool.true [] => predicateResult op h tail true
    | .ctor ``Bool.false [] => predicateResult op h tail false
    | _ => .stuck

@[noinline] def testFilterMap (f h tail : Closure) : Action :=
  testTag f h fun
    | .ctor ``Option.none [] => .delay tail fun y => .eval y []
    | .ctor ``Option.some [a] => .delay tail fun y => .done (.ctor ``List.cons [a,y])
    | _ => .stuck

def loopStep (ctx : Context) (op : Derive.Loop) (f z : Closure) : Value → Action
  | .ctor ``List.nil [] =>
    match op with
    | .all => bool true
    | .any => bool false
    | .map | .filterMap | .take | .drop | .filter | .flatten => .done (.ctor ``List.nil [])
    | .append | .foldr | .foldl => applyClosure z []
    | .length => numeral ctx 0
  | .ctor ``List.cons [h,t] =>
    let tail := Closure.loop 0 op f z t
    match op with
    | .append | .take => .delay tail fun y => .done (.ctor ``List.cons [h,y])
    | .drop => .delay tail fun y => .eval y []
    | .map => bindArg (.mk mapHead #[f,h]) fun x =>
      .delay tail fun y => .done (.ctor ``List.cons [x,y])
    | .foldr => .delay tail fun y => applyClosure f [h,y]
    | .foldl => bindArg (.mk foldHead #[f,z,h]) fun acc =>
      .delay (.loop 0 .foldl f acc t) fun y => .eval y []
    | .filterMap => testFilterMap f h tail
    | .all | .any | .filter => testBool op f h tail
    | .flatten => .delay tail fun y => .eval (.mk (.const ``List.append [.zero]) #[]) [f,h,y]
    | .length => .delay tail fun y => .force y fun
      | .nat n => result ctx n.succ
      | _ => .stuck
  | _ => .stuck

def lookupLoop : Nat → Nat → Closure → Action
  | 0, _, _ => .stuck
  | fuel+1, i, xs => forceList xs fun
    | .ctor ``List.nil [] => .done (.ctor ``Option.none [])
    | .ctor ``List.cons [h,t] =>
      if i == 0 then .done (.ctor ``Option.some [h])
      else if fuel % 32 == 0 then .delay (.nat (.lit 0)) fun _ => lookupLoop fuel (i-1) t
      else lookupLoop fuel (i-1) t
    | _ => .stuck

def indexList (ctx : Context) : Args → Action
  | [_,xs,i] => forceNat ctx i fun n =>
    if n.fits ctx.maxBytes then lookupLoop 100000000 n.val xs else .stuck
  | _ => .stuck

-- Keep the right operands of nested appends on a shared stack. Suspend
-- occasionally even when an entire path can be read without forcing a thunk.
def cursor : Nat → Closure → List Closure → (Value → Action) → Action
  | 0, x, zs, k => .force (.cursor x zs) k
  | n+1, .loop _ .append _ z xs, zs, k => cursor n xs (z::zs) k
  | _+1, xs, [], k => forceList xs k
  | n+1, xs, z::zs, k => forceList xs fun
    | .ctor ``List.nil [] => cursor n z zs k
    | .ctor ``List.cons [h,t] =>
      .delay (.nat (.lit 0)) fun _ => k (.ctor ``List.cons [h,.cursor t (z::zs)])
    | _ => .stuck

def stream (xs : Closure) (k : Value → Action) : Action :=
  match xs with
  | .loop _ .append _ z xs => cursor 256 xs [z] k
  | .cursor x zs => cursor 256 x zs k
  | _ => forceList xs k

def listIHStep (f xs : Closure) (k : Closure → Closure → Action) : Action :=
  forceList xs fun
  | .ctor ``List.nil [] => k .nil (.mk (.const ``PUnit.unit [.zero]) #[])
  | .ctor ``List.cons [h,t] => .delay (.listIH 0 f t) fun ih => k (.cell h t) ih
  | _ => .stuck

def listIHHead : Expr := .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)

def listIHValue (f xs : Closure) : Action :=
  listIHStep f xs fun cell ih =>
    bindArg (.mk listIHHead #[f,cell,ih]) fun v => .done (.ctor ``PProd.mk [v,ih])

def listRec : Args → Action
  | [_,_,xs,f] => listIHValue f xs
  | _ => .stuck

def treeStep (s : Derive.TreeRec) (f t : Closure) (k : Closure → Closure → Action) : Action :=
  .force t fun
  | .ctor name [] =>
    if name == s.tip then k (.record name []) (.mk (.const ``PUnit.unit [.zero]) #[])
    else .stuck
  | .ctor name [sz,key,v,l,r] =>
    if name == s.node then
      .delay (.treeIH 0 s f l) fun left =>
      .delay (.treeIH 0 s f r) fun right =>
        k (.record name [sz,key,v,l,r]) (.record ``PProd.mk [left,right])
    else .stuck
  | _ => .stuck

def treeValue (s : Derive.TreeRec) (f t : Closure) : Action :=
  treeStep s f t fun cell ih =>
    bindArg (.mk listIHHead #[f,cell,ih]) fun v => .done (.ctor ``PProd.mk [v,ih])

def treeRec (s : Derive.TreeRec) : Args → Action
  | [_,_,_,t,f] => treeValue s f t
  | _ => .stuck

def againCons (h t : Closure) : Closure :=
  .mk (mkApp3 (mkConst ``List.cons [.zero]) (.bvar 2) (.bvar 1) (.bvar 0)) #[Builtin.dead,h,t]

def mergeKey (pairs : Bool) (x : Closure) : Closure :=
  if pairs then .mk (.proj ``Prod 0 (.bvar 0)) #[x] else x

def mergeStep (ctx : Context) (pairs : Bool) (fuel : Nat) (xs ys : Closure) : Action :=
  match fuel with
  | 0 => .eval (.mk (.const ``List.append [.zero]) #[]) [Builtin.dead,xs,ys]
  | n+1 =>
    if numBytes (n+1) > ctx.maxBytes then .stuck else
    forceList xs fun
    | .ctor ``List.nil [] => applyClosure ys []
    | .ctor ``List.cons [x,xt] => forceList ys fun
      | .ctor ``List.nil [] => .done (.ctor ``List.cons [x,xt])
      | .ctor ``List.cons [y,yt] =>
        forceNat ctx (mergeKey pairs x) fun a =>
        forceNat ctx (mergeKey pairs y) fun b =>
          if a.ble b then
            .delay (.merge 0 pairs n xt (againCons y yt)) fun t => .done (.ctor ``List.cons [x,t])
          else
            .delay (.merge 0 pairs n (againCons x xt) yt) fun t => .done (.ctor ``List.cons [y,t])
      | _ => .stuck
    | _ => .stuck

def merge (ctx : Context) (pairs : Bool) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [n,xs,ys] => forceNat ctx n fun fuel => mergeStep ctx pairs fuel.val xs ys
  | _ => slow args

-- Decorate once, then use the same split points, comparison and recursion
-- depth as the checked program. Keep the original elements for the result.
namespace Sorted

abbrev Item := Nat × Closure

def mergeRev : Nat → List Item → List Item → List Item → List Item
  | 0, xs, ys, acc => acc.reverse ++ (xs ++ ys)
  | _+1, [], ys, acc => acc.reverse ++ ys
  | _+1, xs, [], acc => acc.reverse ++ xs
  | n+1, a::xs, b::ys, acc =>
    if a.1.ble b.1 then mergeRev n xs (b::ys) (a::acc)
    else mergeRev n (a::xs) ys (b::acc)

def merge (n : Nat) (xs ys : List Item) := mergeRev n xs ys []

def sort : Nat → List Item → List Item
  | 0, xs => xs
  | n+1, xs =>
    let k := xs.length
    if k ≤ 1 then xs else
      merge k (sort n (xs.take (k/2))) (sort n (xs.drop (k/2)))

def pack (xs : List Item) : Closure :=
  xs.reverse.foldl (fun t x => .cell x.2 t) .nil

def collect (ctx : Context) (pairs : Bool) (depth : Nat) :
    Nat → List Item → Closure → Action
  | 0, _, _ => .stuck
  | n+1, acc, xs => forceList xs fun
    | .ctor ``List.nil [] => .eval (pack (sort depth acc.reverse)) []
    | .ctor ``List.cons [h,t] =>
      forceNat ctx (mergeKey pairs h) fun key =>
        let next := (key.val,h)::acc
        if n % 16 == 0 then .delay h fun _ => collect ctx pairs depth n next t
        else collect ctx pairs depth n next t
    | _ => .stuck

def apply (ctx : Context) (pairs : Bool) (fallback : Args → Action) (args : Args) : Action :=
  match args with
  | [n,xs] => forceNat ctx n fun fuel =>
    if fuel.val == 0 then applyClosure xs [] else
    if fuel.val ≤ 64 && 64 ≤ ctx.maxBytes then collect ctx pairs fuel.val 131073 [] xs
    else fallback args
  | _ => fallback args

end Sorted

def decideHead : Expr := .proj ``Decidable 0 mapHead

def decision (b : Bool) : Action :=
  .done (.ctor ``Decidable.intro [.mk (.const (Derive.DecideList.boolName b) []) #[], Builtin.dead])

def decideLoop : Nat → Closure → Closure → Action
  | 0, _, _ => .stuck
  | n+1, f, xs => stream xs fun
    | .ctor ``List.nil [] => decision true
    | .ctor ``List.cons [h,t] =>
      .force (.mk decideHead #[f,h]) fun
        | .ctor ``Bool.true [] => decideLoop n f t
        | .ctor ``Bool.false [] => decision false
        | _ => .stuck
    | _ => .stuck

def decideList (fallback : Args → Action) (args : Args) : Action :=
  match args with
  | [_,_,f,xs] => decideLoop 10000000 f xs
  | _ => fallback args

def accepts (m : Derive.Method) : Closure → Bool
  | .mk (.app (.app (.const n [_]) _) i) ls
  | .thunk _ (.app (.app (.const n [_]) _) i) ls =>
    m.wrapper == n && baseInstance m.base (close i ls)
  | _ => false

namespace ByteData
open Derive

def comparator : Derive.Method := ⟨``instBEqOfDecidableEq, ``instDecidableEqUInt8⟩

def comparison : Pattern :=
  let v := Pattern.app (.const ``UInt8.ofNat 0) (.hole 3)
  let self := Pattern.app (.app (.const comparator.wrapper 1) (.hole 1)) (.const comparator.base 0)
  .app (.app (.app (.app (.const ``BEq.beq 1) (.hole 0)) self) v) v

def reflexive (ctx : Context) : Bool :=
  match run ctx.env ctx.maxBytes [] comparison with
  | some (.op ``Nat.beq [x,y]) => byte ctx x && byte ctx y
  | _ => false

end ByteData

def isByteList : Closure → Bool
  | .byteList .. => true
  | _ => false

def sameBytes (self : Closure) : Closure → Closure → Bool
  | .byteList b i, .byteList c j =>
    i == j && accepts ByteData.comparator self && decide (b = c)
  | _, _ => false

def equalHead : Expr :=
  mkApp4 (.const ``BEq.beq [.zero]) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)

-- A failed first comparison can rule out every subsequent list with the same
-- head. Even the element comparator may be a user-defined instance.
namespace Miss
open Derive

def input : Pattern :=
  .app (.app (.app (.app (.const ``BEq.beq 1) (.hole 0))
    (.app (.app (.const ``List.instBEq 1) (.hole 7)) (.hole 1))) (.hole 2)) (.hole 3)

def mismatch : Case :=
  [⟨.call 2 [], ``List.cons, [.hole 4,.hole 6]⟩,
   ⟨.call 3 [], ``List.cons, [.hole 5,.hole 8]⟩,
   ⟨.apply ``BEq.beq 1 [.hole 7,.hole 1,.hole 4,.hole 5], ``Bool.false, []⟩]

def check (ctx : Context) : Bool :=
  decide (run ctx.env ctx.maxBytes mismatch input = some (.ctor ``Bool.false []))

def text := Pattern.app (.const ``String.toList 0) (.hole 3)

def first : Case :=
  [⟨.jump (.proj ``Array 0 (.proj ``ByteArray 0 (.proj ``String 0 (.hole 3)))),
    ``List.cons, [.hole 5,.hole 6]⟩,
   ⟨.apply ``ByteArray.Internal.parseFirstByte 0 [.hole 5], ``ByteArray.Internal.FirstByte.done, []⟩]

def keepByte (i : Nat) : Pattern := if i == 5 then .hole 5 else .stuck

def onlyByte : Pattern → Bool
  | .pi .. => false
  | .hole i => i == 5
  | .app f x | .letE f x => onlyByte f && onlyByte x
  | .proj _ _ x | .lam x => onlyByte x
  | _ => true

def textHead? (ctx : Context) : Option Pattern :=
  match ctx.env.find? ``Array.mk with
  | some (.ctorInfo info) =>
    if info.induct != ``Array then none else
    match run ctx.env ctx.maxBytes first text with
    | some (.ctor ``List.cons [h,l]) => if onlyByte h && l.bounded 0 then some h else none
    | _ => none
  | _ => none

def unstring : Closure → Option UInt8
  | .mk (.lit (.strVal s)) _ | .thunk _ (.lit (.strVal s)) _ => s.toUTF8[0]?
  | _ => none

def byte? : Closure → Option UInt8
  | .mk (.app f s) ls | .thunk _ (.app f s) ls =>
    if baseInstance ``String.toList (close f ls) then unstring (close s ls) else none
  | _ => none

def first? : Closure → Option Expr
  | .mk (.app (.app (.app (.const ``List.cons [_]) _) h) _) _
  | .thunk _ (.app (.app (.app (.const ``List.cons [_]) _) h) _) _ =>
    if small 6 h then some h else none
  | _ => none

abbrev Reject := Closure → Bool
def never : Reject := fun _ => false

def prepare (ctx : Context) (candidate : Closure) (k : Reject → Action) : Action :=
  if let some e := first? candidate then
    k fun x => match first? x with
      | some f => same e f
      | none => false
  else if let some b := byte? candidate then
    if let some _ := textHead? ctx then
      .force (.mk (.app (.const ``ByteArray.Internal.parseFirstByte []) (.bvar 0)) #[byteHead b]) fun
        | .ctor ``ByteArray.Internal.FirstByte.done [] => k fun x => byte? x == some b
        | _ => k never
    else k never
  else k never

def quoteSmall? : Closure → Option Pattern
  | .thunk _ e _ | .mk e _ => if small 8 e then some (raw [] 0 e) else none
  | _ => none

def byteArg (d : UInt8) : Pattern := .app (.const ``UInt8.ofNat 0) (.lit (.natVal d.toNat))

-- Verify the comparison at the first literal. Only an observed mismatch
-- with a decoded head independent of the tail can reject further inputs.
def direct? (ctx : Context) (inst a h : Closure) : Option UInt8 := do
  let d ← byte? h
  let x ← quoteSmall? a
  let .app _ (.lit _) := x | none
  let i ← quoteSmall? inst
  let t ← textHead? ctx
  guard (t.bounded 0)
  let eval := run ctx.env ctx.maxBytes []
  let byte := byteArg d
  guard (decide (eval (.app (.const ``ByteArray.Internal.parseFirstByte 0) byte) =
    some (.ctor ``ByteArray.Internal.FirstByte.done [])))
  let y := t.replace fun j => if j == 5 then byte else .stuck
  let cmp := Pattern.app (.app (.app (.app (.const ``BEq.beq 1) (.hole 0)) i) x) y
  guard (decide (eval cmp = some (.ctor ``Bool.false [])))
  return d

def inspect (ctx : Context) (el inst needle xs : Closure) (k : Reject → Action) : Action :=
  if !check ctx then k never else
  forceList xs fun
  | .ctor ``List.cons [h,_] =>
    forceList needle fun
    | .ctor ``List.cons [a,_] =>
      if let some d := direct? ctx inst a h then k fun x => byte? x == some d else
      forceList h fun
      | .ctor ``List.cons [b,_] =>
        .force (.mk equalHead #[el,inst,a,b]) fun
          | .ctor ``Bool.false [] => prepare ctx h k
          | _ => k never
      | _ => k never
    | _ => k never
  | _ => k never

def start (ctx : Context) (self needle xs : Closure) (k : Reject → Action) : Action :=
  match self with
  | .thunk _ (.app (.app (.const ``List.instBEq [_]) el) inst) ls
  | .mk (.app (.app (.const ``List.instBEq [_]) el) inst) ls =>
    inspect ctx (close el ls) (close inst ls) needle xs k
  | _ => k never

def test (reject : Reject) (ty self needle h : Closure) (k : Value → Action) : Action :=
  if reject h then .delay (.nat (.lit 0)) fun _ => k (.ctor ``Bool.false [])
  else .force (.mk equalHead #[ty,self,needle,h]) k

end Miss

namespace Text
open Derive

def check (ctx : Context) (name : Name) (arity : Nat) : Bool :=
  arity == 0 && (name == ``instDecidableEqString || name == ``String.decEq) &&
    ByteEq.check ctx name

def apply (fallback : Args → Action) (args : Args) : Action :=
  match args with
  | [x,y] => .force x fun
    | .str a => .force y fun
      | .str b =>
        match ByteEq.compare? a b with
        | some r => decision r
        | none => fallback args
      | _ => fallback args
    | _ => fallback args
  | _ => fallback args

end Text

def charCheck (ctx : Context) : Thunk Bool :=
  Thunk.mk fun _ => Character.fieldsOK ctx && Character.checkBEq ctx

def listTest (ctx : Context) (ok : Thunk Bool) (n : Nat) (self x y : Closure)
    (slow : (Value → Action) → Action) (k : Value → Action) : Action :=
  if Character.accepts self && ok.get && n % 32 != 0 then
    Character.compare ctx x y fun b => k (.ctor (Derive.DecideList.boolName b) [])
  else slow k

def elemLoop (ctx : Context) (ok : Thunk Bool) (reject : Miss.Reject) : Nat → Closure → Closure → Closure → Closure → Action
  | 0, _, _, _, _ => .stuck
  | n+1, ty, self, needle, xs => Character.readList xs fun
    | .ctor ``List.nil [] => bool false
    | .ctor ``List.cons [h,t] =>
      listTest ctx ok n self needle h (Miss.test reject ty self needle h) fun
        | .ctor ``Bool.true [] => bool true
        | .ctor ``Bool.false [] => elemLoop ctx ok reject n ty self needle t
        | _ => .stuck
    | _ => .stuck

def elem (ctx : Context) (ok : Thunk Bool) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [ty, self, needle, xs] => Miss.start ctx self needle xs fun reject =>
    elemLoop ctx ok reject 10000000 ty self needle xs
  | _ => slow args

def equalLoop (ctx : Context) (ok : Thunk Bool) (k : Bool → Action) : Nat → Bool → Closure → Closure → Closure → Closure → Action
  | 0, _, _, _, _, _ => .stuck
  | n+1, packed, ty, self, xs, ys =>
    if packed && sameBytes self xs ys then k true else
    Character.readList xs fun
      | .ctor ``List.nil [] => Character.readList ys fun
        | .ctor ``List.nil [] => k true
        | .ctor ``List.cons [_,_] => k false
        | _ => .stuck
      | .ctor ``List.cons [a,as] => Character.readList ys fun
        | .ctor ``List.nil [] => k false
        | .ctor ``List.cons [b,bs] =>
          listTest ctx ok n self a b (.force (.mk equalHead #[ty,self,a,b])) fun
            | .ctor ``Bool.true [] => equalLoop ctx ok k n (packed && !isByteList xs) ty self as bs
            | .ctor ``Bool.false [] => k false
            | _ => .stuck
        | _ => .stuck
      | _ => .stuck

def equal (ctx : Context) (ok : Thunk Bool) (packed : Bool) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [ty, self, xs, ys] => equalLoop ctx ok bool 10000000 packed ty self xs ys
  | _ => slow args

namespace ListCmp
open Derive

def input (s : Name) : Pattern :=
  let inst := Pattern.app (.app (.const ``List.instBEq 1) (.hole 1)) (.hole 2)
  .app (.app (.app (.app (.const s 1) (.hole 0)) inst) (.hole 10)) (.hole 3)

def target := Head.apply ``List.beq 1 [.hole 1,.hole 2,.hole 10,.hole 3]

def branch (v : Bool) : Case := [⟨target,DecideList.boolName v,[]⟩]

def check (ctx : Context) (s : Name) (u : Nat) : Bool :=
  (s == ``bne || s == ``BEq.beq) && u == 1 &&
  Derive.Equal.check ctx.env ctx.maxBytes ``List.beq 1 &&
  let eval := run ctx.env ctx.maxBytes
  if s == ``bne then
    decide (eval (branch true) (input s) = some (.ctor ``Bool.false [])) &&
    decide (eval (branch false) (input s) = some (.ctor ``Bool.true []))
  else decide (eval [] (input s) = some target)

def unpack : Closure → Option (Closure × Closure)
  | .mk (.app (.app (.const ``List.instBEq [_]) a) b) ls
  | .thunk _ (.app (.app (.const ``List.instBEq [_]) a) b) ls => some (close a ls,close b ls)
  | _ => none

def apply (ctx : Context) (ok : Thunk Bool) (s : Name) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,inst,x,y] =>
    if let some (a,b) := unpack inst then
      equalLoop ctx ok (if s == ``bne then fun v => bool (!v) else bool) 10000000 false a b x y
    else slow args
  | _ => slow args

end ListCmp

def loopBody (ctx : Context) (op : Derive.Loop) (f z xs : Closure) : Action :=
  if op.slice then
    forceNat ctx f fun n =>
      if n.leFrom 1 then
        if n.fits ctx.maxBytes then forceList xs (loopStep ctx op (.nat n.pred) z) else .stuck
      else if op = .drop then applyClosure xs [] else .done (.ctor ``List.nil [])
  else stream xs (loopStep ctx op f z)

def lengthLoop (ctx : Context) : Nat → Nat → Closure → Action
  | 0, _, _ => .stuck
  | n+1, acc, xs => stream xs fun
    | .ctor ``List.nil [] => numeral ctx acc
    | .ctor ``List.cons [_,t] =>
      if n % 16 == 0 then .delay (.nat (.lit acc)) fun _ => lengthLoop ctx n (acc+1) t
      else lengthLoop ctx n (acc+1) t
    | _ => .stuck

def startLoop (ctx : Context) (op : Derive.Loop) (fallback : Args → Action) (args : Args) : Action :=
  match op, args with
  | .append, [_,xs,z] => stream xs (loopStep ctx .append z z)
  | .map, [_,_,f,xs] => stream xs (loopStep ctx .map f f)
  | .filterMap, [_,_,f,xs] => stream xs (loopStep ctx .filterMap (specializeTest ctx f) f)
  | .foldr, [_,_,f,z,xs] => stream xs (loopStep ctx .foldr f z)
  | .foldl, [_,_,f,z,xs] => stream xs (loopStep ctx .foldl f z)
  | .length, [_,xs] => lengthLoop ctx 100000000 0 xs
  | .take, [a,n,xs] => loopBody ctx .take n a xs
  | .drop, [a,n,xs] => loopBody ctx .drop n a xs
  | .all, [_,xs,f] => stream xs (loopStep ctx .all f f)
  | .any, [_,xs,f] => stream xs (loopStep ctx .any f f)
  | .filter, [_,f,xs] => stream xs (loopStep ctx .filter f f)
  | .flatten, [a,xs] => stream xs (loopStep ctx .flatten a a)
  | _, _ => fallback args

structure Method where
  spec : Derive.Method
  op : Args → Action

def method? (ctx : Context) (name : Name) (arity : Nat) : Option Method := do
  guard (arity == 3)
  let m ← Derive.Method.candidate name
  let some (.binary prim) := Derive.run ctx.env ctx.maxBytes [] (m.test name) | none
  let op ← primitive? ctx prim 0
  return ⟨m, op⟩

def Method.run (m : Method) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,_,_,self,x,y] => if accepts m.spec self then m.op [x,y] else slow args
  | _ => slow args

namespace Order

open Derive

def start :=
  Pattern.app (.app (.app (.app (.const ``Ord.compare 1) (.hole 0))
    (.const ``instOrdNat 0)) (.hole 1)) (.hole 2)

def testWith (x y u v : Pattern) (lt eq : Bool) : Case :=
  [⟨.op ``Nat.ble [.app (.const ``Nat.succ 0) x,y],
    if lt then ``Bool.true else ``Bool.false, []⟩,
   ⟨.op ``Nat.beq [u,v], if eq then ``Bool.true else ``Bool.false, []⟩]

def test := testWith (.hole 1) (.hole 2) (.hole 1) (.hole 2)

def wrapped : Pattern :=
  let f := Pattern.app (.app (.const ``Ord.compare 1) (.hole 5)) (.hole 4)
  let self := Pattern.app (.app (.const ``Ord.mk 1) (.hole 3)) f
  .app (.app (.app (.app (.const ``Ord.compare 1) (.hole 0)) self) (.hole 1)) (.hole 2)

def byKey : Pattern :=
  .app (.app (.app (.app (.app (.app (.const ``compareOn 2) (.hole 0)) (.hole 3))
    (.hole 4)) (.hole 5)) (.hole 1)) (.hole 2)

def getter : Pattern :=
  .app (.app (.app (.app (.const ``Ord.compare 1) (.hole 0)) (.hole 6)) (.hole 1)) (.hole 2)

def projection : Pattern := .app (.app (.proj ``Ord 0 (.hole 6)) (.hole 1)) (.hole 2)

def layout (ctx : Context) : Bool :=
  match ctx.env.find? ``Ord.mk with
  | some (.ctorInfo info) => info.induct == ``Ord
  | _ => false

def record : Pattern := .app (.app (.const ``Ord.mk 1) (.hole 0)) (.hole 1)

def checkKey (ctx : Context) : Bool :=
  decide (run ctx.env ctx.maxBytes [] byKey =
    some (.apply ``Ord.compare 1 [.hole 0,.hole 4,.app (.hole 5) (.hole 1),.app (.hole 5) (.hole 2)]))

def check (ctx : Context) (name : Name) (arity : Nat) : Bool :=
  ((name == ``Ord.compare && arity == 1 &&
    decide (run ctx.env ctx.maxBytes [] wrapped =
      some (.apply ``Ord.compare 1 [.hole 5,.hole 4,.hole 1,.hole 2])) &&
    layout ctx && decide (run ctx.env ctx.maxBytes [] getter = some (.jump projection)) &&
    decide (run ctx.env ctx.maxBytes [] record = some (.ctor ``Ord.mk [.hole 1]))) ||
   (name == ``compareOn && arity == 2 && checkKey ctx)) &&
  decide (run ctx.env ctx.maxBytes (test true false) start = some (.ctor ``Ordering.lt [])) &&
  decide (run ctx.env ctx.maxBytes (test false true) start = some (.ctor ``Ordering.eq [])) &&
  decide (run ctx.env ctx.maxBytes (test false false) start = some (.ctor ``Ordering.gt []))

def compare (ctx : Context) (a b : Number) : Action :=
  if a.succ.fits ctx.maxBytes then
    .done (.ctor (if a.val < b.val then ``Ordering.lt
      else if a.val == b.val then ``Ordering.eq else ``Ordering.gt) [])
  else .stuck

def numbers (ctx : Context) (checked : Bool) (x y : Closure) : Action :=
  operand ctx checked x fun a => operand ctx checked y fun b => compare ctx a b

def byteValue (x : Pattern) : Pattern := .proj ``Fin 0 (.proj ``BitVec 0 (.proj ``UInt8 0 x))

def byteStart : Pattern :=
  .app (.app (.app (.app (.const ``Ord.compare 1) (.hole 0))
    (.const ``UInt8.instOrd 0)) (.hole 1)) (.hole 2)

-- The less-than and equality tests use different definitions to access the same fields.
def checkByte (ctx : Context) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes
  let some (.test ``Nat.ble [.app (.const ``Nat.succ 0) x,y]) := eval [] byteStart | return false
  let lt : Assumption := ⟨.op ``Nat.ble [.app (.const ``Nat.succ 0) x,y], ``Bool.false, []⟩
  let some (.test ``Nat.beq [u,v]) := eval [lt] byteStart | return false
  let branch := testWith x y u v
  return decide (eval [] x = some (.jump (byteValue (.hole 1)))) &&
    decide (eval [] y = some (.jump (byteValue (.hole 2)))) &&
    decide (eval [] u = some (.jump (byteValue (.hole 1)))) &&
    decide (eval [] v = some (.jump (byteValue (.hole 2)))) &&
    decide (eval (branch true false) byteStart = some (.ctor ``Ordering.lt [])) &&
    decide (eval (branch false true) byteStart = some (.ctor ``Ordering.eq [])) &&
    decide (eval (branch false false) byteStart = some (.ctor ``Ordering.gt []))

def unbox (x : Closure) : Closure := .mk (.proj ``Fin 0 (.proj ``BitVec 0 (.proj ``UInt8 0 (.bvar 0)))) #[x]

@[inline] def method? : Closure → Option Closure
  | .mk (.app (.app (.const ``Ord.mk [_]) _) f) ls
  | .thunk _ (.app (.app (.const ``Ord.mk [_]) _) f) ls => some (close f ls)
  | _ => none

@[inline] def unwrap? : Closure → Option (Closure × Closure)
  | .mk (.app (.app (.const ``Ord.compare [_]) t) i) ls
  | .thunk _ (.app (.app (.const ``Ord.compare [_]) t) i) ls => some (close t ls, close i ls)
  | _ => none

-- Keep a constant function in the head position for the ordinary unary call cache.
def mapped (f x : Closure) : Closure :=
  match f with
  | .mk (.const n us) _ => .mk (.app (.const n us) (.bvar 0)) #[x]
  | _ => .mk mapHead #[f,x]

def keys (ctx : Context) (checked : Bool) (f x y : Closure) : Action :=
  bindArg (mapped f x) fun a => bindArg (mapped f y) fun b => numbers ctx checked a b

def lookupKey? (ctx : Context) (name : Name) : Option Closure := do
  let some (.defnInfo d) := ctx.env.find? name | none
  let .app (.app (.const ``Ord.mk [_]) _)
      (.app (.app (.app (.app (.const ``compareOn [_,_]) _) _) (.const ``instOrdNat [])) f) :=
    d.value | none
  guard (d.safety == .safe && d.levelParams.length == 0 &&
    (Spec.primitive? ctx.env ctx.maxBytes name 0).isNone)
  return .mk f #[]

def key? (ctx : Context) : Closure → Option Closure
  | .mk (.const name []) _ | .thunk _ (.const name []) _ => lookupKey? ctx name
  | _ => none

def direct (ctx : Context) (checked : Bool) (bytes keyValid : Thunk Bool) (fallback : Args → Action)
    (ty self x y : Closure) : Action :=
  if baseInstance ``instOrdNat self then numbers ctx checked x y else
  if baseInstance ``UInt8.instOrd self && bytes.get then numbers ctx checked (unbox x) (unbox y) else
  match key? ctx self with
  | some f => if keyValid.get then keys ctx checked f x y else fallback [ty,self,x,y]
  | none => fallback [ty,self,x,y]

def apply (ctx : Context) (checked keys : Bool) (bytes keyValid : Thunk Bool)
    (fallback : Args → Action) (args : Args) : Action :=
  if keys then
    match args with
    | [_,_,self,f,x,y] =>
      if baseInstance ``instOrdNat self then
        Order.keys ctx checked f x y
      else fallback args
    | _ => fallback args
  else
    match args with
    | [ty,self,x,y] =>
      match (method? self).bind unwrap? with
      | some (t,i) => direct ctx checked bytes keyValid fallback t i x y
      | none => direct ctx checked bytes keyValid fallback ty self x y
    | _ => fallback args

end Order

namespace ByteLex
open Derive Derive.Equal

def start : Pattern :=
  .app (.app (.app (.app (.const ``List.compareLex 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)

def both (result : Name) : Case :=
  [leftCons, rightCons, ⟨.call 1 [.hole 4,.hole 5], result, []⟩]

def step (ctx : Context) (p tail : Pattern) : Bool :=
  let eval := run ctx.env ctx.maxBytes
  decide (eval [leftNil,rightNil] p = some (.ctor ``Ordering.eq [])) &&
  decide (eval [leftNil,rightCons] p = some (.ctor ``Ordering.lt [])) &&
  decide (eval [leftCons,rightNil] p = some (.ctor ``Ordering.gt [])) &&
  decide (eval (both ``Ordering.lt) p = some (.ctor ``Ordering.lt [])) &&
  decide (eval (both ``Ordering.gt) p = some (.ctor ``Ordering.gt [])) &&
  decide (eval (both ``Ordering.eq) p = some (.jump tail))

def check (ctx : Context) : Bool :=
  Order.checkByte ctx &&
  ByteData.byte ctx (Order.byteValue (.app (.const ``UInt8.ofNat 0) (.hole 3))) &&
  match run ctx.env ctx.maxBytes (both ``Ordering.eq) start with
  | some (.jump t) =>
    let body := t.replace rename
    let tail := body.replace update
    step ctx start tail && step ctx body tail
  | _ => false

-- Forcing the initial list exposes a head and a packed tail. Check the head
-- separately since it need not have come from the same buffer as the tail.
inductive View where
  | nil
  | cons (n : Nat) (buf : ByteArray) (i : Nat)

def view? : Value → Option View
  | .ctor ``List.nil [] => some .nil
  | .ctor ``List.cons [.thunk _ (.app (.const ``UInt8.ofNat []) (.lit (.natVal n))) _, .byteList b i] =>
    some (.cons (n % 256) b i)
  | _ => none

abbrev Next := ByteArray → Nat → ByteArray → Nat → Action

@[inline] def compareHeads (next : Next) : View → View → Action
  | .nil, .nil => .done (.ctor ``Ordering.eq [])
  | .nil, .cons .. => .done (.ctor ``Ordering.lt [])
  | .cons .., .nil => .done (.ctor ``Ordering.gt [])
  | .cons x a i, .cons y b j =>
    if x < y then .done (.ctor ``Ordering.lt [])
    else if x == y then next a i b j
    else .done (.ctor ``Ordering.gt [])

@[inline] def advance (a : ByteArray) (i : Nat) (b : ByteArray) (j : Nat) (next : Next) : Action :=
  if h : i < a.size then
    if k : j < b.size then
      compareHeads next (.cons a[i].toNat a (i+1)) (.cons b[j].toNat b (j+1))
    else .done (.ctor ``Ordering.gt [])
  else if j < b.size then .done (.ctor ``Ordering.lt []) else .done (.ctor ``Ordering.eq [])

-- Pass the buffers and offsets directly around the loop. Yield periodically
-- so long common prefixes still consume fuel and allow interruption.
def scan : Nat → Next
  | 0, _, _, _, _ => .stuck
  | fuel+1, a, i, b, j =>
    advance a i b j fun u m v n =>
      if fuel % 256 == 0 then .delay (.nat (.lit 0)) fun _ => scan fuel u m v n
      else scan fuel u m v n

def tails (a : ByteArray) (i : Nat) (b : ByteArray) (j : Nat) : Action :=
  scan (a.size - i + 1) a i b j

def apply (checked : Thunk Bool) (fallback : Args → Action) (args : Args) : Action :=
  match args with
  | [_,cmp,x,y] =>
    match Order.unwrap? cmp with
    | none => fallback args
    | some (_,inst) =>
      if baseInstance ``UInt8.instOrd inst && checked.get then
        .force x fun vx => match view? vx with
          | none => fallback args
          | some a => .force y fun vy => match view? vy with
            | none => fallback args
            | some b => compareHeads tails a b
      else fallback args
  | _ => fallback args

-- Comparisons of the lists of UTF-8 bytes can operate directly on the
-- buffers. Check the definitions of the comparator, projections and list
-- order separately so the symbolic checks are shared across tree operations.
def listOrder : Pattern :=
  let u := Pattern.const ``UInt8 0
  let inst := Pattern.app (.app (.const ``List.instOrd 1) u) (.const ``UInt8.instOrd 0)
  .app (.app (.app (.app (.const ``Ord.compare 1) (.app (.const ``List 1) u)) inst) (.hole 0)) (.hole 1)

def chars (x : Pattern) : Pattern :=
  .app (.app (.const ``Array.toList 1) (.const ``UInt8 0))
    (.app (.const ``ByteArray.data 0) (.app (.const ``String.toByteArray 0) x))

def method : Pattern :=
  let self := Pattern.app (.app (.const ``Ord.mk 1) (.hole 3)) (.hole 4)
  .app (.app (.app (.app (.const ``Ord.compare 1) (.hole 0)) self) (.hole 1)) (.hole 2)

def checkText (ctx : Context) : Bool :=
  let eval := run ctx.env ctx.maxBytes []
  let u := Pattern.const ``UInt8 0
  let cmp := Pattern.app (.app (.const ``Ord.compare 1) u) (.const ``UInt8.instOrd 0)
  decide (eval method = some (.call 4 [.hole 1,.hole 2])) &&
  decide (eval listOrder = some (.apply ``List.compareLex 1 [u,cmp,.hole 0,.hole 1])) &&
  decide (eval (chars (.hole 2)) =
    some (.jump (.proj ``Array 0 (.proj ``ByteArray 0 (.proj ``String 0 (.hole 2)))))) &&
  (match ctx.env.find? ``Array.mk with
    | some (.ctorInfo info) => info.induct == ``Array
    | _ => false) &&
  check ctx

def isChars (i : Nat) : Expr → Bool
  | .app (.app (.const array [_]) (.const u []))
      (.app (.const data []) (.app (.const text []) (.bvar j))) =>
    i == j && array == ``Array.toList && u == ``UInt8 && data == ``ByteArray.data && text == ``String.toByteArray
  | _ => false

def isTextOrder : Expr → Bool
  | .lam _ _ (.lam _ _ (.app (.app (.app (.app (.const ord [_])
      (.app (.const list [_]) (.const u [])))
      (.app (.app (.const inst [_]) (.const v [])) (.const cmp []))) a) b) _) _ =>
    ord == ``Ord.compare && list == ``List && u == ``UInt8 && inst == ``List.instOrd &&
      v == ``UInt8 && cmp == ``UInt8.instOrd && isChars 1 a && isChars 0 b
  | _ => false

def textImpl (ctx : Context) (name : Name) : Bool :=
  match ctx.env.find? name with
  | some (.defnInfo d) =>
    isTextOrder d.value && d.safety == .safe && d.levelParams.isEmpty &&
      (Spec.primitive? ctx.env ctx.maxBytes name 0).isNone
  | _ => false

def textOrder (ctx : Context) : Closure → Bool
  | .mk (.const name []) _ | .thunk _ (.const name []) _ => textImpl ctx name
  | _ => false

def ordHead : Expr :=
  .app (.app (.app (.app (.const ``Ord.compare [.zero]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)

def compareText (ctx : Context) (valid : Thunk Bool) (args : Args) : Action :=
  match args with
  | [a,self,x,y] =>
    let slow := fun _ : Unit => Action.force (.mk ordHead #[a,self,x,y]) .done
    match Order.method? self with
    | some f =>
      if textOrder ctx f && valid.get then
        .force x fun
        | .str u => .force y fun
          | .str v => advance u.toUTF8 0 v.toUTF8 0 tails
          | _ => slow ()
        | _ => slow ()
      else slow ()
    | none => slow ()
  | _ => .stuck


end ByteLex

def orderPlan (ctx : Context) : Plan.Compare := Thunk.mk fun _ =>
  let slow := ByteLex.compareText ctx (Thunk.mk fun _ => ByteLex.checkText ctx)
  if Order.check ctx ``Ord.compare 1 then
    some <| Order.apply ctx (checkedNatLiteral ctx) false (Thunk.mk fun _ => Order.checkByte ctx)
      (Thunk.mk fun _ => Order.checkKey ctx) slow
  else some slow

namespace Order

-- A closed key function such as an enumeration's `ctorIdx` can select a
-- literal using only the constructor name. Check the arity and the actual
-- branch result. The order of the constructors in the declaration is irrelevant.
def literal? (s : Builtin.Switch) (e : Expr) : Option Nat := do
  let .input 0 := s.major | none
  let .const name [] := e | none
  let some ⟨_,_,code,some (arity,total)⟩ :=
    s.rules.get? Builtin.Branch.name name | none
  let some (.leaf (.call (.fixed (.mk (.lit (.natVal n)) _)) [])) := code.get | none
  if arity != 0 || total != 0 then none else some n

def readKey? (s : Builtin.Switch) : Closure → Option Nat
  | .mk e _ | .thunk _ e _ => literal? s e
  | _ => none

@[inline] def keyPair? (s : Builtin.Switch) (name : Name) (self x y : Closure) : Option (Nat × Nat) := do
  let i := ((method? self).bind unwrap?).map Prod.snd |>.getD self
  guard (baseInstance name i)
  return (← readKey? s x, ← readKey? s y)

def compareKeys (ctx : Context) (name : Name) (s : Builtin.Switch) (slow : Args → Action)
    (args : Args) : Action :=
  match args with
  | [_,inst,x,y] =>
    match keyPair? s name inst x y with
    | some (a,b) => compare ctx (.lit a) (.lit b)
    | none => slow args
  | _ => slow args

-- The instance precedes the input list. The fast path checks the instance
-- again at each comparison, so the position is only a heuristic.
def prepare? (ctx : Context) (args : Args) : Option (Args → Action) := do
  let inst ← args[args.length-2]?
  let i := ((method? inst).bind unwrap?).map Prod.snd |>.getD inst
  let name ← match i with
    | .mk (.const n []) _ | .thunk _ (.const n []) _ => some n
    | _ => none
  let some (.mk f _) := lookupKey? ctx name | none
  let s ← Builtin.derive (Builtin.subplan ctx 1) 0 512 ctx 1024 (.node f []) [.input 0]
  let slow ← (orderPlan ctx).get
  guard (checkKey ctx && Order.check ctx ``Ord.compare 1)
  return compareKeys ctx name s slow

end Order

def specialized? (ctx : Context) (name : Name) (arity : Nat) : Option (Args → Action) := do
  let general ← Plan.plan? ctx (orderPlan ctx) name arity
  return fun args =>
    match Order.prepare? ctx args with
    | some key =>
      match Plan.plan? ctx (Thunk.mk fun _ => some key) name arity with
      | some code => code args
      | none => general args
    | none => general args




def natZero : Closure → Bool
  | .mk e _ | .thunk _ e _ => small 6 e && same e Derive.NatSum.zero
  | _ => false

namespace Mapper
open Derive

-- Evaluate a unary function on a saturated constructor with one hole per
-- argument. A projected field is usable only if the actual argument is a numeral.
def pattern (name : Name) (arity : Nat) : Nat → Pattern
  | 0 => .const name arity
  | n+1 => .app (pattern name arity n) (.hole n)

structure Rule (ctx : Context) (fn : Name) (u : Nat) where
  name : Name
  arity : Nat
  size : Nat
  result : Thunk (Option Head)
  ok : result.get = run ctx.env ctx.maxBytes [] (.app (.const fn u) (pattern name arity size))

def compile (ctx : Context) (fn : Name) (u : Nat) (name : Name) : Option (Rule ctx fn u) := do
  let some (.ctorInfo info) := ctx.env.find? name | none
  let arity := info.levelParams.length
  let size := info.numParams + info.numFields
  guard (size ≤ 32)
  let result := Thunk.mk fun _ =>
    run ctx.env ctx.maxBytes [] (.app (.const fn u) (pattern name arity size))
  return ⟨name, arity, size, result, rfl⟩

def table (ctx : Context) (fn : Name) (us : List Level) : List (Rule ctx fn us.length) := Id.run do
  let some s := Builtin.derive (Builtin.subplan ctx 1) 0 32 ctx 128
    (.node (.const fn us) []) [.input 0] | return []
  if s.ind.ctors.length > 32 then return []
  return s.ind.ctors.filterMap (compile ctx fn us.length)

def getArg : Nat → Expr → Expr
  | 0, .app _ x => x
  | n+1, .app f _ => getArg n f
  | _, e => e

def number (ctx : Context) (checked : Bool) : Expr → Option Nat
  | .lit (.natVal n) => if numBytes n ≤ ctx.maxBytes then some n else none
  | .app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``instOfNatNat []) (.lit (.natVal n))) =>
    if checked && numBytes n ≤ ctx.maxBytes then some n else none
  | _ => none

def select (ctx : Context) (checked : Bool) {f : Name} {u : Nat} (rules : List (Rule ctx f u)) (e : Expr) : Option Nat := do
  let .const name us := e.getAppFn | none
  let r ← rules.find? (·.name == name)
  guard (r.arity == us.length && r.size == e.getAppNumArgs)
  match ← r.result.get with
  | .num n => return n
  | .call i [] =>
    guard (i < r.size)
    number ctx checked (getArg (r.size-1-i) e)
  | _ => none

def apply (ctx : Context) (checked : Bool) {f : Name} {u : Nat} (rules : List (Rule ctx f u))
    (fn x : Closure) : Closure :=
  match x with
  | .mk e _ | .thunk _ e _ =>
    match select ctx checked rules e with
    | some n => .known (.lit n)
    | none => .mk mapHead #[fn,x]
  | _ => .mk mapHead #[fn,x]

-- Store the partial application so the compiler cannot sink table construction into the loop.
structure Plan where
  map : Closure → Closure

def prepare (ctx : Context) (fn : Closure) : Plan :=
  match fn with
  | .mk (.const name us) _ | .thunk _ (.const name us) _ =>
    ⟨apply ctx (checkedNatLiteral ctx) (table ctx name us) fn⟩
  | _ => ⟨fun h => .mk mapHead #[fn,h]⟩

end Mapper

def sumLoop (ctx : Context) (mapper : Closure → Closure) : Nat → Nat → Closure → Action
  | 0, _, _ => .stuck
  | n+1, acc, xs => stream xs fun
    | .ctor ``List.nil [] => numeral ctx acc
    | .ctor ``List.cons [h,t] => .force (mapper h) fun
      | .nat v =>
        let a := v.val + acc
        if numBytes a ≤ ctx.maxBytes then sumLoop ctx mapper n a t else .stuck
      | _ => .stuck
    | _ => .stuck

namespace Repeat
open Derive

def start := Pattern.app (.app (.app (.const ``List.replicate 1) (.hole 0)) (.hole 2)) (.hole 1)

def rename : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 7 => .hole 2
  | _ => .stuck

def update : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 7
  | _ => .stuck

def check (ctx : Context) : Bool :=
  let eval := run ctx.env ctx.maxBytes
  match eval Loop.succCase start with
  | some (.ctor ``List.cons [.hole 1,t]) =>
    let body := t.replace rename
    body.bounded 0 && decide (t = body.replace update) &&
    decide (eval Loop.zeroCase start = some (.ctor ``List.nil [])) &&
    decide (eval Loop.zeroCase body = some (.ctor ``List.nil [])) &&
    decide (eval Loop.succCase body = some (.ctor ``List.cons [.hole 1,t]))
  | _ => false

end Repeat


-- A constant list needs at most one evaluation of its element. Do not
-- force the element when the count is zero.
def sumInput (ctx : Context) (mapper : Closure → Closure) (xs : Closure) : Action :=
  let slow := fun _ : Unit => sumLoop ctx mapper 100000000 0 xs
  match xs with
  | .thunk _ (.app (.app (.app (.const ``List.replicate [_]) _) n) x) ls
  | .mk (.app (.app (.app (.const ``List.replicate [_]) _) n) x) ls =>
    if Repeat.check ctx then forceNat ctx (close n ls) fun count =>
      let k := count.val
      if k ≥ 2^63 || ctx.maxBytes < 8 then .stuck
      else if k == 0 then numeral ctx 0
      else .force (mapper (close x ls)) fun
        | .nat v => numeral ctx (k * v.val)
        | _ => .stuck
    else slow ()
  | _ => slow ()


def sum (ctx : Context) (fallback : Args → Action) (args : Args) : Action :=
  match args with
  | [_,inst,z,xs] =>
    if baseInstance ``instAddNat inst && natZero z then
      match xs with
      | .thunk _ (.app (.app (.app (.app (.const ``List.map [_,_]) _) _) f) x) ls =>
        let fn := close f ls
        sumInput ctx (Mapper.prepare ctx fn).map (close x ls)
      | _ => sumInput ctx id xs
    else fallback args
  | _ => fallback args

namespace Word
open Derive

def literal (inst : Name) : Pattern :=
  .app (.app (.app (.const ``OfNat.ofNat 1) (.hole 1)) (.hole 2)) (.app (.const inst 0) (.hole 3))

def input (toBits inst : Name) : Pattern :=
  .app (.app (.const ``BitVec.toNat 0) (.hole 0)) (.app (.const toBits 0) (literal inst))

def check (ctx : Context) (toBits inst : Name) (width : Nat) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes []
  let some (.op ``Nat.mod [x,m]) := eval (input toBits inst) | return false
  let some (.op ``Nat.pow [a,b]) := eval m | return false
  return decide (eval x = some (.call 3 [])) &&
    decide (eval a = some (.num 2)) && decide (eval b = some (.num width))

structure Plan where
  toBits : Name
  inst : Name
  width : Nat

def valid (ctx : Context) (p : Plan) : Bool :=
  p.width ≤ 64 && 512 ≤ ctx.maxBytes && check ctx p.toBits p.inst p.width

-- A proof need only inspect the conversions for the word widths it uses.
abbrev Plans := List (Plan × Thunk Bool)

def plans (ctx : Context) : Plans :=
  [⟨``Int64.toBitVec, ``Int64.instOfNat, 64⟩, ⟨``UInt64.toBitVec, ``UInt64.instOfNat, 64⟩,
   ⟨``Int32.toBitVec, ``Int32.instOfNat, 32⟩, ⟨``UInt32.toBitVec, ``UInt32.instOfNat, 32⟩,
   ⟨``Int16.toBitVec, ``Int16.instOfNat, 16⟩, ⟨``UInt16.toBitVec, ``UInt16.instOfNat, 16⟩,
   ⟨``Int8.toBitVec, ``Int8.instOfNat, 8⟩, ⟨``UInt8.toBitVec, ``UInt8.instOfNat, 8⟩].map (fun p : Plan => (p, Thunk.mk fun _ => valid ctx p))

def numeral? (ps : Plans) (toBits : Name) : Closure → Option Nat
  | .mk (.app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const inst []) (.lit (.natVal n)))) _
  | .thunk _ (.app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const inst []) (.lit (.natVal n)))) _ =>
    (ps.find? fun (p, ok) => p.toBits == toBits && p.inst == inst && ok.get).map
      (fun (p, _) => n % (2^p.width))
  | _ => none

def unbox? (ps : Plans) : Closure → Option Nat
  | .mk (.app (.const toBits []) x) ls | .thunk _ (.app (.const toBits []) x) ls =>
    numeral? ps toBits (close x ls)
  | _ => none

def apply (ctx : Context) (ps : Plans) (fallback : Args → Action) (args : Args) : Action :=
  match args with
  | [_,x] =>
    match unbox? ps x with
    | some n => numeral ctx n
    | none => fallback args
  | _ => fallback args

end Word
namespace Scalar

-- A collision with this marker only sends the original closure to forceNat.
-- Keep the hot recursive path free of Option allocations.
def invalid : Number := .below 0 1
@[inline] def missing : Number → Bool
  | .below 0 1 => true
  | _ => false

def eval (ctx : Context) (ps : Word.Plans) : Nat → Expr → Array Closure → Number
  | 0, _, _ => invalid
  | n+1, e, ls =>
    match e with
    | .lit (.natVal x) => if numBytes x ≤ ctx.maxBytes then .lit x else invalid
    | .bvar i =>
      match local? ls i with
      | some (.nat k) | some (.known k) => k
      | some (.mk f xs) | some (.thunk _ f xs) => eval ctx ps n f xs
      | _ => invalid
    | .app (.app (.app (.const ``OfNat.ofNat [_]) _) _) (.app (.const ``instOfNatNat []) (.lit (.natVal x))) =>
      if numBytes x ≤ ctx.maxBytes then .lit x else invalid
    | .app (.const ``Nat.succ []) a =>
      let x := eval ctx ps n a ls
      if missing x then invalid else
      let v := x.succ
      if v.fits ctx.maxBytes then v else invalid
    | .app (.app (.const ``BitVec.toNat []) _) (.app (.const toBits []) x) =>
      ((Word.numeral? ps toBits (close x ls)).map Number.lit).getD invalid
    | .app (.app (.const op []) a) b =>
      let x := eval ctx ps n a ls
      if missing x then invalid else
      let y := eval ctx ps n b ls
      if missing y then invalid else (calculate ctx op x y).getD invalid
    | _ => invalid

@[inline] def demand (ctx : Context) (ps : Word.Plans) (x : Closure) (k : Number → Action) : Action :=
  let v := match x with
    | .nat x | .known x => x
    | .thunk _ e ls | .mk e ls => eval ctx ps 5 e ls
    | _ => invalid
  if missing v then forceNat ctx x k else k v

def compare (ctx : Context) (ps : Word.Plans) (x y : Closure) : Action :=
  demand ctx ps x fun a => demand ctx ps y fun b => bool (a.equal b)

def test (ctx : Context) (ps : Word.Plans) : Args → Action
  | [x,y] => compare ctx ps x y
  | _ => .stuck

end Scalar

namespace Strict
open Derive

def entry (name : Name) : Pattern :=
  .app (.app (.app (.const name 0) (.hole 0)) (.hole 2)) (.hole 3)

def check (ctx : Context) (name : Name) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes
  let p := entry name
  let some (.call 3 [z]) := eval Loop.zeroCase p | return false
  let some (.call 3 [s]) := eval Loop.succCase p | return false
  return z.bounded 0 && s.bounded 0 &&
    decide (eval [] z = some (.num 0)) && decide (eval [] s = some (.inc (.hole 7)))

def detect (ctx : Context) (name : Name) (arity : Nat) : Bool := Id.run do
  unless arity == 0 do return false
  let some (.defnInfo d) := ctx.env.find? name | return false
  let .lam _ _ (.lam _ _ (.lam _ _ body _) _) _ := d.value | return false
  unless body.getAppNumArgs == 4 && body.appFn!.appFn!.appArg!.isBVar do return false
  return check ctx name && checkedNatLiteral ctx

def apply (ctx : Context) (ps : Word.Plans) (fallback : Args → Action) (args : Args) : Action :=
  match args with
  | [_,x,k] => Scalar.demand ctx ps x fun n =>
    if n.fits ctx.maxBytes then applyClosure k [.known n] else .stuck
  | _ => fallback args

end Strict

namespace Search

def inspect (s : Derive.Search) (tree : Closure) (k : Value → Action) : Action :=
  let slow := fun (_ : Unit) => Action.force tree k
  match tree with
  | .mk (.app (.app (.app (.app (.const name []) key) v) l) r) ls
  | .thunk _ (.app (.app (.app (.app (.const name []) key) v) l) r) ls =>
    if s.node == name then k (.ctor name [close key ls,close v ls,close l ls,close r ls])
    else slow ()
  | _ => slow ()

def find (ctx : Context) (s : Derive.Search) (checked : Bool) (needle : Number) :
    Nat → Closure → Action
  | 0, _ => .stuck
  | n+1, tree => inspect s tree fun
    | .ctor name [] => if s.empty == name then .done (.ctor ``Option.none []) else .stuck
    | .ctor name [key,v,l,r] =>
      if s.node == name then
        operand ctx checked key fun k =>
          if needle.equal k then .done (.ctor ``Option.some [v])
          else find ctx s checked needle n (if needle.ble k then l else r)
      else .stuck
    | _ => .stuck

def apply (ctx : Context) (s : Derive.Search) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [key,tree] => forceNat ctx key fun needle => find ctx s (checkedNatLiteral ctx) needle 128 tree
  | _ => slow args

end Search

namespace Update
open Derive

-- A functional map update. Check both branches before bypassing the
-- conditional. Carry the evaluated lookup key through consecutive misses.
def start (name : Name) : Pattern :=
  .app (.app (.app (.app (.app (.const name 0) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)) (.hole 4)

def test (b : Bool) : Case :=
  [⟨.op ``Nat.beq [.hole 4, .hole 2], if b then ``Bool.true else ``Bool.false, []⟩]

def candidate (ctx : Context) (name : Name) : Bool :=
  match ctx.env.find? name with
  | some (.defnInfo d) =>
    d.value.getNumHeadLambdas == 5 && d.value.getLambdaBody.isAppOfArity ``ite 5
  | _ => false

def detect (ctx : Context) (name : Name) (arity : Nat) : Bool :=
  arity == 0 && candidate ctx name &&
    decide (run ctx.env ctx.maxBytes (test true) (start name) = some (.ctor ``Option.some [.hole 3])) &&
    decide (run ctx.env ctx.maxBytes (test false) (start name) = some (.call 1 [.hole 4]))

@[inline] def key (ctx : Context) (x : Closure) (k : Number → Action) : Action :=
  match x with
  | .known n => k n
  | _ => forceNat ctx x k

def apply (ctx : Context) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,f,i,v,j] =>
    key ctx j fun n => forceNat ctx i fun m =>
      if n.equal m then .done (.ctor ``Option.some [v])
      else applyClosure f [.known n]
  | _ => slow args

end Update

namespace DecideNat
open Derive

def start (n : Name) : Pattern :=
  .app (.app (.const ``Decidable.decide 0) (.hole 0)) (.app (.app (.const n 0) (.hole 1)) (.hole 2))

def checkBase (ctx : Context) (name : Name) (arity : Nat) : Bool :=
  if name != ``Decidable.decide || arity != 0 then false else
  let eval := run ctx.env ctx.maxBytes []
  decide (eval (start ``Nat.decLt) = some (.op ``Nat.ble [.app (.const ``Nat.succ 0) (.hole 1),.hole 2])) &&
  decide (eval (start ``Nat.decLe) = some (.op ``Nat.ble [.hole 1,.hole 2])) &&
  decide (eval (start ``Nat.decEq) = some (.op ``Nat.beq [.hole 1,.hole 2])) &&
  decide (eval (start ``instDecidableEqNat) = some (.op ``Nat.beq [.hole 1,.hole 2]))

def base (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_, .mk (.app (.app (.const f []) x) y) ls]
  | [_, .thunk _ (.app (.app (.const f []) x) y) ls] =>
    match f with
    | ``Nat.decLt => .eval (.mk (.const ``Nat.ble []) #[]) [close (.app (.const ``Nat.succ []) x) ls,close y ls]
    | ``Nat.decLe => .eval (.mk (.const ``Nat.ble []) #[]) [close x ls,close y ls]
    | ``Nat.decEq | ``instDecidableEqNat => .eval (.mk (.const ``Nat.beq []) #[]) [close x ls,close y ls]
    | _ => slow args
  | _ => slow args

def check (ctx : Context) (name : Name) (arity : Nat) : Bool :=
  checkBase ctx name arity &&
    decide (run ctx.env ctx.maxBytes [] Character.Boolean.test = some (.call 0 []))

def apply (ctx : Context) (ok : Thunk Bool) (slow : Args → Action) (args : Args) : Action :=
  Character.direct ctx ok (Character.Boolean.forward (base slow)) args

end DecideNat

namespace Filter
open Derive

def input := Pattern.app (.const ``Option.none 1) (.hole 4)

def check (ctx : Context) : Bool :=
  Character.Boolean.checkSelect ctx &&
  decide (run ctx.env ctx.maxBytes [] input = some (.ctor ``Option.none []))

def guard? : Expr → Option Expr
  | .app (.app (.app (.app (.app (.const ``ite [_]) _) _)
      (.app (.app (.const ``instDecidableEqBool []) a) (.const ``Bool.true []))) _)
        (.app (.const ``Option.none [_]) _) => some a
  | _ => none

def plan? : Closure → Option (Expr × Array Closure)
  | .mk (.lam _ _ b _) ls | .thunk _ (.lam _ _ b _) ls =>
    let e := match b with | .mdata _ e => e | _ => b
    (guard? e).map fun a => (a,ls)
  | _ => none

-- Stop at the first successful guard. The regular loop handles the selected
-- branch and keeps the remaining list lazy.
def skip (ctx : Context) (ok : Thunk Bool) (fn : Closure) (test : Expr) (ls : Array Closure) :
    Nat → Closure → Action
  | 0,_ => .stuck
  | n+1,xs =>
    if n % 32 == 0 then .delay .nil fun _ => skip ctx ok fn test ls n xs else
    Character.readList xs fun
      | .ctor ``List.nil [] => .done (.ctor ``List.nil [])
      | .ctor ``List.cons [h,t] =>
        Character.Boolean.testGuard ctx ok (close test (ls.push h)) fun v =>
          if v then loopBody ctx .filterMap fn fn xs else skip ctx ok fn test ls n t
      | _ => .stuck

def start (ctx : Context) (op : Loop) (enabled ok : Thunk Bool) (slow : Args → Action) (args : Args) : Action :=
  match op,args with
  | .filterMap,[_,_,fn,xs] =>
    if let some (a,ls) := plan? fn then
      if enabled.get then skip ctx ok fn a ls 10000000 xs else slow args
    else slow args
  | _,_ => slow args

def compile (ctx : Context) (op : Loop) :=
  start ctx op (Thunk.mk fun _ => check ctx) (Thunk.mk fun _ => Character.Boolean.checkPrefix ctx)

end Filter

def compileLoop (ctx : Context) (op : Derive.Loop) (slow : Args → Action) : Args → Action :=
  let generic := startLoop ctx op slow
  if op = .foldl then Character.Maximum.start ctx (Character.Maximum.checks ctx) op generic
  else if op = .map ∨ op = .take then Materialize.start ctx op generic
  else if op = .filterMap then Filter.compile ctx op generic
  else generic

def constantBase (ctx : Context) (n : Name) (arity : Nat) (args : Args) : Action :=
  if let some op := specialized? ctx n arity then op args else
  if let some s := Derive.TreeRec.detect? ctx.env ctx.maxBytes n arity then treeRec s args else
  if DecideNat.check ctx n arity then DecideNat.apply ctx (Thunk.mk fun _ => Character.checkDecision ctx) (ordinary ctx n arity) args else
  if Update.detect ctx n arity then Update.apply ctx (ordinary ctx n arity) args else
  if Derive.Lookup.check ctx.env ctx.maxBytes n arity then indexList ctx args else
  if Derive.ListRec.check ctx.env ctx.maxBytes n arity then listRec args else
  if n == ``Nat.beq && arity == 0 && checkedNatLiteral ctx then Scalar.test ctx (Word.plans ctx) args
  else if n == ``BitVec.toNat && arity == 0 then
    Word.apply ctx (Word.plans ctx) (ordinary ctx n arity) args
  else if Strict.detect ctx n arity then Strict.apply ctx (Word.plans ctx) (ordinary ctx n arity) args
  else
  if let some s := Derive.Search.detect? ctx.env ctx.maxBytes n arity then
    Search.apply ctx s (ordinary ctx n arity) args
  else
  if let some pairs := Derive.SortLoop.detect? ctx.env ctx.maxBytes n arity then
    Sorted.apply ctx pairs (ordinary ctx n arity) args
  else
  if let some pairs := Derive.Merge.detect? ctx.env ctx.maxBytes n arity then
    merge ctx pairs (ordinary ctx n arity) args
  else
  if Derive.NatSum.check ctx.env ctx.maxBytes n arity then sum ctx (ordinary ctx n arity) args else
  if Derive.DecideList.check ctx.env ctx.maxBytes n arity then decideList (ordinary ctx n arity) args else
  if n == ``List.compareLex && arity == 1 then
    ByteLex.apply (Thunk.mk fun _ => ByteLex.check ctx) (ordinary ctx n arity) args
  else
  if Text.check ctx n arity then Text.apply (ordinary ctx n arity) args else
  if Derive.Elem.check ctx.env ctx.maxBytes n arity then
    elem ctx (charCheck ctx) (ordinary ctx n arity) args
  else
  if ListCmp.check ctx n arity then
    ListCmp.apply ctx (charCheck ctx) n (ordinary ctx n arity) args
  else
  if Derive.Equal.check ctx.env ctx.maxBytes n arity then
    equal ctx (charCheck ctx) (ByteData.reflexive ctx) (ordinary ctx n arity) args
  else
  match Derive.Loop.detect? ctx.env ctx.maxBytes n arity with
  | some op => compileLoop ctx op (ordinary ctx n arity) args
  | none =>
    match method? ctx n arity with
    | some m => m.run (ordinary ctx n arity) args
    | none =>
      if Order.check ctx n arity then Order.apply ctx (checkedNatLiteral ctx)
        (n == ``compareOn) (Thunk.mk fun _ => Order.checkByte ctx) (Thunk.mk fun _ => Order.checkKey ctx)
        (ordinary ctx n arity) args else
      if let some plan := ByteFold.compile? ctx n arity then plan.run ctx (ordinary ctx n arity) args else
      match Numeric.compile? ctx n arity with
      | some code => code.run ctx (ordinary ctx n arity) args
      | none => ordinary ctx n arity args

namespace Lists
open Derive

def reverseAux : Pattern :=
  .app (.app (.app (.const ``List.reverseAux 1) (.hole 0)) (.hole 4)) (.hole 3)

def cons : Pattern := .app (.app (.app (.const ``List.cons 1) (.hole 0)) (.hole 5)) (.hole 3)

def rename (i : Nat) : Pattern := .hole (if i == 6 then 4 else 0)

def next (p : Pattern) : Pattern := .app (p.replace (Loop.update .append)) cons

def reverseStep (ctx : Context) (p f : Pattern) : Bool :=
  let eval := run ctx.env ctx.maxBytes
  decide (eval [Loop.nilInput] p = some (.call 3 [])) &&
  decide (eval [Loop.consInput] p = some (.jump (next f)))

def checkReverse (ctx : Context) (s : Name) (u : Nat) : Bool := Id.run do
  unless s == ``List.reverseAux && u == 1 do return false
  let eval := run ctx.env ctx.maxBytes
  let some (.jump (.app f _)) := eval [Loop.consInput] reverseAux | return false
  let p := f.replace rename
  return reverseStep ctx reverseAux p && reverseStep ctx (.app p (.hole 3)) p &&
    decide (eval [] cons = some (.ctor ``List.cons [.hole 5,.hole 3])) &&
    decide (eval [] Loop.literalCons = some Loop.literalFields)

def reverse : Nat → Closure → Closure → Action
  | 0,_,_ => .stuck
  | fuel+1,xs,acc =>
    if fuel % 64 == 0 then .delay .nil fun _ => reverse fuel xs acc else
    Character.readList xs fun
      | .ctor ``List.nil [] => applyClosure acc []
      | .ctor ``List.cons [h,t] => reverse fuel t (.cell h acc)
      | _ => .stuck

def runReverse (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,xs,z] => reverse 10000000 xs z
  | _ => slow args

def append : Pattern :=
  let inst := Pattern.app (.app (.const ``instHAppendOfAppend 1) (.hole 3))
    (.app (.const ``List.instAppend 1) (.hole 4))
  .app (.app (.app (.app (.app (.app (.const ``HAppend.hAppend 3) (.hole 0)) (.hole 1))
    (.hole 2)) inst) (.hole 5)) (.hole 6)

def checkAppend (ctx : Context) (s : Name) (u : Nat) : Bool :=
  s == ``HAppend.hAppend && u == 3 &&
  decide (run ctx.env ctx.maxBytes [] append = some (.apply ``List.append 1 [.hole 4,.hole 5,.hole 6])) &&
  decide (Loop.detect? ctx.env ctx.maxBytes ``List.append 1 = some .append)

def standard : Closure → Bool
  | .mk (.app (.app (.const ``instHAppendOfAppend [_]) _) (.app (.const ``List.instAppend [_]) _)) _
  | .thunk _ (.app (.app (.const ``instHAppendOfAppend [_]) _) (.app (.const ``List.instAppend [_]) _)) _ => true
  | _ => false

def runAppend (ctx : Context) (slow : Args → Action) (args : Args) : Action :=
  match args with
  | [_,_,_,inst,xs,ys] =>
    if standard inst then stream xs (loopStep ctx .append ys ys) else slow args
  | _ => slow args

def shortcut? (ctx : Context) (s : Name) (u : Nat) : Option Character.Shortcut :=
  if checkAppend ctx s u then some (runAppend ctx)
  else if checkReverse ctx s u then some runReverse
  else Stream.shortcut? ctx s u

end Lists

def shortcut? (ctx : Context) (name : Name) (arity : Nat) : Option Character.Shortcut :=
  match Graph.operation? ctx name arity with
  | some op => some op
  | none => Lists.shortcut? ctx name arity

def constant (ctx : Context) (name : Name) (arity : Nat) (args : Args) : Action :=
  match shortcut? ctx name arity with
  | some op => op (constantBase ctx name arity) args
  | none => constantBase ctx name arity args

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

-- Applied first projections can pass arguments straight to the minor premise.
-- Bare projections retain the shared result for any subsequent use.
@[inline] def projectWith (s : Name) (i : Nat) (args : Args) (c : Closure)
    (k : Value → Action) : Action :=
  match c with
  | .listIH _ f xs =>
    if s == ``PProd && i == 0 && !args.isEmpty then
      listIHStep f xs fun cell ih => .eval f (cell::ih::args)
    else .force c k
  | _ => .force c k

-- Only build a binding when the closed application fits in a fixed cache key.
@[noinline] def closedCall? (e : Expr) (locals : Array Closure) : Option Closure :=
  match closeSmall? locals 6 e with
  | some g => if small 6 g then some (.mk g #[]) else none
  | none => none

-- In `xs.any (fun x => f x)`, the call `f x` has no binding of its own.
-- Substitute the argument into the callback body so that this case and
-- `xs.any f` use the same key. Bound the work on unsuccessful attempts.
@[noinline] def callback? (locals : Array Closure) (i j : Nat) : Option Closure :=
  match local? locals i, local? locals j with
  | some (.mk (.lam _ _ b _) xs), some x =>
    if b.isApp && fitsCallback b then closedCall? b (xs.push x) else none
  -- WellFounded.Nat.fix applies the induction hypothesis to the next input.
  -- Expose its body to the key. On a miss the new argument is a plain
  -- closure, so entering this application cannot trigger this case again.
  | some f, some (.thunk _ g ys) =>
    if isNatRec f then some (.mk (.app (.bvar 1) (.bvar 0)) #[f, .mk g ys])
    else closedCall? (.app (.bvar i) (.bvar j)) locals
  | _, _ => closedCall? (.app (.bvar i) (.bvar j)) locals

@[inline] def shareApp? (e : Expr) (locals : Array Closure) (noArgs : Bool) : Option Closure :=
  if !noArgs then none else
  match e with
  | .app (.bvar i) (.bvar j) => callback? locals i j
  | .app (.app (.bvar _) (.bvar _)) (.bvar i) =>
    match local? locals i with
    | some (.thunk _ _ xs) => if xs.isEmpty then closedCall? e locals else none
    | _ => none
  | .app (.app _ (.bvar _)) (.const ..) => closedCall? e locals
  | _ => none

@[inline] def demandCall (c : Closure) : Action :=
  bindArg c fun v => .force v .done

@[inline] def bindAppArg (f a : Expr) (x : Closure) (k : Closure → Action) : Action :=
  if delayArg (some f) a x then .delay x k else k x

def enter (ctx : Context) (e : Expr) (locals : Array Closure) (args : Args) : Action :=
  match e with
  | .app f a =>
    match shareApp? e locals args.isEmpty with
    | some g => demandCall g
    | none => bindAppArg f a (close a locals) fun x => enter ctx f locals (x :: args)
  | .lam _ _ body _ => match args with
    | x :: xs => enter ctx body (locals.push x) xs
    | [] => .stuck
  | .letE _ _ v body _ => bindArg (close v locals) fun x => enter ctx body (locals.push x) args
  | .bvar i => match local? locals i with
    | some x => applyClosure x args
    | none => .stuck
  | .mdata _ e => enter ctx e locals args
  | .forallE _ d b _ =>
    if b.hasLooseBVar 0 || !args.isEmpty then .stuck
    else .done (.type none [close d locals, close b (locals.push (.mk (.sort .zero) #[]))])
  | .const n us => constant ctx n us.length args
  | .lit (.natVal n) => if args.isEmpty then numeral ctx n else .stuck
  | .lit (.strVal s) => if args.isEmpty then .done (.str s) else .stuck
  | .lit (.byteArrayVal b) => if args.isEmpty then .done (.bytes b) else .stuck
  | .proj s i e =>
    projectWith s i args (close e locals) (project ctx s i args)
  | _ => .stuck

abbrev Cache := Array Value

def capacity := 8192
structure Heap (ctx : Context) where
  cells : Cache
  next : Nat
  memo : Memo ctx := .empty

def emptyHeap {ctx : Context} : Heap ctx := ⟨Array.replicate capacity .empty, 1, .empty⟩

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
  | fields
  | unary
  | other

@[inline] def hint : Expr → Hint
  | .proj .. | .app (.proj ..) _ => .fields
  | .app (.const ..) (.bvar _) => .unary
  | _ => .other

@[inline] def Closure.hint : Closure → Hint
  | .thunk _ e _ => Machine.hint e
  | .loop .. | .merge .. => .fields
  | _ => .other

-- Age counts bindings allocated since the thunk was created. Keep results
-- that span a traversal. Evicting a record can also lose the identities of
-- its delayed fields, so promote multi-field constructors sooner.
@[inline] def retain (h : Hint) (age : Nat) : Value → Bool
  | .ctor _ (_ :: _ :: _) =>
    match h with
    | .fields => true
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

-- Keep frequently allocated application keys from evicting global values.
@[inline] def applicationSlots (size : Nat) := reservedSlots size - reservedSlots size / 8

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
  | .projected t => (hash t).toUInt32.toNat % max 1 (applicationSlots size)
  | .app f _ arg => (mixHash f.hash arg.hash).toUInt32.toNat % max 1 (applicationSlots size)
  | .fixed e _ =>
    let n := reservedSlots size
    let j := n / 8
    if e.isConst && j > 0 then n - j + e.hash.toUInt32.toNat % j
    else e.hash.toUInt32.toNat % max 1 (applicationSlots size)

@[inline] def direct (size : Nat) (key : Key) (v : Value) : Bool :=
  match v with
  | .projected .. | .app .. | .empty | .saved .. | .recent .. | .fixed .. => false
  | _ => match key with
    | .fresh i => i < dynamicSlots size
    | .app .. | .fixed .. | .recent .. | .projected .. => false

-- Store the payload of the key in the cache marker itself.
@[inline] def box (k : Key) (v : Value) :=
  match k with
  | .fresh i => Value.saved i v
  | .recent i => Value.recent i v
  | .app f h x => Value.app f h x v
  | .fixed e h => Value.fixed e h v
  | .projected t => Value.projected t v

@[inline] def Value.entry (size : Nat) (key : Key) (v : Value) :=
  if direct size key v then v else box key v

@[inline] def Value.get (size : Nat) (k : Key) : Value → Option Value
  | .empty => none
  | .saved i v => if k == .fresh i && !direct size k v then some v else none
  | .recent i v => if k == .recent i then some v else none
  | .app f h x v => if k == .app f h x then some v else none
  | .projected t v => if k == .projected t then some v else none
  | .fixed e h v => if k == .fixed e h then some v else none
  | v => if direct size k v then some v else none

@[inline] def lookup (cache : Cache) (key : Key) : Option Value := do
  Value.get cache.size key (← cache[slot cache.size key]?)

@[inline] def save (cache : Cache) (key : Key) (v : Value) : Cache :=
  if key == .fresh 0 then cache
  else cache.setIfInBounds (slot cache.size key) (.entry cache.size key v)

@[inline] def Closure.key : Closure → Key
  | .thunk key e locals => bindingKey key e locals
  | .loop key .. | .treeIH key .. | .listIH key .. | .merge key .. => .fresh key
  | _ => .fresh 0

@[inline] def stepWith (ctx : Context) (get : Key → Option Value) (c : Closure)
    (args : Args) : Action :=
  match c with
  | .mk e locals => enter ctx e locals args
  | .erased => .stuck
  | .nat n | .known n => if args.isEmpty then .done (.nat n) else .stuck
  | .selector fn _ => .eval fn args
  | .thunk key e locals =>
    let body := Closure.mk e locals
    if args.isEmpty then
      if let some v := probeKey get (bindingKey key e locals) then .done v else .eval body []
    else .eval body args
  | .record name fs => if args.isEmpty then .done (.ctor name fs) else .stuck
  | .treeIH key s f t =>
    if args.isEmpty then
      if let some v := probeKey get (.fresh key) then .done v else treeValue s f t
    else .stuck
  | .listIH key f xs =>
    if args.isEmpty then
      if let some v := probeKey get (.fresh key) then .done v else listIHValue f xs
    else .stuck
  | .merge key pairs n x y =>
    if args.isEmpty then
      if let some v := probeKey get (.fresh key) then .done v else mergeStep ctx pairs n x y
    else .stuck
  | .loop key op f z xs =>
    if args.isEmpty then
      if let some v := probeKey get (.fresh key) then .done v else loopBody ctx op f z xs
    else .stuck
  -- The kernel expands the data field into an array of UInt8.ofNat applications.
  | .nil => if args.isEmpty then .done (.ctor ``List.nil []) else .stuck
  | .cursor x zs => if args.isEmpty then cursor 256 x zs .done else .stuck
  | .cell h t => if args.isEmpty then .done (.ctor ``List.cons [h,t]) else .stuck
  | .byteList b i =>
    if !args.isEmpty then .stuck
    else if h : i < b.size then
      .done (.ctor ``List.cons [byteHead b[i], .byteList b (i+1)])
    else .done (.ctor ``List.nil [])

@[inline] def step (ctx : Context) (cache : Cache) (c : Closure) (args : Args) : Action :=
  stepWith ctx (lookup cache) c args

def Heap.advance {ctx : Context} (heap : Heap ctx) : Heap ctx := { heap with next := heap.next + 1 }

def Heap.write {ctx : Context} (heap : Heap ctx) (key : Key) (v : Value) : Heap ctx :=
  { heap with cells := save heap.cells key v }

abbrev Result (ctx : Context) := Option (Value × Nat × Heap ctx)

-- Each compiled operation sees the caller's resource check at its own
-- fuel index. The specification proof works for every sequence of checks.
abbrev Checks := Nat → Watch

/-- Pass unused fuel and the updated cache to the continuation of each demand. -/
def eval (ctx : Context) (n : Nat) (a : Action) (cache : Heap ctx)
    (checks : Checks := fun _ => .none) : Result ctx :=
  match n with
  | 0 => none
  | fuel+1 => match a with
    | .reduce op slow =>
      let r := Graph.invoke ctx op cache.memo fuel (checks fuel)
      eval ctx (fuel - r.cost) (r.resume slow) { cache with memo := r.memo } checks
    | .stuck => none
    | .done v => some (v, fuel, cache)
    | .eval c args => eval ctx fuel (step ctx cache.cells c args) cache checks
    | .delay c k => eval ctx fuel (k (.shared cache.next c)) cache.advance checks
    | .force c k =>
      let c := c.forDemand ctx
      match eval ctx fuel (.eval c []) cache checks with
      | none => none
      | some (v, left, cache) =>
        if _h : left ≤ fuel then
          eval ctx left (k v) (cache.write (place c.key c.hint cache.next v) v) checks
        else none
termination_by n

def observe {ctx : Context} : Result ctx → LBool
  | none => .undef
  | some (v, _) => match v with
    | .ctor ``Bool.true [] => .true
    | .ctor ``Bool.false [] => .false
    | _ => .undef

def closed (e : Expr) : Bool :=
  !e.hasLooseBVars && !e.hasFVar && !e.hasMVar

def evalBoolUsing (ctx : Context) (e : Expr) (fuel cacheSize : Nat) (checks : Checks) : LBool :=
  if closed e then
    observe (eval ctx fuel (.eval (.mk e #[]) []) ⟨Array.replicate cacheSize .empty, 1, .empty⟩ checks)
  else .undef

/-- Abstract machine for closed, well-typed Boolean expressions. -/
public def evalBool (env : Decls) (e : Expr) (fuel := 10000000)
    (maxBytes := 134217728) (cacheSize := 8192) : LBool :=
  evalBoolUsing ⟨env, maxBytes⟩ e fuel cacheSize (fun _ => .none)

end Lean.Kernel.Nbe.Machine
