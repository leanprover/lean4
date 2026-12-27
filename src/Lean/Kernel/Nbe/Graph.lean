/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.Data.Array.Zip
import Init.Data.List.Sort
import Init.Data.Int.Basic
import Init.Data.UInt.Lemmas
import Init.Data.List.Find
import Init.Data.List.Range
import Init.Data.List.TakeDrop
import Init.Data.Array.Lemmas
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Symbolic
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.ByteEq

/-!
Evaluate closed decisions with a bounded table of forced thunks. A thunk
depends only on the free variables of its code. Compare these bindings
recursively to reuse results across distinct calls with equal arguments.
-/

namespace Lean.Kernel.Nbe.Graph

open Machine

@[inline] def mix (x y : UInt64) := (x ^^^ y) * 11400714819323198485 + 2153

structure Method where
  fn : Name
  parent : Name
  ty : Name
  inst : Name
  deriving DecidableEq

def method? : Expr → Expr → Option Method
  | .app (.app (.app (.const fn [_,_,_]) _) _) _,
    .app (.app (.const parent [_]) (.const ty [])) (.const inst []) =>
    if (ty == ``Int || ty == ``Nat) && (fn == ``HAdd.hAdd || fn == ``HMul.hMul || fn == ``HSub.hSub ||
        fn == ``HDiv.hDiv || fn == ``HMod.hMod) then some ⟨fn,parent,ty,inst⟩ else none
  | _, _ => none

inductive C where
  | method (key : Method)
  | var (i : Nat)
  | app (f x : C) (h m : UInt64)
  | lam (body : C) (h m : UInt64)
  | letE (x b : C) (h m : UInt64)
  | proj (s : Name) (i : Nat) (x : C) (h m : UInt64)
  | decl (s : Name) (u : Nat)
  | lit (n : Nat)
  | str (s : String)
  | fail
  deriving Inhabited, DecidableEq

@[inline] def C.free : C → UInt64
  | .var i => if i < 63 then 1 <<< i.toUInt64 else 0xffffffffffffffff
  | .app _ _ _ m | .lam _ _ m | .letE _ _ _ m | .proj _ _ _ _ m => m
  | _ => 0
@[inline] def cHash : C → UInt64
  | .var i => i.toUInt64 + 1
  | .app _ _ h _ | .lam _ h _ | .letE _ _ h _ | .proj _ _ _ h _ => h
  | .method k => k.inst.hash
  | .decl s _ => s.hash
  | .str t => t.hash
  | .lit n => n.toUInt64 + 11
  | _ => 0

def shift (m : UInt64) := if m == 0xffffffffffffffff then m else m >>> 1

-- An erased argument may stand for any closed term. If execution needs
-- its value, forcing .dead fails and the caller uses ordinary evaluation.
def looksErased (x : Expr) : Bool :=
  if x.isBVar || x.isLit then false else
  let body := x.getLambdaBody
  if body.isForall || body.isSort then true else
  match body.getAppFn with
  | .const n _ =>
    match n with
    | ``Nat | ``Bool | ``Fin | ``Int | ``Option | ``List | ``Prod | ``PProd | ``PSigma
    | ``Eq | ``True | ``False | ``Ne | ``Not | ``And | ``Or | ``Iff | ``Decidable
    | ``LT.lt | ``LE.le | ``Nat.below | ``List.below | ``Nat.succ_pos => true
    | _ => false
  | _ => false

def erase (f x : Expr) : Bool :=
  if looksErased x then true else
  match f.getAppFn with
  | .const c _ =>
    let i := f.getAppNumArgs
    match c with
    | ``Nat.rec | ``Nat.casesOn | ``Bool.rec | ``Bool.casesOn | ``Int.rec | ``Int.casesOn
    | ``Nat.brecOn | ``Decidable.decide => i == 0
    | ``Fin.mk | ``Decidable.intro => i != 1
    | ``Nat.decidableBallLT | ``Nat.decidableForallFin => i == 1
    | ``ite | ``dite | ``List.rec | ``List.casesOn | ``List.brecOn
    | ``Fin.rec | ``Fin.casesOn | ``Decidable.rec | ``Decidable.casesOn
    | ``Decidable.isTrue | ``Decidable.isFalse => i < 2
    | ``Eq.ndrec_symm | ``Eq.ndrec | ``Eq.rec => i == 0 || i == 2 || i == 5
    | ``decidable_of_iff => i < 3
    | ``decidable_of_decidable_of_iff => i != 2
    | ``Prod.mk | ``PProd.mk | ``PSigma.mk | ``Vector.get | ``Option.rec | ``Option.casesOn
    | ``Prod.rec | ``Prod.casesOn | ``PProd.fst | ``PProd.snd => i < 2
    | ``List.cons | ``List.nil | ``List.get | ``List.map | ``List.all | ``List.any | ``List.foldl
    | ``List.foldr | ``List.filter | ``List.length | ``List.append | ``Option.some | ``Option.none
    | ``OfNat.ofNat | ``HAdd.hAdd | ``HMul.hMul | ``HSub.hSub | ``Add.add | ``Mul.mul
    | ``Sub.sub | ``Neg.neg | ``BEq.beq | ``decEq | ``Fin.val | ``Fin.succ | ``id => i == 0
    | ``Nat.allLTTR.loop => i == 4
    | ``Nat.allLTTR.split => i == 5
    | ``Array.getInternal => i == 0 || i == 3
    | ``Fin.induction | ``Fin.cases => i == 1
    | ``Fin.cast => i < 3
    | _ => false
  | _ => false

def compile : Expr → C
  | .bvar i => .var i
  | .app f x =>
    match method? f x with
    | some k => .method k
    | none =>
      let a := compile f
      let b := if erase f x then C.fail else compile x
      .app a b (mix (cHash a) (cHash b)) (a.free ||| b.free)
  | .lam _ _ b _ =>
    let b := compile b
    .lam b (cHash b + 77) (shift b.free)
  | .letE _ _ x b _ =>
    let a := compile x
    let b := compile b
    .letE a b (mix (cHash a) (cHash b)) (a.free ||| shift b.free)
  | .proj s i x =>
    let a := compile x
    .proj s i a (mix (cHash a) (s.hash + i.toUInt64)) a.free
  | .const s u => .decl s u.length
  | .lit (.natVal n) => .lit n
  | .lit (.strVal s) => .str s
  | .mdata _ x => compile x
  | _ => .fail

-- A fact records the part of a value that the caller has established.
-- For example, a filtered list can be empty, a singleton, or a cons
-- whose tail is known to be nonempty.
inductive Fact where
  | pair (i j : Nat)
  | more
  | picked (z : Int)
  | bit
  | decision
  | predicate (size : Nat)
  deriving DecidableEq

inductive Cell
  | fact (info : Fact)
  | dead
  | demand (x : Cell) (h : UInt64)
  | fin (n : Nat)
  | label (i : Nat)
  | known (n : Nat)
  | ref (term : C) (xs : List Cell) (h : UInt64)
  deriving Inhabited

abbrev Args := List Cell

@[inline] def Cell.h : Cell → UInt64
  | .ref _ _ h | .demand _ h => h
  | .fact (.pair i j) => i.toUInt64 * 333 + j.toUInt64 + 141
  | .fact (.picked z) => z.toNat.toUInt64 * 739 + z.natAbs.toUInt64 + 659
  | .fin n => n.toUInt64 + 29911
  | .label i => i.toUInt64 + 736
  | .known n => n.toUInt64 + 11
  | _ => 0

@[inline] def sameCode (a b : @& C) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])

mutual
def same (a b : @& Cell) : { r : Bool // a = b → r } :=
  match a, b with
  | .ref t xs h, .ref s ys k =>
    ⟨h == k && sameCode t s && withPtrEq xs ys
      (fun _ => (sameVars t.free xs ys).val) (sameVars t.free xs ys).property,
     by intro eq; cases eq; simp [sameCode, withPtrEq, (sameVars t.free xs xs).property rfl]⟩

  | .demand x _, .demand y _ =>
    ⟨withPtrEq x y (fun _ => (same x y).val) (same x y).property,
     by intro eq; cases eq; simp [withPtrEq, (same x x).property rfl]⟩
  | .fact a, .fact b => ⟨decide (a = b), by intro h; cases h; simp⟩
  | .fact _, .dead | .fact _, .known _ | .fact _, .ref .. | .fact _, .fin _ | .fact _, .demand .. | .fact _, .label _
  | .dead, .fact _ | .known _, .fact _ | .ref .., .fact _ | .fin _, .fact _ | .demand .., .fact _ | .label _, .fact _ =>
    ⟨false, by intro h; cases h⟩
  | .label a, .label b => ⟨a == b, by intro h; cases h; simp⟩
  | .label _, .dead | .label _, .known _ | .label _, .ref .. | .label _, .fin _ | .label _, .demand ..
  | .dead, .label _ | .known _, .label _ | .ref .., .label _ | .fin _, .label _ | .demand .., .label _ =>
    ⟨false, by intro h; cases h⟩
  | .fin a, .fin b => ⟨a == b, by intro h; cases h; simp⟩
  | .known a, .known b => ⟨a == b, by intro h; cases h; simp⟩
  | .dead, .dead => ⟨true, fun _ => rfl⟩
  | .demand .., .dead | .demand .., .ref .. | .demand .., .fin .. | .demand .., .known ..
  | .dead, .demand .. | .ref .., .demand .. | .fin .., .demand .. | .known .., .demand ..
  | .fin _, .dead | .fin _, .known _ | .fin _, .ref .. | .dead, .fin _ | .known _, .fin _ | .ref .., .fin _
  | .dead, .ref .. | .dead, .known .. | .ref .., .dead | .ref .., .known ..
  | .known .., .dead | .known .., .ref .. => ⟨false, by intro h; cases h⟩

def sameVars (m : UInt64) (xs ys : @& Args) : { r : Bool // xs = ys → r } :=
  if _ : m == 0 then ⟨true, fun _ => rfl⟩ else
  match xs, ys with
  | x::xs, y::ys =>
    ⟨(m &&& 1 == 0 || withPtrEq x y (fun _ => (same x y).val) (same x y).property) &&
      withPtrEq xs ys (fun _ => (sameVars (shift m) xs ys).val) (sameVars (shift m) xs ys).property,
     by intro eq; cases eq; simp [withPtrEq, (same x x).property rfl, (sameVars (shift m) xs xs).property rfl]⟩
  | [], [] => ⟨true, fun _ => rfl⟩
  | [], _::_ | _::_, [] => ⟨false, by intro h; cases h⟩
end

@[inline] def matchesCell (x y : @& Cell) : Bool :=
  withPtrEq x y (fun _ => (same x y).val) (same x y).property

-- Reserve the top bits of the hash for an upper bound on the work
-- of comparing the captured bindings, counting repeated edges.
def weightLimit : UInt64 := 4096
@[inline] def packed (h w : UInt64) : UInt64 := (h &&& (0xffffffffffff : UInt64)) ||| (min w weightLimit <<< 48)

def hashVars (h m : UInt64) (xs : @& Args) (weight : UInt64 := 0) : UInt64 :=
  if m == 0 then packed h weight else
  match xs with
  | [] => packed h weight
  | x::ys =>
    if m &&& 1 == 0 then hashVars h (shift m) ys (weight+1) else
    hashVars (mix h x.h) (shift m) ys (weight + (x.h >>> 48) + 1)

inductive V where
  | bad
  | num (n : Nat)
  | int (s : Name) (n : Nat)
  | quot (x : Cell)
  | ctor (s : Name) (fields : Args)
  deriving Inhabited
inductive Def where
  | tab (x code : C) (arity : Nat)
  | body (x : C)
  | memo (x code : C) (arity : Nat) (trial : Bool)
  | ctor (p n : Nat)
  | recu (idx pre : Nat) (rules : List (Name × Nat × C))
  | op (op : Nat → Nat → Option Spec.Value)
  | zero | succ
  | qmk | qlift | eqrec
  | stop
  deriving Inhabited

def fits (e : Expr) : Bool :=
  e.approxDepth < 2048 && Derive.measure e 262144 != 0

def rule (r : RecursorRule) := (r.ctor, r.nfields, compile r.rhs)

-- A course-of-values fold over two functions may ignore the second one
-- entirely. Try it without that input, so all such calls share the result.
def twoFunctions : Expr → Bool
  | .lam _ ty b _ =>
    match b with
    | .lam _ ty' body _ =>
      if body.isLambda then twoFunctions b else
      ty.isForall && ty'.isForall && body.isAppOfArity ``Nat.brecOn 5
    | _ => false
  | _ => false

def finCount : Expr → Nat
  | .lam _ t b _ => (if t.isAppOfArity ``Fin 1 then 1 else 0) + finCount b
  | _ => 0
def tailPair : Expr → Bool
  | .lam _ t b _ =>
    if b.isLambda then tailPair b
    else t.isAppOfArity ``Prod 2 && t.appFn!.appArg!.isAppOfArity ``Fin 1 && t.appArg!.isAppOfArity ``Fin 1
  | _ => false
def tabArity (e : Expr) (n : Nat) : Nat :=
  if n ≥ 1 && n ≤ 12 && tailPair e then n+2 else
  match e with
  | .lam _ t (.lam _ u _ _) _ =>
    if t.isAppOfArity ``Fin 1 && u.isAppOfArity ``Fin 1 then 4 else 0
  | _ => 0

def tabulate (n : Nat) :=
  (List.range n).foldl (fun f i => Expr.app f (.bvar (i+1))) (.bvar 0)

def definition (e : Expr) : Def :=
  let n := e.getNumHeadLambdas
  let m := tabArity e n
  if m != 0 then .tab (compile e) (compile (tabulate m)) m else
  if n ≤ 32 && twoFunctions e then
    .memo (compile e) (compile e.getLambdaBody) n true
  else if n ≥ 3 && n ≤ 16 && finCount e ≥ 3 then
    .memo (compile e) (compile e.getLambdaBody) n false
  else .body (compile e)

def ordinary (ctx : Context) (s : Name) (u : Nat) : Def :=
  if (Spec.primitive? ctx.env ctx.maxBytes s u).isSome then .stop else
  match ctx.env.find? s with
  | none => .stop
  | some i =>
    if i.levelParams.length != u then .stop else
    match i with
    | .defnInfo d =>
      if d.safety == .safe && fits d.value then definition d.value else .stop
    | .ctorInfo c => .ctor c.numParams c.numFields
    | .quotInfo q => match q.kind with
      | .ctor => .qmk
      | .lift => .qlift
      | _ => .stop
    | .recInfo r =>
      if (recInduct? ctx r).isSome && r.rules.all (fun v => fits v.rhs) then
        .recu r.getMajorIdx r.getFirstIndexIdx (r.rules.map rule)
      else .stop
    | _ => .stop

def resolve (ctx : Context) (s : Name) (u : Nat) : Def :=
  match s,u with
  | ``Nat.beq,0 => .op fun a b => Spec.bool (a == b)
  | ``Nat.ble,0 => .op fun a b => Spec.bool (a ≤ b)
  | ``Nat.add,0 => .op fun a b => Spec.numeral ctx.maxBytes (a+b)
  | ``Nat.sub,0 => .op fun a b => Spec.numeral ctx.maxBytes (a-b)
  | ``Nat.mul,0 => .op fun a b => Spec.numeral ctx.maxBytes (a*b)
  | ``Nat.div,0 => .op fun a b => Spec.numeral ctx.maxBytes (a/b)
  | ``Nat.mod,0 => .op fun a b => Spec.numeral ctx.maxBytes (a%b)
  | ``Nat.zero,0 => .zero
  | ``Nat.succ,0 => .succ
  | ``Eq.rec,2 => if Spec.hasEqRec ctx.env then .eqrec else .stop
  | _,_ => ordinary ctx s u

namespace Fuse

open Derive

def start (s : Name) : Pattern :=
  .app (.app (.app (.app (.app (.const s 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)) (.hole 4)

def test (b : Bool) : Case :=
  [⟨.jump (.proj ``Decidable 0 (.hole 2)), if b then ``Bool.true else ``Bool.false, []⟩]

def condArgs (dep : Bool) : List Pattern :=
  if dep then [.app (.app (.const ``Decidable.reflects_decide 0) (.hole 1)) (.hole 2)] else []

def condOK (ctx : Context) (s : Name) (dep : Bool) : Bool :=
  let check := run ctx.env ctx.maxBytes
  decide (check (test true) (start s) = some (.call 3 (condArgs dep))) &&
  decide (check (test false) (start s) = some (.call 4 (condArgs dep)))

inductive Op where
  | add | sub | mul
  deriving Inhabited, DecidableEq

def Op.name : Op → Name
  | .add => ``Nat.add
  | .sub => ``Nat.sub
  | .mul => ``Nat.mul

@[inline] def Op.apply : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul

def parseOp : Name → Option Op
  | ``Nat.add => some .add
  | ``Nat.sub => some .sub
  | ``Nat.mul => some .mul
  | _ => none

inductive F where
  | var (i : Nat)
  | num (n : Nat)
  | succ (x : F)
  | op (o : Op) (x y : F)
  deriving Inhabited, DecidableEq

def formula (ctx : Context) (c : Case) : Nat → Pattern → Option F
  | 0, _ => none
  | n+1, p => do
    match ← run ctx.env ctx.maxBytes c p with
    | .call i [] => if i == 2 || i == 3 || i == 6 then some (.var i) else none
    | .num k => some (.num k)
    | .op ``Nat.succ [x] => return .succ (← formula ctx c n x)
    | .op s [x,y] =>
      return .op (← parseOp s) (← formula ctx c n x) (← formula ctx c n y)
    | _ => none

@[inline] def checked (limit n : Nat) : Option Nat := if Spec.numBytes n ≤ limit then some n else none

def F.eval (limit x y z : Nat) : F → Option Nat
  | .var i => some (if i == 2 then x else if i == 3 then y else z)
  | .num k => some k
  | .succ a => do checked limit ((← a.eval limit x y z)+1)
  | .op o a b => do checked limit (o.apply (← a.eval limit x y z) (← b.eval limit x y z))

def F.stable : F → Bool
  | .var i => i == 2 || i == 3
  | .succ x => x.stable
  | .op _ x y => x.stable && y.stable
  | .num _ => true

structure Leaf where
  tag : Name
  field : F
  deriving Inhabited, DecidableEq

def leafFrom (ctx : Context) (c : Case) (h : Option Head) : Option Leaf := do
  let .ctor tag [x] ← h | none
  guard (x.bounded 0)
  return ⟨tag, ← formula ctx c 5 x⟩

def leaf (ctx : Context) (c : Case) (p : Pattern) : Option Leaf :=
  leafFrom ctx c (run ctx.env ctx.maxBytes c p)

def zero (s : Name) (a b : Pattern) : Assumption := ⟨.op s [a,b], ``Nat.zero, []⟩
def succ (s : Name) (a b : Pattern) : Assumption := ⟨.op s [a,b], ``Nat.succ, [.hole 6]⟩

inductive Tree where
  | ret (r : Leaf)
  | branch (test : F) (z nz : Leaf)
  | stop
  deriving Inhabited, DecidableEq

def signCase (a b : Name) : Case :=
  [⟨.call 0 [],a,[.hole 2]⟩,⟨.call 1 [],b,[.hole 3]⟩]

def arith (s : Name) : Pattern := .app (.app (.const s 0) (.hole 0)) (.hole 1)

def signs := [``Int.ofNat, ``Int.negSucc]
def sameField (b : Bool) : Assumption :=
  ⟨.op ``Nat.beq [.hole 2,.hole 3], DecideList.boolName b, []⟩

def eqOK (ctx : Context) (s : Name) : Bool :=
  signs.all fun l => signs.all fun r => [true,false].all fun b =>
    DecideList.result (l == r && b) (run ctx.env ctx.maxBytes (sameField b :: signCase l r) (arith s))

def tree (ctx : Context) (c : Case) (p : Pattern) : Tree :=
  let head := run ctx.env ctx.maxBytes c p
  match head with
  | some (.test s [a,b]) =>
    match parseOp s, formula ctx c 5 a, formula ctx c 5 b,
          leaf ctx (zero s a b :: c) p, leaf ctx (succ s a b :: c) p with
    | some op, some x, some y, some z, some nz =>
      if x.stable && y.stable then .branch (.op op x y) z nz else .stop
    | _,_,_,_,_ => .stop
  | _ => match leafFrom ctx c head with
    | some r => .ret r
    | none => .stop

structure Cases where
  pp : Tree
  pn : Tree
  np : Tree
  nn : Tree
  deriving Inhabited, DecidableEq

def deriveCases (ctx : Context) (s : Name) : Cases :=
  let f := fun a b => tree ctx (signCase a b) (arith s)
  ⟨f ``Int.ofNat ``Int.ofNat, f ``Int.ofNat ``Int.negSucc,
   f ``Int.negSucc ``Int.ofNat, f ``Int.negSucc ``Int.negSucc⟩

@[inline] def Cases.select (cs : Cases) : Name → Name → Tree
  | ``Int.ofNat, ``Int.ofNat => cs.pp
  | ``Int.ofNat, ``Int.negSucc => cs.pn
  | ``Int.negSucc, ``Int.ofNat => cs.np
  | ``Int.negSucc, ``Int.negSucc => cs.nn
  | _, _ => .stop

-- Avoid the two recursive calls for operations on the original fields.
@[inline] def F.evalBinary (limit x y z : Nat) (f : F) : Option Nat :=
  match f with
  | .op o (.var 2) (.var 3) => checked limit (o.apply x y)
  | .op o (.var 3) (.var 2) => checked limit (o.apply y x)
  | _ => f.eval limit x y z

@[inline] def Leaf.eval (limit x y z : Nat) (r : Leaf) : V :=
  match r.field.evalBinary limit x y z with
  | some n => .int r.tag n
  | none => .bad

@[inline] def Tree.eval (limit x y : Nat) : Tree → V
  | .ret r => r.eval limit x y 0
  | .branch f z nz => match f.evalBinary limit x y 0 with
    | some 0 => z.eval limit x y 0
    | some (n+1) => nz.eval limit x y n
    | none => .bad
  | .stop => .bad
end Fuse

namespace Select
open Derive

structure Branch where
  ctor : Name
  fields : Nat
  fn : Nat
  args : List Nat

structure Table where
  major : Nat
  arity : Nat
  rules : Thunk (List Branch)

def input (s : Name) (k n : Nat) : Pattern :=
  (List.range n).foldl (fun p i => .app p (.hole (i+16))) (.const s k)

def test (i : Nat) (c : Name) (m : Nat) : Case :=
  [⟨.call (i+16) [], c, (List.range m).map fun j => Pattern.hole j⟩]

def hole? : Pattern → Option Nat
  | .hole i => some i
  | _ => none

def branch? (ctx : Context) (s : Name) (k n i : Nat) (c : Name) (m : Nat) : Option Branch := do
  guard (m ≤ 16)
  let .call j as ← run ctx.env ctx.maxBytes (test i c m) (input s k n) | none
  return ⟨c,m,j,← as.mapM hole?⟩

def tables (ctx : Context) (s : Name) (k i n : Nat) (cs : List (Name × Nat)) : List Table :=
  if n > 18 || i ≥ n then [] else
    [n,n+1,n+2,n+3].map fun j =>
      ⟨i,j,Thunk.mk fun _ => cs.filterMap (fun (c,m) => branch? ctx s k j i c m)⟩

def detect (ctx : Context) (s : Name) (k : Nat) : List Table := Id.run do
  let some (.defnInfo d) := ctx.env.find? s | return []
  let e := d.value.getLambdaBody
  let .const f _ := e.getAppFn | return []
  let some (i,cs) := shape? f <|> extra? ctx f | return []
  if i ≥ e.getAppNumArgs then return []
  let .bvar b := e.getArg! i e.getAppNumArgs | return []
  let n := d.value.getNumHeadLambdas
  return tables ctx s k (n-1-b) n cs
where
  extra? (ctx : Context) (f : Name) : Option (Nat × List (Name × Nat)) := do
    let .str p suffix := f | none
    guard (suffix == "casesOn" || suffix == "rec")
    let .inductInfo ind ← ctx.env.find? p | none
    guard (p != ``Fin && ind.ctors.length ≤ 12 && ind.numIndices == 0)
    let cs ← ind.ctors.mapM fun c => do
      let .ctorInfo info ← ctx.env.find? c | none
      return (c,info.numFields)
    return (if suffix == "rec" then ind.numParams + 1 + cs.length else ind.numParams+1, cs)
  shape? (f : Name) : Option (Nat × List (Name × Nat)) :=
    match f with
    | ``Nat.casesOn => some (1,[(``Nat.zero,0),(``Nat.succ,1)])
    | ``Nat.rec => some (3,[(``Nat.zero,0),(``Nat.succ,1)])
    | ``Bool.rec => some (3,[(``Bool.true,0),(``Bool.false,0)])
    | ``Bool.casesOn => some (1,[(``Bool.true,0),(``Bool.false,0)])
    | ``Int.rec => some (3,[(``Int.ofNat,1),(``Int.negSucc,1)])
    | ``Int.casesOn => some (1,[(``Int.ofNat,1),(``Int.negSucc,1)])
    | ``List.rec => some (4,[(``List.nil,0),(``List.cons,2)])
    | ``List.casesOn => some (2,[(``List.nil,0),(``List.cons,2)])
    | ``Decidable.rec => some (3,[(``Decidable.intro,2)])
    | _ => none
end Select

namespace Assoc
open Derive

def start : Pattern :=
  .app (.app (.app (.app (.app (.const ``List.lookup 2)
    (.hole 0)) (.hole 3)) (.hole 1)) (.hole 2)) (.hole 4)

def test (b : Bool) : Case :=
  [Loop.consInput, ⟨.call 5 [],``Prod.mk,[.hole 7,.hole 8]⟩,
   ⟨.apply ``BEq.beq 1 [.hole 0,.hole 1,.hole 2,.hole 7], DecideList.boolName b, []⟩]

def rename (i : Nat) : Pattern := if i == 6 then .hole 4 else if i < 4 then .hole i else .stuck
def update (i : Nat) : Pattern := if i == 4 then .hole 6 else .hole i

def equations (ctx : Context) (p tail : Pattern) : Bool :=
  let eval := run ctx.env ctx.maxBytes
  decide (eval [Loop.nilInput] p = some (.ctor ``Option.none [])) &&
  decide (eval (test true) p = some (.ctor ``Option.some [.hole 8])) &&
  decide (eval (test false) p = some (.jump tail))

def check (ctx : Context) : Bool :=
  match run ctx.env ctx.maxBytes (test false) start with
  | some (.jump t) =>
    let body := t.replace rename
    let tail := body.replace update
    equations ctx start tail && equations ctx body tail
  | _ => false
end Assoc

namespace FinElim
open Derive

-- Fin.cases and its wrappers select the first branch on zero and
-- apply the second to the predecessor on a successor.
def test (next : Bool) : Case :=
  let v : Assumption := ⟨.call 0 [],``Fin.mk,[.hole 1,.hole 2]⟩
  if next then
    [v, ⟨.call 1 [],``Nat.succ,[.hole 3]⟩, ⟨.op ``Nat.succ [.hole 3],``Nat.succ,[.hole 3]⟩]
  else
    [v, ⟨.call 1 [],``Nat.zero,[]⟩, ⟨.num 0,``Nat.zero,[]⟩]

def more (b : Bool) : List Pattern := if b then [.hole 9] else []

def start (s : Name) (k : Nat) (b : Bool) : Pattern :=
  (more b).foldl .app (.app (.app (.app (.app (.app (.const s k)
    (.hole 4)) (.hole 5)) (.hole 6)) (.hole 7)) (.hole 0))

def check (ctx : Context) (s : Name) (k : Nat) (b : Bool) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes
  let p := start s k b
  let some (.call 7 (x::as)) := eval (test true) p | return false
  let some (.ctor ``Fin.mk [.hole 3,pf]) := eval [] x | return false
  return decide (as = more b) && x.bounded 0 && pf.bounded 0 &&
    decide (eval (test false) p = some (.call 6 (more b)))

def detect (s : Name) : Bool :=
  if s == ``Fin.cases then true else
  match s with
  | .str _ "cons" | .str _ "vecCons" => true
  | _ => false
end FinElim

namespace Get
open Derive

def start : Pattern := .app (.app (.app (.const ``List.get 1) (.hole 0)) (.hole 4)) (.hole 3)

def test (next : Bool) : Case :=
  [Loop.consInput, ⟨.call 3 [],``Fin.mk,[.hole 1,.hole 2]⟩,
    ⟨.call 1 [], if next then ``Nat.succ else ``Nat.zero, if next then [.hole 7] else []⟩]

def rename : Nat → Pattern
  | 0 => .hole 0
  | 6 => .hole 4
  | _ => .stuck

def update : Nat → Pattern
  | 0 => .hole 0
  | 4 => .hole 6
  | _ => .stuck

def equations (ctx : Context) (p f : Pattern) (h : Option Head := run ctx.env ctx.maxBytes (test true) p) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes
  let some (.jump (.app g t)) := h | return false
  let some (.ctor ``Fin.mk [.hole 7,pf]) := eval [] t | return false
  return decide (f = g) && t.bounded 0 && pf.bounded 0 &&
    decide (eval (test false) p = some (.call 5 []))

def check (ctx : Context) : Bool :=
  let head := run ctx.env ctx.maxBytes (test true) start
  match head with
  | some (.jump (.app f _)) =>
    let body := f.replace rename
    let tail := body.replace update
    equations ctx start tail head && equations ctx (.app body (.hole 3)) tail
  | _ => false
end Get

namespace Scan
open Derive

-- Fold two functions on Fin n. Each guard may skip the current entry.
-- The contribution and the accumulator operation are supplied by the caller.
structure Plan where
  op : Name
  arity : Nat
  defaultClass : Name

def start (s : Name) (k : Nat) : Pattern :=
  ([0,1,2,3,8,9,4,10,11].map Pattern.hole).foldl .app (.const s k)

def empty : Case :=
  [⟨.num 0,``Nat.zero,[]⟩,⟨.call 4 [],``Nat.zero,[]⟩]

def more : Case :=
  [⟨.successor,``Nat.succ,[.hole 7]⟩,⟨.call 4 [],``Nat.succ,[.hole 7]⟩]

def nextIndex (i : Pattern) : Pattern := .app (.app (.const ``Fin.succ 0) (.hole 7)) i

def stepCase : Case := [⟨.call 5 [],``Fin.mk,[.hole 0,.hole 1]⟩]

def stepOK (ctx : Context) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes stepCase
  let some (.ctor ``Fin.mk [v,pf]) := eval (nextIndex (.hole 5)) | return false
  return v.bounded 0 && pf.bounded 0 && decide (eval v = some (.inc (.hole 0)))

def firstOK (ctx : Context) (i : Pattern) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes []
  let some (.ctor ``Fin.mk [v,pf]) := eval i | return false
  let some (.op ``Nat.mod [x,y]) := eval v | return false
  return i.bounded 0 && v.bounded 0 && pf.bounded 0 &&
    decide (eval x = some (.num 0)) && decide (eval y = some (.inc (.hole 7)))

def rename : Nat → Pattern
  | 7 => .hole 4
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 2
  | 3 => .hole 3
  | 8 => .hole 8
  | 9 => .hole 9
  | _ => .stuck

def update : Nat → Pattern
  | 4 => .hole 7
  | i => .hole i

def shiftFn (i : Nat) := Pattern.lam (.app (.hole i) (nextIndex (.var 0)))

def tail (p : Pattern) : Pattern :=
  .app (.app (p.replace update) (shiftFn 10)) (shiftFn 11)

def atIndex (f : Nat) (i : Pattern) := Pattern.app (.hole f) i

def combine (r : Plan) (i p : Pattern) : Pattern :=
  let m := ([0,1,2,3,8].map Pattern.hole).foldl .app (.const r.op r.arity)
  let x := Pattern.app (.app m (atIndex 10 i)) (atIndex 11 i)
  .app (.app (.proj ``Add 0 (.hole 9)) x) (tail p)

def test (f : Nat) (i z : Pattern) := Pattern.app (.app (.hole 1) (atIndex f i)) z

def equations (ctx : Context) (p q : Pattern) (r : Plan) : Bool := Id.run do
  let eval := run ctx.env ctx.maxBytes more
  let some (.apply ``ite 1 [t,c,.app (.app (.hole 1) (.app (.hole 10) i)) z,l,b]) := eval q
    | return false
  let some (.apply ``ite 1 [u,d,w,j,a]) := eval b | return false
  let zero := some (Head.jump (.proj r.defaultClass 0 (.hole 2)))
  return t.bounded 0 && c.bounded 0 && l.bounded 0 && b.bounded 0 && z.bounded 0 &&
    u.bounded 0 && d.bounded 0 && j.bounded 0 && a.bounded 0 && firstOK ctx i &&
    decide (w = test 11 i z) && decide (run ctx.env ctx.maxBytes [] z = zero) &&
    decide (eval l = some (.jump (tail p))) && decide (eval j = some (.jump (tail p))) &&
    decide (eval a = some (.jump (combine r i p))) &&
    decide (run ctx.env ctx.maxBytes empty q = zero)

def parse (ctx : Context) (s : Name) (k : Nat) : Option (Plan × Pattern) := do
  let eval := run ctx.env ctx.maxBytes more
  let q := start s k
  let .jump (.proj tag 0 (.hole 2)) ← run ctx.env ctx.maxBytes empty q | none
  let .apply ``ite _ [_,_,_,l,b] ← eval q | none
  let .apply ``ite _ [_,_,_,_,z] ← eval b | none
  let .jump (.app (.app p _) _) ← eval l | none
  let .jump (.app (.app _ m) _) ← eval z | none
  let .app (.app (.app (.app (.app (.app (.app (.const op arity) _) _) _) _) _) _) _ := m | none
  return (⟨op,arity,tag⟩,p)

def detect (ctx : Context) (s : Name) (k : Nat) : Option Plan := do
  let .defnInfo d ← ctx.env.find? s | none
  guard (d.value.getNumHeadLambdas == 9 && twoFunctions d.value && fits d.value)
  let (r,t) ← parse ctx s k
  let p := t.replace rename
  guard (r.arity ≤ 2 && p.bounded 0 && stepOK ctx && Fuse.condOK ctx ``ite false)
  guard (equations ctx p (start s k) r)
  guard (equations ctx p (.app (.app p (.hole 10)) (.hole 11)) r)
  return r

end Scan

def Scan.applyPrefix (s : Name) (k : Nat) : Expr :=
  let e := Expr.const s (List.replicate k .zero)
  .app (.app (.app (.app (.app e (.bvar 0)) (.bvar 1)) (.bvar 2)) (.bvar 3)) (.bvar 4)

namespace Pair
open Derive

-- Check the decision tree generated for records with two integer fields.
def fields (tag : Name) : Case :=
  [⟨.call 0 [],tag,[.hole 2,.hole 3]⟩, ⟨.call 1 [],tag,[.hole 4,.hole 5]⟩]

def field (i j : Nat) (b : Bool) : Assumption :=
  let d := Pattern.app (.app (.const ``Int.instDecidableEq 0) (.hole i)) (.hole j)
  ⟨.jump (.proj ``Decidable 0 d),DecideList.boolName b,[]⟩

def next (ctx : Context) (p : Pattern) (c : Case) (i j : Nat) : Option Pattern := do
  guard (DecideList.result false (run ctx.env ctx.maxBytes (field i j false :: c) p))
  let .apply ``Eq.rec 2 [_,.hole u,_,q,.hole v,_] ←
    run ctx.env ctx.maxBytes (field i j true :: c) p | none
  guard (i == u && j == v)
  return q

def check (ctx : Context) (s tag : Name) : Bool := Id.run do
  let c := fields tag
  let some q := next ctx (Fuse.arith s) c 2 4 | return false
  let c := field 2 4 true :: c
  let some p := next ctx q c 3 5 | return false
  return DecideList.result true (run ctx.env ctx.maxBytes (field 3 5 true :: c) p)

def valid (ctx : Context) (s tag : Name) : Bool := Id.run do
  let some (.ctorInfo info) := ctx.env.find? ``Decidable.intro | return false
  let ok := fun n => decide (run ctx.env ctx.maxBytes [] (.const n 0) = some (.ctor n []))
  return info.induct == ``Decidable && ok ``Bool.true && ok ``Bool.false && Spec.hasEqRec ctx.env &&
    Fuse.eqOK ctx ``Int.instDecidableEq && check ctx s tag

def detect (ctx : Context) (s : Name) (k : Nat) : Option Name := do
  guard (k == 0)
  let .defnInfo d ← ctx.env.find? s | none
  let .app (.const ``DecidableEq _) (.const ty []) := d.type | none
  let .inductInfo i ← ctx.env.find? ty | none
  let [tag] := i.ctors | none
  let .ctorInfo c ← ctx.env.find? tag | none
  guard (c.numFields == 2)
  let .forallE _ (.const ``Int []) (.forallE _ (.const ``Int []) _ _) _ := c.type | none
  guard (valid ctx s tag)
  return tag

end Pair

inductive Code where
  | pair (tag : Name)
  | scan (zero prefixOp : C)
  | lookup
  | eqInt
  | listAll
  | listGet
  | atFin
  | text
  | select (ts : List Select.Table) (d : Def)
  | base (d : Def)
  | cond (dep : Bool) (d : Def)
  | arith (cs : Fuse.Cases)

def generate (ctx : Context) (s : Name) (u : Nat) : Code :=
  if let some tag := Pair.detect ctx s u then .pair tag else
  if let some plan := Scan.detect ctx s u then
    let partialOp := Scan.applyPrefix plan.op plan.arity
    .scan (compile (.proj plan.defaultClass 0 (.bvar 0))) (compile partialOp)
  else
  if Derive.DecideList.check ctx.env ctx.maxBytes s u then .listAll else
  if s == ``List.get && u == 1 && Get.check ctx then .listGet else
  if FinElim.detect s && FinElim.check ctx s u false && FinElim.check ctx s u true then .atFin else
  if u == 0 && (s == ``Int.instDecidableEq || s == ``Int.decEq) && Fuse.eqOK ctx s then .eqInt else
  if u == 2 && s == ``List.lookup && Assoc.check ctx then .lookup else
  if u == 0 && (s == ``instDecidableEqString || s == ``String.decEq) && ByteEq.check ctx s then .text else
  if u == 1 && (s == ``ite || s == ``dite) && Fuse.condOK ctx s (s == ``dite) then
    .cond (s == ``dite) (resolve ctx s u)
  else if u == 0 && (s == ``Int.add || s == ``Int.mul) then
    .arith (Fuse.deriveCases ctx s)
  else
    match Select.detect ctx s u with
    | [] => .base (resolve ctx s u)
    | ts => .select ts (resolve ctx s u)

namespace Grid

/-! A coordinate is the position of a binder in the enclosing finite computation.
Tables omit coordinates on which a subexpression does not depend. -/

inductive Data where
  | fail
  | val (z : Int)
  | node (i : Nat) (xs : Array Data)
  deriving Inhabited

@[inline] def small (x : Int) : Bool := x.natAbs < 1073741824

-- Preserve the leading coordinate of either input, matching the
-- corresponding rows when both inputs depend on it.
@[specialize] def combine (op : Int → Int → Int) : Nat → Data → Data → Data
  | 0,_,_ => .fail
  | _+1,.val x,.val y => if small x && small y then .val (op x y) else .fail
  | n+1,a@(.node i xs),b@(.node j ys) =>
    if i == j then
      if xs.size == ys.size then .node i (xs.zipWith (combine op n) ys) else .fail
    else if i > j then .node i (xs.map fun x => combine op n x b)
    else .node j (ys.map fun y => combine op n a y)
  | n+1,.node i xs,b => .node i (xs.map fun x => combine op n x b)
  | n+1,a,.node j ys => .node j (ys.map fun y => combine op n a y)
  | _+1,_,_ => .fail

def restrict (i k : Nat) : Nat → Data → Data
  | 0,_ => .fail
  | n+1,.node j xs =>
    if i == j then
      if h : 0 < xs.size then restrict i k n (xs[k % xs.size]'(Nat.mod_lt _ h)) else .fail
    else .node j (xs.map (restrict i k n))
  | _+1,d => d

def zero : Nat → Data → Bool
  | 0,_ | _,.fail => false
  | _+1,.val z => z == 0
  | n+1,.node _ xs => !xs.isEmpty && xs.all (zero n)

def plus := combine Int.add 16
def times := combine Int.mul 16
def agrees (x y : Data) := zero 16 (combine Int.sub 16 x y)

structure Axis where
  id : Nat
  cells : Array Cell
abbrev Scope := List Axis

end Grid

inductive Slot where
  | grid (s : Name) (xs : Grid.Scope) (d : Grid.Data)
  | empty
  | key (t : Cell) (v : V)
  | sameData (x y : Cell)
  | row (e z f : Cell) (n : Nat) (xs : List Bool)
  deriving Inhabited

open Derive in
def Method.pattern (k : Method) : Pattern :=
  let inst : Pattern := .app (.app (.const k.parent 1) (.const k.ty 0)) (.const k.inst 0)
  .app (.app (.app (.app (.app (.app (.const k.fn 3) (.hole 0)) (.hole 1))
    (.hole 2)) inst) (.hole 4)) (.hole 5)

def Method.resolve (ctx : Context) (k : Method) : Option (Name × Code) :=
  match Derive.run ctx.env ctx.maxBytes [] k.pattern with
  | some (.binary s) => some (s,generate ctx s 0)
  | _ => none

inductive Entry (ctx : Context) where
  | empty
  | method (key : Method) (v : Option (Name × Code)) (ok : v = key.resolve ctx)
  | cached (name : Name) (arity : Nat) (d : Code) (ok : d = generate ctx name arity)

-- Carry the caller's cancellation check through the pure state machine.
-- The pure evaluator does not install a check.
inductive Watch where
  | none
  | active (check : Nat → BaseIO Bool) (world : ST.Internal.Void IO.RealWorld)
  | cancelled (world : ST.Internal.Void IO.RealWorld)

structure S (ctx : Context) where
  decls : Array (Entry ctx)
  memo : Array Slot
  fuel : Nat
  watch : Watch

def initial (ctx : Context) (fuel : Nat) (watch := Watch.none) : S ctx :=
  ⟨Array.replicate (min 16384 fuel) .empty, Array.replicate (min 32768 fuel) .empty, fuel, watch⟩

def getVar : (@& Args) → Nat → Cell
  | [], _ => .dead
  | a::_, 0 => a
  | _::as, n+1 => getVar as n

@[inline] def delay (e : C) (xs : @& Args) : Cell :=
  match e with
  | .var i => getVar xs i
  | .fail => .dead
  | .lit n => .known n
  | _ =>
    let m := C.free e
    if m == 0 then .ref e [] (packed (cHash e) 0)
    else .ref e xs (hashVars (cHash e) m xs)

abbrev M (ctx : Context) := StateM (S ctx)
abbrev Eval (ctx : Context) := C → Args → Args → M ctx V

-- Keep the update out of callers that borrow the state to inspect the key.
@[noinline] def cacheDecl {ctx : Context} (st : S ctx) (i : Nat) (d : Entry ctx) : S ctx :=
  {st with decls := st.decls.setIfInBounds i d}

@[inline] def getDef (ctx : Context) (s : Name) (u : Nat) : M ctx Code := fun st =>
  let i := ((s.hash ^^^ (s.hash >>> 32)) &&& 16383).toNat
  let d := fun _ : Unit =>
    let d := generate ctx s u
    (d, cacheDecl st i (.cached s u d rfl))
  match st.decls[i]? with
  | some (.cached t k v _) => if s == t && u == k then (v,st) else d ()
  | _ => d ()

@[inline] def getMethod (ctx : Context) (key : Method) : M ctx (Option (Name × Code)) := fun st =>
  let i := (key.inst.hash &&& 16383).toNat
  let d := fun _ : Unit =>
    let d := key.resolve ctx
    (d, cacheDecl st i (.method key d rfl))
  match st.decls[i]? with
  | some (.method k v _) =>
    if withPtrEq key k (fun _ => decide (key = k)) (by simp +contextual) then (v,st) else d ()
  | _ => d ()

def index (h : UInt64) := ((h ^^^ (h >>> 32)) &&& 32767).toNat

variable {ctx : Context}

def storeResult (s : S ctx) (a : Cell) (v : V) :=
  {s with memo := s.memo.setIfInBounds (index a.h) (.key a v)}

def cached? (s : S ctx) (a : Cell) : Option V :=
  if a.h >>> 48 ≥ weightLimit then none else
  match s.memo[index a.h]? with
  | some (.key k v) => if matchesCell a k then some v else none
  | _ => none

-- A sealed cell can only be forced without arguments.
@[specialize] def force (go : Eval ctx) : Cell → M ctx V
  | .demand a _ => force go a
  | .fact (.pair i j) => pure (.ctor ``Prod.mk [.fin i,.fin j])
  | .fact .more => pure (.ctor ``List.cons [.dead,.dead])
  | .fact (.picked (.negSucc 0)) => pure (.ctor ``List.nil [])
  | .fact (.picked (.negSucc (m+1))) => pure (.ctor ``List.cons [.fin m,.fact .more])
  | .fact (.picked (.ofNat m)) => pure (.ctor ``List.cons [.fin m,.fact (.picked (-1))])
  | .fact .bit => pure (.ctor ``Bool.true [])
  | .fact .decision => pure (.ctor ``Decidable.intro [.fact .bit,.dead])
  | .fact (.predicate _) | .label _ | .dead => pure .bad
  | .known n => pure (.num n)
  | .fin n => pure (.ctor ``Fin.mk [.known n,.dead])
  | a@(.ref e xs _) => fun s =>
    match cached? s a with
    | some v => (v,s)
    | none =>
      let (v,t) := go e xs [] s
      (v,storeResult t a v)

@[inline] def applyCell (go : Eval ctx) (a : Cell) (args : Args) : M ctx V :=
  match args with
  | [] => force go a
  | _::_ => match a with
    | .ref e xs _ => go e xs args
    | .fact (.predicate size) => do
      let [x] := args | return .bad
      let .ctor ``Fin.mk [u,_] ← force go x | return .bad
      let .num k ← force go u | return .bad
      if k < size then return .ctor ``Decidable.intro [.fact .bit,.dead] else return .bad
    | _ => pure .bad

@[inline] def expand : V → V
  | .int t n => .ctor t [.known n]
  | v => v

def compareHead (env : Decls) : V → V → Option (Args × Args)
  | .num x, .num y => if x == y then some ([], []) else none
  | .quot x, .quot y => some ([x],[y])
  | .ctor n xs,.ctor m ys =>
    if n == m && xs.length == ys.length then
      let k := Spec.dataFields env n xs.length
      some (xs.take k,ys.take k)
    else none
  | _,_ => none

def check (go : Eval ctx) : Nat → Args → Args → M ctx Bool
  | _, [], [] => pure true
  | n+1, x::xs, y::ys => do
    let a ← force go x
    let b ← force go y
    let some (as,bs) := compareHead ctx.env (expand a) (expand b) | return false
    check go n (as ++ xs) (bs ++ ys)
  | _,_,_ => pure false

def result : Option Spec.Value → V
  | some (.nat n) => .num n
  | some (.ctor n []) => .ctor n []
  | _ => .bad

def unpack : V → Option (Name × Args)
  | .int c n => some (c,[.known n])
  | .num 0 => some (``Nat.zero,[])
  | .num (n+1) => some (``Nat.succ,[.known n])
  | .ctor n fs => some (n,fs)
  | _ => none

def hideLast : Args → Args
  | [] => []
  | _::xs => .dead :: xs

-- In Quot.rec the first endpoint projects a representative out of a
-- dependent pair. Try it with just the most recent binding (the quotient).
-- On failure, retry with all bindings.
def project (x : Cell) : Cell :=
  match x with
  | .ref e (a::_) _ => .ref e [a] (hashVars (cHash e) e.free [a])
  | _ => x

def checkAndStore (go : Eval ctx) (x y : Cell) (i : Nat) : M ctx Bool := fun st =>
  let (r,t) := check go Spec.maxDataChecks [x] [y] st
  if r then (true,{t with memo := t.memo.setIfInBounds i (.sameData x y)})
  else (false,t)

@[inline] def checkAt (go : Eval ctx) (x y : Cell) (i : Nat) : M ctx Bool := fun st =>
  if x.h >>> 48 ≥ weightLimit || y.h >>> 48 ≥ weightLimit then check go Spec.maxDataChecks [x] [y] st else
  match st.memo[i]? with
  | some (.sameData u v) =>
    if matchesCell x u && matchesCell y v then (true,st) else checkAndStore go x y i st
  | _ => checkAndStore go x y i st

def verifyData (go : Eval ctx) (x y : Cell) : M ctx Bool := do
  if x matches .ref (.app (.app (.app (.decl ``PSigma.fst _) ..) ..) ..) _ _ then
    let a := project x
    if ← checkAt go a y (index (mix a.h y.h)) then return true
  check go Spec.maxDataChecks [x] [y]

def indexVal (go : Eval ctx) (a : Cell) : M ctx (Option Nat) := do
  if let .fin i := a then return some i
  let .ctor ``Fin.mk [x,_] ← force go a | return none
  let .num i ← force go x | return none
  return some i

def indexPair (go : Eval ctx) (p : Cell) : M ctx (Option Cell) := do
  let .ctor ``Prod.mk [a,b] ← force go p | return none
  let some i ← indexVal go a | return none
  let some j ← indexVal go b | return none
  return some (.fact (.pair i j))

def tabArgs (go : Eval ctx) (args : Args) : M ctx (Option Args) := do
  match args with
  | [a,b,x,y] =>
    let some i ← indexVal go a | return none
    let some j ← indexVal go b | return none
    let some k ← indexVal go x | return none
    let some l ← indexVal go y | return none
    return some [.fin i,.fin j,.fin k,.fin l]
  | _ =>
    let n := args.length - 3
    let [p,x,y] := args.drop n | return none
    let some a ← indexPair go p | return none
    let some k ← indexVal go x | return none
    let some l ← indexVal go y | return none
    return some (args.take n ++ [a,.fin k,.fin l])

@[specialize] def execute (go : Eval ctx) (s : Name) (args : Args) : Def → M ctx V
  | .body x => go x [] args
  | .tab x b n => do
    if args.length == n then
      if let some ys ← tabArgs go args then return ← force go (delay b (delay x [] :: ys))
    go x [] args
  | .memo x b n trial => do
    if args.length == n then
      if !trial then return ← force go (delay b args.reverse)
      let v ← force go (delay b (hideLast args.reverse))
      unless v matches .bad do return v
    go x [] args
  | .ctor p n =>
    pure (if args.length == p + n then .ctor s (args.drop p) else .bad)
  | .recu i pre rules => do
    let some major := args[i]? | return .bad
    let some (name,fields) := unpack (← force go major) | return .bad
    let some (_,k,b) := rules.find? (·.1 == name) | return .bad
    if k != fields.length then return .bad
    go b [] (args.take pre ++ fields ++ args.drop (i+1))
  | .op op => do
    let [x,y] := args | return .bad
    let .num a ← force go x | return .bad
    let .num b ← force go y | return .bad
    return result (op a b)
  | .zero => pure (if args.isEmpty then .num 0 else .bad)
  | .succ => do
    let [x] := args | return .bad
    let .num a ← force go x | return .bad
    return result (Spec.numeral ctx.maxBytes (a+1))
  | .qmk => match args with
    | [_,_,x] => pure (.quot x)
    | _ => pure .bad
  | .qlift => do
    let _::_::_::f::_::m::as := args | return .bad
    let .quot x ← force go m | return .bad
    applyCell go f (x::as)
  | .eqrec => do
    let _::x::_::z::y::_::as := args | return .bad
    unless ← verifyData go x y do return .bad
    applyCell go z as
  | .stop => pure .bad

def Select.lookup (args fields : Args) (i : Nat) : Cell :=
  if i < 16 then getVar fields i else getVar args (i-16)

def findKey (go : Eval ctx) (ty inst x : Cell) : Nat → Cell → M ctx V
  | 0,_ => pure .bad
  | n+1,xs => do
    match ← force go xs with
    | .ctor ``List.nil [] => return .ctor ``Option.none []
    | .ctor ``List.cons [entry,rest] =>
      let .ctor ``Prod.mk [key,v] ← force go entry | return .bad
      match ← go (.decl ``BEq.beq 1) [] [ty,inst,x,key] with
      | .ctor ``Bool.true [] => return .ctor ``Option.some [v]
      | .ctor ``Bool.false [] => findKey go ty inst x n rest
      | _ => return .bad
    | _ => return .bad

def answer (b : Bool) : V :=
  let name := Derive.DecideList.boolName b
  .ctor ``Decidable.intro [.ref (.decl name 0) [] (packed name.hash 0),.dead]

-- Avoid probing short lists. Look only at the spine and keep the forced cells.
def longList (go : Eval ctx) : Nat → Cell → M ctx Bool
  | 0,_ => pure true
  | n+1,xs => do
    let .ctor ``List.cons [_,t] ← force go xs | return false
    longList go n t

def testElement (go : Eval ctx) (f x : Cell) : M ctx (Option Bool) := do
  let .ctor k (bit::_) ← applyCell go f [x] | return none
  let some (.ctorInfo info) := ctx.env.find? k | return none
  if info.induct != ``Decidable then return none
  match ← force go bit with
  | .ctor ``Bool.true [] => return some true
  | .ctor ``Bool.false [] => return some false
  | _ => return none

-- If the predicate succeeds without inspecting the element, it suffices to
-- check that the rest of the list reduces to a sequence of conses and a nil.
def probe (go : Eval ctx) (f xs : Cell) : M ctx Bool := do
  unless ← longList go 3 xs do return false
  let some true ← testElement go f .dead | return false
  return true

def allList (go : Eval ctx) (f : Cell) (uniform : Bool) : Nat → Cell → M ctx V
  | 0,_ => pure .bad
  | n+1,xs => do
    match ← force go xs with
    | .ctor ``List.nil [] => return answer true
    | .ctor ``List.cons [x,t] =>
      let some result ← (if uniform then pure (some true) else testElement go f x) | return .bad
      if result then allList go f uniform n t else return answer false
    | _ => return .bad

def seek (go : Eval ctx) : Nat → Cell → M ctx V
  | i,xs => do
    let .ctor ``List.cons [x,rest] ← force go xs | return .bad
    match i with
    | 0 => force go x
    | n+1 => seek go n rest

@[inline] def readInt (go : Eval ctx) (v : V) : M ctx V := do
  match v with
  | .int .. => return v
  | .ctor c [u] =>
    let .num n ← force go u | return .bad
    return .int c n
  | _ => return .bad

@[inline] def asInt (go : Eval ctx) (a : Cell) : M ctx V := do
  readInt go (← force go a)

namespace Scan

@[inline] def protect (x : Cell) : Cell := if x matches .demand .. then x else .demand x x.h

@[inline] def entry (f : @& Cell) (i : Nat) : Cell :=
  protect (delay (compile (.app (.bvar 0) (.bvar 1))) [f,.fin i])

@[inline] def bit (eq x z : Cell) : Cell :=
  delay (compile (.proj ``Decidable 0 (.app (.app (.bvar 0) (.bvar 1)) (.bvar 2)))) [eq,x,z]

@[inline] def guardEntry (go : Eval ctx) (eq x z : Cell) : M ctx (Option Bool) := do
  match ← force go (bit eq x z) with
  | .ctor ``Bool.true [] => return some true
  | .ctor ``Bool.false [] => return some false
  | _ => return none

def sum (add x y : Cell) : Cell :=
  delay (compile (.app (.app (.proj ``Add 0 (.bvar 0)) (.bvar 1)) (.bvar 2))) [add,x,y]

def contribution (op x y : Cell) : Cell :=
  delay (compile (.app (.app (.bvar 0) (.bvar 1)) (.bvar 2))) [op,x,y]

-- Each guard in the first input is independent of the second input.
-- Reuse the answers across all calls with the same row.
def collect (go : Eval ctx) (eq z f : Cell) (i : Nat) : Nat → M ctx (Option (List Bool))
  | 0 => pure (some [])
  | n+1 => do
    let some skip ← guardEntry go eq (entry f i) (protect z) | return none
    let some tail ← collect go eq z f (i+1) n | return none
    return some (skip::tail)

def computeRow (go : Eval ctx) (eq z f : Cell) (n i : Nat) : M ctx (Option (List Bool)) := fun st =>
  let (a,t) := collect go eq z f 0 n st
  match a with
  | none => (none,t)
  | some xs => (some xs,{t with memo := t.memo.setIfInBounds i (.row eq z f n xs)})

@[inline] def summarizeAt (go : Eval ctx) (eq z f : Cell) (n i : Nat) (heavy : Bool) : M ctx (Option (List Bool)) := fun st =>
  let fresh := fun _ : Unit => computeRow go eq z f n i st
  if heavy then fresh () else
  match st.memo[i]? with
  | some (.row e z' f' n' xs) =>
    if n == n' && matchesCell f f' && matchesCell eq e && matchesCell z z' then (some xs,st)
    else fresh ()
  | _ => fresh ()

@[inline] def summarize (go : Eval ctx) (eq z f : Cell) (n : Nat) : M ctx (Option (List Bool)) :=
  summarizeAt go eq z f n (index (mix f.h (mix eq.h z.h)))
    (f.h >>> 48 ≥ weightLimit || eq.h >>> 48 ≥ weightLimit || z.h >>> 48 ≥ weightLimit)

def loop (go : Eval ctx) (eq z op add f g : @& Cell) (i : Nat) : List Bool → M ctx Cell
  | [] => pure (protect z)
  | b::is => do
    let some skip ← (if b then pure (some true) else guardEntry go eq (entry g i) (protect z)) | return .dead
    let tail ← loop go eq z op add f g (i+1) is
    if skip then return protect tail
    return protect (sum add (contribution op (entry f i) (entry g i)) tail)

def use (go : Eval ctx) (zcode pcode : C) (arg : Args) : M ctx V := do
  let [ty,eq,z,o,mul,add,n,f,g] := arg | return .bad
  let .num k ← force go n | return .bad
  if k > 256 || ctx.maxBytes < 8 then return .bad
  let zero := delay zcode [z]
  let op := delay pcode [ty,eq,z,o,mul]
  let some is ← summarize go eq zero f k | return .bad
  force go (← loop go eq zero op add f g 0 is)

end Scan

def Pair.compare (go : Eval ctx) (x y : Cell) : M ctx (Option Bool) := do
  let .int a i ← asInt go x | return none
  let .int b j ← asInt go y | return none
  unless Fuse.signs.contains a && Fuse.signs.contains b do return none
  return some (a == b && i == j)

@[specialize] def runCode (go : Eval ctx) (s : Name) (args : Args) : Code → M ctx V
  | .scan z p => Scan.use go z p args
  | .pair tag => do
    let [x,y] := args | return .bad
    let .ctor a [u,v] ← force go x | return .bad
    let .ctor b [p,q] ← force go y | return .bad
    unless a == tag && b == tag do return .bad
    let some r ← Pair.compare go u p | return .bad
    unless r do return answer false
    let some r ← Pair.compare go v q | return .bad
    return answer r
  | .atFin => do
    let _::_::z::succ::x::extra := args | return .bad
    unless extra.length ≤ 1 do return .bad
    let .ctor ``Fin.mk [u,_] ← force go x | return .bad
    let .num k ← force go u | return .bad
    match k with
    | 0 => applyCell go z extra
    | n+1 =>
      if Spec.numBytes (n+1) ≤ ctx.maxBytes then applyCell go succ (.fin n::extra)
      else return .bad
  | .listAll => do
    let [_,_,f,xs] := args | return .bad
    allList go f (← probe go f xs) 8192 xs
  | .listGet => do
    let [_,xs,i] := args | return .bad
    let .ctor ``Fin.mk [u,_] ← force go i | return .bad
    let .num j ← force go u | return .bad
    if j ≤ 4096 then seek go j xs else return .bad
  | .eqInt => do
    let [x,y] := args | return .bad
    let .int a i ← asInt go x | return .bad
    let .int b j ← asInt go y | return .bad
    unless Fuse.signs.contains a && Fuse.signs.contains b do return .bad
    let name := Derive.DecideList.boolName (a == b && i == j)
    return .ctor ``Decidable.intro [.ref (.decl name 0) [] (packed name.hash 0),.dead]
  | .lookup => do
    let [ty,_,inst,x,xs] := args | return .bad
    findKey go ty inst x 1024 xs
  | .text => do
    if let [.label i, .label j] := args then return answer (i == j)
    let [.ref (.str a) ..,.ref (.str b) ..] := args | return .bad
    let some r := ByteEq.compare? a b | return .bad
    let name := Derive.DecideList.boolName r
    return .ctor ``Decidable.intro [.ref (.decl name 0) [] (packed name.hash 0),.dead]
  | .select ts d => do
    let len := args.length
    let some t := ts.find? (fun t => t.arity == len) | execute go s args d
    if t.rules.get.isEmpty then return ← execute go s args d
    let some (c,fs) := unpack (← force go (getVar args t.major)) | return .bad
    let some b := t.rules.get.find? (fun b => b.ctor == c && b.fields == fs.length) | execute go s args d
    applyCell go (Select.lookup args fs b.fn) (b.args.map (Select.lookup args fs))
  | .base d => execute go s args d
  | .cond dep d => do
    let [_,_,cond,a,b] := args | execute go s args d
    let .ctor c (bit::_) ← force go cond | return .bad
    let some (.ctorInfo info) := ctx.env.find? c | return .bad
    if info.induct != ``Decidable then return .bad
    let .ctor n [] ← force go bit | return .bad
    let extra := if dep then [Cell.dead] else []
    if n == ``Bool.true then applyCell go a extra
    else if n == ``Bool.false then applyCell go b extra
    else return .bad
  | .arith cs => do
    let [x,y] := args | return .bad
    let .int a i ← asInt go x | return .bad
    let .int b j ← asInt go y | return .bad
    return (cs.select a b).eval ctx.maxBytes i j

@[inline] def operand (go : Eval ctx) (e : C) (xs : Args) : M ctx V := do
  let v ← match e with
    | .app (.app (.method k) ..) .. =>
      if k.fn == ``HAdd.hAdd then go e xs [] else force go (delay e xs)
    | .app (.var _) _ .. => go e xs []
    | _ => force go (delay e xs)
  readInt go v

@[inline] def eager (go : Eval ctx) (k : Method) (x y : C) (xs args : Args) : M ctx V := do
  unless args.isEmpty do return .bad
  let some (_,d) ← getMethod ctx k | return .bad
  match d with
  | .arith cs =>
    let .int a i ← operand go x xs | return .bad
    let .int b j ← operand go y xs | return .bad
    return (cs.select a b).eval ctx.maxBytes i j
  | _ => go (.method k) [] [delay x xs,delay y xs]

@[inline] def step (go : Eval ctx) (e : @& C) (xs args : Args) : M ctx V :=
  match e with
  | .app f x .. => go f xs (delay x xs :: args)
  | .letE x b .. => go b (delay x xs :: xs) args
  | .lam b .. => match args with
    | y::ys => go b (y::xs) ys
    | [] => pure .bad
  | .var i => applyCell go (getVar xs i) args
  | .lit n => pure (if args.isEmpty then .num n else .bad)
  | .proj s i x .. => do
    let .ctor n fields ← force go (delay x xs) | return .bad
    let some (.ctorInfo info) := ctx.env.find? n | return .bad
    if info.induct != s then return .bad
    let some f := fields[i]? | return .bad
    applyCell go f args
  | .method k => do
    let [_,_] := args | return .bad
    let some (s,d) ← getMethod ctx k | return .bad
    runCode go s args d
  | .decl s u => do runCode go s args (← getDef ctx s u)
  | .str _ | .fail => pure .bad

@[noinline] def poll (n : Nat) (s : S ctx) (k : M ctx V) : V × S ctx :=
  match s.watch with
  | .active check world =>
      match check n world with
      | ⟨true, world⟩ => k {s with watch := .active check world}
      | ⟨false, world⟩ => (.bad, {s with watch := .cancelled world, fuel := 0})
  | _ => k s

def eval (ctx : @& Context) : Nat → Eval ctx
  | 0 => fun _ _ _ => pure .bad
  | depth+1 => fun e xs args s =>
    match e with
    | .app (.app (.method k) x ..) y .. => eager (eval ctx depth) k x y xs args s
    | .app f x .. => eval ctx depth f xs (delay x xs :: args) s
    | .letE x b .. => eval ctx depth b (delay x xs :: xs) args s
    | .lam b .. => match args with
      | y::ys => eval ctx depth b (y::xs) ys s
      | [] => (.bad,s)
    | _ =>
      match s.fuel with
      | 0 => (.bad,s)
      | n+1 =>
        if n.toUInt32 &&& 2047 == 2047 then
          poll (n+1) {s with fuel := n} (step (eval ctx depth) e xs args)
        else step (eval ctx depth) e xs args {s with fuel := n}

def observe : V → LBool
  | .ctor ``Bool.true [] => .true
  | .ctor ``Bool.false [] => .false
  | _ => .undef

namespace Grid
open Machine Derive

variable {ctx : Context}

def buildRows (f : Cell → M ctx Data) : List Cell → M ctx (List Data)
  | [] => pure []
  | c::cs => do
    let x ← f c
    let xs ← buildRows f cs
    return x::xs

-- Positions omitted here contain .dead, so a missed dependency stops evaluation.
def tabulate (slots : Scope) (f : Args → M ctx Data) : List Nat → Args → M ctx Data
  | [],xs => f xs
  | j::js,xs => do
    let some a := slots[j]? | return .fail
    let cells ← buildRows (fun x => tabulate slots f js (xs.set j x)) a.cells.toList
    return .node a.id cells.toArray

def integer (go : Eval ctx) (c : C) (xs : Args) : M ctx Data := do
  let .int s n ← asInt go (delay c xs) | return .fail
  if s == ``Int.ofNat then return .val (.ofNat n)
  if s == ``Int.negSucc then return .val (.negSucc n)
  return .fail

def schedule (slots : Scope) (c : C) : List Nat :=
  let ids := (List.range slots.length).filter fun i => c.free &&& ((1 : UInt64) <<< i.toUInt64) != 0
  ids.mergeSort fun i j => ((slots[i]?.map Axis.id).getD 0) ≥ ((slots[j]?.map Axis.id).getD 0)

def leaf (go : Eval ctx) (slots : Scope) (e : Expr) : M ctx Data :=
  let c := compile e
  tabulate slots (integer go c) (schedule slots c) (List.replicate slots.length .dead)

-- Saturated calls with only variable arguments amount to a permutation of the axes.
def spine? (slots : Scope) : Expr → Scope → Option (Name × Scope)
  | .app f (.bvar i),args => do spine? slots f ((← slots[i]?)::args)
  | .const s [],args => some (s,args.reverse)
  | _,_ => none

def unfold? (ctx : Context) (slots : Scope) (e : Expr) : Option (Name × Expr × Scope) := do
  let (s,ys) ← spine? slots e []
  let .defnInfo d ← ctx.env.find? s | none
  guard (d.safety == .safe && d.levelParams.isEmpty && (Spec.primitive? ctx.env ctx.maxBytes s 0).isNone)
  -- Duplicating an axis here would exceed the bound on the number of rows.
  guard (ys.length ≤ slots.length && (ys.map Axis.id).eraseDups.length == ys.length &&
    fits d.value && d.value.getNumHeadLambdas == ys.length)
  let b := d.value.getLambdaBody
  guard (b.isApp && (b.appArg!.isLambda || b.isAppOf ``HAdd.hAdd || b.isAppOf ``HMul.hMul || b.isAppOf ``ite))
  return (s,b,ys)

def compatible (a b : Axis) : Bool :=
  a.id == b.id && a.cells.size == b.cells.size &&
    (List.range a.cells.size).all fun i =>
      match a.cells[i]?, b.cells[i]? with
      | some x, some y => matchesCell x y
      | _,_ => false

def compatibleScope : Scope → Scope → Bool
  | [],[] => true
  | a::xs,b::ys => compatible a b && compatibleScope xs ys
  | _,_ => false

def memo (s : Name) (xs : Scope) (m : M ctx Data) : M ctx Data := fun st =>
  let i := index (xs.foldl (fun h a => mix h (a.id.toUInt64+1)) (s.hash + 355))
  let miss := fun _ : Unit =>
    let (v,t) := m st
    (v,{t with memo := t.memo.setIfInBounds i (.grid s xs v)})
  match st.memo[i]? with
  | some (.grid s' ys v) =>
    if s == s' && compatibleScope xs ys then (v,st) else miss ()
  | _ => miss ()

def expand (go : Eval ctx) (xs : Scope) (e : Expr) (f : Scope → Expr → M ctx Data) : M ctx Data :=
  if let some (s,body,ys) := unfold? ctx xs e then memo s ys (f ys body)
  else leaf go xs e

open Fuse
def lt : F := .var 2
def rt : F := .var 3
def pos (a : F) : Leaf := ⟨``Int.ofNat,a⟩
def neg (a : F) : Leaf := ⟨``Int.negSucc,a⟩

def addCases : Cases :=
  ⟨.ret (pos (.op .add lt rt)),
   .branch (.op .sub (.succ rt) lt) (pos (.op .sub lt (.succ rt))) (neg (.var 6)),
   .branch (.op .sub (.succ lt) rt) (pos (.op .sub rt (.succ lt))) (neg (.var 6)),
   .ret (neg (.succ (.op .add lt rt)))⟩

def mulCases : Cases :=
  ⟨.ret (pos (.op .mul lt rt)),
   .branch (.op .mul lt (.succ rt)) (pos (.num 0)) (neg (.var 6)),
   .branch (.op .mul (.succ lt) rt) (pos (.num 0)) (neg (.var 6)),
   .ret (pos (.op .mul (.succ lt) (.succ rt)))⟩

def operation (ctx : Context) (f inst : Expr) : M ctx (Option Bool) := do
  let some key := method? f inst | return none
  let some (name,.arith cs) ← getMethod ctx key | return none
  if name == ``Int.add && decide (cs = addCases) then return some true
  if name == ``Int.mul && decide (cs = mulCases) then return some false
  return none

-- Derive the arguments of a sum of the form f x₀ + ... + f xₙ.
def terms (ctx : Context) : Expr → M ctx (Option (List Cell))
  | .app (.app (.app f inst) lhs) (.app (.bvar 0) x) => do
    let some true ← operation ctx f inst | return none
    let some cs ← terms ctx lhs | return none
    return some (delay (compile x) [] :: cs)
  | .app (.bvar 0) x => pure (some [delay (compile x) []])
  | _ => pure none

def summands (ctx : Context) (s : Name) : M ctx (Option (List Cell)) := do
  let some (.defnInfo d) := ctx.env.find? s | return none
  if !(d.safety == .safe && d.levelParams.isEmpty && (Spec.primitive? ctx.env ctx.maxBytes s 0).isNone &&
       Derive.measure d.value 1024 != 0 && d.value.approxDepth < 128) then return none
  let .lam _ _ b _ := d.value | return none
  terms ctx b

def sum (i : Nat) (d : Data) : Nat → Nat → Data
  | _,0 => .fail
  | j,1 => restrict i j 16 d
  | j,n+2 => plus (sum i d (j+1) (n+1)) (restrict i j 16 d)

def readFin (go : Eval ctx) (a : Cell) : M ctx Data := do
  let .ctor ``Fin.mk [u,_] ← force go a | return .fail
  let .num k ← force go u | return .fail
  return .val (.ofNat k)

def readIndex (go : Eval ctx) (p : Option C) (c : C) (xs : Args) : M ctx Data := do
  let a := delay c xs
  if let some f := p then
    let .ctor k [] ← applyCell go (delay f []) [a] | return .fail
    if k == ``Bool.false then return .val (-1)
    if k != ``Bool.true then return .fail
  readFin go a

def tabIndex (go : Eval ctx) (slots : Scope) (p : Option C) (e : Expr) : M ctx Data :=
  let c := compile e
  tabulate slots (readIndex go p c) (schedule slots c) (List.replicate slots.length .dead)

-- A nonempty suffix changes a singleton into a list of length at least two.
def prepend (x y : Int) : Int :=
  if x == -1 then y else if y == -1 then x else .negSucc (x.toNat+1)

def filter (go : Eval ctx) (xs : Scope) (p : C) : Nat → Expr → M ctx Data
  | 0,_ => pure .fail
  | _+1,.app (.const ``List.nil [_]) _ => pure (.val (-1))
  | n+1,.app (.app (.app (.const ``List.cons [_]) _) a) as => do
    let x ← tabIndex go xs (some p) a
    let y ← filter go xs p n as
    return combine prepend 16 x y
  | _+1,_ => pure .fail

def shallow : Nat → Data → Bool
  | 0,_ | _,.fail => false
  | _+1,.val _ => true
  | n+1,.node _ xs => xs.all (shallow n)

def values : Nat → Data → List Int
  | 0,_ | _,.fail => []
  | _+1,.val z => [z]
  | n+1,.node _ xs => xs.toList.flatMap (values n)

def equalLists : Expr :=
  .proj ``Decidable 0 (.app (.app (.app (.app (.const ``instDecidableEqList [.zero])
    (.bvar 0)) (.bvar 1)) (.bvar 2)) (.bvar 3))

def verifyPair (go : Eval ctx) (inst : Cell) (x y : Int) : M ctx Bool := do
  let .ctor s [] ← force go (delay (compile equalLists)
    [.dead,inst,.fact (.picked x),.fact (.picked y)]) | return false
  return s == DecideList.boolName (x == y)

-- Check the actual equality instance on all pairs of summaries that occur.
def verifyPairs (go : Eval ctx) (inst : Cell) (a b : Data) : M ctx Bool := do
  unless shallow 16 a && shallow 16 b do return false
  let xs := (values 16 a).eraseDups
  let ys := (values 16 b).eraseDups
  if xs.length * ys.length > 64 then return false
  xs.allM fun x => ys.allM (verifyPair go inst x)

def filterOK (ctx : Context) : Bool := Id.run do
  return condOK ctx ``ite false &&
    decide (run ctx.env ctx.maxBytes [] (.app (.const ``List.nil 1) (.hole 0)) = some (.ctor ``List.nil [])) &&
    decide (Loop.detect? ctx.env ctx.maxBytes ``List.filter 1 = some .filter)

def condition (go : Eval ctx) (ok : Thunk Bool) (xs : Scope) (e : Expr) : M ctx (Option Data) := do
  let .app (.app (.app (.app (.const ``instDecidableEqList [_]) _) inst)
    (.app (.app (.app (.const ``List.filter [_]) _) pred) elems))
    (.app (.app (.app (.const ``List.cons [_]) _) t) (.app (.const ``List.nil [_]) _)) := e | return none
  unless ok.get do return none
  let a ← filter go xs (compile pred) 16 elems
  let b ← tabIndex go xs none t
  unless ← verifyPairs go (delay (compile inst) []) a b do return none
  return some (combine (fun x y => if x == y then 1 else 0) 16 a b)

def choose (q a b : Data) : Data :=
  plus (combine (fun x y => if x == 1 then y else 0) 16 q a)
    (combine (fun x y => if x == 1 then 0 else y) 16 q b)

-- Each coordinate ranges over a finite binder or the summands of a sum.
-- Compute only the rows selected by the free variables of each leaf.
-- Arithmetic combines the rows pointwise. A sum eliminates one coordinate.
def compute (go : Eval ctx) (ok : Thunk Bool) : Nat → Nat → Nat → Scope → Expr → M ctx Data
  | 0,_,_,_,_ => pure .fail
  | n+1,depth,size,xs,e => do
    match e with
    | .app (.app (.app (.app (.app (.const ``ite [_]) _) _) p) a) b =>
      let some q ← condition go ok xs p | leaf go xs e
      let l ← compute go ok n depth size xs a
      let r ← compute go ok n depth size xs b
      return choose q l r
    | .app (.const s []) (.lam _ _ b _) =>
      let some cells ← summands ctx s | return .fail
      let k := cells.length
      if k > 32 || size*k > 4096 || depth ≥ 12 then return .fail
      let d ← compute go ok n (depth+1) (size*k) (⟨depth,cells.toArray⟩ :: xs) b
      return sum depth d 0 k
    | .app (.app (.app f inst) a) b =>
      if let some add ← operation ctx f inst then
        let l ← compute go ok n depth size xs a
        let r ← compute go ok n depth size xs b
        if add then return plus l r else return times l r
      expand go xs e (compute go ok n depth size)
    | _ =>
      expand go xs e (compute go ok n depth size)

def checkDecision (go : Eval ctx) (v : V) : M ctx Bool := do
  let .ctor ``Decidable.intro [x,_] := v | return false
  let .ctor ``Bool.true [] ← force go x | return false
  return true

def checkEq (ctx : Context) (s : Name) : Bool :=
  DecideList.result true (run ctx.env ctx.maxBytes
    (sameField true :: signCase s s) (arith ``Int.instDecidableEq))

def positive : Nat → Data → Bool
  | 0,_ | _,.fail => false
  | _+1,.val z => z ≥ 0
  | n+1,.node _ xs => xs.all (positive n)

def test (go : Eval ctx) (negOK : Thunk Bool) (depth size : Nat) (xs : Scope) :
    Nat → Expr → M ctx Bool
  | 0,_ => pure false
  | n+1,e => do
    match e with
    | .app (.app (.const ``Int.instDecidableEq []) x) y =>
      let ok := Thunk.mk fun _ => filterOK ctx
      let a ← compute go ok 12 depth size xs x
      let b ← compute go ok 12 depth size xs y
      return agrees a b && (positive 16 a || negOK.get)
    | .app (.app (.app (.app (.const ``instDecidableAnd []) _) _) a) b =>
      unless ← test go negOK depth size xs n a do return false
      unless ← test go negOK depth size xs n b do return false
      checkDecision go (← go (.decl ``instDecidableAnd 0) [] [.dead,.dead,.fact .decision,.fact .decision])
    | _ => return false

def evalDecision (go : Eval ctx) (c : C) (xs : Args) : M ctx Bool := do
  checkDecision go (← go c xs [])

-- Enumerate outer binders first. Before the last two loops, try to prove
-- the body with both indices unavailable. This covers zero rows in sparse
-- products where the remaining factors need never be inspected.
def enumerate (go : Eval ctx) (slots : Scope) (c : C) : List Nat → Args → M ctx Bool
  | [],xs => evalDecision go c xs
  | j::js,xs => do
    if ← (if js.length == 1 then evalDecision go c xs else pure false) then return true
    let some a := slots[j]? | return false
    if a.cells.size = 0 then return false
    a.cells.toList.allM fun x => enumerate go slots c js (xs.set j x)

def visit (go : Eval ctx) (slots : Scope) (e : Expr) : M ctx Bool :=
  let c := compile e
  enumerate go slots c (schedule slots c).reverse (List.replicate slots.length .dead)

def arithmetic (e : Expr) :=
  e.isAppOfArity ``Int.instDecidableEq 2 || e.isAppOfArity ``instDecidableAnd 4

def quantifier : Expr :=
  .app (.app (.app (.const ``Nat.decidableForallFin []) (.bvar 0)) (.bvar 1)) (.bvar 2)

def all (go : Eval ctx) : Nat → Nat → Nat → Scope → Expr → M ctx Bool
  | 0,_,_,_,_ => pure false
  | n+1,depth,size,xs,e => do
    match e with
    | .app (.app (.app (.const ``Nat.decidableForallFin []) l) _) (.lam _ _ b _) =>
      let .num k ← force go (delay (compile l) []) | return false
      if k == 0 || k > 32 || size*k > 4096 || depth ≥ 12 then return false
      let cs := (List.range k).toArray.map Cell.fin
      unless ← all go n (depth+1) (size*k) (⟨depth,cs⟩::xs) b do return false
      let v ← force go (delay (compile quantifier) [.known k,.dead,.fact (.predicate k)])
      checkDecision go v
    | _ =>
      unless arithmetic e do return ← visit go xs e
      unless checkEq ctx ``Int.ofNat do return false
      test go (Thunk.mk fun _ => checkEq ctx ``Int.negSucc) depth size xs 8 e

def mkFin : Pattern :=
  .app (.app (.app (.const ``Fin.mk 0) (.hole 1)) (.hole 0)) (.hole 1)

def ready (ctx : Context) : Bool :=
  decide (run ctx.env ctx.maxBytes [] mkFin = some (.ctor ``Fin.mk [.hole 0,.hole 1])) &&
  decide (run ctx.env ctx.maxBytes [] (.const ``Bool.true 0) = some (.ctor ``Bool.true []))

def runGrid (go : Eval ctx) (e : Expr) : M ctx V := do
  if ctx.maxBytes < 8 then return .bad
  let .app (.app (.const ``Decidable.decide []) _) d := e | return .bad
  unless ready ctx do return .bad
  unless ← all go 12 0 1 [] d do return .bad
  go (.decl ``Decidable.decide 0) [] [.dead,.fact .decision]

def candidate : Expr → Bool
  | .app (.app (.const ``Decidable.decide []) _)
      (.app (.app (.app (.const ``Nat.decidableForallFin []) _) _) (.lam _ _ b _)) =>
    b.isAppOf ``Nat.decidableForallFin
  | _ => false

def tryEval (go : Eval ctx) (e : Expr) : M ctx V := do
  if candidate e then
    let v ← runGrid go e
    if let .bad := v then go (compile e) [] [] else return v
  else go (compile e) [] []

end Grid

namespace Batch
open Derive

-- Only abstract string literals in closed constructor and application trees.
def collect : Expr → Array String → Array String
  | .app f x, a => collect x (collect f a)
  | .lit (.strVal s), a => if a.size ≥ 48 || a.contains s then a else a.push s
  | _, a => a

def template (a : Array String) : Expr → Expr
  | .app f x => .app (template a f) (template a x)
  | .lit (.strVal s) => .bvar (a.idxOf s)
  | e => e

def check (a : Array String) : Expr → Expr → Bool
  | .app f x, .app g y => check a f g && check a x y
  | .bvar i, .lit (.strVal s) => a[i]? == some s
  | .const s us, .const t vs => s == t && us.length == vs.length
  | .lit (.natVal n), .lit (.natVal m) => n == m
  | _, _ => false

def distinct (a : Array String) : Bool :=
  let ids := List.range a.size
  ids.all fun i => ids.all fun j =>
    match a[i]?,a[j]? with
    | some x,some y => ByteEq.compare? x y == some (i == j)
    | _,_ => false

def verify (f t : Expr) (n : Nat) : Expr → Bool
  | .app (.app (.app (.const ``List.cons [_]) _) x) xs =>
    let q := Expr.app f x
    let a := collect q #[]
    n == a.size && check a t q && distinct a && verify f t n xs
  | .app (.const ``List.nil [_]) _ => true
  | _ => false

def root : Pattern :=
  .app (.app (.const ``Decidable.decide 0) (.hole 1))
    (.app (.app (.const ``instDecidableEqBool 0) (.hole 0)) (.const ``Bool.true 0))

def prepare (ctx : Context) (e : Expr) : Option (Expr × Nat) := do
  let .app (.app (.const ``Decidable.decide []) _)
      (.app (.app (.const ``instDecidableEqBool []) (.app (.app (.app (.const ``List.all [_]) _) (.const s [])) f))
         (.const ``Bool.true [])) := e | none
  let .defnInfo d ← ctx.env.find? s | none
  guard (d.levelParams.isEmpty && d.safety == .safe && (Spec.primitive? ctx.env ctx.maxBytes s 0).isNone)
  let .app (.app (.app (.const ``List.cons [_]) _) x) (.app (.app (.app (.const ``List.cons [_]) _) _) _) := d.value | none
  guard (fits d.value && Derive.measure f 512 != 0)
  let q := Expr.app f x
  let a := collect q #[]
  guard (a.size > 0)
  let t := template a q
  guard (verify f t a.size d.value)
  guard (decide (Loop.detect? ctx.env ctx.maxBytes ``List.all 1 = some .all))
  guard (decide (run ctx.env ctx.maxBytes [] root = some (.call 0 [])))
  guard (decide (run ctx.env ctx.maxBytes [] (.app (.const ``List.nil 1) (.hole 0)) = some (.ctor ``List.nil [])))
  return (t,a.size)
end Batch

def beginEval (ctx : Context) (e : Expr) (n : Nat) (w : Watch) : V × S ctx :=
  let s := initial ctx n w
  match Batch.prepare ctx e with
  | none => Grid.tryEval (eval ctx 8192) e s
  | some (t,k) =>
    let (v,st) := eval ctx 8192 (compile t) ((List.range k).map Cell.label) [] s
    match v with
    | .ctor ``Bool.true [] => (v,st)
    | _ => (.bad,st)

def evalBool (env : Decls) (e : Expr) (steps : Nat) (maxBytes := 134217728) : LBool :=
  if e.hasLooseBVars || e.hasFVar || e.hasMVar || !fits e then .undef else
  let ctx := Context.mk env maxBytes
  observe (beginEval ctx e steps .none).1

def evalWith (env : Decls) (e : Expr) (steps maxBytes : Nat)
    (check : Nat → BaseIO Bool) : BaseIO (Option LBool) := fun world =>
  if e.hasLooseBVars || e.hasFVar || e.hasMVar || !fits e then ⟨some .undef, world⟩ else
  let ctx := Context.mk env maxBytes
  let (v,s) := beginEval ctx e steps (.active check world)
  match s.watch with
  | .active _ w => ⟨some (observe v), w⟩
  | .cancelled w => ⟨none, w⟩
  | .none => ⟨none, world⟩

-- Nested finite quantification repeats calls under different substitutions.
def candidate (e : Expr) : Bool :=
  match e with
  | .app (.app (.const ``Decidable.decide []) p) inst =>
    inst.getAppFn.isConstOf ``Nat.decidableForallFin ||
      (p.isAppOfArity ``Eq 3 && p.appFn!.appArg!.isApp &&
       (p.appFn!.appArg!.appArg!.isAppOfArity ``List.finRange 1 ||
        (p.appFn!.appArg!.isAppOfArity ``List.all 3 && p.appFn!.appArg!.appFn!.appArg!.isConst)))
  | _ => false

end Lean.Kernel.Nbe.Graph
