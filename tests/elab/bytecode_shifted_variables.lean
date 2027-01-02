import Lean

/-!
Shifts the stack slots of all variables in the functions of `Programs` by `k` and checks that the
result of `Programs.main` stays the same. If `k` is 200 or more, the interpreter copies variables to
low stack slots. There are two ways to shift: `k` unused variables or `k` unused parameters in front
of the others. The test also decodes the bytecode of all functions.
-/

namespace Programs

/-! ## Constructor objects with scalar fields -/

structure S where
  (a : UInt64) (b : UInt8) (c : Float) (u : USize) (d : UInt16) (e : UInt32) (n : Nat) (s : String)

@[noinline] def S.update (p : S) (x : UInt64) : S :=
  { p with a := p.a + x, b := p.b + 1, u := p.u + 3, n := p.n + 1, c := p.c * 2, e := p.e + 9 }

@[noinline] def S.sum (p : S) : Nat :=
  p.a.toNat + p.b.toNat + p.c.toUInt64.toNat + p.u.toNat + p.d.toNat + p.e.toNat + p.n + p.s.length

def scalarFields (n : Nat) : Nat :=
  let p : S := ⟨n.toUInt64, 3, 2.0, 5, 6, 7, n, "abc"⟩
  ((p.update 5).update 6).sum

/-- `p` is shared at the call of `update`. -/
def sharedObject (n : Nat) : Nat :=
  let p : S := ⟨n.toUInt64, 3, 2.0, 5, 6, 7, n, "abc"⟩
  (p.update 1).sum + p.sum

/-! ## Constructor objects with many fields -/

structure Big where (a b c d e f g h i j k : Nat)

@[noinline] def Big.mk' (n : Nat) : Big :=
  ⟨n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7, n + 8, n + 9, n + 10⟩
@[noinline] def Big.swap (b : Big) : Big := { b with a := b.k, k := b.a, e := b.e + b.f }
@[noinline] def ten (a b c d e f g h i j : Nat) : Nat :=
  a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j

def manyFields (n : Nat) : Nat :=
  let b := Big.mk' n
  let c := b.swap.swap.swap
  ten c.a c.b c.c c.d c.e c.f c.g c.h c.i c.k + b.a

inductive Tree where
  | leaf
  | node (l : Tree) (k v : Nat) (r : Tree) (red : Bool)

@[noinline] def Tree.insert : Tree → Nat → Nat → Tree
  | .leaf, k, v => .node .leaf k v .leaf true
  | .node l k' v' r c, k, v =>
    if k < k' then .node (l.insert k v) k' v' r c
    else if k == k' then .node l k v r c
    else .node l k' v' (r.insert k v) (!c)

def Tree.sum : Tree → Nat
  | .leaf => 0
  | .node l k v r c => l.sum + k * v + r.sum + c.toNat

def trees (n : Nat) : Nat := Id.run do
  let mut t := Tree.leaf
  for i in [0:n] do t := t.insert (i * 7 % 13) i
  return t.sum + (t.insert 5 1000).sum

/-! ## Calls, closures and jumps -/

partial def tailCall10 (n a b c d e f g h i : Nat) : Nat :=
  if n == 0 then ten a b c d e f g h i 1 else tailCall10 (n - 1) b c d e f g h i a
partial def tailCall3 (n a b : Nat) : Nat :=
  if n == 0 then a * 100 + b else tailCall3 (n - 1) b (a + n)

@[noinline] def apply6 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (x : Nat) : Nat :=
  f x (x + 1) (x + 2) (x + 3) (x + 4) (x + 5)
@[noinline] def apply3 (f : Nat → Nat → Nat → Nat) (x : Nat) : Nat := f x (x + 1) (x + 2) + f x x x

def closures (n : Nat) : Nat :=
  apply6 (fun a b c d e f => a * b + c * d + e * f + n) n + apply3 (fun a b c => a * b + c + n) n +
    apply3 (ten n 1 2 3 4 5 6) n

def loops (n : Nat) : Nat := Id.run do
  let mut a := #[]
  let mut s := 0
  for i in [0:n] do
    a := a.push (i * i)
    if i % 3 == 0 then s := s + a[i / 2]! else continue
  for x in a do s := s + x
  a := (a.set! 1 77).swapIfInBounds 0 1
  return s + a[0]!

def firstLarge (n : Nat) : Except String Nat := do
  let mut s := 0
  for i in [0:n] do
    if i == 20 then throw s!"large {s}"
    s := s + i
  return s

/-! ## Operations with their own instructions -/

def floats (n : Nat) : Nat := Id.run do
  let mut x : Float := 1.5
  for i in [0:n] do x := x * 1.25 + i.toFloat / 3.0
  let y : Float32 := x.toFloat32 * 2
  return x.toUInt64.toNat + y.toUInt64.toNat

def strings (n : Nat) : Nat :=
  let s := toString n ++ "αβ" ++ "x".pushn 'q' n
  s.length + s.foldl (fun a c => a + c.toNat) 0

def integers (n : Nat) : Nat :=
  let i : Int := (n : Int) - 10
  (i * i - 3 * i).toNat + (if i < 0 then 1 else 2) + (n.toUSize <<< 3 ^^^ 5).toNat +
    (n.toUInt8 - 7).toNat + ((n.toUInt32 * 77) >>> 2).toNat

def main (n : Nat) : List Nat :=
  [scalarFields n, sharedObject n, manyFields n, trees n, closures n, loops n,
   tailCall10 n 1 2 3 4 5 6 7 8 9, tailCall3 n 4 5, floats n, strings n, integers n,
   match firstLarge n with | .ok a => a | .error e => e.length + 1000]

end Programs

open Lean IR

inductive Mode where
  | variables | parameters
  deriving Repr, BEq

/-- `k` is the distance by which variables move, and `ds` contains the names of the functions. -/
structure Context where
  mode : Mode
  k : Nat
  ds : NameSet

namespace Context
variable (c : Context)

def name (f : Name) : Name := if c.ds.contains f then `Shifted ++ f else f

/-- Whether `f` gets `k` unused parameters. `main` keeps its type, because the test calls it. -/
def moreParams (f : Name) : Bool :=
  c.mode == .parameters && c.ds.contains f && !(``Programs.main).isPrefixOf f

def var (x : VarId) : VarId := ⟨x.idx + c.k⟩
def param (x : Param) : Param := { x with x := c.var x.x }
def arg : Arg → Arg
  | .var x => .var (c.var x)
  | .erased => .erased
def args (f : Name) (xs : Array Arg) : Array Arg :=
  (if c.moreParams f then .replicate c.k .erased else #[]) ++ xs.map c.arg

def expr : IR.Expr → IR.Expr
  | .ctor i ys => .ctor i (ys.map c.arg)
  | .reset n x => .reset n (c.var x)
  | .reuse x i u ys => .reuse (c.var x) i u (ys.map c.arg)
  | .proj i x => .proj i (c.var x)
  | .uproj i x => .uproj i (c.var x)
  | .sproj n o x => .sproj n o (c.var x)
  | .fap f ys m => .fap (c.name f) (c.args f ys) m
  | .pap f ys m => .pap (c.name f) (c.args f ys) m
  | .ap x ys => .ap (c.var x) (ys.map c.arg)
  | .box t x => .box t (c.var x)
  | .unbox x => .unbox (c.var x)
  | .lit l => .lit l
  | .isShared x => .isShared (c.var x)

partial def body : FnBody → FnBody
  | .vdecl x t e b => .vdecl (c.var x) t (c.expr e) (body b)
  | .jdecl j xs v b => .jdecl j (xs.map c.param) (body v) (body b)
  | .set x i y b => .set (c.var x) i (c.arg y) (body b)
  | .setTag x i b => .setTag (c.var x) i (body b)
  | .uset x i y b => .uset (c.var x) i (c.var y) (body b)
  | .sset x i o y t b => .sset (c.var x) i o (c.var y) t (body b)
  | .inc x n o p b => .inc (c.var x) n o p (body b)
  | .dec x n o p b => .dec (c.var x) n o p (body b)
  | .del x b => .del (c.var x) (body b)
  | .case t x ty alts => .case t (c.var x) ty <| alts.map fun
    | .ctor i b => .ctor i (body b)
    | .default b => .default (body b)
  | .ret x => .ret (c.arg x)
  | .jmp j ys => .jmp j (ys.map c.arg)
  | .unreachable => .unreachable

def decl : Decl → Decl
  | .fdecl f xs t b info =>
    let xs := xs.map c.param
    let b := c.body b
    let info := { info with maxVar := info.maxVar + c.k }
    if c.moreParams f then
      let unused := (Array.range c.k).map fun i =>
        { x := ⟨i + 1⟩, borrow := false, ty := .tagged : Param }
      .fdecl (c.name f) (unused ++ xs) t b info
    else
      let b := c.k.fold (init := b) fun i _ b => .vdecl ⟨i + 1⟩ .tagged (.lit (.num 1)) b
      .fdecl (c.name f) xs t b info
  | d => d

end Context

/-- info: wrong: [] -/
#guard_msgs in
run_meta
  let env ← getEnv
  let ds := (declMapExt.getState env).foldl (init := #[]) fun ds _ d =>
    if d matches .fdecl .. && d.params.size > 0 && !(`Context).isPrefixOf d.name then ds.push d
    else ds
  let names : NameSet := ds.foldl (·.insert ·.name) {}
  let inputs := [2, 3, 7, 25]
  let mut wrong := #[]
  for mode in [Mode.variables, .parameters] do
    for k in [100, 195, 199, 200, 201, 1000] ++ (List.range 40).map (225 + ·) do
      let c : Context := { mode, k, ds := names }
      let env := ds.foldl (fun env d => declMapExt.addEntry env (c.decl d)) env
      let main ← ofExcept <| unsafe env.evalConst (Nat → List Nat) {} (c.name ``Programs.main)
      unless inputs.map main == inputs.map Programs.main do wrong := wrong.push (repr mode, k)
      for d in ds do
        if let .error e ← Compiler.Bytecode.Format.formatDecl env {} (c.decl d) then
          throwError "{d.name}, {repr mode} {k}: {e}"
  logInfo m!"wrong: {wrong.toList}"
