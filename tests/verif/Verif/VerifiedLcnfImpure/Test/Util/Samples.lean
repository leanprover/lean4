/-!
Plain Lean definitions exercising the impure LCNF compiler pipeline. `Test/DiffTest/Dump.lean` runs
the real compiler's impure passes on their mono declarations to produce JSON traces for
differential testing and precondition checking.

This file is deliberately not a `module`: module files postpone compilation, so their mono
declarations would not be available in the `.olean`.
-/

namespace VerifSamples

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)

def Tree.insert (t : Tree Nat) (x : Nat) : Tree Nat :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r =>
    if x < v then .node (l.insert x) v r
    else if v < x then .node l v (r.insert x)
    else t

def Tree.size : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def Tree.mirror : Tree α → Tree α
  | .leaf => .leaf
  | .node l v r => .node r.mirror v l.mirror

def Tree.toList : Tree α → List α
  | .leaf => []
  | .node l v r => l.toList ++ v :: r.toList

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def mapAdd (n : Nat) (xs : List Nat) : List Nat :=
  xs.map (· + n)

def zipWithIdx : List α → Nat → List (Nat × α)
  | [], _ => []
  | x :: xs, i => (i, x) :: zipWithIdx xs (i + 1)

def myReverse (xs : List α) : List α :=
  go xs []
where
  go : List α → List α → List α
    | [], acc => acc
    | x :: xs, acc => go xs (x :: acc)

structure Pixel where
  r : UInt8
  g : UInt8
  b : UInt8
  alpha : Float
  id : UInt64
  pos : USize
  name : String

def Pixel.brighten (p : Pixel) (d : UInt8) : Pixel :=
  { p with r := p.r + d, g := p.g + d, b := p.b + d }

def Pixel.weight (p : Pixel) : Float :=
  p.alpha * (p.r.toNat.toFloat + p.g.toNat.toFloat + p.b.toNat.toFloat)

def Pixel.key (p : Pixel) : UInt64 :=
  p.id + p.pos.toUInt64

def mkPixel (n : Nat) : Pixel :=
  { r := n.toUInt8, g := 0, b := 255, alpha := 0.5, id := n.toUInt64, pos := n.toUSize, name := s!"px{n}" }

inductive Color where
  | red | green | blue | yellow | cyan | magenta
  deriving Inhabited

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .yellow
  | .yellow => .cyan
  | .cyan => .magenta
  | .magenta => .red

def Color.isWarm : Color → Bool
  | .red | .yellow | .magenta => true
  | _ => false

def Color.code : Color → Nat
  | .red => 1
  | .green => 2
  | .blue => 3
  | _ => 4

def Color.code2 : Color → UInt32
  | .red => 7
  | .green => 7
  | .blue => 7
  | .yellow => 9
  | .cyan => 7
  | .magenta => 7

def arraySum (xs : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    s := s + x
  return s

def arrayDouble (xs : Array Nat) : Array Nat :=
  xs.map (· * 2)

def arrayPushRange (n : Nat) : Array Nat := Id.run do
  let mut arr := #[]
  for i in [0:n] do
    arr := arr.push (i * i)
  return arr

def arraySwapFirst (xs : Array UInt64) : Array UInt64 :=
  if h : 1 < xs.size then
    xs.swap 0 1
  else
    xs

def byteArraySum (b : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for x in b do
    s := s + x.toUInt64
  return s

def adder (n : Nat) : Nat → Nat :=
  fun m => n + m

def applyTwice (f : α → α) (x : α) : α :=
  f (f x)

def useClosures (n : Nat) : Nat :=
  applyTwice (adder n) n + applyTwice (· * 3) n

def compose3 (f : Nat → Nat) (g : Nat → Nat) (h : Nat → Nat) : Nat → Nat :=
  f ∘ g ∘ h

def partialApp (xs : List Nat) (k : Nat) : List Nat :=
  xs.map (Nat.add k) |>.filter (Nat.ble k)

def classify (n : Nat) (b : Bool) : String :=
  let s := if n % 2 == 0 then "even" else "odd"
  let t := match b, n with
    | true, 0 => "zero"
    | true, _ => "pos"
    | false, _ => "any"
  s ++ "-" ++ t

def nestedMatch (x : Option (Option Nat)) (y : List Nat) : Nat :=
  match x, y with
  | some (some a), b :: _ => a + b
  | some none, [] => 1
  | some none, _ :: bs => bs.length
  | none, [_] => 2
  | none, _ => 3
  | some (some a), [] => a

def joinPoint (n : Nat) (b : Bool) : Nat :=
  let x := if b then n + 1 else n * 2
  let y := match n with
    | 0 => x
    | 1 => x + 1
    | _ => x + 2
  x * y

def strOps (s : String) : String :=
  if s.isEmpty then "empty"
  else if s.startsWith "a" then s.toUpper ++ "!" else s ++ s

def strLen (xs : List String) : Nat :=
  xs.foldl (fun acc s => acc + s.length) 0

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n

def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

mutual
inductive Expr' where
  | num (n : Nat)
  | add (a b : Expr')
  | block (s : Stmts)

inductive Stmts where
  | nil
  | cons (e : Expr') (rest : Stmts)
end

mutual
def Expr'.eval : Expr' → Nat
  | .num n => n
  | .add a b => a.eval + b.eval
  | .block s => s.evalLast

def Stmts.evalLast : Stmts → Nat
  | .nil => 0
  | .cons e .nil => e.eval
  | .cons _ rest => rest.evalLast
end

def optionBox (x : Option UInt32) : Option UInt32 :=
  match x with
  | some v => some (v + 1)
  | none => some 0

def optionBool (xs : List Bool) : Option Bool :=
  match xs with
  | [] => none
  | b :: _ => some (!b)

def boolArr (xs : Array Bool) : Nat :=
  xs.foldl (fun acc b => if b then acc + 1 else acc) 0

def floatStuff (x : Float) (n : Nat) : Float :=
  if x > 1.0 then x * n.toFloat else x / 2.0

def mapOption (f : Nat → Nat) : Option Nat → Option Nat
  | some x => some (f x)
  | none => none

def updatePairs : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (a, b) :: xs => (b, a + b) :: updatePairs xs

def replaceHead (xs : List Nat) (y : Nat) : List Nat :=
  match xs with
  | [] => [y]
  | _ :: ys => y :: ys

def sumPairs (xs : Array (Nat × Nat)) : Nat × Nat :=
  xs.foldl (fun (a, b) (c, d) => (a + c, b + d)) (0, 0)

def unaryNat (n : Nat) : Nat :=
  match n with
  | 0 => 100
  | 1 => 200
  | 2 => 200
  | 3 => 200
  | _ => 300

def uint64Match (x : UInt64) : UInt64 :=
  match x with
  | 0 => 5
  | 1 => 5
  | _ => x * 2

def charStuff (c : Char) : Bool :=
  c.isAlpha || c == '_'

def exceptStuff (n : Nat) : Except String Nat :=
  if n == 0 then .error "zero" else .ok (n - 1)

def stateLoop (n : Nat) : StateM Nat Unit := do
  for i in [0:n] do
    modify (· + i)

def runState (n : Nat) : Nat :=
  (stateLoop n |>.run 0).2

def ioStuff (n : Nat) : IO Nat := do
  let r ← IO.mkRef 0
  for i in [0:n] do
    r.modify (· + i)
  r.get

def thunkStuff (n : Nat) : Nat :=
  let t := Thunk.mk fun _ => n * n
  t.get + t.get

structure Wrapper where
  val : Nat
  flag : Bool
  small : UInt16

def Wrapper.bump (w : Wrapper) : Wrapper :=
  if w.flag then { w with val := w.val + 1, small := w.small + 1 } else w

def Wrapper.mk' (n : Nat) : Wrapper :=
  ⟨n, n > 10, n.toUInt16⟩

def sameBranches (n : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | [] => [n]
  | [_] => [n]
  | _ => xs

def unreachableBranch (xs : List Nat) (h : xs ≠ []) : Nat :=
  match xs, h with
  | x :: _, _ => x

def deepNested (a b c : Option Nat) : Nat :=
  match a with
  | some x =>
    match b with
    | some y =>
      match c with
      | some z => x + y + z
      | none => x + y
    | none => x
  | none =>
    match c with
    | some z => z
    | none => 0

def nestedSame (c : Color) (o : Option Nat) (xs : List Nat) : Nat :=
  match c, o with
  | .red, some n => n + xs.length
  | .green, some n => n + xs.length
  | .blue, some n => n + xs.length
  | .cyan, some n => n * xs.length
  | _, _ => 0

def sameWithJoin (c : Color) (a b : Nat) : Nat :=
  match c with
  | .red =>
    let x := if a < b then a else b
    x * x + x
  | .green =>
    let x := if a < b then a else b
    x * x + x
  | .blue => a
  | _ =>
    let x := if a < b then a else b
    x * x + x

def ctorArms (c : Color) (xs : List Nat) : List Nat :=
  match c, xs with
  | .red, y :: ys => ys ++ [y]
  | .green, y :: ys => ys ++ [y]
  | .yellow, y :: ys => y :: y :: ys
  | _, _ => xs

def treeArms (c : Color) (t : Tree Nat) : Nat :=
  match c with
  | .red | .green | .blue => t.size + 1
  | .yellow => t.size
  | .cyan | .magenta =>
    match t with
    | .leaf => 0
    | .node _ v _ => v

def scalarArms (x : UInt8) (p : Pixel) : UInt8 :=
  match x with
  | 0 => p.r
  | 1 => p.g
  | 2 => p.r
  | 3 => p.r
  | _ => p.b

def stringArms (s : String) (n : Nat) : String :=
  match n with
  | 0 => s ++ "a"
  | 1 => s ++ "b"
  | 2 => s ++ "a"
  | _ => s ++ "a"

def allExplicit (c : Color) (o : Option Nat) : Nat :=
  match c with
  | .red => match o with | some n => n + 1 | none => 0
  | .green => match o with | some n => n + 1 | none => 0
  | .blue => match o with | some n => n + 1 | none => 0
  | .yellow => 5
  | .cyan => match o with | some n => n + 1 | none => 0
  | .magenta => 6

def allExplicitList (c : Color) (xs : List Nat) : List Nat :=
  match c with
  | .red => match xs with | y :: ys => y :: y :: ys | [] => []
  | .green => match xs with | y :: ys => y :: y :: ys | [] => []
  | .blue => xs
  | .yellow => match xs with | y :: ys => y :: y :: ys | [] => []
  | .cyan => []
  | .magenta => match xs with | y :: ys => y :: y :: ys | [] => []

def allExplicitTree (c : Color) (t : Tree Nat) : Tree Nat :=
  match c with
  | .red => match t with | .node l v r => .node r v l | .leaf => .leaf
  | .green => .leaf
  | .blue => match t with | .node l v r => .node r v l | .leaf => .leaf
  | .yellow => t
  | .cyan => match t with | .node l v r => .node r v l | .leaf => .leaf
  | .magenta => match t with | .node l v r => .node l (v + 1) r | .leaf => .leaf

inductive Shape where
  | circle (r : Nat)
  | square (s : Nat)
  | tri (a : Nat) (b : Nat)
  | blobA (xs : List Nat)
  | blobB (xs : List Nat)
  | poly (n : Nat) (pts : Array (Nat × Nat))

def Shape.firstDim : Shape → Nat
  | .circle r => r + 1
  | .square s => s + 1
  | .tri a _ => a * 2
  | .blobA _ => 0
  | .blobB _ => 0
  | .poly n _ => n + 1

def Shape.nested : Shape → Nat
  | .circle r => match r with | 0 => 1 | n + 1 => n
  | .square r => match r with | 0 => 1 | n + 1 => n
  | .tri a b => a + b
  | .blobA xs => match xs with | [] => 0 | y :: ys => y + ys.length
  | .blobB xs => match xs with | [] => 0 | y :: ys => y + ys.length
  | .poly _ pts => pts.size

def Shape.grow (s : Shape) (k : Nat) : Shape :=
  match s with
  | .circle r => .circle (r + k)
  | .square r => .circle (r + k)
  | .tri a b => .tri b a
  | .blobA xs => .blobA (match xs with | [] => [k] | y :: ys => (y + k) :: ys)
  | .blobB xs => .blobA (match xs with | [] => [k] | y :: ys => (y + k) :: ys)
  | .poly n pts => .poly (n + k) (pts.push (k, k))

def Shape.withJoin (s : Shape) (k : Nat) : Nat :=
  match s with
  | .circle r =>
    let x := if r < k then r else k
    x * x + x
  | .square r =>
    let x := if r < k then r else k
    x * x + x
  | .tri a _ => a
  | .blobA xs | .blobB xs =>
    let n := match xs with | [] => k | y :: _ => y
    n + n
  | .poly n _ => n

/--
`elimDeadBranches` knows that this returns `some`, and no simplifier runs after it in the mono
phase, so code that only the `none` arms use reaches `elimDeadVars` dead (`deadJoin`, `deadStores`).
-/
@[noinline] def alwaysSome (n : Nat) : Option Nat := some (n + 1)

def deadJoin (n : Nat) (b c : Bool) : Nat :=
  match alwaysSome n, b, c with
  | some a, _, _ => a
  | none, true, true => 1
  | _, _, _ => n * n + n + 5

def deadJoin2 (n : Nat) (xs : List Nat) (b : Bool) : Nat :=
  let r :=
    match alwaysSome n, xs, b with
    | some a, _, _ => a
    | none, [], true => 1
    | none, [x], _ => x
    | _, _, _ => n * n + n + 5
  r * r + n

def act : IO Unit := IO.println "act"

def ioIgnore (f : Unit → IO Nat) (r : IO.Ref Nat) : IO Unit := do
  let _ ← f ()
  let _ ← r.get
  act
  let _ ← r.modifyGet fun x => (x, x + 1)
  r.set 3

def projDead (p : Pixel) (xs : List (Nat × Nat)) : Nat :=
  match xs with
  | [] => p.r.toNat
  | (a, _) :: _ => a + p.id.toNat

def baseIgnore (f : Unit → BaseIO Unit) (g : Nat → BaseIO Nat) : BaseIO Unit := do
  f ()
  let _ ← g 3
  f ()

structure Rec where
  a : UInt64
  p : USize
  b : Nat

@[noinline] def consume (r : Rec) : Nat := r.b + r.a.toNat + r.p.toNat

/-- `r` is allocated with `sset`/`uset` stores, but only used in arms that become unreachable. -/
def deadStores (n : Nat) (u : UInt64) (w : USize) : Nat :=
  let r : Rec := ⟨u + 1, w + 2, n⟩
  match alwaysSome n with
  | some a =>
    match alwaysSome a with
    | some x => x
    | none => consume r + 1
  | none => consume r + 2

/-! Samples for `pushProj`. -/

/-- `x` is used in both arms, `y` and `z` (projections of a projection) only in one each. -/
def pushSome (p : Nat × Nat × Nat) (b : Bool) : Nat :=
  match p with
  | (x, y, z) =>
    match b with
    | true => x + y
    | false => x * z

/-- Projections pushed through two levels of nested `cases`. -/
def pushNested (o : Option (Nat × Nat)) (xs : List Nat) : Nat :=
  match o with
  | some (a, b) =>
    match xs with
    | [] => a
    | y :: ys =>
      match ys with
      | [] => b + y
      | _ :: _ => a * b
  | none => 0

/-- The projections sit in the body of a join point. -/
def pushInJp (b : Bool) (p q : Nat × Nat) (c : Bool) : Nat :=
  let t := if b then p else q
  match t with
  | (x, y) => if c then x + 1 else y * 2

/-- Scalar projections (`sproj`) and an object projection, each used in some arms only. -/
def pushScalar (p : Pixel) (c : Color) : UInt8 :=
  match p with
  | { r, g, b, name, .. } =>
    match c with
    | .red => r + g
    | .green => b
    | .blue => r + name.length.toUInt8
    | _ => 0

/-- `USize` projections (`uproj`). -/
def pushUSize (p : Pixel) (b : Bool) : USize :=
  match p with
  | { pos, id, .. } => if b then pos + 1 else id.toUSize

/-- `o` is the discriminant of the inner `cases` and stays, `n` is pushed. -/
def pushDiscr (p : Option Nat × Nat) : Nat :=
  match p with
  | (o, n) =>
    match o with
    | some x => x + n
    | none => n

/-- `a` stays since the discriminant `q` depends on it, `c` is pushed. -/
def pushDepDiscr (p : (Option Nat × Nat) × Nat) : Nat :=
  match p with
  | ((q, n), c) =>
    match q with
    | some x => x + c
    | none => n

/-- Projections of a structure that are only used after the `cases` in one arm. -/
def pushUnused (p : Nat × Nat) (xs : List Nat) : Nat :=
  match p with
  | (x, y) =>
    match xs with
    | [] => 0
    | [_] => x
    | _ :: _ :: _ => y

/-- A join point between the projections and the `cases` stops the pushing. -/
def pushBlocked (p : Nat × Nat) (b c : Bool) : Nat :=
  match p with
  | (x, y) =>
    let r := if b then x else y
    match c with
    | true => r + x
    | false => r + y

/-! Samples for `resetReuse`. -/

/-- Two nested `cases` whose cells are both reused for constructors of the same type. -/
def swapAll : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (a, b) :: xs => (b, a) :: swapAll xs

/-- `Option.some` and `Except.ok` have the same layout, so only the relaxed run reuses the cell. -/
def optToExcept : Option Nat → Except String Nat
  | some x => .ok (x + 1)
  | none => .error "none"

/-- A `Prod.mk` cell reused for a `PSigma.mk`, again only in the relaxed run. -/
def pairToSigma (p : Nat × List Nat) : (_ : Nat) ×' List Nat :=
  match p with
  | (n, xs) => ⟨n + 1, 0 :: xs⟩

/-- Both reuse candidates of the second run are blocked: `xs` was already reset by the first run. -/
def mixedReuse (xs : List Nat) (o : Option Nat) : List Nat × Except Nat Nat :=
  match xs, o with
  | y :: ys, some z => (z :: ys, .ok y)
  | _, _ => ([], .error 0)

/-- The join point parameter `zs` only receives borrowed values, so it becomes borrowed. -/
def jpBorrow (xs ys : @& List Nat) (b : Bool) : List Nat :=
  let zs := if b then xs else ys
  match zs with
  | [] => []
  | z :: zs => (z + 1) :: zs

/-- The join point parameter `zs` receives a borrowed and an owned value, so it stays owned. -/
def jpMixed (xs : @& List Nat) (ys : List Nat) (b : Bool) : List Nat :=
  let zs := if b then xs else ys
  match zs with
  | [] => []
  | z :: zs => (z + 1) :: zs

@[noinline] def lenB (xs : @& List Nat) : Nat := xs.length

@[noinline] def wrap (xs : List Nat) : List (List Nat) := [xs, xs]

/-- The allocation sits in the body of a join point. -/
def reuseInJp (xs : List Nat) (b : Bool) : List Nat :=
  match xs with
  | [] => []
  | x :: ys =>
    let r := if b then x + 1 else x * 2
    r :: ys

/-- `xs` is live in the continuation of the join point but dead in its body. -/
def reuseJpBody (xs : List Nat) (b : Bool) (n : Nat) : List Nat :=
  match xs with
  | [] => []
  | _ :: ys =>
    let r := if b then lenB xs + n else n * 2
    r :: ys

/-- A borrowed parameter is not reset. -/
def borrowBlocked (xs : @& List Nat) : List Nat :=
  match xs with
  | [] => []
  | x :: ys => (x + 1) :: ys

/-- A projection of a borrowed parameter is borrowed as well. -/
def borrowProj (xss : @& List (List Nat)) : List Nat :=
  match xss with
  | (x :: ys) :: _ => (x + 1) :: ys
  | _ => []

/-- `xs` is passed as a borrowed argument before the allocation, so it is reset after the call. -/
def borrowedUse (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | y :: ys => (lenB xs + y) :: ys

/-- `xs` is passed as an owned argument, so it is not reset. -/
def ownedUse (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | y :: ys => ((wrap xs).length + y) :: ys

/-- `xs` is stored in the new constructor, so its cell is not reused. -/
def storedInCtor (xs : List Nat) : List Nat × List Nat :=
  match xs with
  | [] => ([], [])
  | _ :: ys => (xs, ys)

/-- A reuse in each alternative of a nested `cases` on another variable. -/
def reuseInArms (t : Tree Nat) (c : Color) : Tree Nat :=
  match t with
  | .leaf => .leaf
  | .node l v r =>
    match c with
    | .red => .node r v l
    | .green => .node l (v + 1) r
    | _ => .node .leaf v .leaf

/-- Reuses for another constructor of the same type, which update the header. -/
def Shape.swapKind : Shape → Shape
  | .circle r => .square r
  | .square s => .circle (s + 1)
  | .blobA xs => .blobB (0 :: xs)
  | s => s

structure RRP where
  a : Nat
  b : Nat

structure RRFoo where
  p : RRP
  n : UInt8

/--
A reuse of `y` for a constructor that stores `x`, followed by its `sset`, in an alternative of a
`cases x` whose other constructor application could reuse `x`.
-/
def resetBeforeSset (y : RRFoo) (x : RRP) : RRFoo × (Nat × Nat) :=
  match y with
  | ⟨_, n⟩ =>
    match x with
    | ⟨a, b⟩ => (⟨x, n + 1⟩, (b, a))

/-! Samples for `inferBorrow`. -/

set_option compiler.exportBorrowAnnotation true in
/-- An exported function keeps its user borrow annotation, which only needs to be read. -/
@[export verif_samples_export_len]
def exportLen (xs : @& List Nat) (n : Nat) : Nat := xs.length + n

/-- An exported function without annotations has owned parameters only. -/
@[export verif_samples_export_read]
def exportRead (xs : List Nat) (ys : List Nat) : Nat := xs.length + ys.length

set_option compiler.exportBorrowAnnotation true in
/-- An exported function whose borrowed parameter is passed on in a tail call. -/
@[export verif_samples_export_tail]
def exportTail (xs : @& List Nat) (acc : Nat) : Nat :=
  match xs with
  | [] => acc
  | _ :: ys => exportTail ys (acc + 1)

/-- A self tail call with an owned argument overrides the user annotation of `xs`. -/
def tailOverride (xs : @& List Nat) : Nat → Nat
  | 0 => xs.length
  | n + 1 => tailOverride (n :: xs) n

/-- A self tail call with a projection of a borrowed parameter keeps it borrowed. -/
def tailKeep (xs : @& List Nat) (acc : List Nat) : List Nat :=
  match xs with
  | [] => acc
  | y :: ys => tailKeep ys (y :: acc)

/-- A non-tail self call does not force ownership. -/
def nonTail (xs : List Nat) (n : Nat) : Nat :=
  match n with
  | 0 => xs.length
  | n + 1 => nonTail xs n + 1

/-- A partial application of a borrowed parameter; the annotation blocks owning it. -/
def papBorrow (xs : @& List Nat) (ys : List Nat) : List (List Nat) :=
  ys.map (fun y => y :: xs)

/-- A closure call owns its arguments. -/
def closureCall (f : List Nat → Nat) (xs : List Nat) (b : Bool) : Nat :=
  if b then f xs else xs.length

/-- Array accesses propagate ownership from the array to the element. -/
def arrayGets (a : Array (List Nat)) (i : Nat) (h : i < a.size) : List Nat × List Nat :=
  (a[i], a[i + 1]!)

/-- `Array.uget` in a loop. -/
def arrayLenSum (a : Array (List Nat)) : Nat := Id.run do
  let mut s := 0
  for xs in a do
    s := s + xs.length
  return s

/-- Ownership flows backwards through projections into a constructor argument. -/
def projToCtor (p : List Nat × List Nat) : List (List Nat) :=
  match p with
  | (xs, ys) => [ys, xs]

/-- A jump in tail position with an owned argument makes the join point parameter owned. -/
def jpTail (xs : List Nat) (b : Bool) : List Nat :=
  let ys := if b then 0 :: xs else xs
  match ys with
  | [] => []
  | _ :: zs => zs

/-- A call with a literal argument; string literals are allocated. -/
def litArg (n : Nat) : String := toString n ++ "lit"

/-! Samples for `explicitBoxing`. -/

/-- Scalar parameters and result: requires a boxed version. -/
def scalarMix (a : UInt32) (b : UInt8) (c : UInt64) : UInt32 :=
  a + b.toUInt32 * 3 + c.toUInt32

/-- A partial application of a function with scalar parameters, retargeted to its boxed version. -/
def papScalar (xs : List UInt32) : List UInt32 :=
  xs.map (scalarMix · 7 9)

/-- A closure returning a scalar: the result of the closure call is unboxed. -/
def applyScalar (f : Nat → UInt8) (n : Nat) : UInt8 :=
  f n + f (n + 1)

/-- A lambda-lifted closure with a captured scalar. -/
def mkScalarClosure (k : UInt16) : List Nat → List UInt16 :=
  fun xs => xs.map fun n => n.toUInt16 + k

/-- `UInt64` constants stored in a list are boxed through auxiliary declarations. -/
def u64Consts (n : Nat) : List UInt64 :=
  [n.toUInt64, 0xFFFFFFFFFFFF, 0x123456789]

/-- The same constant as in `u64Consts`: a cache hit across declarations. -/
def u64Again (n : Nat) : List UInt64 :=
  [0xFFFFFFFFFFFF, n.toUInt64, 0xFFFFFFFFFFFF]

/-- Boxing of `Float` constants (closed terms extracted into nullary declarations). -/
def floatConsts (x : Float) : List Float :=
  [x, 1.5, 2.25, x * 3.5]

def floatAgain (x : Float) : Array Float :=
  #[2.25, x, 1.5]

def float32Consts (x : Float32) : List Float32 :=
  [x, 1.5, x * 2.5]

def floatFn (x : Float) (y : Float32) : Float :=
  x * 2.0 + y.toFloat

def papFloat (xs : Array Float) : Array Float :=
  xs.map (floatFn · 1.5)

def float32Fn (x : Float32) : Float32 := x * x + 1.0

def papFloat32 (xs : List Float32) : List Float32 := xs.map float32Fn

/-- An extern declaration with object parameters requires a boxed version. -/
@[extern "verif_samples_ext_add"]
opaque extAdd (a b : Nat) : Nat

def papExtern (xs : List Nat) : List Nat := xs.map (extAdd 1)

@[extern "verif_samples_ext_scalar"]
opaque extScalar (a : UInt8) (b : Nat) : UInt64

def callExtern (a : UInt8) (n : Nat) : UInt64 := extScalar a n + extScalar (a + 1) n

def papExternScalar (xs : List Nat) : List UInt64 := xs.map (extScalar 3)

/-- Join points with scalar parameters. -/
def jpScalar (b : Bool) (x y : UInt64) (n : Nat) : UInt64 :=
  let r := if b then x + 1 else if n == 0 then y * 2 else n.toUInt64
  r * r + 3

def jpFloat (b : Bool) (x : Float) (xs : List Float) : Float :=
  let r := match xs with
    | [] => x
    | y :: _ => if b then y else 2.5
  r * r

/-- A borrowed parameter requires a boxed version. -/
def borrowParam (xs : @& List Nat) (n : Nat) : Nat := xs.length + n

def papBorrowParam (xss : List (List Nat)) : List Nat := xss.map (borrowParam · 3)

/-- More parameters than `closureMaxArgs`. -/
def manyArgs (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : Nat) : Nat :=
  a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17

def papManyArgs (xs : List Nat) : List Nat :=
  xs.map (manyArgs 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16)

/-- Scalar fields of constructors (`sset`/`uset`) and scalar projections. -/
def mkRec (a : UInt64) (p : USize) (n : Nat) : Rec := ⟨a * 2, p + 1, n⟩

def recScalars (r : Rec) : UInt64 × USize := (r.a, r.p)

/-- Scalars stored in polymorphic containers and read back. -/
def scalarPair (a : UInt8) (b : UInt64) : UInt8 × UInt64 := (a + 1, b + 1)

def scalarOpt (o : Option UInt32) : UInt32 :=
  match o with
  | some x => x + 1
  | none => 0

def scalarList (xs : List UInt16) : UInt16 :=
  match xs with
  | [] => 0
  | x :: _ => x * 2

/-- Enumerations are scalars. -/
def colorNext (c : Color) : Color :=
  match c with
  | .red => .green
  | .green => .blue
  | _ => .red

def colorList (c : Color) : List Color := [c, colorNext c, .red]

def papColor (cs : List Color) : List Color := cs.map colorNext

/-- `IO` actions with a `void` world parameter require boxed versions. -/
def ioScalar (x : UInt64) : IO UInt64 := do
  IO.println "x"
  return x + 1

def papIO (xs : List UInt64) : List (IO UInt64) := xs.map ioScalar

/-- Scalar constants returned from a function with an object result type. -/
def boxedResult (b : Bool) : Option UInt64 := if b then some 0xFFFFFFFFFFFF else none

/-- Small scalar literals are cheap to box and are not turned into auxiliary declarations. -/
def smallConsts (n : Nat) : List UInt8 × List UInt16 := ([n.toUInt8, 3], [n.toUInt16, 300])

/-- A string and a big natural number literal. -/
def bigLits (n : Nat) : List Nat × List String := ([n, 2^70], ["a", toString n])

/-- `USize` and `UInt32` constants. -/
def otherConsts (n : Nat) : List USize × List UInt32 := ([n.toUSize, 77], [n.toUInt32, 123456])

/-- A recursive function with a scalar accumulator, applied partially. -/
def sumTo (acc : UInt64) : Nat → UInt64
  | 0 => acc
  | n + 1 => sumTo (acc + n.toUInt64) n

def papSumTo (xs : List Nat) : List UInt64 := xs.map (sumTo 0)

/--
Partial applications that are stored instead of being specialized away: each callee requires a
boxed version (extern, scalar parameters or result, `Float`/`Float32`, more than `closureMaxArgs`
parameters, an `IO` action).
-/
def papStored (n : Nat) (k : UInt32) (x : Float) :
    (Nat → Nat) × (Nat → UInt64) × (UInt64 → UInt32) × (Float32 → Float) × (Float32 → Float32) ×
    (Nat → Nat) × (Nat → UInt64) × (UInt64 → IO UInt64) :=
  (extAdd n, extScalar k.toUInt8, scalarMix k 3, floatFn x, float32Fn,
    manyArgs 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16, sumTo k.toUInt64, ioScalar)

/-- Calls of stored closures returning scalars. -/
def callStored (n : Nat) (k : UInt32) (x : Float) : UInt64 :=
  let (_, f, g, h, i, _, j, _) := papStored n k x
  f n + (g 5).toUInt64 + (h 1.5).toUInt64 + (i 2.5).toUInt64 + j n

/-- A join point that consumes the discriminant, jumped to from the alternative of a nullary constructor. -/
@[noinline] def tstLen (xs : List Nat) (r : Nat) : Nat := xs.length + r

def tstJpAfterNil3 (xs : List Nat) (b : Bool) : List Nat :=
  let r := match xs with | [] => (if b then 3 else 4) | y :: _ => y + 1
  let a := tstLen xs r
  let c := tstLen xs a
  let d := tstLen xs (c + a)
  d :: a :: c :: xs

/-- The same with a borrowed discriminant, which the join point reads. -/
def tstJpAfterNilB (xs : @& List Nat) (b : Bool) : Nat :=
  let r := match xs with | [] => (if b then 3 else 4) | y :: _ => y + 1
  let a := tstLen xs r
  let c := tstLen xs a
  let d := tstLen xs (c + a)
  d + a + c

/-- The same with a constant discriminant. -/
@[noinline] def tstConstList : List Nat := (List.range 10).reverse

def tstJpAfterNilC (b : Bool) : Nat :=
  let xs := tstConstList
  let r := match xs with | [] => (if b then 3 else 4) | y :: _ => y + 1
  let a := tstLen xs r
  let c := tstLen xs a
  let d := tstLen xs (c + a)
  d + a + c

/-- An inductive with more than `maxCtorTag + 1` constructors: only the first one has a field. -/
inductive ManyCtors where
  | c0 (n : Nat)
  | c1
  | c2
  | c3
  | c4
  | c5
  | c6
  | c7
  | c8
  | c9
  | c10
  | c11
  | c12
  | c13
  | c14
  | c15
  | c16
  | c17
  | c18
  | c19
  | c20
  | c21
  | c22
  | c23
  | c24
  | c25
  | c26
  | c27
  | c28
  | c29
  | c30
  | c31
  | c32
  | c33
  | c34
  | c35
  | c36
  | c37
  | c38
  | c39
  | c40
  | c41
  | c42
  | c43
  | c44
  | c45
  | c46
  | c47
  | c48
  | c49
  | c50
  | c51
  | c52
  | c53
  | c54
  | c55
  | c56
  | c57
  | c58
  | c59
  | c60
  | c61
  | c62
  | c63
  | c64
  | c65
  | c66
  | c67
  | c68
  | c69
  | c70
  | c71
  | c72
  | c73
  | c74
  | c75
  | c76
  | c77
  | c78
  | c79
  | c80
  | c81
  | c82
  | c83
  | c84
  | c85
  | c86
  | c87
  | c88
  | c89
  | c90
  | c91
  | c92
  | c93
  | c94
  | c95
  | c96
  | c97
  | c98
  | c99
  | c100
  | c101
  | c102
  | c103
  | c104
  | c105
  | c106
  | c107
  | c108
  | c109
  | c110
  | c111
  | c112
  | c113
  | c114
  | c115
  | c116
  | c117
  | c118
  | c119
  | c120
  | c121
  | c122
  | c123
  | c124
  | c125
  | c126
  | c127
  | c128
  | c129
  | c130
  | c131
  | c132
  | c133
  | c134
  | c135
  | c136
  | c137
  | c138
  | c139
  | c140
  | c141
  | c142
  | c143
  | c144
  | c145
  | c146
  | c147
  | c148
  | c149
  | c150
  | c151
  | c152
  | c153
  | c154
  | c155
  | c156
  | c157
  | c158
  | c159
  | c160
  | c161
  | c162
  | c163
  | c164
  | c165
  | c166
  | c167
  | c168
  | c169
  | c170
  | c171
  | c172
  | c173
  | c174
  | c175
  | c176
  | c177
  | c178
  | c179
  | c180
  | c181
  | c182
  | c183
  | c184
  | c185
  | c186
  | c187
  | c188
  | c189
  | c190
  | c191
  | c192
  | c193
  | c194
  | c195
  | c196
  | c197
  | c198
  | c199
  | c200
  | c201
  | c202
  | c203
  | c204
  | c205
  | c206
  | c207
  | c208
  | c209
  | c210
  | c211
  | c212
  | c213
  | c214
  | c215
  | c216
  | c217
  | c218
  | c219
  | c220
  | c221
  | c222
  | c223
  | c224
  | c225
  | c226
  | c227
  | c228
  | c229
  | c230
  | c231
  | c232
  | c233
  | c234
  | c235
  | c236
  | c237
  | c238
  | c239
  | c240
  | c241
  | c242
  | c243
  | c244
  | c245
  | c246
  | c247
  | c248
  | c249

/-- Constructs and matches nullary constructors with tags above `maxCtorTag`. -/
@[noinline] def manyMk (n : Nat) : ManyCtors :=
  if n == 0 then .c249 else if n == 1 then .c245 else .c0 n

def manyTag (x : ManyCtors) : Nat :=
  match x with
  | .c0 n => n + 1
  | .c249 => 249
  | .c245 => 245
  | _ => 0

def manyRoundtrip (n : Nat) : Nat := manyTag (manyMk n) + manyTag (manyMk (n + 1))

/-- `ST.Internal.Void` values: boxes of type `void`, stored in fields and passed at object types. -/
@[noinline] def passW {σ} (w : ST.Internal.Void σ) : ST.Internal.Void σ := w

def useW {σ} (w : ST.Internal.Void σ) : ST.Internal.Void σ := passW (passW w)

def pairW {σ} (w : ST.Internal.Void σ) (n : Nat) : Nat × ST.Internal.Void σ := (n, passW w)

@[noinline] def idA {α} (a : α) : α := a

def useIdW {σ} (w : ST.Internal.Void σ) : ST.Internal.Void σ := idA (passW w)

def optW {σ} (w : ST.Internal.Void σ) : Option (ST.Internal.Void σ) := some (passW w)

def arrW {σ} (w : ST.Internal.Void σ) : Array (ST.Internal.Void σ) := #[passW w]

/-- Reuse of constructors with `usize` and scalar fields of every size. -/
structure Mixed where
  name : String
  tag : UInt8
  w : UInt16
  d : UInt32
  q : UInt64
  f : Float
  f32 : Float32
  u : USize
  b : Bool

def Mixed.rename (m : Mixed) (s : String) : Mixed := { m with name := s }

def Mixed.bump (m : Mixed) : Mixed := { m with q := m.q + 1, name := m.name ++ "!" }

def Mixed.flip (m : Mixed) : Mixed := { m with b := !m.b, tag := m.tag + 1 }

inductive Figure where
  | circle (r : Float) (label : String)
  | rect (w h : UInt32) (label : String)
  | tagged (u : USize) (q : UInt64) (label : String)

def Figure.relabel (s : Figure) (l : String) : Figure :=
  match s with
  | .circle r _ => .circle (r * 2.0) l
  | .rect w h _ => .rect h w l
  | .tagged u q _ => .tagged (u + 1) q l

def Figure.relabelAll (xs : List Figure) (l : String) : List Figure := xs.map (·.relabel l)

def DepBox : Bool → Type
  | true => UInt64
  | false => Nat

@[noinline] def useDepBox : (b : Bool) → (t : @& DepBox b) → Nat
  | true, t => (t : UInt64).toNat
  | false, t => (t : Nat)

def jpBoxedArg (b : Bool) (x : UInt64) (n : Nat) : Nat :=
  let r : DepBox b := match b with
    | true => (x : DepBox true)
    | false => (n : DepBox false)
  let z := useDepBox b r
  z + z * z + 7 + n

/--
`a[i]!` on an array of scalars with a non-constant default, whose boxed result is passed to a
borrowed join point parameter.
-/
def jpScalarGet (a : @& Array UInt64) (d : UInt64) (i : Nat) (b : Bool) (n : Nat) : Nat :=
  let r : DepBox b := match b with
    | true => (@getElem! (Array UInt64) Nat UInt64 _ _ ⟨d⟩ a i : DepBox true)
    | false => (n : DepBox false)
  let z := useDepBox b r
  z + z * z + 7 + n

/-! Samples for `unboxResults` and `coalesceRefField?`. -/

/-- Eligible `@[unbox]` tagged sum (`Except`): `unboxResults` emits `returnValues`. -/
@[noinline] def unboxDiv (a b : Nat) : Except String Nat :=
  if b == 0 then .error "div0" else .ok (a / b)

/-- Direct call matched and projected: `unboxResults` emits `letValues` and `cases` on `UInt8`. -/
def unboxCallMatch (a b : Nat) : Nat :=
  match unboxDiv a b with
  | .ok n => n + 1
  | .error s => s.length

/-- Direct call forwarded in tail position: `letValues` followed by `returnValues`. -/
def unboxForward (a b : Nat) : Except String Nat :=
  unboxDiv (a + 1) b

/-- Escaping call result: stays an ordinary `fap`. -/
def unboxEscape (a b : Nat) : List (Except String Nat) :=
  [unboxDiv a b]

/-- Partial application of a function with a result layout: requires a boxed version. -/
def unboxPap (xs : List Nat) : List (Except String Nat) :=
  xs.map (unboxDiv · 2)

/-- Single field projection from an `IO.Ref` snapshot: triggers `coalesceRefField?` (`ST.Prim.Ref.getField`). -/
def refGetFieldFst (r : IO.Ref (Nat × String)) : IO Nat := do
  return (← r.get).1

def refGetFieldSnd (r : IO.Ref (Nat × String)) : IO String := do
  return (← r.get).2

end VerifSamples
