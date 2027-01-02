module

/-!
Types with private constructors or fields, whose definition must not be visible to importing
modules. See the other modules of this package for their uses.
-/

private def Alias := Nat

private inductive Hidden where
  | a | b (n : Nat)
deriving Inhabited, Repr

/-- A private field whose type is private as well. -/
public structure S where
  x : Nat
  private y : Alias
  z : UInt8 := 3

public def S.make (n : Nat) : S := { x := n, y := n + 1, z := 7 }
public def S.sum (s : S) : Nat := s.x + (show Nat from s.y) + s.z.toNat

/-- The code of this function refers to a private field, and is inlined into other modules. -/
@[inline] public def S.getY (s : S) : Nat := (show Nat from s.y)
/-- The code of this function refers to a private constructor, and is inlined into other modules. -/
@[inline] public def S.setX (s : S) (n : Nat) : S := { s with x := n }

public theorem S.make_x (n : Nat) : (S.make n).x = n := by rfl

/-- Trivial structure with a private constructor. -/
public structure Trivial where
  private mk ::
  val : UInt8
  prf : val ≠ 0

public def Trivial.ofNat (n : Nat) : Trivial :=
  if h : n.toUInt8 ≠ 0 then ⟨n.toUInt8, h⟩ else ⟨1, by decide⟩

/-- Trivial structure with a private field with private type. -/
public structure TrivialPriv where
  private val : Alias

public def TrivialPriv.make (n : Nat) : TrivialPriv := ⟨n⟩
@[inline] public def TrivialPriv.get (t : TrivialPriv) : Nat := (show Nat from t.val)

/-- Parameters, dependent fields, type class. -/
public structure P (α : Type u) (n : Nat) where
  arr : Array α
  size_eq : arr.size = n
  private h : Hidden
  fn : Nat → Nat

public def P.make (a : α) : P α 1 := { arr := #[a], size_eq := rfl, h := .b 2, fn := (· + 1) }

public class C (α : Type) where
  op : α → α
  private aux : Alias

@[no_expose] public instance : C Nat where
  op := (· * 2)
  aux := (5 : Nat)

/-- An inductive type with a mix of public and private constructors. -/
public inductive Mix where
  | pub (n : Nat)
  | private priv (h : Hidden) (m : Mix)

public def Mix.make (n : Nat) : Mix := .priv (.b n) (.pub n)
public def Mix.depth : Mix → Nat
  | .pub n => n
  | .priv _ m => m.depth + 1

/-- The code of these functions uses a private type, and is inlined into other modules. -/
private structure Pair where
  a : Alias
  b : UInt8
private structure Single where
  val : UInt16
@[inline] public def viaPair (n : Nat) : Nat :=
  let p : Pair := ⟨n, n.toUInt8⟩
  (show Nat from p.a) + p.b.toNat
@[inline] public def viaHidden (n : Nat) (f : Nat → Nat) : Nat :=
  match (if n = 0 then Hidden.a else Hidden.b (f n)) with
  | .a => 0
  | .b m => m
@[specialize] public def viaSingle (n : Nat) (f : Nat → Nat) : Nat :=
  let rec go : Nat → Single → Nat
    | 0, o => f o.val.toNat
    | k+1, o => go k ⟨o.val + 1⟩
  go n ⟨5⟩

private partial def loop (h : Hidden) : Hidden := loop h
public partial def runLoop (n : Nat) : Nat := if n = 0 then viaHidden n id else runLoop (n - 1)

/-- An enumeration. -/
public inductive Enum where
  | a | b | private c
public def Enum.toNat : Enum → Nat
  | .a => 0 | .b => 1 | .c => 2
public def Enum.last : Enum := .c

mutual
public inductive Tree where
  | private node (n : Nat) (cs : Forest)
public inductive Forest where
  | nil
  | cons (t : Tree) (f : Forest)
end

public structure D where
  a : Nat
  private b : Nat
deriving Repr, BEq, DecidableEq, Inhabited, Hashable

/-- A public structure that extends another one, with a private field. -/
public structure Parent where
  p : Nat
public structure Child extends Parent where
  private q : Alias
public def Child.make : Child := { p := 11, q := (4 : Nat) }

/-- Fully public, so visible to other modules. -/
public structure Open where
  s : S
  n : Nat

/-- Returned by value, so all modules must agree on its representation. -/
@[unbox] public inductive Res where
  | private ok (n : List Nat)
  | err (s : List Nat)

@[noinline] public def Res.make (n : Nat) : Res := if n = 0 then .err [7] else .ok [n]
@[noinline] public def Res.get : Res → Nat
  | .ok n => n.length
  | .err s => s.length + 10
@[inline] public def Res.sum : Res → Nat
  | .ok n => n.sum
  | .err s => s.sum + 100

/-- Computed fields change the representation of the constructors. -/
public inductive Comp where
  | private leaf (n : Nat)
  | private node (l r : Comp)
with
  @[computed_field] public size : Comp → Nat
    | .leaf n => n
    | .node l r => l.size + r.size + 1

@[noinline] public def Comp.make (n : Nat) : Comp := .node (.leaf n) (.leaf (n + 1))
@[inline] public def Comp.left : Comp → Nat
  | .leaf n => n
  | .node l _ => l.size
@[inline] public def Comp.wrap (c : Comp) : Comp := .node c c

/-! A structure with a private constructor can extend another one. -/

public structure Base where
  private mk ::
  h : Nat
  i : List Nat := [h]

public structure Derived extends Base where
  private mk ::

public structure Derived2 (α : Type) extends Base where
  private mk ::
  j : α
  k : Nat := h + 1

/-- Shares `Base` with its other parent. -/
public structure Diamond extends Derived, Derived2 Nat where
  private mk ::
  l : h = h := by rfl

@[noinline] public def Base.make (h : Nat) : Base := { h }
public def Derived.make (h : Nat) : Derived := ⟨Base.make h⟩
public def Derived2.make (h : Nat) : Derived2 Nat := { h, j := 5 }
@[noinline] public def Diamond.make (h : Nat) : Diamond := { h, j := 6 }

/--
error: Cannot extend structure `Base`: its constructor is private

Hint: A structure can extend `Base` here if its own constructor is private as well
-/
#guard_msgs in
public structure BadDerived extends Base where
  m : Nat

/-- Public fields are still elaborated in the public scope. -/
private def HiddenNat := Nat
#guard_msgs (drop error) in
public structure BadField extends Base where
  private mk ::
  m : HiddenNat
