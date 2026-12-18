def ex1 (x y : Nat) (i j : Int) :=
  binrel% LT.LT x i

def ex2 (x y : Nat) (i j : Int) :=
  binrel% LT.LT i x

def ex3 (x y : Nat) (i j : Int) :=
  binrel% LT.LT (i + 1) x

def ex4 (x y : Nat) (i j : Int) :=
  binrel% LT.LT i (x + 1)

def ex5 (x y : Nat) (i j : Int) :=
  binrel% LT.LT i (x + y)

def ex6 (x y : Nat) (i j : Int) :=
  binrel% LT.LT (i + j) (x + 0)

def ex7 (x y : Nat) (i j : Int) :=
  binrel% LT.LT (i + j) (x + i)

def ex8 (x y : Nat) (i j : Int) :=
  binrel% LT.LT (i + 0) (x + i)

def ex9 (n : UInt32) :=
  binrel% LT.LT n 0xd800

def ex10 (x : Lean.Syntax) : Bool :=
  x.getArgs.all (binrel% BEq.beq ·.getKind `foo)

def ex11 (xs : Array (Nat × Nat)) :=
  let f a b := binrel% LT.LT a.1 b.1
  f xs[1]! xs[2]!

def ex12 (i j : Int) :=
  binrel% Eq (i, j) (0, 0)

def ex13 (i j : Int) :=
  (i, j) = (0, 0)
