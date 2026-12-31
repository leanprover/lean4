import Lean

/-!
A function with more than 240 parameters moves the parameters 240 to 255 at its start, because their
stack slots are reserved for copies. `f` uses each of its `n` parameters and calls itself with
rotated arguments, so the moves happen again after the tail call. `n` is around the limits 240 and
256.
-/

open Lean IR

def param (i : Nat) (ty : IRType := .tobject) : Param := { x := ⟨i⟩, borrow := false, ty }
def var (i : Nat) : Arg := .var ⟨i⟩
def nat (i v : Nat) (b : FnBody) : FnBody := .vdecl ⟨i⟩ .tagged (.lit (.num v)) b
def call (i : Nat) (fn : Name) (args : Array Arg) (b : FnBody) : FnBody :=
  .vdecl ⟨i⟩ .tobject (.fap fn args .anonymous) b
def ctor (cidx : Nat) (b : FnBody) : Alt :=
  .ctor { name := `c, cidx, size := 0, usize := 0, ssize := 0 } b

/--
```
f k x_2 … x_n :=
  if k == 0 then (((0 * 3 + x_2) * 3 + x_3) * 3 + …) * 3 + x_n
  else f (k - 1) x_3 … x_n x_2
```
-/
def f (n : Nat) : Decl :=
  let acc (i : Nat) := n + 8 + 2 * i
  let sum := (n - 1).foldRev (init := .ret (var (acc (n - 1)))) fun i _ b =>
    call (acc i + 1) ``Nat.mul #[var (acc i), var (n + 3)] <| .dec ⟨acc i⟩ 1 true false <|
    call (acc (i + 1)) ``Nat.add #[var (acc i + 1), var (i + 2)] <|
    .dec ⟨acc i + 1⟩ 1 true false b
  .fdecl `f ((Array.range n).map fun i => param (i + 1)) .tobject
    (nat (n + 1) 0 <| nat (n + 3) 3 <|
     .vdecl ⟨n + 2⟩ .uint8 (.fap ``Nat.decEq #[var 1, var (n + 1)] .anonymous) <|
     .case `Bool ⟨n + 2⟩ .uint8 #[
      ctor 0 (nat (n + 4) 1 <| call (n + 5) ``Nat.sub #[var 1, var (n + 4)] <|
        call (n + 6) `f (#[var (n + 5)] ++ (Array.range (n - 2)).map (var <| · + 3) ++ #[var 2]) <|
        .ret (var (n + 6))),
      ctor 1 (nat (acc 0) 0 sum)])
    { maxVar := acc n, maxJp := 0 }

/-- The parameters `x_2 … x_n`. -/
def inputs (n : Nat) : List Nat := (List.range (n - 1)).map fun i => (i + 1) * (i + 1) % 7

/-- `c := f k x_2 … x_n` -/
def c (n k : Nat) : Decl :=
  let xs := (k :: inputs n).toArray
  .fdecl `c #[] .tobject
    (xs.size.foldRev (init := call (n + 1) `f ((Array.range n).map (var <| · + 1)) <|
        .ret (var (n + 1))) fun i _ b => nat (i + 1) xs[i] b)
    { maxVar := n + 1, maxJp := 0 }

/-- info: wrong: [] -/
#guard_msgs in
run_meta
  let mut wrong := #[]
  for n in [3, 150, 199, 223, 224, 239, 240, 241, 242, 255, 256, 257, 258, 1000] do
    for k in [0, 1, 5] do
      let env := [f n, c n k].foldl (declMapExt.addEntry ·) (← getEnv)
      let r ← ofExcept <| unsafe env.evalConst Nat {} `c
      let xs := inputs n
      unless r == (xs.drop k ++ xs.take k).foldl (3 * · + ·) 0 || k ≥ n - 1 do
        wrong := wrong.push (n, k)
  logInfo m!"wrong: {wrong.toList}"
