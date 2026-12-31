module
meta import all Lean.Compiler.Bytecode.Lower
meta import all Lean.Compiler.Bytecode.Format
meta import Lean

/-!
A jump in bytecode has 16 bits for its distance. If the distance does not fit, the jump finds it in
the constant pool. The functions `loop` and `join` jump over a number of unused variables, so that
the distances are small, just below the limit, just above the limit, and far above it. The list of
the jumps to a join point also contains jumps that are more than 64 KB apart. With `w := 300`, the
jumps in `join` have operands with 32 bits.

The index of the constant has 16 bits. Lowering rejects a function that needs a larger index.
-/

open Lean IR Compiler.Bytecode

meta def param (i : Nat) : Param := { x := ⟨i⟩, borrow := false, ty := .tobject }
meta def ctor (i : Nat) (b : FnBody) : Alt :=
  .ctor { name := `c, cidx := i, size := 0, usize := 0, ssize := 0 } b
meta def var (i : Nat) : Arg := .var ⟨i⟩
meta def lit (x n : Nat) (b : FnBody) : FnBody := .vdecl ⟨x⟩ .tagged (.lit (.num n)) b
/-- `n` unused variables and then `b` -/
meta def fill (n : Nat) (b : FnBody) (first := 20) : FnBody :=
  n.fold (init := b) fun i _ b => lit (first + i) 1 b

/--
```
f x_1 x_2 x_3 :=
  case x_1 == 0 of
  | false => let x_7 := x_1 - 1;
    case x_7 == 0 of
    | false => (n variables); let x_9 := x_3 + 0; f x_7 x_9 x_2
    | true => (m variables); let x_9 := x_3 + 0; f x_7 x_9 x_2
  | true => ret x_2
```
-/
meta def loop (n m : Nat) : Decl :=
  let again (n : Nat) : FnBody := fill n <|
    .vdecl ⟨9⟩ .tobject (.fap ``Nat.add #[var 3, var 4] .anonymous) <|
    .vdecl ⟨10⟩ .tobject (.fap `f #[var 7, var 9, var 2] .anonymous) (.ret (var 10))
  let isZero (d x : Nat) (b : FnBody) : FnBody :=
    .vdecl ⟨d⟩ .uint8 (.fap ``Nat.decEq #[var x, var 4] .anonymous) b
  .fdecl `f #[param 1, param 2, param 3] .tobject
    (lit 4 0 <| isZero 5 1 <| .case `Bool ⟨5⟩ .uint8 #[
      ctor 0 (lit 6 1 <| .vdecl ⟨7⟩ .tobject (.fap ``Nat.sub #[var 1, var 6] .anonymous) <|
        isZero 8 7 <| .case `Bool ⟨8⟩ .uint8 #[ctor 0 (again n), ctor 1 (again m)]),
      ctor 1 (.ret (var 2))])
    { maxVar := max n m + 20, maxJp := 0 }

/--
```
f x_1 x_2 x_3 :=
  (w variables);
  j_0 x_5 x_6 := (m variables); ret x_5;
  case x_1 of
  | 0 => jmp j_0 x_2 x_3
  | 1 => (n variables); jmp j_0 x_3 x_2
  | 2 => jmp j_0 x_3 x_2
  | 3 => (m variables); jmp j_0 x_2 x_3
```
-/
meta def join (n m : Nat) (w := 0) : Decl :=
  .fdecl `f #[param 1, param 2, param 3] .tobject
    (fill w (first := max n m + 20) <| .vdecl ⟨4⟩ .uint8 (.unbox ⟨1⟩) <|
     .jdecl ⟨0⟩ #[param 5, param 6] (fill m <| .ret (var 5)) <|
     .case `T ⟨4⟩ .uint8 #[
      ctor 0 (.jmp ⟨0⟩ #[var 2, var 3]),
      ctor 1 (fill n <| .jmp ⟨0⟩ #[var 3, var 2]),
      ctor 2 (.jmp ⟨0⟩ #[var 3, var 2]),
      ctor 3 (fill m <| .jmp ⟨0⟩ #[var 2, var 3])])
    { maxVar := max n m + w + 20, maxJp := 0 }

/-- the size of the bytecode, and the results of `f x 7 8` -/
meta def run (d : Decl) (xs : List Nat) : CoreM (Nat × List Nat) := do
  let some r ← Lower.lower d | throwError "not lowered"
  discard <| ofExcept (Format.decode r)
  let env := declMapExt.addEntry (← getEnv) d
  let f ← ofExcept <| unsafe env.evalConst (Nat → Nat → Nat → Nat) {} `f
  return (r.code.size, xs.map (f · 7 8))

/-- numbers around the smallest `n` for which the bytecode of `d n` has 64 KB -/
meta def nearLimit (d : Nat → Decl) : CoreM (List Nat) := do
  let mut lo := 0
  let mut hi := 20000
  while hi - lo > 1 do
    let mid := (lo + hi) / 2
    if (← run (d mid) []).1 < 65536 then lo := mid else hi := mid
  return (List.range 12).map (lo - 6 + ·)

meta def sizes (d : Nat → Nat → Decl) : CoreM (List (Nat × Nat)) := do
  let ns ← nearLimit fun n => d n 0
  let ms ← nearLimit fun m => d 0 m
  return [(0, 0), (300, 2), (9000, 9000), (20000, 20000), (20000, 3), (3, 20000)]
    ++ ns.map (fun n => (n, 0)) ++ ms.map (fun m => (0, m))

/-- info: wrong: [] -/
#guard_msgs in
run_meta
  let mut wrong := #[]
  for (n, m) in ← sizes loop do
    unless (← run (loop n m) [0, 1, 2, 9]).2 == [7, 8, 7, 8] do
      wrong := wrong.push s!"loop {n} {m}"
  for (n, m) in ← sizes join do
    for w in [0, 300] do
      unless (← run (join n m w) [0, 1, 2, 3]).2 == [7, 8, 8, 7] do
        wrong := wrong.push s!"join {n} {m} {w}"
  logInfo m!"wrong: {wrong.toList}"

/--
```
f x_1 :=
  case x_1 of
  | false => ret x_1
  | true => (n variables with different constants); ret x_1
```
-/
meta def constants (n : Nat) : Decl :=
  .fdecl `f #[param 1] .tobject
    (.case `Bool ⟨1⟩ .uint8 #[
      ctor 0 (.ret (var 1)),
      ctor 1 (n.fold (init := .ret (var 1)) fun i _ b =>
        .vdecl ⟨i + 2⟩ .uint64 (.lit (.num (2 ^ 40 + i))) b)])
    { maxVar := n + 2, maxJp := 0 }

/-- info: [true, true, false, false] -/
#guard_msgs in
run_meta
  let ok ← [100, 65534, 65535, 100000].mapM fun n => return (← Lower.lower (constants n)).isSome
  logInfo m!"{ok}"
