import Lean

/-!
Runs IR that the tests build by hand. The compiler does not produce this IR, or only for very large
programs: functions with many parameters or variables, invalid join points, unreachable code, and
declarations that change between two evaluations.
-/

open Lean IR

def param (i : Nat) (ty : IRType := .tobject) : Param := { x := ⟨i⟩, borrow := false, ty }

def ctorInfo (name : Name) (cidx : Nat) : CtorInfo := { name, cidx, size := 0, usize := 0, ssize := 0 }

def withDecls (ds : List Decl) : CoreM Environment :=
  return ds.foldl (declMapExt.addEntry ·) (← getEnv)

/-- evaluates the constant `c` of the declarations `ds` and logs its value or the exception -/
def logConst (ds : List Decl) (c : Name) : CoreM Unit := do
  match unsafe (← withDecls ds).evalConst Nat {} c with
  | .ok n => logInfo m!"{n}"
  | .error e => logInfo m!"{e}"

/-!
## Closures with many parameters

The runtime stores the arity of a closure in 16 bits, and a closure of a bytecode function has four
additional arguments. A function with 65531 parameters is the largest one with a closure. For a
larger function, both a partial application and `evalConst` throw an exception.
-/

namespace ClosureArity

/-- the function `g x_1 … x_n := ret x_n` -/
def wide (n : Nat) : Decl :=
  .fdecl `g ((Array.range n).map fun i => param (i + 1) .tagged) .tagged (.ret (.var ⟨n⟩))
    { maxVar := n, maxJp := 0 }

/-- the function `f x_1 := let x_2 := pap g x_1 … x_1; let x_3 := app x_2 x_1; ret x_3` -/
def partialApp (n : Nat) : Decl :=
  .fdecl `f #[param 1 .tagged] .tagged
    (.vdecl ⟨2⟩ .object (.pap `g (.replicate (n - 1) (.var ⟨1⟩)) .anonymous) <|
     .vdecl ⟨3⟩ .tagged (.ap ⟨2⟩ #[.var ⟨1⟩]) <| .ret (.var ⟨3⟩))
    { maxVar := 3, maxJp := 0 }

/-- the constant `c := let x_1 := 42; let x_2 := f x_1; ret x_2` -/
def callConst : Decl :=
  .fdecl `c #[] .tagged (.vdecl ⟨1⟩ .tagged (.lit (.num 42)) <|
    .vdecl ⟨2⟩ .tagged (.fap `f #[.var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩)) { maxVar := 2, maxJp := 0 }

/--
info: 42
---
info: (interpreter) cannot run 'f', its IR is not supported or it is too large
-/
#guard_msgs in
run_meta
  for n in [65531, 65532] do
    logConst [wide n, partialApp n, callConst] `c

/--
info: closure
---
info: (interpreter) cannot create a closure of 'g', it has too many parameters
-/
#guard_msgs in
run_meta
  for n in [65531, 65532] do
    match unsafe (← withDecls [wide n]).evalConst (Nat → Nat) {} `g with
    | .ok _ => logInfo "closure"
    | .error e => logInfo m!"{e}"

end ClosureArity

/-!
## Functions with many parameters

A function with more than 240 parameters moves the parameters 240 to 255 at its start, because their
stack slots are reserved for copies. `f` uses each of its `n` parameters and calls itself with
rotated arguments, so the moves happen again after the tail call. `n` is around the limits 240 and
256.
-/

namespace ManyParams

def var (i : Nat) : Arg := .var ⟨i⟩
def nat (i v : Nat) (b : FnBody) : FnBody := .vdecl ⟨i⟩ .tagged (.lit (.num v)) b
def call (i : Nat) (fn : Name) (args : Array Arg) (b : FnBody) : FnBody :=
  .vdecl ⟨i⟩ .tobject (.fap fn args .anonymous) b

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
      .ctor (ctorInfo `Bool.false 0) (nat (n + 4) 1 <| call (n + 5) ``Nat.sub #[var 1, var (n + 4)] <|
        call (n + 6) `f (#[var (n + 5)] ++ (Array.range (n - 2)).map (var <| · + 3) ++ #[var 2]) <|
        .ret (var (n + 6))),
      .ctor (ctorInfo `Bool.true 1) (nat (acc 0) 0 sum)])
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
      let env ← withDecls [f n, c n k]
      let r ← ofExcept <| unsafe env.evalConst Nat {} `c
      let xs := inputs n
      unless r == (xs.drop k ++ xs.take k).foldl (3 * · + ·) 0 || k ≥ n - 1 do
        wrong := wrong.push (n, k)
  logInfo m!"wrong: {wrong.toList}"

end ManyParams

/-!
## Functions with many variables

Interprets a function with 100000 `let` variables. A function whose variables do not fit in a frame
throws an exception. The frame includes the arguments of a tail call.
-/

namespace LargeFrame

/-- the declaration `f x_1 := let x_2 := 0; …; let x_{n+1} := n - 1; ret x_{n+1}` -/
def manyVars (f : Name) (n : Nat) : Decl :=
  let body := n.fold (init := FnBody.ret (.var ⟨n + 1⟩)) fun i _ b =>
    .vdecl ⟨n + 1 - i⟩ .tagged (.lit (.num (n - 1 - i))) b
  .fdecl f #[param 1 .object] .tobject body { maxVar := n + 1, maxJp := 0 }

/-- info: 99999 -/
#guard_msgs in
run_meta
  let env ← withDecls [manyVars `manyVars.f 100000]
  let f ← ofExcept <| unsafe env.evalConst (Nat → Nat) {} `manyVars.f
  logInfo m!"{f 1}"

/-- the constant `f := let x_1 := 42; let x_2 := Nat.add x_1 x_1; ret x_2` with `n` variables -/
def largeConst (f : Name) (n : Nat) : Decl :=
  .fdecl f #[] .tagged (.vdecl ⟨1⟩ .tagged (.lit (.num 42)) <|
    .vdecl ⟨2⟩ .tagged (.fap ``Nat.add #[.var ⟨1⟩, .var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩))
    { maxVar := n, maxJp := 0 }

/-- the function `f x_1 := let x_n := 7; ret x_n` with `n` variables -/
def largeVar (f : Name) (n : Nat) : Decl :=
  .fdecl f #[param 1] .tobject
    (.vdecl ⟨n⟩ .tagged (.lit (.num 7)) <| .ret (.var ⟨n⟩)) { maxVar := n, maxJp := 0 }

/-- the constant `f := let x_1 := 1; let x_2 := g x_1; ret x_2` -/
def callConst (f g : Name) : Decl :=
  .fdecl f #[] .tobject (.vdecl ⟨1⟩ .tagged (.lit (.num 1)) <|
    .vdecl ⟨2⟩ .tobject (.fap g #[.var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩)) { maxVar := 2, maxJp := 0 }

def throws (ds : List Decl) (const : Name) : CoreM Bool := do
  let env ← withDecls ds
  try
    discard <| ofExcept <| unsafe env.evalConst Nat {} const
    return false
  catch _ => return true

/-- info: [false, true, true] [false, true, true] -/
#guard_msgs in
run_meta
  let consts ← [100, 2 ^ 23, 2 ^ 64].mapM fun n => throws [largeConst `c n] `c
  let fns ← [100, 2 ^ 29, 2 ^ 32 + 100].mapM fun n => throws [largeVar `g n, callConst `c `g] `c
  logInfo m!"{consts} {fns}"

/-- info: (interpreter) cannot run 'f', its IR is not supported or it is too large -/
#guard_msgs in
run_meta
  let n := 1000000
  let params := (Array.range n).map fun i => param (i + 1) .erased
  let g : Decl := .fdecl `g params .tagged (.ret .erased) { maxVar := n, maxJp := 0 }
  let f : Decl := .fdecl `f #[param 1] .tagged
    (.vdecl ⟨2⟩ .tagged (.fap `g (Array.replicate n .erased) .anonymous) <| .ret (.var ⟨2⟩))
    { maxVar := 2, maxJp := 0 }
  logConst [g, f, callConst `c `f] `c

end LargeFrame

/-!
## Shared stack slots

The arms of a `case` share stack slots, and so do the body of a join point and the code that jumps to
it. `f` jumps to a join point with its arguments swapped, from inside another join point, and the body
of the join point uses the slots of the variables in the arms. A variable that is not declared is
rejected.
-/

namespace SharedSlots

def lit (x n : Nat) (b : FnBody) : FnBody := .vdecl ⟨x⟩ .tagged (.lit (.num n)) b
def sub (x y z : Nat) (b : FnBody) : FnBody :=
  .vdecl ⟨x⟩ .tobject (.fap ``Nat.sub #[.var ⟨y⟩, .var ⟨z⟩] .anonymous) b
def case (x : Nat) (f t : FnBody) : FnBody :=
  .case `Bool ⟨x⟩ .tagged #[.ctor (ctorInfo `Bool.false 0) f, .ctor (ctorInfo `Bool.true 1) t]

/--
```
f x_1 x_2 :=
  j_0 x_3 x_4 := let x_5 := 1; let x_6 := x_3 - x_4; let x_7 := x_6 - x_5; ret x_7;
  j_1 x_8 x_9 := case x_2 of
    | false => jmp j_0 x_9 x_8
    | true => let x_10 := 5; let x_11 := x_9 - x_10; jmp j_0 x_11 x_8;
  case x_1 of
  | false => let x_12 := 10; let x_13 := 100; jmp j_1 x_12 x_13
  | true => let x_14 := 200; let x_15 := 20; jmp j_1 x_15 x_14
```
-/
def f : Decl :=
  .fdecl `f #[param 1 .tagged, param 2 .tagged] .tobject
    (.jdecl ⟨0⟩ #[param 3, param 4] (lit 5 1 <| sub 6 3 4 <| sub 7 6 5 <| .ret (.var ⟨7⟩)) <|
     .jdecl ⟨1⟩ #[param 8, param 9]
       (case 2 (.jmp ⟨0⟩ #[.var ⟨9⟩, .var ⟨8⟩])
         (lit 10 5 <| sub 11 9 10 <| .jmp ⟨0⟩ #[.var ⟨11⟩, .var ⟨8⟩])) <|
     case 1 (lit 12 10 <| lit 13 100 <| .jmp ⟨1⟩ #[.var ⟨12⟩, .var ⟨13⟩])
       (lit 14 200 <| lit 15 20 <| .jmp ⟨1⟩ #[.var ⟨15⟩, .var ⟨14⟩]))
    { maxVar := 15, maxJp := 1 }

/-- info: 89 84 179 174 -/
#guard_msgs in
run_meta
  let env ← withDecls [f]
  let f ← ofExcept <| unsafe env.evalConst (Bool → Bool → Nat) {} `f
  logInfo m!"{f false false} {f false true} {f true false} {f true true}"

/-- info: (interpreter) cannot run 'g', its IR is not supported or it is too large -/
#guard_msgs in
run_meta
  let g : Decl := .fdecl `g #[param 1] .tobject (.ret (.var ⟨2⟩)) { maxVar := 2, maxJp := 0 }
  let c : Decl := .fdecl `c #[] .tobject
    (lit 1 0 <| .vdecl ⟨2⟩ .tobject (.fap `g #[.var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩))
    { maxVar := 2, maxJp := 0 }
  logConst [g, c] `c

end SharedSlots

/-!
## Invalid join points

Lowering rejects IR with a join point that is out of range, not declared or not in scope. It must
not panic, because the panic message goes to the current `stderr` stream, which can be interpreted
code, and this code would wait for the lock that lowering holds.
-/

namespace Malformed

def stream (r : IO.Ref Nat) : IO.FS.Stream where
  flush := pure ()
  read _ := pure .empty
  write _ := pure ()
  getLine := pure ""
  putStr s := r.modify (· + s.length)
  isTty := pure false

/-- evaluates the constant `badJp := body` with an interpreted `stderr` stream -/
unsafe def run (body : FnBody) : CoreM Unit := do
  let decl : Decl := .fdecl `badJp #[] .tobject body { maxVar := 2, maxJp := 0 }
  let env ← withDecls [decl]
  let r ← IO.mkRef 0
  IO.withStderr (stream r) do
    -- the condition keeps the evaluation inside the scope of `stream`
    match env.evalConst Nat {} (if (← r.get) == 0 then `badJp else `none) with
    | .ok n => IO.println s!"{n}"
    | .error e => IO.println e

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it is too large -/
#guard_msgs in
#eval run <| .vdecl ⟨1⟩ .tobject (.lit (.num 3)) <|
  .jdecl ⟨5⟩ #[param 2] (.ret (.var ⟨2⟩)) (.jmp ⟨5⟩ #[.var ⟨1⟩])

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it is too large -/
#guard_msgs in
#eval run <| .vdecl ⟨1⟩ .tobject (.lit (.num 3)) (.jmp ⟨5⟩ #[.var ⟨1⟩])

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it is too large -/
#guard_msgs in
#eval run (.jmp ⟨0⟩ #[])

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it is too large -/
#guard_msgs in
#eval run <| .vdecl ⟨1⟩ .tobject (.lit (.num 3)) <|
  .jdecl ⟨0⟩ #[param 2] (.jmp ⟨0⟩ #[.var ⟨2⟩]) (.jmp ⟨0⟩ #[.var ⟨1⟩])

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it is too large -/
#guard_msgs in
#eval
  run <| .vdecl ⟨1⟩ .tagged (.lit (.num 0)) <| .case `Bool ⟨1⟩ .tagged #[
    .ctor (ctorInfo `Bool.false 0) (.jmp ⟨0⟩ #[.var ⟨1⟩]),
    .ctor (ctorInfo `Bool.true 1) (.jdecl ⟨0⟩ #[param 2] (.ret (.var ⟨2⟩)) (.jmp ⟨0⟩ #[.var ⟨1⟩]))]

end Malformed

/-!
## Unreachable code and unsupported types

Checks that interpreted code that reaches `unreachable` throws an exception. The IR of a function with an
`init` or `implemented_by` attribute has such a body. The interpreter also rejects a use of a constant of a
`struct` type.
-/

namespace Unreachable

/-- info: unreachable code -/
#guard_msgs in
run_meta
  let f := mkDummyExternDecl `unreachableF #[param 1] .tobject
  let c := .fdecl `unreachableC #[] .tobject
    (.vdecl ⟨1⟩ .tobject (.fap `unreachableF #[.erased] .anonymous) (.ret (.var ⟨1⟩)))
    { maxVar := 1, maxJp := 0 }
  logConst [f, c] `unreachableC

/-- info: (interpreter) cannot run 'structConst', its IR is not supported or it is too large -/
#guard_msgs in
run_meta
  -- the `case` makes the interpreter create bytecode for the constant
  let c := .fdecl `structConst #[] .tobject
    (.vdecl ⟨1⟩ .tagged (.lit (.num 0)) <| .case `Bool ⟨1⟩ .tagged #[
      .default (.vdecl ⟨2⟩ (.struct none #[]) (.fap `other #[] .anonymous) (.ret (.var ⟨1⟩)))])
    { maxVar := 2, maxJp := 0 }
  logConst [c] `structConst

end Unreachable

/-!
## References to other declarations

Tests how bytecode refers to other declarations. `caller` creates a partial application of a
declaration that is in the environment only after the interpreter created the bytecode of `caller`.
`viaNative` calls a function that has native code and an IR body with a different result, so that the
result shows which of them runs. It must follow `interpreter.prefer_native` at each evaluation.
-/

namespace Symbols

/-- `caller b x := if b then (callee x) 77 else 0`, where `callee x` is a partial application -/
def callerDecl : Decl :=
  .fdecl `caller #[param 1 .tagged, param 2 .tobject] .tobject
    (.case `Bool ⟨1⟩ .tagged #[
      .ctor (ctorInfo `Bool.false 0) <| .vdecl ⟨3⟩ .tagged (.lit (.num 0)) <| .ret (.var ⟨3⟩),
      .ctor (ctorInfo `Bool.true 1) <|
        .vdecl ⟨4⟩ .tobject (.pap `callee #[.var ⟨2⟩] .anonymous) <|
        .vdecl ⟨5⟩ .tagged (.lit (.num 77)) <|
        .vdecl ⟨6⟩ .tobject (.ap ⟨4⟩ #[.var ⟨5⟩]) <| .ret (.var ⟨6⟩)])
    { maxVar := 6, maxJp := 0 }

/-- `callee x y := y` -/
def calleeDecl : Decl :=
  .fdecl `callee #[param 1 .tobject, param 2 .tobject] .tobject (.ret (.var ⟨2⟩))
    { maxVar := 2, maxJp := 0 }

unsafe def evalCaller (env : Environment) (b : Bool) : IO Nat := do
  let f ← IO.ofExcept <| env.evalConst (Bool → Nat → Nat) {} `caller
  return f b 10

/-- info: 0 77 -/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← withDecls [callerDecl]
  let n ← unsafe evalCaller env false
  IO.println s!"{n} {← unsafe evalCaller (declMapExt.addEntry env calleeDecl) true}"

/-- `Nat.nextPowerOfTwo x := 0` -/
def nativeDecl : Decl :=
  .fdecl ``Nat.nextPowerOfTwo #[param 1 .tobject] .tobject
    (.vdecl ⟨2⟩ .tagged (.lit (.num 0)) <| .ret (.var ⟨2⟩)) { maxVar := 2, maxJp := 0 }

/-- `viaNative x := Nat.nextPowerOfTwo x` -/
def viaNativeDecl : Decl :=
  .fdecl `viaNative #[param 1 .tobject] .tobject
    (.vdecl ⟨2⟩ .tobject (.fap ``Nat.nextPowerOfTwo #[.var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩))
    { maxVar := 2, maxJp := 0 }

unsafe def evalViaNative (env : Environment) (native : Bool) : IO Nat := do
  let opts := ({} : Options).set `interpreter.prefer_native native
  return (← IO.ofExcept <| env.evalConst (Nat → Nat) opts `viaNative) 5

/-- info: [0, 8, 0, 8] -/
#guard_msgs in
#eval show CoreM Unit from do
  let env ← importModules (loadExts := false) #[] {}
  let env := declMapExt.addEntry (declMapExt.addEntry env nativeDecl) viaNativeDecl
  IO.println s!"{← [false, true, false, true].mapM fun b => unsafe evalViaNative env b}"

end Symbols

/-!
## Declarations that no environment refers to

The interpreter frees the bytecode of declarations that no environment refers to. This test runs
declarations of the same names in many environments, each of which is dropped before the next one. A
closure from the first environment runs again at the end.
-/

namespace Sweep

/-- the declaration `f x_1 := let x_2 := k; let x_3 := g x_2; ret x_3` or, without `g`, `f x_1 := k` -/
def mkDecl (f : Name) (k : Nat) (g? : Option Name) : Decl :=
  let ret (x : Index) := FnBody.ret (.var ⟨x⟩)
  let body := FnBody.vdecl ⟨2⟩ .tobject (.lit (.num k)) <| match g? with
    | some g => .vdecl ⟨3⟩ .tobject (.fap g #[.var ⟨2⟩] .anonymous) (ret 3)
    | none => ret 2
  .fdecl f #[param 1] .tobject body { maxVar := 3, maxJp := 0 }

unsafe def evalIn (k : Nat) : CoreM (Nat → Nat) := do
  let env ← withDecls [mkDecl `sweepG (2 ^ 70 + k) none, mkDecl `sweepF k (some `sweepG)]
  IO.ofExcept <| env.evalConst (Nat → Nat) {} `sweepF

unsafe def test : CoreM Unit := do
  let first ← evalIn 0
  for k in *...5000 do
    let n := (← evalIn k) 0
    unless n == 2 ^ 70 + k do throwError "{n}, expected 2 ^ 70 + {k}"
  IO.println s!"{first 0 == 2 ^ 70}"

/-- info: true -/
#guard_msgs in
#eval test

end Sweep
