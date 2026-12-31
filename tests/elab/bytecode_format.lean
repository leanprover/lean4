import Lean

/-! Tests the option `trace.compiler.bytecode`, which prints bytecode. -/

/-! The examples from the documentation in `Lean.Compiler.Bytecode` and in `Bytecode.Lower` -/

set_option trace.compiler.bytecode true in
def f (x y : Nat) : Nat := x * y + x

set_option trace.compiler.bytecode true in
def g (x : Nat) : Nat := f x x + 1

set_option trace.compiler.bytecode true in
def h (b : Bool) (x y : Nat) : Nat := match b with | false => y | true => x

/-! Lean constants, closures, native functions and sites appear as names. -/

@[extern "missing_c_function"] opaque missing : Nat → Nat

set_option trace.compiler.bytecode true in
def join (s : String) (n : Nat) : Nat → String
  | 0 => s ++ "αβ"
  | k + 1 => join (s ++ toString (missing n)) n k

set_option trace.compiler.bytecode true in
def closure (n : Nat) : Nat → Nat := f n

/-!
`Nat.gcd` and `Nat.gcd._boxed` belong to the same native function. The text contains the name from
the function itself, also if the interpreter has already lowered a function with the other name.
-/

set_option trace.compiler.bytecode true in
def first (a b : Nat) : Nat := Nat.gcd a b

structure T where (f : Nat → Nat → Nat)

set_option trace.compiler.bytecode true in
def second : T := ⟨Nat.gcd⟩

/-!
Decodes the bytecode of the functions in several modules of `Lean`. `formatDecl` reports an error if
the last instruction does not end at the end of the bytecode, or if a jump target is not the
position of an instruction.
-/

open Lean IR Compiler.Bytecode.Format

/-- info: functions: true, errors: [] -/
#guard_msgs in
run_meta
  let env ← getEnv
  let mut errors := #[]
  let mut n := 0
  for m in [`Init.Data.Format.Basic, `Lean.Elab.App, `Lean.Data.Json.Parser] do
    let some i := env.getModuleIdx? m | throwError "unknown module {m}"
    for d in declMapExt.getModuleIREntries env i do
      if d matches .fdecl .. then
        n := n + 1
        if let .error e ← formatDecl env (← getOptions) d then errors := errors.push (d.name, e)
  logInfo m!"functions: {decide (n > 1000)}, errors: {errors.toList}"

/-! The declaration does not have to be in the environment. -/

/--
info:    0: 0 := movi 3
   4: ret 0
-/
#guard_msgs in
run_meta
  let d : Decl := .fdecl `unknown #[] .tagged (.vdecl ⟨1⟩ .tagged (.lit (.num 1)) (.ret (.var ⟨1⟩)))
    { maxVar := 1, maxJp := 0 }
  logInfo (← ofExcept (← formatDecl (← getEnv) {} d))

/-! Instructions that the functions above do not contain -/

/--
```
f x_1 x_2 :=
  let x_3 := reset x_2;
  let x_4 := reuse x_3 in ctor_3 x_1 … x_1;
  let x_5 := ctor_4 x_1 … x_1;
  let x_6 := app x_1 x_1 … x_1;
  let x_7 := unknown x_1;
  let x_8 := pap unknown x_1;
  let x_9 : u32 := sproj[9, 4] x_4; sset x_4[9, 4] := x_9; set_tag x_4 7; inc[300] x_4;
  ret x_4
```
-/
def rare : Decl :=
  let xs (n : Nat) : Array Arg := .replicate n (.var ⟨1⟩)
  let ctor (i : Nat) : CtorInfo := { name := `c, cidx := i, size := 9, usize := 0, ssize := 300 }
  .fdecl `rare (#[1, 2].map fun i => { x := ⟨i⟩, borrow := false, ty := .tobject }) .tobject
    (.vdecl ⟨3⟩ .object (.reset 9 ⟨2⟩) <|
     .vdecl ⟨4⟩ .object (.reuse ⟨3⟩ (ctor 3) true (xs 9)) <|
     .vdecl ⟨5⟩ .object (.ctor (ctor 4) (xs 9)) <|
     .vdecl ⟨6⟩ .tobject (.ap ⟨1⟩ (xs 6)) <|
     .vdecl ⟨7⟩ .tobject (.fap `unknown (xs 1) .anonymous) <|
     .vdecl ⟨8⟩ .tobject (.pap `unknown (xs 1) .anonymous) <|
     .vdecl ⟨9⟩ .uint32 (.sproj 9 4 ⟨4⟩) <| .sset ⟨4⟩ 9 4 ⟨9⟩ .uint32 <| .setTag ⟨4⟩ 7 <|
     .inc ⟨4⟩ 300 true false <| .ret (.var ⟨4⟩))
    { maxVar := 9, maxJp := 0 }

run_meta logInfo (← ofExcept (← formatDecl (← getEnv) {} rare))
