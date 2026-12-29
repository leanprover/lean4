import Lean

/-!
Tests how bytecode refers to other declarations. `caller` creates a partial application of a
declaration that is in the environment only after the interpreter created the bytecode of `caller`.
`viaNative` calls a function that has native code and an IR body with a different result, so that the
result shows which of them runs. It must follow `interpreter.prefer_native` at each evaluation.
-/

open Lean IR

def param (i : Nat) (ty : IRType) : Param := { x := ⟨i⟩, borrow := false, ty }

/-- `caller b x := if b then (callee x) 77 else 0`, where `callee x` is a partial application -/
def callerDecl : Decl :=
  let c (n : Name) (i : Nat) : CtorInfo := { name := n, cidx := i, size := 0, usize := 0, ssize := 0 }
  .fdecl `caller #[param 1 .tagged, param 2 .tobject] .tobject
    (.case `Bool ⟨1⟩ .tagged #[
      .ctor (c `Bool.false 0) <| .vdecl ⟨3⟩ .tagged (.lit (.num 0)) <| .ret (.var ⟨3⟩),
      .ctor (c `Bool.true 1) <|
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
  let env := declMapExt.addEntry (← getEnv) callerDecl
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
