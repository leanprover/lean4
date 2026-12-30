import Lean

/-!
The runtime stores the arity of a closure in 16 bits, and a closure of a bytecode function has four
additional arguments. A function with 65531 parameters is the largest one with a closure. For a
larger function, both a partial application and `evalConst` throw an exception.
-/

open Lean IR

def param (i : Nat) : Param := { x := ⟨i⟩, borrow := false, ty := .tagged }

/-- the function `g x_1 … x_n := ret x_n` -/
def wide (n : Nat) : Decl :=
  .fdecl `g ((Array.range n).map fun i => param (i + 1)) .tagged (.ret (.var ⟨n⟩))
    { maxVar := n, maxJp := 0 }

/-- the function `f x_1 := let x_2 := pap g x_1 … x_1; let x_3 := app x_2 x_1; ret x_3` -/
def partialApp (n : Nat) : Decl :=
  .fdecl `f #[param 1] .tagged
    (.vdecl ⟨2⟩ .object (.pap `g (.replicate (n - 1) (.var ⟨1⟩)) .anonymous) <|
     .vdecl ⟨3⟩ .tagged (.ap ⟨2⟩ #[.var ⟨1⟩]) <| .ret (.var ⟨3⟩))
    { maxVar := 3, maxJp := 0 }

/-- the constant `c := let x_1 := 42; let x_2 := f x_1; ret x_2` -/
def callConst : Decl :=
  .fdecl `c #[] .tagged (.vdecl ⟨1⟩ .tagged (.lit (.num 42)) <|
    .vdecl ⟨2⟩ .tagged (.fap `f #[.var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩)) { maxVar := 2, maxJp := 0 }

def withWide (n : Nat) : CoreM Environment :=
  return [wide n, partialApp n, callConst].foldl (declMapExt.addEntry ·) (← getEnv)

/--
info: 42
---
info: (interpreter) cannot run 'f', its IR is not supported or it has too many variables
-/
#guard_msgs in
run_meta
  for n in [65531, 65532] do
    match unsafe (← withWide n).evalConst Nat {} `c with
    | .ok n => logInfo m!"{n}"
    | .error e => logInfo m!"{e}"

/--
info: closure
---
info: (interpreter) cannot create a closure of 'g', it has too many parameters
-/
#guard_msgs in
run_meta
  for n in [65531, 65532] do
    match unsafe (← withWide n).evalConst (Nat → Nat) {} `g with
    | .ok _ => logInfo "closure"
    | .error e => logInfo m!"{e}"
