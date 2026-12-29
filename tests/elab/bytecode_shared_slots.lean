import Lean

/-!
The arms of a `case` share stack slots, and so do the body of a join point and the code that jumps to
it. `f` jumps to a join point with its arguments swapped, from inside another join point, and the body
of the join point uses the slots of the variables in the arms. A variable that is not in scope is
rejected.
-/

open Lean IR

def param (i : Nat) (ty : IRType := .tobject) : Param := { x := ⟨i⟩, borrow := false, ty }
def ctor (n : Name) (i : Nat) : CtorInfo := { name := n, cidx := i, size := 0, usize := 0, ssize := 0 }
def lit (x n : Nat) (b : FnBody) : FnBody := .vdecl ⟨x⟩ .tagged (.lit (.num n)) b
def sub (x y z : Nat) (b : FnBody) : FnBody :=
  .vdecl ⟨x⟩ .tobject (.fap ``Nat.sub #[.var ⟨y⟩, .var ⟨z⟩] .anonymous) b
def case (x : Nat) (f t : FnBody) : FnBody :=
  .case `Bool ⟨x⟩ .tagged #[.ctor (ctor `Bool.false 0) f, .ctor (ctor `Bool.true 1) t]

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
  let env := declMapExt.addEntry (← getEnv) f
  let f ← ofExcept <| unsafe env.evalConst (Bool → Bool → Nat) {} `f
  logInfo m!"{f false false} {f false true} {f true false} {f true true}"

/-- info: (interpreter) cannot run 'g', its IR is not supported or it has too many variables -/
#guard_msgs in
run_meta
  let g : Decl := .fdecl `g #[param 1] .tobject (.ret (.var ⟨2⟩)) { maxVar := 2, maxJp := 0 }
  let c : Decl := .fdecl `c #[] .tobject
    (lit 1 0 <| .vdecl ⟨2⟩ .tobject (.fap `g #[.var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩))
    { maxVar := 2, maxJp := 0 }
  let env := declMapExt.addEntry (declMapExt.addEntry (← getEnv) g) c
  match unsafe env.evalConst Nat {} `c with
  | .ok n => logInfo m!"{n}"
  | .error e => logInfo m!"{e}"
