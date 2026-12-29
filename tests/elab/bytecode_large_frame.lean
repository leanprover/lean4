import Lean

/-!
Interprets a function with 100000 `let` variables. A function whose variables do not fit in a frame
throws an exception. The frame includes the arguments of a tail call.
-/

open Lean IR

/-- the declaration `f x_1 := let x_2 := 0; …; let x_{n+1} := n - 1; ret x_{n+1}` -/
def manyVars (f : Name) (n : Nat) : Decl :=
  let body := n.fold (init := FnBody.ret (.var ⟨n + 1⟩)) fun i _ b =>
    .vdecl ⟨n + 1 - i⟩ .tagged (.lit (.num (n - 1 - i))) b
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .object }] .tobject body { maxVar := n + 1, maxJp := 0 }

/-- info: 99999 -/
#guard_msgs in
run_meta
  let env := declMapExt.addEntry (← getEnv) (manyVars `manyVars.f 100000)
  let f ← ofExcept <| unsafe env.evalConst (Nat → Nat) {} `manyVars.f
  logInfo m!"{f 1}"

/-- the constant `f := let x_1 := 42; let x_2 := Nat.add x_1 x_1; ret x_2` with `n` variables -/
def largeConst (f : Name) (n : Nat) : Decl :=
  .fdecl f #[] .tagged (.vdecl ⟨1⟩ .tagged (.lit (.num 42)) <|
    .vdecl ⟨2⟩ .tagged (.fap ``Nat.add #[.var ⟨1⟩, .var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩))
    { maxVar := n, maxJp := 0 }

/-- the function `f x_1 := let x_n := 7; ret x_n` with `n` variables -/
def largeVar (f : Name) (n : Nat) : Decl :=
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject
    (.vdecl ⟨n⟩ .tagged (.lit (.num 7)) <| .ret (.var ⟨n⟩)) { maxVar := n, maxJp := 0 }

/-- the constant `f := let x_1 := 1; let x_2 := g x_1; ret x_2` -/
def callConst (f g : Name) : Decl :=
  .fdecl f #[] .tobject (.vdecl ⟨1⟩ .tagged (.lit (.num 1)) <|
    .vdecl ⟨2⟩ .tobject (.fap g #[.var ⟨1⟩] .anonymous) <| .ret (.var ⟨2⟩)) { maxVar := 2, maxJp := 0 }

def throws (ds : List Decl) (const : Name) : CoreM Bool := do
  let env := ds.foldl (declMapExt.addEntry ·) (← getEnv)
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

/-- info: (interpreter) cannot run 'f', its IR is not supported or it has too many variables -/
#guard_msgs in
run_meta
  let n := 1000000
  let params := (Array.range n).map fun i => { x := ⟨i + 1⟩, borrow := false, ty := .erased : Param }
  let g : Decl := .fdecl `g params .tagged (.ret .erased) { maxVar := n, maxJp := 0 }
  let f : Decl := .fdecl `f #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tagged
    (.vdecl ⟨2⟩ .tagged (.fap `g (Array.replicate n .erased) .anonymous) <| .ret (.var ⟨2⟩))
    { maxVar := 2, maxJp := 0 }
  let env := [g, f, callConst `c `f].foldl (declMapExt.addEntry ·) (← getEnv)
  match unsafe env.evalConst Nat {} `c with
  | .ok n => logInfo m!"{n}"
  | .error e => logInfo m!"{e}"
