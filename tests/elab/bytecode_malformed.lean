import Lean

/-!
Lowering rejects IR with a join point that is out of range, not declared or not in scope. It must
not panic, because the panic message goes to the current `stderr` stream, which can be interpreted
code, and this code would wait for the lock that lowering holds.
-/

open Lean IR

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
  let env := declMapExt.addEntry (← getEnv) decl
  let r ← IO.mkRef 0
  IO.withStderr (stream r) do
    -- the condition keeps the evaluation inside the scope of `stream`
    match env.evalConst Nat {} (if (← r.get) == 0 then `badJp else `none) with
    | .ok n => IO.println s!"{n}"
    | .error e => IO.println e

def param : Param := { x := ⟨2⟩, borrow := false, ty := .tobject }

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it has too many variables -/
#guard_msgs in
#eval run <| .vdecl ⟨1⟩ .tobject (.lit (.num 3)) <|
  .jdecl ⟨5⟩ #[param] (.ret (.var ⟨2⟩)) (.jmp ⟨5⟩ #[.var ⟨1⟩])

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it has too many variables -/
#guard_msgs in
#eval run <| .vdecl ⟨1⟩ .tobject (.lit (.num 3)) (.jmp ⟨5⟩ #[.var ⟨1⟩])

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it has too many variables -/
#guard_msgs in
#eval run (.jmp ⟨0⟩ #[])

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it has too many variables -/
#guard_msgs in
#eval run <| .vdecl ⟨1⟩ .tobject (.lit (.num 3)) <|
  .jdecl ⟨0⟩ #[param] (.jmp ⟨0⟩ #[.var ⟨2⟩]) (.jmp ⟨0⟩ #[.var ⟨1⟩])

/-- info: (interpreter) cannot run 'badJp', its IR is not supported or it has too many variables -/
#guard_msgs in
#eval
  let ctor (i : Nat) (b : FnBody) : Alt :=
    .ctor { name := `c, cidx := i, size := 0, usize := 0, ssize := 0 } b
  run <| .vdecl ⟨1⟩ .tagged (.lit (.num 0)) <| .case `Bool ⟨1⟩ .tagged #[
    ctor 0 (.jmp ⟨0⟩ #[.var ⟨1⟩]),
    ctor 1 (.jdecl ⟨0⟩ #[param] (.ret (.var ⟨2⟩)) (.jmp ⟨0⟩ #[.var ⟨1⟩]))]
