# Checks that a thread that waits for a branch of the environment holds no lock that this branch needs.
# The imported function `caller` refers to a declaration that no module contains, so that its lookup waits
# until all previous branches are checked. `caller 1` does not call this declaration, `caller 0` does.
cat > "$TMP_DIR"/Caller.lean <<'LEAN'
import Lean
open Lean IR

def param (i : Nat) (ty : IRType) : Param := { x := ⟨i⟩, borrow := false, ty }
def ctor (n : Name) (i : Nat) : CtorInfo := { name := n, cidx := i, size := 0, usize := 0, ssize := 0 }

/- `caller n := if n = 0 then unknown n else n` -/
run_cmd modifyEnv (declMapExt.addEntry · <| .fdecl `caller #[param 1 .tobject] .tobject
  (.vdecl ⟨2⟩ .tagged (.lit (.num 0)) <|
   .vdecl ⟨3⟩ .uint8 (.fap ``Nat.beq #[.var ⟨1⟩, .var ⟨2⟩] `Init.Prelude) <|
   .case `Bool ⟨3⟩ .uint8 #[
    .ctor (ctor ``false 0) <| .ret (.var ⟨1⟩),
    .ctor (ctor ``true 1) <|
      .vdecl ⟨4⟩ .tobject (.fap `unknown #[.var ⟨1⟩] .anonymous) <| .ret (.var ⟨4⟩)])
  { maxVar := 4, maxJp := 0 })
LEAN
cat > "$TMP_DIR"/main.lean <<'LEAN'
import Lean
open Lean IR

unsafe def eval (env : Environment) (n : Name) (x : Nat) : IO Nat := do
  let f ← IO.ofExcept <| env.evalConst (Nat → Nat) {} n (checkMeta := false)
  return f x

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  let env ← importModules (loadExts := false) #[{ module := `Init.Prelude }, { module := `Caller }] {}
  let env := declMapExt.addEntry env <|
    .fdecl `same #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject (.ret (.var ⟨1⟩)) { maxVar := 1, maxJp := 0 }
  let r ← env.addConstAsync `foo .axiom
  let main ← IO.asTask (prio := .dedicated) (eval r.mainEnv `caller args[0]!.toNat!)
  IO.sleep 300
  let async ← IO.asTask (prio := .dedicated) do
    let n ← eval r.asyncEnv `same 2
    let decl := .axiomDecl { name := `foo, levelParams := [], type := .sort 0, isUnsafe := false }
    let .ok env := r.asyncEnv.addDeclCore 0 0 decl none | throw <| .userError "addDecl"
    r.commitCheckEnv env
    return n
  IO.println s!"{← IO.ofExcept (← IO.wait async)} {← IO.ofExcept (← IO.wait main)}"
LEAN
cd "$TMP_DIR"
lean -o Caller.olean Caller.lean || fail "Failed to compile Caller.lean"
out="$(timeout 20 lean --run main.lean 1)" || fail "caller 1: the evaluation failed or did not end"
[ "$out" = "2 1" ] || fail "Unexpected output: $out"
out="$(timeout 20 lean --run main.lean 0 2>&1)" && fail "caller 0: the call of an unknown function succeeded"
case "$out" in *"unknown declaration 'unknown'"*) ;; *) fail "caller 0: unexpected output: $out" ;; esac
