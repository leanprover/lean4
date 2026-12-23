module

meta import Lean.CoreM

/-!
Bytecode functions are found by the address of their declaration, and their bytecode holds addresses
of literals. Both can lie in an `.olean` that `withImportModules` unmaps. This test imports two
versions of a module one after the other. The declaration `f` has the same address in both, and the
address of the literal that the first version returns lies inside another string in the second one.
-/

open Lean

meta section

/-- compiles a module `BytecodeFreeRegions` with `f false = s` and `f true = t` -/
def compile (dir : System.FilePath) (s t : String) : IO Unit := do
  let file := dir / "BytecodeFreeRegions.lean"
  -- without closed term extraction, the bytecode of `f` holds the addresses of the literals
  IO.FS.writeFile file s!"set_option compiler.extract_closed false
def f : Bool → String
  | false => {s.quote}
  | true => {t.quote}
"
  let olean := (file.withExtension "olean").toString
  -- the previous version can still be mapped
  if ← System.FilePath.pathExists olean then IO.FS.removeFile olean
  discard <| IO.Process.run
    { cmd := (← IO.appPath).toString, args := #["-R", dir.toString, "-o", olean, file.toString] }

unsafe def eval (b : Bool) : IO String :=
  withImportModules #[{ module := `BytecodeFreeRegions }] {} fun env => do
    let f ← IO.ofExcept <| env.evalConst (Bool → String) {} `f
    -- the result must not point into the region
    return String.ofList ((f b).toList.map fun c => Char.ofNat c.toNat)

unsafe def test : IO Unit :=
  IO.FS.withTempDir fun dir => do
    searchPathRef.modify (dir :: ·)
    let short := "".pushn 'a' 8
    let long := "".pushn 'b' 200
    compile dir short long
    IO.println s!"{(← eval false).length} {(← eval true).length}"
    compile dir long short
    IO.println s!"{(← eval false).length} {(← eval true).length}"

/--
info: 8 200
200 8
-/
#guard_msgs in
#eval test
