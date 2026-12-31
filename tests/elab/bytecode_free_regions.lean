module

meta import Lean.Compiler.IR.CompilerM
meta import Lean.CoreM

/-!
Bytecode functions are found by the address of their declaration, and their bytecode holds addresses
of literals. Both can lie in an `.olean` that `withImportModules` unmaps. `test` imports two
versions of a module one after the other. The declaration `f` has the same address in both, and the
address of the literal that the first version returns lies inside another string in the second one.
`testTemporary` runs a new declaration that refers to a name in an unmapped `.olean`, and `testSig` runs a
declaration whose IR refers to names in another file, which is unmapped first. In `testCaller`, a
function in the unmapped region calls a new declaration that refers to a name in this region. In
`testTwoRegions`, the name lies in another region, which is unmapped first. `testPermanent` adds
declarations that refer to a name and a string in an unmapped region to an environment with permanent
imports. In `testSurvivor`, functions outside of the unmapped region call a function in it, and run again
with a new version of this function. In `testThreads`, other threads use strings that a declaration refers to while a region is freed.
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

/-- the declaration `f x_1 := let x_2 := k; let x_3 := g x_2; ret x_3` -/
def callWith (f g : Name) (k : Nat) : IR.Decl :=
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject
    (.vdecl ⟨2⟩ .tobject (.lit (.num k)) <| .vdecl ⟨3⟩ .tobject (.fap g #[.var ⟨2⟩] .anonymous) <|
      .ret (.var ⟨3⟩))
    { maxVar := 3, maxJp := 0 }

unsafe def evalCallWith (env : Environment) (g : Name) (k : Nat) : IO Nat := do
  let env := IR.declMapExt.addEntry env (callWith `callWith g k)
  return (← IO.ofExcept <| env.evalConst (Nat → Nat) {} `callWith) 0

/-- compiles a module `BytecodeFreeSig` whose IR refers to names in the `.ir.sig` file -/
def compileSig (dir : System.FilePath) : IO Unit := do
  let file := dir / "BytecodeFreeSig.lean"
  IO.FS.writeFile file "module
@[noinline] public def bar : Nat := 10 ^ 21
@[noinline] public def qux (n : Nat) : Nat := n + bar
public def foo (n : Nat) : Nat := qux n + bar
"
  let setup := dir / "setup.json"
  IO.FS.writeFile setup <| toString <| toJson ({ name := `BytecodeFreeSig, isModule := true } : ModuleSetup)
  let app ← IO.appPath
  let path (ext : String) := (file.withExtension ext).toString
  discard <| IO.Process.run
    { cmd := app.toString
      args := #["-Dcompiler.postponeCompile=true", "-R", dir.toString, "-o", path "olean", file.toString] }
  discard <| IO.Process.run
    { cmd := (app.withFileName "leanir" |>.addExtension System.FilePath.exeExtension).toString
      args := #[setup.toString, path "ir", path "c"]
      env := #[("LEAN_PATH", dir.toString)] }

unsafe def withSig (act : Environment → IO Nat) : IO Nat := do
  let env ← importModules (loadExts := false) (level := .private)
    #[{ module := `BytecodeFreeSig, importAll := true }] {}
  let n ← act env
  env.freeRegions
  return n

unsafe def testTemporary : CoreM Unit := do
  let n ← withSig fun env => do
    let some info := env.find? `foo | throw <| .userError "no `foo`"
    evalCallWith env info.name 4
  -- so many declarations that the interpreter frees the unused ones
  for k in *...5000 do
    discard <| evalCallWith (← getEnv) ``Nat.nextPowerOfTwo k
  IO.println s!"{n}"

unsafe def testSig : IO Unit := do
  let n ← withSig fun env => return (← IO.ofExcept <| env.evalConst (Nat → Nat) {} `foo) 0
  IO.println s!"{n}"

/-- a function in `region` calls `localCallee`, whose IR refers to a name in `region` -/
@[noinline] unsafe def runCaller (path : System.FilePath) (env : Environment) : IO Nat := do
  let (d, region) ← CompactedRegion.read (α := IR.Decl) path #[]
  let callee : IR.Decl :=
    .fdecl `localCallee #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject
      (.vdecl ⟨2⟩ .tagged (.ctor { name := d.name, cidx := 0, size := 0, usize := 0, ssize := 0 } #[]) <|
        .ret (.var ⟨1⟩))
      { maxVar := 2, maxJp := 0 }
  let n ← do
    let env := IR.declMapExt.addEntry (IR.declMapExt.addEntry env d) callee
    pure <| (← IO.ofExcept <| env.evalConst (Nat → Nat) {} `regionCaller) 0
  region.free
  return n

unsafe def testCaller (dir : System.FilePath) : CoreM Unit := do
  let path := dir / "caller.region"
  discard <| CompactedRegion.save path `caller (callWith `regionCaller `localCallee 7) #[] none
  let n ← runCaller path (← importModules (loadExts := false) #[] {})
  for k in *...5000 do
    discard <| evalCallWith (← getEnv) ``Nat.nextPowerOfTwo k
  IO.println s!"{n}"

/-- `f x_1 := x_1`; the IR refers to the name `n` and the string `s` -/
def refersTo (f n : Name) (s : String) : IR.Decl :=
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject
    (.vdecl ⟨2⟩ .tagged (.ctor { name := n, cidx := 0, size := 0, usize := 0, ssize := 0 } #[]) <|
      .vdecl ⟨3⟩ .object (.lit (.str s)) <| .dec ⟨3⟩ 1 true false <| .ret (.var ⟨1⟩))
    { maxVar := 3, maxJp := 0 }

@[noinline] unsafe def runTwoRegions (path₁ path₂ : System.FilePath) (env : Environment) : IO Nat := do
  let (n, region₁) ← CompactedRegion.read (α := Name) path₁ #[]
  let (d, region₂) ← CompactedRegion.read (α := IR.Decl) path₂ #[]
  let r ← do
    let env := IR.declMapExt.addEntry (IR.declMapExt.addEntry env d) (refersTo `localCallee n "")
    pure <| (← IO.ofExcept <| env.evalConst (Nat → Nat) {} `regionCaller) 0
  region₁.free
  region₂.free
  return r

unsafe def testTwoRegions (dir : System.FilePath) : IO Unit := do
  let path₁ := dir / "name.region"
  let path₂ := dir / "caller2.region"
  discard <| CompactedRegion.save path₁ `name `nameInRegion #[] none
  discard <| CompactedRegion.save path₂ `caller2 (callWith `regionCaller `localCallee 8) #[] none
  IO.println s!"{← runTwoRegions path₁ path₂ (← importModules (loadExts := false) #[] {})}"

@[noinline] unsafe def runPermanent (path : System.FilePath) (env : Environment) : IO Nat := do
  let ((n, s), region) ← CompactedRegion.read (α := Name × String) path #[]
  let r ← do
    let envName := IR.declMapExt.addEntry env (refersTo `refersToName n "")
    let envString := IR.declMapExt.addEntry env (refersTo `refersToString `n s)
    let f ← IO.ofExcept <| envName.evalConst (Nat → Nat) {} `refersToName
    let g ← IO.ofExcept <| envString.evalConst (Nat → Nat) {} `refersToString
    pure (f 4 + g 5)
  -- the thread keeps the caches of the last environment, which must not refer to the region
  discard <| evalCallWith env ``Nat.nextPowerOfTwo 1
  region.free
  return r

unsafe def testPermanent (dir : System.FilePath) : CoreM Unit := do
  let path := dir / "permanent.region"
  discard <| CompactedRegion.save path `permanent (`anotherNameInRegion, "a string in the region") #[] none
  let n ← runPermanent path (← getEnv)
  for k in *...5000 do
    discard <| evalCallWith (← getEnv) ``Nat.nextPowerOfTwo k
  IO.println s!"{n}"

/-- the declaration `f x_1 := let x_2 := k; ret x_2` -/
def const (f : Name) (k : Nat) : IR.Decl :=
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject
    (.vdecl ⟨2⟩ .tobject (.lit (.num k)) (.ret (.var ⟨2⟩))) { maxVar := 2, maxJp := 0 }

/-- the declaration `f x_1 := let x_2 := pap g; let x_3 := app x_2 x_1; ret x_3` -/
def applyPap (f g : Name) : IR.Decl :=
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject
    (.vdecl ⟨2⟩ .object (.pap g #[] .anonymous) <|
      .vdecl ⟨3⟩ .tobject (.ap ⟨2⟩ #[.var ⟨1⟩]) (.ret (.var ⟨3⟩)))
    { maxVar := 3, maxJp := 0 }

/-- evaluates `f 0` for each function `f` in `callers`, which call `callee` -/
@[noinline] unsafe def runSurvivors (callers : List IR.Decl) (callee : IR.Decl) : IO (List Nat) := do
  let env ← importModules (loadExts := false) #[] {}
  let env := (callee :: callers).foldl (IR.declMapExt.addEntry ·) env
  callers.mapM fun d => return (← IO.ofExcept <| env.evalConst (Nat → Nat) {} d.name) 0

@[noinline] unsafe def runSurvivorsInRegion (path : System.FilePath) (callers : List IR.Decl) :
    IO (List Nat) := do
  let (callee, region) ← CompactedRegion.read (α := IR.Decl) path #[]
  let r ← runSurvivors callers callee
  -- the thread keeps the caches of the last environment
  discard <| runSurvivors [const `other 1] (const `other2 2)
  region.free
  return r

unsafe def testSurvivor (dir : System.FilePath) : IO Unit := do
  let path := dir / "survivor.region"
  discard <| CompactedRegion.save path `survivor (const `inRegion 42) #[] none
  let callers := [callWith `survivor `inRegion 1, applyPap `survivorPap `inRegion]
  let r ← runSurvivorsInRegion path callers
  -- these functions get the entries of the freed functions in the function table
  let other ← runSurvivors ((List.range 5).map fun i => const (.num `unrelated i) (70 + i)) (const `other 1)
  IO.println s!"{r} {other} {← runSurvivors callers (const `inRegion 43)}"

/-- counts references to `strs` until `stop` is set -/
@[noinline] def hammer (strs : Array String) (stop : IO.Ref Bool) : IO Nat := do
  let mut n := 0
  while !(← stop.get) do
    for s in strs do
      let p := (s, s)
      n := n + p.1.length + p.2.utf8ByteSize
  return n

@[noinline] unsafe def runThreads (path₁ path₂ : System.FilePath) (other : Environment)
    (strs : Array String) : IO Nat := do
  let (n, region₁) ← CompactedRegion.read (α := Name) path₁ #[]
  let (d, region₂) ← CompactedRegion.read (α := IR.Decl) path₂ #[]
  let r ← do
    let .fdecl f xs ty b info := refersTo `localCallee n "" | return 0
    let b := strs.foldl (init := b) fun b s =>
      .vdecl ⟨3⟩ .object (.lit (.str s)) <| .dec ⟨3⟩ 1 true false b
    let env ← importModules (loadExts := false) #[] {}
    let env := IR.declMapExt.addEntry (IR.declMapExt.addEntry env d) (.fdecl f xs ty b info)
    pure <| (← IO.ofExcept <| env.evalConst (Nat → Nat) {} `regionCaller) 0
  -- the thread keeps the caches of the last environment
  discard <| IO.ofExcept <| other.evalConst (Nat → Nat) {} `other
  region₁.free
  region₂.free
  return r

unsafe def testThreads (dir : System.FilePath) : IO Unit := do
  let path₁ := dir / "name.region"
  let path₂ := dir / "caller2.region"
  let other := IR.declMapExt.addEntry (← importModules (loadExts := false) #[] {}) (refersTo `other `n "")
  let mut sum := 0
  for i in *...20 do
    let strs := (Array.range 200).map fun k => "".pushn (Char.ofNat (65 + (i + k) % 26)) 32
    let stop ← IO.mkRef false
    let ts ← (List.range 2).mapM fun _ => IO.asTask (prio := .dedicated) (hammer strs stop)
    sum := sum + (← runThreads path₁ path₂ other strs)
    stop.set true
    for t in ts do discard <| IO.ofExcept (← IO.wait t)
  IO.println s!"{sum}"

/--
info: 2000000000000000000004
2000000000000000000000
7
8
9
[42, 42] [70, 71, 72, 73, 74] [43, 43]
160
-/
#guard_msgs in
#eval show CoreM Unit from
  IO.FS.withTempDir fun dir => do
    searchPathRef.modify (dir :: ·)
    compileSig dir
    testTemporary
    testSig
    testCaller dir
    testTwoRegions dir
    testPermanent dir
    testSurvivor dir
    testThreads dir
