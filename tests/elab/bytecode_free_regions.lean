module

meta import Lean.Compiler.IR.CompilerM
meta import Lean.Compiler.Bytecode.Format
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
imports.

A function calls the declarations from the environment in which it ran first. In `testSurvivor`,
functions outside of the region call a function in it, and run again after the region is freed. In
`testStaleCallee`, the function that they call lies outside of the region and refers to a string in
it. In `testConstants`, a function in the region uses a constant, and a function that is lowered
later uses another constant. In `testRunning`, the region is freed while a function that called a
function in it runs, and this function then calls itself. In `testClosure`, a function whose
environment no longer exists is applied by its last closure after the region is freed. In
`testKeptRegion`, a function in one region refers to a name in another region. In
`testFailedLowering`, the lowering of a function fails after it reached a call of a function in the
region, so the region is freed although the caller is alive. In `testThreads`, other threads use
strings that a declaration refers to while a region is freed.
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

@[noinline] unsafe def runStaleCallee (path : System.FilePath) (callers : List IR.Decl) :
    IO (List Nat) := do
  let (s, region) ← CompactedRegion.read (α := String) path #[]
  let r ← runSurvivors callers (refersTo `staleCallee `n s)
  -- the thread keeps the caches of the last environment
  discard <| runSurvivors [const `other 1] (const `other2 2)
  region.free
  return r

unsafe def testStaleCallee (dir : System.FilePath) : IO Unit := do
  let path := dir / "stale.region"
  discard <| CompactedRegion.save path `stale ("".pushn 'x' 4096) #[] none
  let callers := [callWith `staleCaller `staleCallee 5, callWith `staleOuter `staleCaller 6]
  let r ← runStaleCallee path callers
  IO.println s!"{r} {← runSurvivors callers (refersTo `staleCallee `n "")}"

/-- the declaration `f x_1 := let x_2 := c; ret x_2` for a constant `c` -/
def useConst (f c : Name) : IR.Decl :=
  .fdecl f #[{ x := ⟨1⟩, borrow := false, ty := .tobject }] .tobject
    (.vdecl ⟨2⟩ .tobject (.fap c #[] .anonymous) <| .inc ⟨2⟩ 1 true false (.ret (.var ⟨2⟩)))
    { maxVar := 2, maxJp := 0 }

/-- the constant `c := k` -/
def constant (c : Name) (k : Nat) : IR.Decl :=
  .fdecl c #[] .tobject (.vdecl ⟨1⟩ .tobject (.lit (.num k)) (.ret (.var ⟨1⟩))) { maxVar := 1, maxJp := 0 }

/-- runs `constCaller` in `env` with the bytecode that calls a function in the region -/
@[noinline] unsafe def runConstants (path : System.FilePath) (env : Environment) : IO (List Nat) := do
  let (d, region) ← CompactedRegion.read (α := IR.Decl) path #[]
  let r ← [IR.declMapExt.addEntry env d, env].mapM fun env =>
    return (← IO.ofExcept <| env.evalConst (Nat → Nat) {} `constCaller) 0
  region.free
  return r

unsafe def testConstants (dir : System.FilePath) : CoreM Unit := do
  let path := dir / "constants.region"
  discard <| CompactedRegion.save path `constants (useConst `constInRegion `const1) #[] none
  let env := [constant `const1 111, constant `const2 222, callWith `constCaller `constInRegion 0,
    useConst `constLater `const2].foldl (IR.declMapExt.addEntry ·) (← getEnv)
  let r ← runConstants path env
  IO.println s!"{r} {(← IO.ofExcept <| env.evalConst (Nat → Nat) {} `constLater) 0}"

def boolCtor (b : Bool) : IR.CtorInfo :=
  { name := if b then `Bool.true else `Bool.false, cidx := b.toNat, size := 0, usize := 0, ssize := 0 }

/-- `let x_{i+1} := x_i + x_j; …; ret x_60`, starting at `i` -/
def addUpTo60 (i j : Nat) : IR.FnBody :=
  (List.range (60 - i)).foldr (init := .ret (.var ⟨60⟩)) fun k b =>
    .vdecl ⟨i + k + 1⟩ .tobject (.fap ``Nat.add #[.var ⟨i + k⟩, .var ⟨j⟩] .anonymous) b

def param (i : Nat) (ty : IR.IRType := .tobject) : IR.Param := { x := ⟨i⟩, borrow := false, ty }

/-- `running b g := if b then g 0; g 0 + running false g + 40 else inRegion 0` -/
def running : IR.Decl :=
  .fdecl `running #[param 1 .tagged, param 2 .object] .tobject
    (.vdecl ⟨3⟩ .tagged (.lit (.num 0)) <| .case `Bool ⟨1⟩ .tagged #[
      .ctor (boolCtor false) <| .dec ⟨2⟩ 1 true false <|
        .vdecl ⟨4⟩ .tobject (.fap `inRegion #[.var ⟨3⟩] .anonymous) <| .ret (.var ⟨4⟩),
      .ctor (boolCtor true) <| .inc ⟨2⟩ 2 true false <| .vdecl ⟨5⟩ .tobject (.ap ⟨2⟩ #[.var ⟨3⟩]) <|
        .vdecl ⟨6⟩ .tobject (.fap `running #[.var ⟨3⟩, .var ⟨2⟩] .anonymous) <|
        .vdecl ⟨7⟩ .tobject (.ap ⟨2⟩ #[.var ⟨3⟩]) <| .vdecl ⟨8⟩ .tagged (.lit (.num 1)) <|
        .vdecl ⟨20⟩ .tobject (.fap ``Nat.add #[.var ⟨7⟩, .var ⟨6⟩] .anonymous) (addUpTo60 20 8)])
    { maxVar := 60, maxJp := 0 }

unsafe def evalRunning (env : Environment) (inRegion : IR.Decl) (b : Bool) (g : Nat → Nat) : IO Nat := do
  let env := [inRegion, running].foldl (IR.declMapExt.addEntry ·) env
  return (← IO.ofExcept <| env.evalConst (Bool → (Nat → Nat) → Nat) {} `running) b g

@[noinline] unsafe def lowerRunning (env : Environment) (path : System.FilePath) : IO CompactedRegion := do
  let (d, region) ← CompactedRegion.read (α := IR.Decl) path #[]
  discard <| evalRunning env d false id
  return region

/-- frees the region at the first call, and fills freed memory at the second one -/
@[noinline] unsafe def freeAndFill (region : IO.Ref (Option CompactedRegion))
    (keep : IO.Ref (Array ByteArray)) (n : Nat) : Nat :=
  match unsafeIO (do
    if let some region ← region.modifyGet (·, none) then region.free
    else for size in *...600 do
      keep.modify (·.push ⟨.replicate (4 * size) 0xff⟩)) with
  | .ok _ => n
  | .error _ => n + 1000

unsafe def testRunning (dir : System.FilePath) : CoreM Unit := do
  let path := dir / "running.region"
  discard <| CompactedRegion.save path `running (const `inRegion 42) #[] none
  let region ← lowerRunning (← getEnv) path
  -- the thread keeps the caches of the last environment
  discard <| runSurvivors [const `other 1] (const `other2 2)
  IO.println s!"{← evalRunning (← getEnv) (const `inRegion 42) true
    (freeAndFill (← IO.mkRef (some region)) (← IO.mkRef #[]))}"

/-- `makeClosure b := if b then pap applied else inRegion 0; pap applied` -/
def makeClosure : IR.Decl :=
  .fdecl `makeClosure #[param 1 .tagged] .object
    (.vdecl ⟨2⟩ .object (.pap `applied #[] .anonymous) <| .case `Bool ⟨1⟩ .tagged #[
      .ctor (boolCtor false) <| .vdecl ⟨3⟩ .tagged (.lit (.num 0)) <|
        .vdecl ⟨4⟩ .tobject (.fap `inRegion #[.var ⟨3⟩] .anonymous) <| .dec ⟨4⟩ 1 true false <|
        .ret (.var ⟨2⟩),
      .ctor (boolCtor true) (.ret (.var ⟨2⟩))])
    { maxVar := 4, maxJp := 0 }

/-- `applied g := g 0 + 40` -/
def applied : IR.Decl :=
  .fdecl `applied #[param 1 .object] .tobject
    (.vdecl ⟨2⟩ .tagged (.lit (.num 0)) <| .vdecl ⟨20⟩ .tobject (.ap ⟨1⟩ #[.var ⟨2⟩]) <|
      .vdecl ⟨3⟩ .tagged (.lit (.num 1)) (addUpTo60 20 3))
    { maxVar := 60, maxJp := 0 }

/-- `applyClosure c g := c g` -/
def applyClosure : IR.Decl :=
  .fdecl `applyClosure #[param 1 .object, param 2 .object] .tobject
    (.vdecl ⟨3⟩ .tobject (.ap ⟨1⟩ #[.var ⟨2⟩]) <| .ret (.var ⟨3⟩)) { maxVar := 3, maxJp := 0 }

abbrev Closure := (Nat → Nat) → Nat

@[noinline] unsafe def evalClosure (env : Environment) (ds : List IR.Decl) (b : Bool) : IO Closure := do
  let env := (makeClosure :: ds).foldl (IR.declMapExt.addEntry ·) env
  return (← IO.ofExcept <| env.evalConst (Bool → Closure) {} `makeClosure) b

@[noinline] unsafe def lowerClosure (env : Environment) (path : System.FilePath) : IO CompactedRegion := do
  let (d, region) ← CompactedRegion.read (α := IR.Decl) path #[]
  -- a copy that only this environment refers to
  let .fdecl f xs ty b info := applied | return region
  discard <| evalClosure env [d, .fdecl f xs ty b { info with sorryDep? := none }] false
  return region

/-- evaluates so many functions that the interpreter frees the unused ones, and fills freed memory -/
@[noinline] unsafe def sweepAndFill (keep : IO.Ref (Array ByteArray)) (n : Nat) : Nat :=
  match unsafeIO (do
    let env ← importModules (loadExts := false) #[] {}
    for k in *...10000 do
      discard <| evalCallWith (IR.declMapExt.addEntry env (const `tmp k)) `tmp k
    for size in *...600 do keep.modify (·.push ⟨.replicate (4 * size) 0xff⟩)) with
  | .ok _ => n
  | .error _ => n + 1000

unsafe def testClosure (dir : System.FilePath) : CoreM Unit := do
  let path := dir / "closure.region"
  discard <| CompactedRegion.save path `closure (const `inRegion 42) #[] none
  let region ← lowerClosure (← getEnv) path
  let ds := [const `inRegion 43, const `applied 7]
  let c ← evalClosure (← getEnv) ds true
  -- the thread keeps the caches of the last environment
  discard <| runSurvivors [const `other 1] (const `other2 2)
  region.free
  let n := (← evalClosure (← getEnv) ds false) id
  let env := IR.declMapExt.addEntry (← getEnv) applyClosure
  let apply ← IO.ofExcept <| env.evalConst (Closure → (Nat → Nat) → Nat) {} `applyClosure
  IO.println s!"{n} {apply c (sweepAndFill (← IO.mkRef #[]))}"

@[noinline] unsafe def lowerKept (caller : IR.Decl) (path₁ path₂ : System.FilePath) :
    IO (CompactedRegion × CompactedRegion) := do
  let (_, region₁) ← CompactedRegion.read (α := Name) path₁ #[]
  let (d, region₂) ← CompactedRegion.read (α := IR.Decl) path₂ #[region₁]
  discard <| runSurvivors [caller] d
  return (region₁, region₂)

unsafe def testKeptRegion (dir : System.FilePath) : IO Unit := do
  for order in *...3 do
    let path₁ := dir / s!"kept{order}.name.region"
    let path₂ := dir / s!"kept{order}.region"
    let n := `nameInKeptRegion
    let compactor ← CompactedRegion.save path₁ `kept₁ n #[] none
    discard <| CompactedRegion.save path₂ `kept₂ (refersTo `inKeptRegion n "") #[] (some compactor)
    let caller := callWith `keptCaller `inKeptRegion (90 + order)
    let (region₁, region₂) ← lowerKept caller path₁ path₂
    -- the thread keeps the caches of the last environment
    discard <| runSurvivors [const `other 1] (const `other2 2)
    match order with
    | 0 => CompactedRegion.freeAll #[region₁, region₂]
    | 1 => region₁.free; region₂.free
    | _ => region₂.free; region₁.free
    IO.println s!"{← runSurvivors [caller] (const `inKeptRegion 7)}"

@[noinline] unsafe def lowerFailing (caller : IR.Decl) (path : System.FilePath) : IO CompactedRegion := do
  let (d, region) ← CompactedRegion.read (α := IR.Decl) path #[]
  let env := IR.declMapExt.addEntry (← importModules (loadExts := false) #[] {}) d
  if let .ok s ← Compiler.Bytecode.Format.formatDecl env {} caller then IO.println s
  return region

unsafe def testFailedLowering (dir : System.FilePath) : IO Unit := do
  let path := dir / "failing.region"
  discard <| CompactedRegion.save path `failing (const `inFailingRegion 1) #[] none
  -- the jump has no join point
  let caller : IR.Decl := .fdecl `failing #[param 1] .tobject
    (.vdecl ⟨2⟩ .tobject (.fap `inFailingRegion #[.var ⟨1⟩] .anonymous) <| .jmp ⟨1⟩ #[])
    { maxVar := 2, maxJp := 0 }
  (← lowerFailing caller path).free
  let maps : System.FilePath := "/proc/self/maps"
  let content ← if ← maps.pathExists then IO.FS.readFile maps else pure "" -- only Linux has this file
  let mapped : Bool := (content.splitOn "failing.region").length > 1
  IO.println s!"{caller.name} {mapped}"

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
[42, 42] [70, 71, 72, 73, 74] [42, 42]
[5, 5] [5, 5]
[111, 111] 222
82
40 40
[90]
[91]
[92]
failing false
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
    testStaleCallee dir
    testConstants dir
    testRunning dir
    testClosure dir
    testKeptRegion dir
    testFailedLowering dir
    testThreads dir
