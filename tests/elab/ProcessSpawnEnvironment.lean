import Std.Internal.UV

/-!
Tests the environment of children spawned by `IO.Process.spawn`: inherited variables, overrides and
removals processed from left to right, `inheritEnv := false`, case-insensitive names on Windows, and
an inherited environment of more than 64 KiB.

The tests rely on `ProcessSpawnEnvironment.lean.init.sh` exporting `LEAN_SPAWN_TEST_INHERITED`.
-/

open IO.Process

def check (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

def inherited := "LEAN_SPAWN_TEST_INHERITED"

def printenv (var : String) (env : Array (String × Option String) := #[]) (inheritEnv := true) :
    IO (Option String) := do
  let out ← output { cmd := "printenv", args := #[var], env, inheritEnv }
  return if out.exitCode == 0 then some out.stdout.trimAsciiEnd.copy else none

/--
info: some "parent"
some "child"
none
none
some "2"
none
some "1"
-/
#guard_msgs in
#eval show IO Unit from do
  check ((← IO.getEnv inherited) == some "parent") s!"{inherited} is not set, run this via the test suite"
  IO.println (repr (← printenv inherited))
  IO.println (repr (← printenv inherited (env := #[(inherited, some "child")])))
  IO.println (repr (← printenv inherited (env := #[(inherited, none)])))
  -- processed from left to right
  let x := "LEAN_SPAWN_TEST_X"
  IO.println (repr (← printenv x (env := #[(x, some "1"), (x, none)])))
  IO.println (repr (← printenv x (env := #[(x, none), (x, some "2")])))
  let path := #[("PATH", ← IO.getEnv "PATH")]
  IO.println (repr (← printenv inherited (env := path) (inheritEnv := false)))
  IO.println (repr (← printenv x (env := path.push (x, some "1")) (inheritEnv := false)))

-- Windows compares variable names case-insensitively
#eval show IO Unit from do
  unless System.Platform.isWindows do return
  let v ← printenv inherited (env := #[(inherited.toLower, some "child")])
  check (v == some "child") s!"overriding with a lowercase name gave {repr v}"

-- so that overriding `PATH` under a name of different case leaves a single `PATH`
#eval show IO Unit from do
  unless System.Platform.isWindows do return
  let some root ← IO.getEnv "SystemRoot" | throw <| IO.userError "`SystemRoot` is not set"
  let path := s!"{root}\\System32"
  -- `set PATH` prints the variables whose names start with `PATH`
  let out ← output { cmd := "cmd.exe", args := #["/c", "set", "PATH"], env := #[("pAtH", some path)] }
  let values := (out.stdout.splitOn "\r\n").filterMap fun line =>
    match line.splitOn "=" with
    | name :: value => if name.toLower == "path" then some ("=".intercalate value) else none
    | [] => none
  check (values == [path]) s!"the child has the `PATH` values {values}:\n{out.stdout}\n{out.stderr}"

-- An inherited environment of more than 64 KiB does not get in the way of an override.
#eval show IO Unit from do
  let big := (List.range 3).map fun i =>
    (s!"LEAN_SPAWN_TEST_BIG{i}", "".pushn (Char.ofNat (97 + i)) 30000)
  try
    for (name, value) in big do
      Std.Internal.UV.System.osSetenv name value
    let x := "LEAN_SPAWN_TEST_X"
    check ((← printenv x (env := #[(x, some "1")])) == some "1") "the override did not reach the child"
    for (name, value) in big do
      check ((← printenv name (env := #[(x, some "1")])) == some value) s!"{name} did not reach the child"
  finally
    for (name, _) in big do
      Std.Internal.UV.System.osUnsetenv name
