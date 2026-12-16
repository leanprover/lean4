/-!
Tests that a child does not inherit the pipe ends of children that are spawned concurrently. A
long-lived child that did would keep the readers below from seeing the end of the file until it
exits.
-/

open IO.Process

def check (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

/-- How long the long-lived children run, in seconds. -/
def sleeperSecs : Nat := 600

#eval show IO Unit from do
  let start ← IO.monoMsNow
  let tasks ← (List.range 8).mapM fun i => IO.asTask (prio := .dedicated) do
    let mut sleepers := #[]
    for j in [0:10] do
      let sleeper ← spawn {
        cmd := "sleep", args := #[toString sleeperSecs], stdin := .null, stdout := .null, stderr := .null }
      sleepers := sleepers.push sleeper
      let out ← output { cmd := "cat" } (input? := some s!"line {i} {j}\n")
      check (out.exitCode == 0 && out.stdout == s!"line {i} {j}\n") s!"task {i} got {repr out.stdout}"
    return sleepers
  let sleepers ← tasks.mapM fun t => IO.ofExcept t.get
  let elapsed := (← IO.monoMsNow) - start
  for sleeper in sleepers.toArray.flatten do
    sleeper.kill
    discard sleeper.wait
  -- With a leak, the readers finish only once the sleepers have exited. The bound leaves room for
  -- slow spawns: under TSan, libuv forks the whole process for each child, which has taken over
  -- 150 s here on loaded CI runners.
  check (elapsed < sleeperSecs * 1000 * 2 / 3)
    s!"the readers took {elapsed} ms to see the end of the file"
