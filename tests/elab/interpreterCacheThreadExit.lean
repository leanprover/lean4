/-!
An interpreter keeps its caches on its thread when it finishes, so that the next interpreter on the
same thread can reuse them. This test checks that a thread frees these caches when it exits: each
dedicated task below evaluates the 8 MB constant `big` on a fresh thread, and 100 such tasks must
not keep 100 copies of `big` alive.
-/

def big : Array Nat := Array.range 1000000

def useBig (i : Nat) : Nat := big.size + i

/-- The resident set size in MB, or `none` without `/proc`. -/
def rssMB? : IO (Option Nat) := do
  let some s ← (some <$> IO.FS.readFile "/proc/self/status").catchExceptions (fun _ => pure none)
    | return none
  for l in s.splitOn "\n" do
    if l.startsWith "VmRSS:" then
      return some (((l.drop 6).trimAscii.toString.takeWhile Char.isDigit).toNat! / 1024)
  return none

#eval show IO Unit from do
  let some r0 ← rssMB? | return
  for i in [0:100] do
    -- the bind delays `useBig` until the task runs, on the task's own thread
    let t ← IO.asTask (prio := .dedicated) (do let j ← pure i; return useBig j)
    let _ ← IO.wait t
  IO.sleep 200
  let some r1 ← rssMB? | return
  -- 100 leaked copies of `big` take 800 MB; the AddressSanitizer quarantine alone can hold 256 MB
  if r1 > r0 + 400 then
    throw <| IO.userError s!"100 dedicated tasks grew the resident set from {r0} MB to {r1} MB"

/-!
The release of the caches can run code that registers new data of the thread. In this test, the
release of the promise `cached` installs a `stdout` stream that refers to another promise. The thread
must also release this stream, so the task of the other promise finishes.
-/

@[noinline] unsafe def cached : IO.Promise Unit := unsafeBaseIO IO.Promise.new

@[noinline] def install (_ : Option Unit) : BaseIO (Task (Option Unit)) := do
  let p ← IO.Promise.new
  discard <| IO.setStdout { (← IO.getStdout) with flush := p.resolve () }
  return p.result?

@[noinline] unsafe def worker : BaseIO (Task (Task (Option Unit))) := do
  discard IO.getStdout
  BaseIO.mapTask install cached.result? (sync := true)

/-- info: true -/
#guard_msgs in
#eval show IO Unit from do
  let t ← BaseIO.asTask (prio := .dedicated) worker
  let released ← IO.wait (← IO.wait t)
  for _ in [0:100] do
    unless (← IO.hasFinished released) do IO.sleep 50
  IO.println (← IO.hasFinished released)
