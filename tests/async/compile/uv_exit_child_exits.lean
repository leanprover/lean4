/-!
The program may end while children that it spawned exit: libuv's `SIGCHLD` handler must not use the
pipe that ending the program closes. Only the thread sanitizer notices when it does.
-/

/-- Ends while its children exit, by returning or through `IO.Process.exit`. -/
def endWithChildren (exit : Bool) : IO UInt32 := do
  for i in [0:12] do
    discard <| IO.Process.spawn { cmd := "sh", args := #["-c", s!"sleep 0.0{i % 10}"] }
  if exit then IO.Process.exit 0
  return 0

def main (args : List String) : IO UInt32 := do
  if let [mode] := args then
    return ← endWithChildren (mode == "exit")
  for mode in ["return", "exit"] do
    for _ in [0:5] do
      let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #[mode] }
      unless out.exitCode == 0 do
        throw <| IO.userError s!"{mode}: exit code {out.exitCode}\n{out.stderr}"
  IO.println "ok"
  return 0
