/-!
Tests that a child that is dropped without waiting for it is still reaped, rather than left a zombie.
-/

open IO.Process

def check (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

#eval show IO Unit from do
  unless System.Platform.isLinux do return
  let mut pids := #[]
  for _ in [0:20] do
    let child ← spawn { cmd := "sh", args := #["-c", "exit 0"] }
    pids := pids.push child.pid
  for pid in pids do
    let stat : System.FilePath := s!"/proc/{pid}/stat"
    let mut reaped := false
    for _ in [0:100] do
      unless ← stat.pathExists do
        reaped := true
        break
      IO.sleep 100
    check reaped s!"the dropped child {pid} was not reaped"
