/-!
Tests waiting for children that run at the same time, after an earlier child has been waited for.

Under ThreadSanitizer this reliably reports a data race between `uv_spawn` starting libuv's
`SIGCHLD` watcher and libuv's signal handler, so the `tsanitize` CI job excludes it.
-/

open IO.Process

#eval show IO Unit from do
  discard <| (← spawn { cmd := "sh", args := #["-c", "exit 0"] }).wait

#eval show IO Unit from do
  let waits ← (Array.range 20).mapM fun i => do
    let child ← spawn { cmd := "sh", args := #["-c", s!"exit {i}"] }
    return child.wait
  for i in [0:20] do
    let code ← waits[i]!
    unless code == i.toUInt32 do throw <| IO.userError s!"child {i} exited with {code}"
