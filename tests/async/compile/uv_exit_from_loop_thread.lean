import Std.Internal.UV

open Std.Internal.UV

/-!
`IO.Process.exit` called from a `(sync := true)` continuation that the event loop thread runs, before
`main` returns, must still end the process through `exit()`, which flushes the open handles (#16701).

The child writes to a file through a handle that it keeps open without flushing, then exits with
code 5 from a timer's continuation.
-/

initialize handleRef : IO.Ref (Option IO.FS.Handle) ← IO.mkRef none

def main (args : List String) : IO UInt32 := do
  if let ["child", path] := args then
    let h ← IO.FS.Handle.mk path .write
    h.putStr "buffered"
    handleRef.set (some h)
    let fired ← (← Timer.mk 1 false).next
    discard <| IO.mapTask (sync := true) (t := fired.result?) fun _ =>
      (IO.Process.exit 5 : IO Unit)
    IO.sleep 10000
    return 0
  let path := (← IO.appPath).toString ++ ".data"
  let child ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["child", path] }
  let code ← child.wait
  IO.println s!"exit code {code}, data written: {(← IO.FS.readFile path) == "buffered"}"
  IO.FS.removeFile path
  return 0
