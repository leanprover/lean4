module
import Lean

/-! Check that imports read only the requested module parts and reuse previous parts on an upgrade. -/

open Lean

private def checkParts (imports : Array Import) (level : OLeanLevel) (expected : Array String) :
    IO Unit := do
  let env ← importModules imports {} (level := level)
  unless (env.find? `Nat).isSome do throw <| IO.userError "missing imported declaration"
  let actual := env.header.regions.filterMap fun r =>
    r.filePath.fileName.bind fun n => if n.startsWith "Prelude.olean" then some n else none
  unless actual == expected do throw <| IO.userError s!"expected {expected}, got {actual}"

#eval show IO Unit from do
  let plain : Import := { module := `Init.Prelude }
  let full := { plain with importAll := true }
  let main := #["Prelude.olean"]
  let server := main.push "Prelude.olean.server"
  let all := server.push "Prelude.olean.private"
  checkParts #[plain] .exported main
  checkParts #[plain] .server server
  checkParts #[plain] .private all
  checkParts #[plain, full] .exported all
  checkParts #[plain, full] .server all
  checkParts #[full, plain] .exported all
