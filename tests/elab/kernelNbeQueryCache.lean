module
import Lean
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Symbolic

/-!
Exercise concurrent symbolic queries with colliding keys in a temporary environment.
Repeat with fresh imports after releasing the previous environment's regions.
-/

open Lean Lean.Kernel.Nbe.Derive

meta section

def checkQueries (env : Kernel.Environment) (offset : Nat) : IO Unit := do
  for i in [:24] do
    -- The arity is checked on a hit but does not contribute to the hash.
    let k := (offset + i) % 3
    let name := if k == 0 then ``Bool.true else ``Bool.false
    let r : Cache.Request := ⟨134217728, [], .const name (if k == 2 then 1 else 0)⟩
    let result ← IO.lazyPure fun _ => (executeQuery env r).val
    unless result = Cache.compute env r do
      throw <| IO.userError s!"incorrect cached answer for {name} at index {k}"
    let op := if i % 2 == 0 then Loop.map else Loop.filter
    unless ← IO.lazyPure fun _ => (op.check env r.limit).isSome do
      throw <| IO.userError "failed to recognize a list equation"

unsafe def checkImports : IO Unit := do
  for round in [:3] do
    withImportModules #[{ module := `Init }] {} fun imported => do
      let env := imported.toKernelEnv
      let tasks ← (List.range 4).mapM fun i => IO.asTask (checkQueries env (round + i))
      -- Join every task before a failure can release the imported regions.
      let results := tasks.map Task.get
      for result in results do
        IO.ofExcept result
      let r : Cache.Request := ⟨134217728, [], .const ``Bool.true 0⟩
      let some x ← IO.lazyPure fun _ => (executeQuery env r).val
        | throw <| IO.userError "missing result"
      let some y ← IO.lazyPure fun _ => (executeQuery env r).val
        | throw <| IO.userError "missing result"
      unless ptrEq x y do throw <| IO.userError "did not reuse the cached answer"

#eval checkImports
