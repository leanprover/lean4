import Lean

/-!
The kernel must not rebuild a universe level when the substitution maps its parameters to themselves.
Rebuilding `max (u+1) 0` simplifies it to `u+1`. The substitution below uses the same objects as the
definition.
-/

open Lean Meta

run_meta do
  let u := mkLevelParam `u
  let l := .max (.succ u) .zero
  addDecl <| .defnDecl {
    name := `sortMax, levelParams := [`u, `v]
    type := .sort (.succ l), value := .sort l
    hints := .abbrev, safety := .safe
  }
  let r ← ofExceptKernelException <| Kernel.whnf (← getEnv) {} (.const `sortMax [u, Level.zero])
  unless r == .sort l do
    throwError "unexpected result {repr r}"
  -- Parameters that change are still instantiated and simplified.
  let r ← ofExceptKernelException <| Kernel.whnf (← getEnv) {} (.const `sortMax [Level.one, Level.zero])
  unless r == .sort (mkLevelSucc Level.one) do
    throwError "unexpected result {repr r}"
