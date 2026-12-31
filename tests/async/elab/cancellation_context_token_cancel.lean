import Std.Sync.CancellationContext

/-!
Regression test for #17603: `CancellationContext.cancel` cancels the descendants of a context whose
token was already cancelled directly, and removes them from the tree.
-/

open Std

#eval show IO Unit from do
  let root ← CancellationContext.new
  let ctx ← root.fork
  let child ← ctx.fork
  let grandchild ← child.fork
  ctx.token.cancel .deadline
  ctx.cancel .shutdown
  unless ← child.isCancelled do throw <| .userError "the child was not cancelled"
  unless ← grandchild.isCancelled do throw <| .userError "the grandchild was not cancelled"
  unless (← ctx.getCancellationReason) == some .deadline do
    throw <| .userError "the reason of the first cancellation was overwritten"
  unless (← root.countAliveTokens) == 1 do throw <| .userError "cancelled contexts are still in the tree"
