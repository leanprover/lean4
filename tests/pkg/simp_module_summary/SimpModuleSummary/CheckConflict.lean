import SimpModuleSummary.Util
import SimpModuleSummary.B
import SimpModuleSummary.N

/-!
`B` adds `p_q` backward, which erases the forward theorem from `A`, so imported entries are replayed.
Check that replay keeps the children in an array and a subsequent insertion shares that array.
-/

open Lean Meta

example : SMI.f 0 = 1 := by simp
example : SMI.f 1 = 2 := by simp
example : SMI.m 1 = 3 := by simp
example (n : Nat) : SMI.q n = SMI.p n := by simp

#eval show MetaM Unit from do
  checkSimpSets [`SimpModuleSummary.A, `SimpModuleSummary.B, `SimpModuleSummary.M] (perModule := false)
  let d ← getSimpTheorems
  unless d.erased.contains (.decl ``SMI.p_q) do throwError "forward `p_q` not erased"
  unless (← d.post.getMatch (mkApp (mkConst ``SMI.f) (mkNatLit 0))).any (·.priority == 2000) do
    throwError "`f_zero` priority not replaced"
  let key := DiscrTree.Key.const ``Eq 3
  let some (.node _ cs) := d.post.root.find? key
    | throwError "expected an ordinary Eq node after import replay"
  let d ← d.addConst ``Nat.succ.injEq
  let some (.wide _ children) := d.post.root.find? key
    | throwError "expected a wide Eq node after adding a simp theorem"
  unless children.base.size == cs.size && children.updates.size == 1 do
    throwError "expected a single update to the imported Eq node"

example : SMI.C.c Nat = 2 := rfl
example : SMI.C.c Int = 3 := rfl

#eval show MetaM Unit from do
  checkInstances [`SimpModuleSummary.A, `SimpModuleSummary.B, `SimpModuleSummary.M]
  unless (← isInstance ``SMI.instCInt) do throwError "`instCInt` is not an instance"
  unless (← getInstancePriority? ``SMI.instCNat2) == some 2000 do
    throwError "`instCNat2` priority not overridden"
