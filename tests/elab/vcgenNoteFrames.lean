import Lean
import Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

/-!
The code after a loop does not belong to the annotations of the loop when `vcgen` frames the spec of
the loop: `vcgen_report_unproved` reports the verification condition of that code at the tactic.
-/

open Lean Elab Tactic Std.WP Lean.Order Lean.Elab.Tactic.VCGen

/-- Frames `⊤` around the spec of an annotated `while` loop, and declines every other spec. -/
def loopFrameProc : FrameInferenceProc := fun i => do
  unless i.spec? == some ``Spec.forInLoopWithInvariantAndVariant do return .decline
  let top ← Meta.mkAppOptM ``Lean.Order.top #[i.unframedApp.Pred, none]
  return .ofFrame i (← Meta.Sym.shareCommon top)

@[frameproc] def loopFP : FrameProc where
  prog := ``StateT
  mkOpAppM := fun info => Meta.mkAppOptM ``Lean.Order.meet #[info.Pred, none]
  mkResourceTy := fun info => pure info.Pred
  opHead := ``Lean.Order.meet
  proc := loopFrameProc

set_option vcgen.notes true in
def count (n : Nat) : StateM Nat Nat := do
  let mut i := n
  while i > 0
      invariant _ s => s = 8
      decreasing i
    do
    i := i - 1
  return (← get)

open scoped Lean.Parser.Tactic

/--
@ +0:6...18
error: unproved
case vc1
n s✝ : Nat
a✝ : s✝ = 7
⊢ WP.Frames meet
    (Gadget.forInLoopWithInvariantAndVariant { } n
      (fun x __s =>
        have i := __s;
        if 0 < i then
          have i := i - 1;
          pure (ForInStep.yield i)
        else pure (ForInStep.done i))
      (WhileInvariant.mk fun __exit i s => s = 8) fun i => i)
    ⊤ fun s => s = 7
---
@ +0:6...28
error: unproved
case vc2
n s✝ : Nat
a✝ : s✝ = 7
⊢ False
---
@ +0:6...18
error: unproved
case vc4
n s✝¹ : Nat
a✝ : s✝¹ = 7
i✝ mb✝ s✝ : Nat
left✝ : mb✝ = i✝
right✝ : s✝ = 8
h✝ : 0 < i✝
i : Nat := i✝ - 1
⊢ i < i✝
---
@ +3:2...34
error: unproved
case vc3
n s✝¹ : Nat
a✝¹ : s✝¹ = 7
i s✝ : Nat
a✝ : s✝ = 8
⊢ False
-/
#guard_msgs (error, positions := true) in
theorem count_spec (n : Nat) : ⦃fun s => s = 7⦄ count n ⦃fun r _ => r = 9⦄ := by
  vcgen [count]
  vcgen_report_unproved "unproved"
