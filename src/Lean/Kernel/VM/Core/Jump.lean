/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Spec

/-! A jump moves slots in order before truncating the frame. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def moveSlots (xs : Array Value) (moves : Array (Nat × Nat)) : Array Value := Id.run do
  let mut frame := xs
  for (dst, src) in moves do
    frame := frame.set! dst frame[src]!
  return frame

theorem jumpAt {c : Context} {P : ValueRep c} {t : Spec.Term}
    {p : Program} {s : Store} {id arity d : Nat} {body : Code}
    {xs ys : Array Value} {moves : Array (Nat × Nat)}
    (bound : id < p.decls.size) (op : p.decls[id]!.op = .body body)
    (len : p.decls[id]!.arity = arity)
    (update : (moveSlots xs moves).shrink arity = ys)
    (next : Realizes P (countCall (debit s) id) (eval p d ys body) t) :
    Realizes P s (eval p (d+1) xs (.jump id moves)) t := by
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  unfold moveSlots at update
  simp only [get_bind_eq, entry_eq p _ id bound, op, len, update] at live ⊢
  unfold countCall at next
  split at next <;> rename_i h <;> simp only [h, ite_true] at live ⊢ <;> exact next live

end Lean.Kernel.VM.Core
