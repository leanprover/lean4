/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Init.System.ST
import all Init.System.IO
public import Lean.Kernel.VM.Core
public import Lean.Kernel.VM.Filter

/-!
The decision VM evaluates closed Boolean expressions during elaboration and
kernel checking. `Core.evaluate_sound` and `Core.Session.eval_sound` relate
its answers to `Spec.evalBool`. A result of `.undef` requests ordinary
reduction. The kernel also uses ordinary reduction for small literal tests.

`LEAN_KERNEL_VM` accepts `on` (the default), `off`, and `check`. In check mode
the caller compares each Boolean answer with ordinary reduction.
-/

namespace Lean.Kernel.VM

-- The refinement proof uses the default kernel numeral limit. Defer to the
-- caller when the process requests a smaller limit.
def useVM (e : Expr) (maxBytes : USize) : Bool :=
  maxBytes.toNat ≥ 134217728 && !preferKernel e

/-- Try the VM with the declarations visible during elaboration. -/
public def evalDecision (env : Decls) (e : Expr) (maxBytes : USize) : LBool :=
  if useVM e maxBytes then Core.evaluate env e else .undef

public theorem evalDecision_sound {env : Decls} {e : Expr} {maxBytes : USize} {r : LBool}
    (h : evalDecision env e maxBytes = r) (defined : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n = r := by
  unfold evalDecision at h
  split at h
  · subst r
    exact Core.evaluate_sound defined
  · exact False.elim (defined h.symm)

abbrev Cache (env : Environment) := IO.Ref (Option (Core.Session (.kernel env)))

def resume (env : Environment) : Option (Core.Session (.kernel env)) → Core.Session (.kernel env)
  | some s => s
  | none => Core.Session.empty (.kernel env)

-- The checker owns one reference per environment. Take the session out
-- before evaluating so that the declaration table can be updated in place.
set_option compiler.exportBorrowAnnotation true in
@[export lean_kernel_vm_eval_cached]
def evalDecisionCached (env : @& Environment) (e : @& Expr) (maxBytes : USize)
    (ref : @& Cache env) : BaseIO LBool := do
  if useVM e maxBytes then
    let s := resume env (← ref.swap none)
    let result := s.eval e
    ref.set (some result.2)
    return result.1
  else
    return .undef

theorem evalDecisionCached_sound {env : Environment} {e : Expr} {maxBytes : USize} {r : LBool}
    {ref : Cache env} {w : ST.Internal.Void IO.RealWorld}
    (h : (evalDecisionCached env e maxBytes ref w).val = r) (defined : r ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel env) e n = r := by
  unfold evalDecisionCached at h
  split at h
  · let s := resume env ((ref.swap none : BaseIO _) w).val
    change (s.eval e).1 = r at h
    subst r
    exact Core.Session.eval_sound defined
  · exact False.elim (defined h.symm)

end Lean.Kernel.VM
