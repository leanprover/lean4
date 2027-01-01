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
public import Lean.Kernel.VM.Core.Snapshot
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

def minStackBytes : Nat := 131072

def stackBudgets (availBytes : USize) : Nat × Nat :=
  let b := availBytes.toNat
  (min defaultMaxDepth (max 256 (b / 384)), min Core.defaultCompileDepth (max 128 (b / 1024)))

@[extern "lean_kernel_vm_interrupted"]
opaque isKernelVMInterrupted : BaseIO Bool

@[extern "lean_kernel_vm_available_stack"]
public opaque getAvailableStackBytes : BaseIO USize

/-- Try the VM with the declarations visible during elaboration. -/
public def evalDecision (env : Decls) (e : Expr) (maxBytes : USize) : LBool :=
  if useVM e maxBytes then Core.evaluate env e else .undef

public def evalDecisionM {m : Type → Type} [Monad m] (env : Decls) (e : Expr)
    (maxBytes availStack : USize) (shouldStop : m Bool) : m LBool := do
  if !useVM e maxBytes || availStack.toNat < minStackBytes then
    return .undef
  let (maxDepth, compileDepth) := stackBudgets availStack
  let (ans, _) ← (Core.Session.empty env).evalSliced e shouldStop
    defaultFuel maxDepth compileDepth
  return ans

public theorem evalDecision_sound {env : Decls} {e : Expr} {maxBytes : USize} {r : LBool}
    (h : evalDecision env e maxBytes = r) (defined : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n = r := by
  unfold evalDecision at h
  split at h
  · subst r
    exact Core.evaluate_sound defined
  · exact False.elim (defined h.symm)

public structure SavedSession (base : ImportedConsts ConstantInfo) where
  origin : Environment
  latest : Environment
  latestImports : latest.constants.map₁ = base
  snap : Core.Snapshot origin latest
  session : Core.Session (.kernel origin)

public abbrev Cache (env : Environment) := IO.Ref (Option (SavedSession env.constants.map₁))

public def mkCache (env : Environment) : BaseIO (Cache env) :=
  IO.mkRef none

public def cachedDeclCount {env : Environment} (ref : Cache env) : BaseIO Nat := do
  match ← ref.get with
  | some s => return s.session.state.val.decls.size
  | none => return 0

def evalFreshAndSave (env : Environment) (e : Expr) (maxDepth compileDepth : Nat)
    (ref : Cache env) : BaseIO LBool := do
  let fresh := Core.Session.empty (.kernel env)
  let result ← fresh.evalSliced e isKernelVMInterrupted defaultFuel maxDepth compileDepth
  ref.set (some ⟨env, env, rfl, .of_lookup (fun _ => rfl), result.2⟩)
  return result.1

theorem evalFreshAndSave_sound {env : Environment} {e : Expr} {maxDepth compileDepth : Nat}
    {ref : Cache env} {r : LBool} {w : ST.Internal.Void IO.RealWorld}
    (h : (evalFreshAndSave env e maxDepth compileDepth ref w).val = r) (defined : r ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel env) e n = r := by
  change (((Core.Session.empty (.kernel env)).evalSliced e isKernelVMInterrupted
    defaultFuel maxDepth compileDepth : BaseIO _) w).val.1 = r at h
  subst r
  exact Core.Session.evalSliced_sound defined

-- The checker owns one reference per import set. Take the session out
-- before evaluating so that the declaration table can be updated in place.
public def evalDecisionCached (env : @& Environment) (e : @& Expr) (maxBytes : USize)
    (ref : @& Cache env) : BaseIO LBool := do
  let avail ← getAvailableStackBytes
  if !useVM e maxBytes || avail.toNat < minStackBytes then
    return .undef
  let (maxDepth, compileDepth) := stackBudgets avail
  match ← ref.swap none with
  | some saved =>
    match Core.Snapshot.checkStep saved.latest env saved.latestImports with
    | some ⟨step⟩ =>
      let snap := saved.snap.trans step
      let result ← saved.session.evalSliced e isKernelVMInterrupted
        defaultFuel maxDepth compileDepth
      if result.1 != .undef then
        ref.set (some ⟨saved.origin, env, rfl, snap, result.2⟩)
        return result.1
      if ← isKernelVMInterrupted then
        ref.set (some ⟨saved.origin, env, rfl, snap, result.2⟩)
        return .undef
      if Core.Snapshot.sameLocalMap saved.origin env then
        ref.set (some ⟨saved.origin, env, rfl, snap, result.2⟩)
        return .undef
      evalFreshAndSave env e maxDepth compileDepth ref
    | none =>
      evalFreshAndSave env e maxDepth compileDepth ref
  | none =>
    evalFreshAndSave env e maxDepth compileDepth ref

theorem evalDecisionCached_sound {env : Environment} {e : Expr} {maxBytes : USize} {r : LBool}
    {ref : Cache env} {w : ST.Internal.Void IO.RealWorld}
    (h : (evalDecisionCached env e maxBytes ref w).val = r) (defined : r ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel env) e n = r := by
  unfold evalDecisionCached at h
  let out0 := (getAvailableStackBytes : BaseIO _) w
  change ((if (!useVM e maxBytes || decide (out0.val.toNat < minStackBytes)) = true then _ else _ : BaseIO _) out0.state).val = r at h
  cases hguard : (!useVM e maxBytes || decide (out0.val.toNat < minStackBytes)) with
  | true =>
    rw [hguard] at h
    exact False.elim (defined h.symm)
  | false =>
    rw [hguard] at h
    let maxDepth := (stackBudgets out0.val).1
    let compileDepth := (stackBudgets out0.val).2
    let out1 := (ref.swap none : BaseIO _) out0.state
    cases hswap : out1.val with
    | none =>
      change ((match out1.val with | some saved => _ | none => _ : BaseIO _) out1.state).val = r at h
      rw [hswap] at h
      exact evalFreshAndSave_sound h defined
    | some saved =>
      change ((match out1.val with | some saved => _ | none => _ : BaseIO _) out1.state).val = r at h
      rw [hswap] at h
      dsimp only at h
      cases hstep : Core.Snapshot.checkStep saved.latest env saved.latestImports with
      | none =>
        rw [hstep] at h
        exact evalFreshAndSave_sound h defined
      | some step =>
        cases step with
        | up stepProof =>
          rw [hstep] at h
          dsimp only at h
          let out2 := (saved.session.evalSliced e isKernelVMInterrupted
            defaultFuel maxDepth compileDepth : BaseIO _) out1.state
          change ((if (out2.val.1 != .undef) = true then _ else _ : BaseIO _) out2.state).val = r at h
          cases hdef : (out2.val.1 != .undef) with
          | true =>
            rw [hdef] at h
            change out2.val.1 = r at h
            subst r
            exact saved.session.evalSliced_snapshot (saved.snap.trans stepProof) defined
          | false =>
            rw [hdef] at h
            let out3 := (isKernelVMInterrupted : BaseIO _) out2.state
            change ((if out3.val = true then _ else _ : BaseIO _) out3.state).val = r at h
            cases hint : out3.val with
            | true =>
              rw [hint] at h
              exact False.elim (defined h.symm)
            | false =>
              rw [hint] at h
              change ((if Core.Snapshot.sameLocalMap saved.origin env = true then _ else _ : BaseIO _) out3.state).val = r at h
              cases hmap : Core.Snapshot.sameLocalMap saved.origin env with
              | true =>
                rw [hmap] at h
                exact False.elim (defined h.symm)
              | false =>
                rw [hmap] at h
                exact evalFreshAndSave_sound h defined

@[extern "lean_kernel_vm_persistent_cache"]
opaque getPersistentCache (base : @& ImportedConsts ConstantInfo) :
    BaseIO (IO.Ref (Option (SavedSession base)))

set_option compiler.exportBorrowAnnotation true in
@[export lean_kernel_vm_eval_cached]
def evalDecisionKernel (env : @& Environment) (e : @& Expr) (maxBytes : USize)
    (localRef : @& Cache env) : BaseIO LBool := do
  if env.header.importsPermanent then
    let persistentRef ← getPersistentCache env.constants.map₁
    evalDecisionCached env e maxBytes persistentRef
  else
    evalDecisionCached env e maxBytes localRef

end Lean.Kernel.VM
