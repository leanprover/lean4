module
import Lean

/-! Check kernel universe substitution through nested maxima, binders and repeated level lists. -/

open Lean

axiom mixSort.{u, v} (_ : Sort u) (_ : Sort v) (α : Sort (imax (u+1) v)) (β : Sort (max u (v+1))) :
  Sort (max (imax u v) (u+1))

def twice.{u, v} (p : Type u) (q : Type v) :=
  ((fun (f : p → q → p) => f), (fun (f : q → p → q) => f))

def mirror.{u, v} {α : Type u} {β : Type v} (p : α × β) : (α × β) × (β × α) × (α × β) :=
  (p, (p.2, p.1), (p.1, p.2))

run_meta do
  let env ← getEnv
  let levels := [Level.zero, Level.one, Level.succ 1, Level.succ (.succ 1)]
  for name in [``mixSort, ``twice, ``mirror] do
    let ci ← getConstInfo name
    for u in levels do
      for v in levels do
        let ls := [u, v]
        let e := mkConst name ls
        let actual ← ofExceptKernelException (Kernel.check env {} e)
        let expected := ci.type.instantiateLevelParams ci.levelParams ls
        unless (← ofExceptKernelException (Kernel.isDefEq env {} actual expected)) &&
            !actual.hasLevelParam do
          throwError "wrong result for {e}, got {actual}, expected {expected}"
        if let some value := ci.value? then
          let unfolded ← ofExceptKernelException (Kernel.whnf env {} e)
          let expected := value.instantiateLevelParams ci.levelParams ls
          unless (← ofExceptKernelException (Kernel.isDefEq env {} unfolded expected)) &&
              !unfolded.hasLevelParam do
            throwError "wrong unfolding of {e}"
    for ls in [[Level.zero], [Level.zero, Level.one, Level.zero]] do
      if (Kernel.check env {} (mkConst name ls)).isOk then
        throwError "accepted wrong universe arity"
