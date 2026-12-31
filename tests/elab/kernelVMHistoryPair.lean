module

import Lean
import all Lean.Kernel.VM.Core.HistoryPair
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement

/-! Check both generated product eliminators, including trailing applications. -/
namespace Lean.Kernel.VM.Core.History.Chain
open Lean Refinement
open Soundness (Closed)
run_cmd do
  let c : Refinement.Context := {env := .kernel (← getEnv).toKernelEnv}
  unless (pairRule? c).isSome do throwError "expected product recursion"
  unless (pairCasesRule? c).isSome do throwError "expected product cases"
  let env := (← getEnv).toKernelEnv
  let some (.recInfo r) := env.find? ``PProd.rec | throwError "expected recursor"
  let some (.defnInfo d) := env.find? ``PProd.casesOn | throwError "expected cases wrapper"
  let replace (n : Name) (info : ConstantInfo) : Refinement.Context :=
    { c with env := .custom (fun m => if m == n then some info else env.find? m) 0 0 }
  let broken := r.rules.map fun rule => {rule with rhs := mkBVar 1}
  let badRec := replace ``PProd.rec (.recInfo {r with rules := broken})
  unless (pairRule? badRec).isNone && (pairCasesRule? badRec).isNone do
    throwError "malformed product recursor rule"
  let badCases := replace ``PProd.casesOn (.defnInfo {d with value := mkBVar 1})
  unless (pairRule? badCases).isSome && (pairCasesRule? badCases).isNone do
    throwError "malformed product cases wrapper"

example {c : Refinement.Context} {α β motive minor t a b : Spec.Term}
    (rule : PairRule c) (hm : Closed minor) (ha : Closed a)
    (ret : Returns c t [] (.ctor ``PProd.mk [a,b])) (xs : List Spec.Term) :
    Reduces c (apps (.const ``PProd.rec 3) ([α,β,motive,minor,t] ++ xs))
      (apps minor ([a,b] ++ xs)) := by
  simp only [apps,List.foldl_append]
  exact (rule hm ha ret).applyMany xs

example {c : Refinement.Context} {α β motive minor t a b : Spec.Term}
    (rule : PairCasesRule c) (hα : Closed α) (hβ : Closed β) (hm : Closed motive)
    (ht : Closed t) (h : Closed minor) (ha : Closed a)
    (ret : Returns c t [] (.ctor ``PProd.mk [a,b])) (xs : List Spec.Term) :
    Reduces c (apps (.const ``PProd.casesOn 3) ([α,β,motive,t,minor] ++ xs))
      (apps minor ([a,b] ++ xs)) := by
  simp only [apps,List.foldl_append]
  exact (rule hα hβ hm ht h ha ret).applyMany xs

end Lean.Kernel.VM.Core.History.Chain
