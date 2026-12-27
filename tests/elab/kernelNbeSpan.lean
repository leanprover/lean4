module
import Lean
import all Lean.Kernel.Nbe.Span
import all Lean.Kernel.Nbe.Basic

/-! Check counting an initial segment with a predicate on adjacent elements. -/

open Lean Kernel.Nbe

def countWhile (ok : Option Char → Char → Bool) : Option Char → List Char → Nat
  | _, [] => 0
  | prev, c :: cs => if ok prev c then countWhile ok (some c) cs + 1 else 0

def countAll (ok : Option Char → Char → Bool) : Option Char → List Char → Nat
  | _, [] => 0
  | prev, c :: cs => (if ok prev c then 1 else 0) + countAll ok (some c) cs

def newChar (prev : Option Char) (x : Char) := prev != some x

run_meta do
  let ctx : Machine.Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  unless Machine.Span.check ctx ``countWhile 0 do throwError "expected initial segment"
  if Machine.Span.check ctx ``countAll 0 then throwError "unexpected initial segment"

example : countWhile newChar none [] = 0 := by decide +kernel
example : countWhile newChar (some 'a') ['a','b'] = 0 := by decide +kernel
example : countWhile newChar none ['a','b','b','d'] = 2 := by decide +kernel
example : countWhile newChar none ['a','β','c'] = 3 := by decide +kernel
example : countAll newChar none ['a','b','b','d'] = 3 := by decide +kernel
