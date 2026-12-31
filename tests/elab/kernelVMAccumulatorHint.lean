module
meta import Lean
meta import all Lean.Kernel.VM.Core

/-! Test widening a recursive accumulator across record fields of an abstract type. -/

namespace Lean.Kernel.VM.Core.AccumulatorHintTests
open Lean Meta Elab Command

def dependent (b : Bool) : Type := if b then Nat else Bool

inductive Phase where
  | start | done | stop

structure State where
  phase : Phase
  payload : dependent true
  elems : List Nat

def toggle : Nat → State → Nat
  | 0, s => match s.phase with
    | .start => 1
    | .done => 2
    | .stop => 3
  | n+1, s => toggle n { s with phase := .done }

def pushed : List Bool → State → Bool
  | [], s => match s.phase with
    | .done => true
    | _ => false
  | b::bs, s =>
    if b then pushed bs { s with phase := .done }
    else pushed bs { s with phase := .stop }

def spin : Nat → State → Nat
  | 0, s => s.elems.headD 0
  | n+1, s => match s.phase with
    | .start => spin n { s with phase := .done }
    | _ => spin n { s with elems := s.elems.reverse }

def initial : State := ⟨.start,(show Nat from 7), [1,2,3]⟩

inductive Task where
  | num (n : Nat)
  | seq (children : List Task)

structure Frame where
  phase : Phase
  payload : dependent true
  work : List Task

def carry : Nat → Frame → Nat
  | 0, _ => 0
  | n+1, s => match s.phase with
    | .start => carry n { s with phase := .done }
    | _ => match s.work with
      | [] => 0
      | .num x :: _ => x
      | .seq xs :: _ => carry n {s with work := xs}

def frame : Frame := ⟨.start,(show Nat from 7), [.seq [.num 19]]⟩

abbrev Tasks := List Task

structure Saved where
  resume : Tasks

structure Work where
  phase : Phase
  source : Tasks
  stack : List Saved
  payload : dependent true

def save : Nat → Work → Nat
  | 0, s => match s.stack with
    | [] => 0
    | item :: _ => item.resume.length
  | n+1, s => match s.phase with
    | .start => save n { s with phase := .done }
    | _ => save n { s with stack := [⟨s.source⟩] }

def work : Work := ⟨.start, [.num 7, .num 8], [⟨[]⟩], (show Nat from 7)⟩

def saved : Work := { work with stack := [⟨[.seq []]⟩] }

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(toggle 0 initial = 1), LBool.true),
      (← `(toggle 3 initial = 2), .true),
      (← `(toggle 2 initial = 3), .false),
      (← `(spin 1 initial = 1), .true),
      (← `(spin 2 initial = 3), .true),
      (← `(spin 3 initial = 1), .true),
      (← `(carry 2 frame = 0), .true),
      (← `(carry 3 frame = 19), .true),
      (← `(carry 5 frame = 0), .false),
      (← `(save 1 work = 0), .true),
      (← `(save 2 work = 2), .true),
      (← `(save 3 work = 0), .false),
      (← `(save 1 saved = 1), .true),
      (← `(save 2 saved = 2), .true),
      (← `(pushed [false,true] initial = true), .true),
      (← `(pushed [true,false] initial = true), .false)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"
end Lean.Kernel.VM.Core.AccumulatorHintTests
