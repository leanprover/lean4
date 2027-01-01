/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Impure.Value

/-!
This module contains the basic infrastructure of the WP-based semantics: post conditions,
contracts and environments. By convention a lot of these operations may return
`none` to indicate that the caller would have triggered UB this way.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem.Impure

/-- An event marks a call to a function together with some arguments and the result. -/
structure Event where
  f : Name
  args : List Val
  result : Val

/-- The event trace of a run in the order the events happened. -/
abbrev Trace := List Event

/--
Post conditions for Impure-level semantics. Equivalently they describe (an overapproximation of)
the set of `Trace` and `Val` pairs that may be produced by a computation.
-/
protected abbrev Post := Trace → Val → Prop

/--
Specifications for functions. Given `spec : Impure.Spec`, `spec args t Q` holds iff a call with
arguments `args` after the trace `t` produces a segment of events and a return value that satisfy
`Q`. The caller appends the segment to `t`, so a contract can depend on the history but not truncate
it. This definition associates a family of post conditions per argument list and history. This does
allow for a few degenerate cases such as containing `Q₁` and `Q₂` but not containing `Q₁ ∧ Q₂`.
However, we have not yet found it necessary to restrict the definition further for our correctness
proofs.
-/
protected abbrev Spec := List Val → Trace → Impure.Post → Prop

/-! The following three definitions make up the state of an Impure-level computation. -/

/--
The global environment, associating functions with their specifications.
For functions that do not exist this should simply map to the specification that is UB on all
inputs.
-/
abbrev Env := Name → Impure.Spec

/--
For each join point contains a pre-condition on the trace before a jump and the join point arguments
that is required for the body to execute without triggering UB.
-/
abbrev JEnv := FVarId → Trace → List Val → Prop

/-- The current assignment for let-bound variables and parameters. -/
abbrev ValEnv := FVarId → Option Val

/-- The empty `Impure.ValEnv`. -/
def ValEnv.empty : ValEnv := fun _ => none

/-- Overwrite the value of `x` with `v` in `ρ`. -/
def ValEnv.set (ρ : ValEnv) (x : FVarId) (v : Val) : ValEnv := fun y =>
  if y = x then some v else ρ y

/--
Given a list of parameters and a corresponding list of values, assign the values to the parameters
in `ρ`.
-/
def ValEnv.bindAll (ρ : ValEnv) : List (Param .impure) → List Val → ValEnv
  | p :: ps, v :: vs => (ρ.set p.fvarId v).bindAll ps vs
  | _, _ => ρ

/-- Evaluate an `Arg` in `ρ`. -/
def ValEnv.evalArg (ρ : ValEnv) : Arg .impure → Option Val
  | .erased => some .erased
  | .fvar x => ρ x

/-- Evaluate all `Arg` in `as` using `ρ`. -/
def ValEnv.evalArgs (ρ : ValEnv) (as : Array (Arg .impure)) : Option (List Val) :=
  as.toList.mapM ρ.evalArg

/-- The empty `Impure.JEnv`. -/
def JEnv.empty : JEnv := fun _ _ _ => False

/-- Register a pre-condition `Jj` for the join point `j` in `J`. -/
def JEnv.set (J : JEnv) (j : FVarId) (Jj : Trace → List Val → Prop) : JEnv := fun i =>
  if i = j then Jj else J i

end Lean.Compiler.LCNF.Sem.Impure
