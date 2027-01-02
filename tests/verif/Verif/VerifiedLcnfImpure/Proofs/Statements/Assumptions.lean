module

public import Lean.Compiler.LCNF.Semantics.Heap.Contracts
public import Lean.Compiler.LCNF.Semantics.Generic.Invariants

/-!
Contract assumptions and definitions used in the end-to-end correctness theorem.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem
open Sem.Impure

/--
Assumptions on the input contracts `Δ` under which `impurePipeline` preserves them in transported
form.
-/
structure ModuleAssumptions (env : Environment) (boxSigs : Sigs)
    (cache : List (AuxDeclCacheKeyModel × Name)) (Δ : Env) (sigs : Sigs) : Prop where
  /--
  The contracts in `Δ` only describe calls that match the ABI given by `sigs`.
  -/
  typed : TypedContracts sigs Δ
  /--
  The contracts in `Δ` only promise values that have a form after closure conversion.
  -/
  noBoxedVals : Env.NoBoxedVals env boxSigs Δ
  /--
  All nullary functions are deterministic and return a value of their declared type.
  -/
  nullaryDet : Env.NullaryDet sigs Δ
  /--
  All nullary functions are effect-free.
  -/
  nullaryConst : ∀ f, (Δ f).nullary.EffectFree
  /--
  Every declaration that is cached fulfills its own semantics according to `Δ`.
  -/
  cached : ∀ (d : Decl .impure) a, (⟨.impure, d⟩, a) ∈ cache → ∀ t P,
    Decl.wp sigs Δ { d with name := a } [] t P → Δ a [] t P

end Lean.Compiler.LCNF.ExplicitBoxingSpec

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec
open Sem.Impure

/--
Well-formedness of the set `consts` of constants for the input `d₀`, state `s₀`, and auxiliary
declarations `auxs` created by `explicitBoxing`.
-/
structure ConstsOk (d₀ : Array (Decl .impure)) (s₀ : CompilerM.StateModel)
    (auxs : List (List (Decl .impure))) (consts : Name → Prop) : Prop where
  constsIn : ∀ decl ∈ d₀, Decl.IsConst decl → consts decl.name
  auxConsts : ∀ d ∈ auxs.flatten, consts d.name
  constParams : ∀ c, consts c →
    s₀.sigs.params c = some #[] ∨ ∃ d ∈ auxs.flatten, d.name = c

/--
The contracts after `explicitBoxing` for source contracts `Δ`.
-/
def boxingContracts (env : Environment) (s : CompilerM.StateModel)
    (auxs : List (List (Decl .impure))) (Δ : Env) : Env :=
  Env.withDecls s.sigs (Env.boxCloTransport env s.sigs Δ) auxs.flatten

end Lean.Compiler.LCNF
