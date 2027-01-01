module

public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Verif.VerifiedLcnfImpure.Proofs.Statements.Pipeline

/-!
The end-to-end correctness statement of the compiler
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec

/--
`auxs` is a valid list of `_boxed_const` auxiliary declarations produced by `explicitBoxing`.
That is, every declaration `a` in `auxs.flatten`
- is saved in `s'.impureDecls`,
- has a corresponding declaration in `d'`, and is named `src._boxed_const_i` for some input
  declaration `src ∈ d₀`.
-/
def AuxBoxedConstsOk (d₀ d' : Array (Decl .impure)) (s' : CompilerM.State)
    (auxs : List (List (Decl .impure))) : Prop :=
  ∀ a ∈ auxs.flatten,
    s'.impureDecls[a.name]? = some a ∧ (∃ x ∈ d', x.name = a.name)
      ∧ ∃ src ∈ d₀, ∃ i, a.name = src.name ++ (`_boxed_const).appendIndexAfter i

/--
The central theorem for impure compiler correctness. In short we claim that partial correctness of
the declarations with respect to their post-conditions is preserved as expected.

Long form: Assuming that
- we get declarations that fulfill the expected pre-conditions established by toImpure
- the impure compiler pipeline returns a result without erroring

We can show that for any given:
- Impure-level contract environment `Δ`
- set of constants `consts` together with a constant contract environment `G`

If they fulfill basic assumptions, most notably:
- the contracts are well-typed with respect to the signatures of the functions
- constants behave as proper pure constants
- the contracts required from the declarations and constants are consistent with their code

When we translate the contracts from the Impure to the Heap level the declarations produced by the
compiler fulfill these contracts.

Note that the semantics currently make a few simplifying assumptions and do not yet model things
like:
- constant initialization (it assumes all are initialized)
- divergence
- finite memory
- certain object kinds like ST.Ref or extern objects
- concurrency
-/
theorem impurePipeline_correct
    {d₀ d' : Array (Decl .impure)} {s₀ s' : CompilerM.State} {ctx : CompilerM.Context}
    (h₀ : ToImpureOk d₀ s₀ ctx) (hrun : impurePipeline d₀ ctx s₀ = .ok (d', s'))
    : ∃ auxs : List (List (Decl .impure)),
      AuxBoxedConstsOk d₀ d' s' auxs
        ∧ ∀ Δ consts G,
          let Δb := Impure.Env.withBuiltins Δ
          ModuleAssumptions s₀.env s'.sigs s₀.auxDeclCache Δb s₀.sigs
            → ConstsOk d₀ s₀ auxs consts
            → Impure.Env.AdmitsConsts (boxingContracts s₀.env s' auxs Δb) consts G
            → Impure.ModuleOk (s₀.sigs) Δb d₀
            → Heap.ModuleOk s'.sigs
              (Heap.Env.withBuiltins
                (Heap.ofImpure s'.sigs consts G consts (boxingContracts s₀.env s' auxs Δb)))
              d' := by
  sorry

end Lean.Compiler.LCNF
