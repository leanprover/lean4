module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes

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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄⟩ :=
    impurePipeline_runs hrun
  obtain ⟨auxs, haux, hwf, htk, hheap⟩ := rc_chain h₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉ r₁₀
  obtain ⟨hS, hD, hn, hh⟩ := after_rc hwf htk r₁₁ r₁₂ r₁₃ r₁₄
  rw [boxingContracts_congr hS, hS]
  refine ⟨auxs, fun a ha => ?_, fun Δ consts G hA hc hG hp => ?_⟩
  · obtain ⟨hs, ⟨x, hx, he⟩, hsrc⟩ := haux a ha
    obtain ⟨x', hx', he'⟩ := hn x hx
    exact ⟨hD ▸ hs, ⟨x', hx', he'.trans he⟩, hsrc⟩
  exact hh.plain _ _ (hheap Δ consts G hA hc hG hp)

end Lean.Compiler.LCNF
