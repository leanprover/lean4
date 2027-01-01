# Verified LCNF Impure

This project contains a verified version of the LCNF impure-level pipeline with respect to the
official LCNF semantics in `src/Lean/Compiler/LCNF/Semantics/`.

## Verification Approach

Because the actual compiler is based on `IO` and `StateRefT`, both of which we cannot really prove
things about, we cannot verify the compiler in `src/` directly. Instead, we maintain a copy of it in
`Base/` and `Passes/` with diffs that:
- enable verification by swapping out unverifiable monads for ones that `vcgen` can handle
- introduce fuel to make things terminate
- make slight changes that make the equation compiler happier

The diff is maintained using golden patches in `Test/SrcDiffs/` checked against `src/` by
`Test/check_src_diffs.sh`. In addition, `Test/run.sh` runs differential tests comparing the
mirrored passes in `Passes/` against the real compiler and checks `ToImpureOk` preconditions
empirically.

In addition, we make some small axiomatic assumptions about opaque functions in `Base/Axioms.lean`.

## What Is Proven

The main partial-correctness statement can be found in `Proofs/Statements/EndToEnd.lean`. It claims
that for any incoming SCC of declarations `d₀` satisfying `ToImpureOk` and its optimized version
`d'` after running the compiler, contracts that held about `d₀` at the Impure level hold about `d'`
when translated to the Heap-level semantics.

### Simplifications
A few things are currently left out of the model for simplicity, most notably:
- no `ST.Ref` heap objects or external objects
- no constant initialization procedure (constants are assumed to be initialized at the beginning of
  execution)
- no divergence
- no finite memory / OOM or panic postconditions
- no concurrency

That said, the current model is sufficient to cover
a large chunk of Lean code that gets compiled and executed in practice and allows us to reason about
this kind of code.

## How It's Proven
The semantics in `src/Lean/Compiler/LCNF/Semantics/` and statements in `Proofs/Statements/` are
mostly human authored and fully reviewed by both humans (not using LLMs) and LLMs. Everything in
`Proofs/Infra/` is fully LLM authored and unreviewed for the most part. The proofs are thus most
likely of suboptimal quality.

## Risks to Validity

There are three main risks:
- The precondition assumed after the `toImpure` translation could be wrong. We have, however, not
  observed this anywhere in `Lean` itself and were also not able to observe it using LLMs as
  makeshift fuzzers. See also `Test/` for this.
- The semantics could be wrong in a way that the AI-generated proofs may make use of. We have also
  not observed this.
- The notion of translation between Impure-level and Heap-level contracts could be wrong in a way
  that the AI-generated proofs may make use of. We have also not observed this.

Regardless of whether any of these turn out to be true in the long run, this verification effort
has helped to uncover several edge cases in the compiler that were treated incorrectly and not
previously noticed. We intend to use it in the future to gain more confidence in new optimization
passes merged into the core compiler.

## Running

- Build all proofs and check golden patches (same as CI):
  - either run regular make tests with `LEAN_TEST_VERIF=1`
  - or in `tests/verif/`: `bash Verif/VerifiedLcnfImpure/Test/check_src_diffs.sh && lake build --wfail`
- Run golden-patch, differential, and precondition checks: `bash Verif/VerifiedLcnfImpure/Test/run.sh`.
