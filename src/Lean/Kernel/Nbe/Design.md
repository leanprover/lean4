<!--
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Normalization by evaluation for `decide`

Checking a proof of `p` by `decide +kernel` requires reducing `decide p` to
`true` in the kernel. We use normalization by evaluation (NbE) to speed
up this reduction for closed terms.

## Specification

We use specification-driven development. [Spec.lean](Spec.lean) contains
a call-by-name interpreter in fewer than 400 lines of Lean. It implements
β- and ζ-reduction by substitution.

The specification is the only part of the Lean evaluator we need to trust.
We assume that if `Spec.evalBool` returns a Boolean, the well-typed closed
input is definitionally equal to that Boolean.

[`evalBool_sound`](Soundness.lean) proves that if the optimized evaluator
returns `.true` or `.false`, the specification returns the same result for
some fuel. `evalDecisionCached_sound` proves this for the kernel entry point.

The evaluator is incomplete. It returns `.undef` if it runs out of fuel
or encounters an unsupported reduction. The kernel then uses ordinary
reduction.

We ran the full evaluator on 8,582 `decide +kernel` proofs from Mathlib,
Doppio, Kraken, and CompCert4Lean. It returned `.true` in every case.

## Architecture

[Machine.lean](Machine.lean) defines the abstract machine. It evaluates
closures and caches the results of demands. `Machine.evalBool_sound` proves
soundness with respect to the specification.

[Nbe.lean](../Nbe.lean) implements the machine using an explicit stack and
executes multiple steps per iteration. [`evalBool_eq_machine`](../NbeProofs.lean)
proves that both pure implementations agree at the same fuel and cache size.

The machine can use a [compiled reduction](Reduction.lean) for a single
call. For example, when it reaches `List.all`, it passes the list and the
predicate to [Graph.lean](Graph.lean). The predicate can share work across
iterations. The result goes back to the caller on the same stack. If the
reduction fails, the machine uses the ordinary rule for that call. Both
paths use the same fuel budget and respect cancellation.

[`Graph.operation_ok`](ReductionProofs.lean) proves that a compiled
reduction implements the call it replaces. The proof uses the simulation
of graph reduction by substitution in [GraphProofs.lean](GraphProofs.lean).
Each instruction preserves the [cache invariant](GraphInvariant.lean).
This lets a call to `Array.getD` reuse the view built by `Array.size`.

## Optimizations

* β-reduction extends a closure's environment. A bounded cache stores
  argument values for reuse.
* We also cache selected calls to functions passed as arguments.
  The key includes only the bindings used by the call. For example,
  `xs.any (fun x => f x)` can reuse the result of `f x` for repeated entries.
* Graph compiles large applications and `let` expressions on demand.
  For example, reading the head of a long literal list leaves its tail
  uncompiled. If `List.all` exposes a suspended chain of `List.cons`
  constructors, the machine can traverse it directly. We inspect the
  tail after reducing the list to its first constructor.
* Graph computes a bit mask of free variables for compiled
  code. Two closures with the same code can share a result if their
  environments agree on these variables. Suspended code retains the
  entire environment.
* We cache the evaluated prefix of an array in a [persistent array](PArray.lean)
  of thunks. An indexed read extends the prefix as needed. Computing the size
  traverses the remaining list without evaluating the elements. Updates share
  unchanged subtrees with the previous version. `Array.replicate` shares one
  subtree per level. We [check the equations](ArrayOps.lean) for `List.replicate`,
  `List.set`, `List.concat`, and `List.dropLast` before using the corresponding
  persistent array operations. `Array.getD` and `a[i]!` use the same cached
  array for the bounds check and the read. `Array.extract` uses reads and pushes.
* For sparse dot products, Graph checks which entries of a
  row are zero once and reuses the answers for each column.
* For repeated `Eq.rec` applications, we can reuse a successful comparison
  of the endpoints even when the terms being transported differ.
* Recursors can reuse results for equal closed subtrees. The cache key
  includes the motives and minor premises. We bound the cost of comparing
  subtrees by limiting the depth and number of applications we inspect.
* The evaluator [checks the defining equations](Derive.lean) before
  replacing a recursive definition such as `List.length` with a loop.
  We use the same technique for character predicates, integer arithmetic,
  and derived equality on records with two integer fields.
* Lexicographic comparison of byte lists can operate directly on packed
  byte arrays.

## Caching

| What we cache | Where we reuse it |
|---|---|
| Machine values, compiled graph declarations, graph values and array views | Within one NbE invocation |
| Values containing symbolic strings | Within one batch |
| [Definitions compiled on demand](Compiler.lean) | Across invocations in the same [type checker](../../../kernel/type_checker.cpp) with the same environment |
| [Symbolic reductions](Symbolic.lean) | Across declarations and type checkers sharing the same imported constants |

Graph operations in the same decision share a declaration table indexed
by the evaluation context. Each entry contains a proof that it was compiled
for this context. If Graph cannot expose an array or its first list cell,
we remember the thunk key and use the ordinary rules for subsequent reads.
Failure farther down the list still allows reads from the available prefix.

Across decisions, we can check the defining equations of `List.replicate` once
and reuse the symbolic reductions in subsequent proofs. We cache only
successful reductions that do not depend on declarations in the current
module. On a hit, Lean checks the full request and verifies that no local
declaration shadows a name used by the reduction. [`Derive.run_eq`](Symbolic.lean)
proves that the result agrees with uncached reduction.

We store the symbolic reduction table in the existing
[imported constant cache](../../../library/const_cache.cpp). This keeps
`Kernel.Environment` immutable and ties the lifetime of the table to the
imports. For imports that can be unloaded, we free the table before
unmapping the imported regions. Permanent imports use a process-global
table. We do not serialize the table in incremental snapshots.

Threads share a lock-free table of 2,048 slots. Whether a lookup hits
can depend on thread scheduling. To keep heartbeat counts deterministic,
we restore the heartbeat counter after each query and mark the result
as shared even on a miss.

The kernel can use this table when checking both `decide` and
`decide +kernel` proofs. During elaboration, [`decide`](../../Elab/Tactic/Decide.lean)
uses its own declaration lookup and bypasses the table.

The standalone [`leanchecker`](../../../LeanChecker.lean) replays all
declarations into an empty environment. A miss in the local declaration
map still queries the ordinary constant cache. The environment has neither
an owned cache nor permanent imports, so NbE bypasses the symbolic
reduction table.

Once the kernel is implemented in Lean, we would like to move the symbolic
reduction cache to `Kernel.Environment`. We could then reuse reductions
that depend on declarations added during replay, provided we prove that
the lookups used by each reduction still give the same results.

## Performance

The largest gains are on expensive decisions. In the 460-entry
[tree-map benchmark](../../../../tests/elab_bench/kernel_nbe_tree_map.lean),
the median time to check the declaration dropped from 3.08 s to 0.15 s
over five runs per configuration.

For simple comparisons, [Light.lean](Light.lean) selects ordinary
reduction or tries a small evaluator without compilation or caching.
Ordinary reduction handles 459 of the 465 Mathlib proofs above.

NbE is enabled by default for `by decide` and `by decide +kernel`.
Use `by decide -nbe` or `by decide -nbe +kernel` to disable it for one proof.
Set `LEAN_KERNEL_NBE=off` to disable it or `LEAN_KERNEL_NBE=check` to compare
definite answers with ordinary reduction.

## Denotational soundness

As an additional check on [Spec.lean](Spec.lean), we proved that if
`Spec.evalBool` returns a Boolean `b` for a closed expression `e : Bool`,
then `e` and `b` have the same denotation. This result does not imply
definitional equality.

[`Soundness.evalBool_sound`](../../../Soundness/Soundness.lean) uses the
set-theoretic semantics extracted from con-leche. [src/Soundness](../../../Soundness/README.md)
describes the assumptions on the input and the environment.

The separate [con-leche-nbe](https://github.com/leanprover/con-leche-nbe)
project proves that the two definitions of `IsModel` are equivalent after
translation. It derives the reduction laws, including the rule for
projections, from con-leche's environment invariants.

[`Agreement.spec_sound`](https://github.com/leanprover/con-leche-nbe/blob/a53d7c9dbaf31a22a94d793e32b1156baae1dcb4/Proof/Result.lean)
proves the result in every con-leche environment model. The input must
translate and type check at `Bool` in con-leche, and the declarations in
scope must match. [`Agreement.accepted`](https://github.com/leanprover/con-leche-nbe/blob/a53d7c9dbaf31a22a94d793e32b1156baae1dcb4/Proof/Accepted.lean)
constructs one model for all such reductions when con-leche accepts the
declarations in verified mode with `allowAxioms = false`.
