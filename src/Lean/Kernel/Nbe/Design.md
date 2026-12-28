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

Each evaluator has a soundness proof with respect to the specification.

* [Machine.lean](Machine.lean) defines a recursive abstract machine.
  We use it to specify sharing and specialized reductions independently
  of the execution loop. `Machine.evalBool_sound` proves soundness with
  respect to the specification.
* [Nbe.lean](../Nbe.lean) implements the machine using an explicit stack
  and executes multiple steps per iteration.
  [`evalBool_eq_machine`](../NbeProofs.lean) proves that both pure evaluators
  agree at the same fuel and cache size.
* [Graph.lean](Graph.lean) handles selected finite quantifiers, list
  traversals, and array operations. It shares computations across different substitutions.
  [`Graph.evalWith_sound`](GraphProofs.lean) proves soundness directly.
  If this evaluator returns `.undef`, we try the abstract machine.

## Optimizations

* β-reduction extends a closure's environment. A bounded cache stores
  argument values for reuse.
* We also cache selected calls to functions passed as arguments.
  The key includes only the bindings used by the call. For example,
  `xs.any (fun x => f x)` can reuse the result of `f x` for repeated entries.
* The graph evaluator computes a bit mask of free variables for each
  subterm. Two closures with the same code can share a result if their
  environments agree on these variables. We bound the cost of this check.
* We cache the evaluated prefix of an array in a [persistent array](PArray.lean)
  of thunks. An indexed read extends the prefix as needed. Computing the size
  traverses the remaining list without evaluating the elements. Updates share
  unchanged subtrees with the previous version. `Array.replicate` shares one
  subtree per level. We [check the equations](ArrayOps.lean) for `List.replicate`,
  `List.set`, `List.concat`, and `List.dropLast` before using the corresponding
  persistent array operations. `Array.getD` and `a[i]!` use the same cached
  array for the bounds check and the read. `Array.extract` uses reads and pushes.
* For sparse dot products, the graph evaluator checks which entries of a
  row are zero once and reuses the answers for each column.
* For repeated `Eq.rec` applications, we can reuse a successful comparison
  of the endpoints even when the terms being transported differ.
* Recursors can reuse results for equal closed subtrees. The cache key
  includes the motives and minor premises. We bound the cost of comparing
  subtrees by limiting the depth and number of applications we inspect.
* The kernel [compiles definitions](Compiler.lean) on demand and reuses
  the code across decisions in the same environment.
* The evaluator [checks the defining equations](Derive.lean) before
  replacing a recursive definition such as `List.length` with a loop.
  We use the same technique for character predicates, integer arithmetic,
  and derived equality on records with two integer fields.
* Lexicographic comparison of byte lists can operate directly on packed
  byte arrays.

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
