<!--
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Lean semantics

This project extracts the set-theoretic semantics of
[con-leche at `2899d8c`](https://github.com/leanprover/con-leche/blob/2899d8c104009e09bc8eca475e1e6467fdf9aa24/ConLeche/IsModel.lean).
The `Semantics` module defines `Lean.Semantics` and imports only `Init` and
local modules. `Soundness` imports the decision VM specification (`Lean.Kernel.VM.Spec`).
Neither depends on con-leche.

Run `lake build` and `lake test` here with the stage 1 toolchain.

[`Expr.eval`](Semantics.lean) interprets an expression as a set.
[`IsModel`](Semantics.lean) specifies what a model must satisfy for each constant.
[`SetTheory`](Semantics/SetTheory.lean) lists the assumptions on sets and universes.

The input is a set of constants after con-leche's `Declaration.constants`
translation. [The syntax](Semantics/Syntax.lean) uses `Lean.Name` and omits
checker metadata. Constants that require only type membership share the
`statement` constructor. Definitions retain their bodies. Recursors retain
the data needed to [extract their ι equations](Semantics/Iota.lean).

## Reduction

`IsModel` constrains the declarations in an environment. It does not specify
which component of a constructor value contains a given field (a model can
satisfy `IsModel`, including recursor equations, while assigning an unrelated
value to a structure projection). [`ReductionModel`](Semantics/Reduction.lean)
adds the computation rule for each projection in a separate table: for a
constructor applied to its parameters and fields, projecting data field `i`
returns field `i`. As in con-leche, all proofs denote the same point.

## Decision VM

[`Soundness.evalBool_sound`](Soundness.lean) proves that when `Spec.evalBool`
returns a Boolean, the input denotes that Boolean. The theorem assumes

* The input [translates](Soundness/Basic.lean) to a closed expression, its
  applications respect function domains (`Valid`), and its value belongs to `Bool`.
* `Agreement` holds for the constants and projections in scope. This includes
  `ReductionModel`, agreement on declaration bodies and constructor layouts,
  and the semantic equations for [recursors](Soundness/Recursor.lean),
  [quotients and structure η](Soundness/Constant.lean), and
  [primitive operations and `Eq.rec`](Soundness/Primitive.lean).

Once the VM refinement theorems land, `Soundness.lean` composes
`evalBool_sound` directly with the VM entry points.

## Relation to con-leche

The separate `con-leche-nbe` project proves the following results at the
revision above.

* `Agreement.isModel` proves that the two definitions of `IsModel` are equivalent
  after translating names and declarations.
* `Agreement.spec_sound` proves the result for every con-leche `EnvModel`.
  It derives the reduction laws from the environment invariants and the input
  conditions from con-leche's typing rules.
* `Agreement.accepted` constructs one model for all matching reductions from a
  successful `checkDeclsPure` run in verified mode with `allowAxioms = false`.

The two checkers use different representations. The expression must translate
and type check at `Bool` in con-leche. The declarations in scope must satisfy
the syntactic correspondence conditions in `Matches`. These include the
recursor rules, constructor layouts and projection tables.

The result is equality of denotations. It does not imply kernel definitional
equality, completeness of the VM, or that every environment accepted by the C++
kernel meets the correspondence conditions.
