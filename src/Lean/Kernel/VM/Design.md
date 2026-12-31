<!--
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Decision VM

Checking a proof produced by `decide` requires reducing `decide p` to
`true` in the kernel. Ordinary `decide` also performs this computation
during elaboration. We use the same VM in both places.

## Specification

[Spec.lean](Spec.lean) is a call-by-name interpreter for closed Boolean
expressions. It implements β- and ζ-reduction by substitution. It is the
specification for the compiler and VM.

[`Core.evaluate_sound`](Core.lean) states that if the VM returns `.true`
or `.false`, the interpreter returns the same result for some fuel.
`Core.Session.eval_sound` proves this for each call in a session.
[VM.lean](../VM.lean) proves the corresponding results for the
elaborator and kernel entry points.

We trust that a Boolean returned by the specification is definitionally
equal to the input in a well-formed environment. The comment in
[Spec.lean](Spec.lean) explains this assumption. The separate
[Soundness](../../../Soundness/README.md) project also proves equality
of denotations under explicit assumptions on the input and model.

## Compilation and execution

[Core.lean](Core.lean) compiles an expression to instructions for
[Run.lean](Run.lean). Each compilation rule constructs code and a proof
relating the result to the source expression. Lean erases the proofs.
The VM can request code for a branch when it first enters it.
[Freeze.lean](Refinement/Freeze.lean) proves that a successful run gives
the same answer with all requested code available from the start.

The compiler specializes functions to the representations of their
arguments. [Scalar.lean](Scalar.lean) and [Arrays.lean](Arrays.lean)
implement primitive operations. For example, `Fin`, `BitVec` and
fixed-width integers use a `Nat`. A `Vector` uses its underlying array.
Each replacement requires a proof that it implements the source operation.

The VM evaluates arguments eagerly. A constructor tag selects a branch.
Recursive hypotheses can be expensive even when constructing the next
recursive argument is cheap. The compiler delays them until needed.
For example, following a [`brecOn` history](Core/Below.lean) to the
second recursive result need not compute the first one.

## Sharing

The compiler shares code for repeated subexpressions. It checks the
source expression and the representations of the inputs before reusing
code. The VM shares constant values and [memoizes](Memo.lean) selected
calls. Each decision starts with a fresh heap and value caches.

A kernel type checker keeps a compilation session for its current
environment. The session retains compiled declarations and loaded
branches. Changing the environment starts a new session.

[Symbolic.lean](Symbolic.lean) uses [const_cache.cpp](../../../library/const_cache.cpp)
to share reduction results for imported declarations across kernel calls.
The results have the same lifetime as the imported declarations. Lean
checks the request and verifies that no local declaration shadows a
dependency. Elaboration uses a restricted lookup function and bypasses
this cache.

## Controls

[Filter.lean](Filter.lean) leaves cheap decisions on literals to ordinary
reduction. The VM is incomplete. If compilation fails, evaluation gets
stuck, or a resource limit is reached, it returns `.undef` and the caller
uses ordinary reduction.

* `decide -vm` and `decide -vm +kernel` disable the VM for a single proof.
* `LEAN_KERNEL_VM` accepts `on` (the default), `off`, and `check`.
  In `check` mode ordinary reduction checks the VM's answers.
* `lake check --paranoid` disables the VM during kernel replay.
