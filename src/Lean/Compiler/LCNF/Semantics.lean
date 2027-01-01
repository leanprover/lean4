/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Base
public import Lean.Compiler.LCNF.Semantics.Builtins
public import Lean.Compiler.LCNF.Semantics.Generic.All
public import Lean.Compiler.LCNF.Semantics.Generic.Alts
public import Lean.Compiler.LCNF.Semantics.Generic.Holds
public import Lean.Compiler.LCNF.Semantics.Generic.ImpureTyped
public import Lean.Compiler.LCNF.Semantics.Generic.Invariants
public import Lean.Compiler.LCNF.Semantics.Generic.Runtime
public import Lean.Compiler.LCNF.Semantics.Generic.Scalar
public import Lean.Compiler.LCNF.Semantics.Generic.Sigs
public import Lean.Compiler.LCNF.Semantics.Heap.Contracts
public import Lean.Compiler.LCNF.Semantics.Heap.Rep
public import Lean.Compiler.LCNF.Semantics.Heap.Value
public import Lean.Compiler.LCNF.Semantics.Heap.Wp
public import Lean.Compiler.LCNF.Semantics.Impure.Base
public import Lean.Compiler.LCNF.Semantics.Impure.Value
public import Lean.Compiler.LCNF.Semantics.Impure.Wp
public import Lean.Compiler.LCNF.Semantics.ToImpureOk

/-!
This module contains semantics for the LCNF impure IR. They describe:
- A semantics based on trees of values for the initial calculus after `toImpure` has run.
  (`Impure/`)
- The pre-conditions established by `toImpure` with respect to these semantics. (`ToImpureOk`)
- A semantics based on an infinite object granularity heap with referenes counting as well as how
  to translate statements between the Impure and Heap semantics. (`Heap/`)

The semantics are WP-based semantics in the omnisemantics style (see [1]) and make use of dynamic
frames (see [2]) to describe the conditions upheld by our reference counting based calling
convention without pulling in a separation logic. In order to make them accessible they have been
documented in detail with as little required knowledge about the topics involved as possible.

[1]: Omnisemantics: Smooth Handling of Nondeterminism
[2]: Dynamic Frames and Automated Verification

The semantics are almost fully human written and have been reviewed in detail by both humans and
LLMs. Furthermore, they have already helped us find a few bugs which gives us confidence they are
related to the real world behavior and semantics of Lean.

However, a few things are currently left out of the model for simplicity, most notably:
- no ST.Ref or external objects
- no constant initialization procedure, constants are assumed initialized at the start
- no divergence
- no concurrency

Regardless, the current model is sufficient to cover a large chunk of Lean code that gets compiled
and executed in practice and allows us to reason about this kind of code.

There is a branch running in parallel to master at `hbv/verified_impure_lcnf` which contains a
`tests/verif` project with a correctness proof of the LCNF impure compiler pipeline with respect
to these semantics. We do not merge this branch into master as to avoid blocking compiler changes
on changing semantic details or grinding out proofs.
-/
