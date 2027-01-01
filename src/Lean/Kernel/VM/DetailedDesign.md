<!--
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Decision VM: Detailed Design

This document captures the high-level architecture, verification strategy,
runtime design, and known limitations and compromises of the Lean decision VM
(see [Design.md](Design.md) for a brief overview).

## 1. Core Idea and Trust Boundary

Checking `decide` and `decide +kernel` proofs requires proving `decide p = true`
by definitional equality. Standard kernel reduction (`type_checker::whnf`) is a
general-purpose, open-term, dependent reducer: it manipulates full `Expr` trees
with binder types, universe levels, proofs, and type arguments on every step.
For large ground computations (BitVec arithmetic, array/list loops, parsers,
validators), that overhead makes kernel checking orders of magnitude slower than
compiled code.

`native_decide` avoids this cost by executing unverified compiled code and
adding an axiom (`Lean.ofReduceBool`), which expands the trusted computing base
(TCB) to the full Lean compiler and runtime and breaks pure kernel checking.

The decision VM takes a middle path: **a partial, statically verified engine
for closed expressions of type `Bool`** (`e : Bool` with no free variables,
metavariables, or loose bound variables).

Its contract is **one-sided soundness with graceful fallback** (see
[VM.lean](../VM.lean)):

* Evaluation returns an `LBool`: `.true`, `.false`, or `.undef`.
* Whenever the VM returns `.true` or `.false`, a statically checked Lean theorem
  (`Core.evaluate_sound`, `Core.Session.eval_sound`, `evalDecisionCached_sound`)
  guarantees that the reference interpreter
  [`Spec.evalBool`](Spec.lean) produces the exact same Boolean for some fuel.
* Whenever the VM encounters anything unsupported—an opaque or irreducible
  constant, an unsupported layout or recursion scheme, a fuel/stack/numeral
  limit, or cancellation—it returns `.undef`, and the caller falls back to
  ordinary `whnf` reduction.

Because fallback is always legal, the VM never needs to be complete—only sound.

## 2. How `decide` and `decide +kernel` Enter the VM

The VM is wired into both the elaborator tactic
([Decide.lean](../../Elab/Tactic/Decide.lean)) and the C++ kernel type checker
([type_checker.cpp](../../../kernel/type_checker.cpp)) via an untrusted hint
protocol.

### Elaborator path (`by decide`)

1. `decide` constructs `dec := @Decidable.decide p inst`, unfolds local `let`
   bindings (`zetaReduce`), and calls `decideVM`.
2. `decideVM` does **not** call `toKernelEnv` (which would block async
   elaboration and expose module-private definitions). Instead, it passes a
   custom `Decls.custom` view that respects:
   * the current elaborator transparency (`@[irreducible]` definitions remain
     hidden unless transparency is `.all`, while proof-erasure and inductive
     layout queries can still inspect visible type aliases via `layoutFind?`);
   * the `exponentiation.threshold` and `shiftLeft.threshold` options.
3. On `.true`, `decide` skips elaborator `whnf` and emits a proof containing a
   kernel hint:
   ```lean
   @of_decide_eq_true p inst (@id (decide p = true) (Eq.refl true))
   ```
   On `.false`, `decide` fails immediately reporting that the proposition is
   false. On `.undef`, it falls back to `Meta.whnf` and runs standard
   diagnostics.

### Kernel path (`decide +kernel` and kernel checking of `decide`)

1. `decide +kernel` skips elaborator evaluation and wraps `Eq.refl true` in
   `@vmReduce (decide p = true) (Eq.refl true)` before passing the proof to the
   kernel via `mkAuxLemma`.
2. In `type_checker::infer_app`, when checking an application whose head is a
   decide hint (`vmReduce` or `@id (decide p = true) (Eq.refl true)` and not
   inside `eagerReduce`), the kernel invokes `try_vm(inferred, expected)` before
   falling back to `is_def_eq`:
   * Syntactically verifies that `expected` is `Eq Bool (Decidable.decide p inst) true`
     and `inferred` is `Eq Bool true true` (the hint itself is completely
     untrusted).
   * Transitively expands local `let`-bound `fvar`s (skipping non-dependent
     `have`s) so the candidate expression is closed.
   * Calls the registered Lean VM entry point (`g_eval_bool`), which first runs
     [`preferKernel`](Filter.lean) to leave trivial literal comparisons
     (`2 < 3`, `true = true`, short-circuiting literal `And`/`Or`) to ordinary
     `whnf`.
   * If the VM returns `.true`, `try_vm` records `(inferred, expected)` in
     `m_st->m_success` and returns `true`, bypassing `is_def_eq`. Otherwise it
     falls through to normal `is_def_eq`.

### Modes and minimal-checker decoupling

* `decide -vm` and `decide -vm +kernel` disable the VM for a single proof.
* `LEAN_KERNEL_VM` accepts `on` (default), `off`, and `check` (invalid values
  emit a warning and disable the VM). In `check` mode, both the elaborator and
  the kernel run the VM *and* ordinary `whnf`, raising an error if the VM
  produces `.true`/`.false` and `whnf` fails to confirm the same Boolean.
* `type_checker.cpp` invokes the VM through a function pointer (`g_eval_bool`)
  registered only during full initialization ([init.cpp](../../../initialize/init.cpp)).
  Minimal and paranoid builds (`leanchecker-paranoid`, `leanchecker --no-vm`)
  never link or depend on `Lean.Kernel.VM`.

## 3. Verification Architecture and Path to `con-leche`

A central design choice is that **the compiler and VM are statically proved
correct in Lean using intrinsic proofs**, with zero `sorry`, `axiom`, `unsafe`,
or `implemented_by` in `src/Lean/Kernel/VM/` and `src/Soundness/`.

Crucially, this is **not** a certifying runtime checker: running the VM never
generates a proof term to be re-checked by the kernel. Instead, the compiler's
return types (`Output`, `DeclBuffer`, `{ p : Program // Correct env e p }`,
`Session.State`) bundle `Prop` correctness invariants directly with the compiled
code rather than proving a separate extrinsic theorem after the fact. Lean
checks all of these proofs once at compiler build time and erases every `Prop`
field completely during code generation, so runtime evaluation pays zero
proof-construction or proof-checking cost.

The verification is factored into three layers:

```text
  con-leche / Set-Theoretic Semantics   (src/Soundness)
               ▲
               │  evalBool_sound / vm_sound / cached_sound
               │
  Spec.evalBool                         (src/Lean/Kernel/VM/Spec.lean)
               ▲                        Compact call-by-name interpreter over erased Terms
               │  Core.evaluate_sound / Session.eval_sound / evalDecisionCached_sound
               │
  Refinement Layer                      (src/Lean/Kernel/VM/Refinement/*.lean)
               ▲                        Logical relations (ValueRep, Realizes, Arrow)
               │  Intrinsic correctness invariants on compiler passes
               │
  Compiler & VM                         (src/Lean/Kernel/VM/Core/*.lean, Run.lean)
                                        Specialized IR (Code), unboxed Value, fast eval
```

1. **Reference semantics ([Spec.lean](Spec.lean)):** A compact, purely
   functional call-by-name interpreter over erased `Term`s (dropping metadata,
   binder types, and universe levels while keeping constant names and universe
   arities). It models β/ζ reduction, constructor projections, ι-rules (with
   large-elimination and structure-η checks), `Quot.lift`, `Eq.rec`
   K-elimination via evaluated endpoint comparison (`sameData`), and Lean's
   `Nat`/`String`/`ByteArray` literal reductions.
2. **Intrinsic refinement ([Refinement/Run.lean](Refinement/Run.lean),
   [Refinement/Nat.lean](Refinement/Nat.lean)):** Logical relations (`ValueRep`
   and `Realizes`) relate runtime `Value`s and `Store`s to `Spec.Term`s. Every
   compiler pass returns its compiled `Code` alongside an intrinsic proof that,
   whenever fuel does not run out (`left ≠ 0`), execution either produces a
   value realizing the source term or yields `.stuck` (which can only lead to
   `.undef`, never the wrong Boolean).
3. **Denotational soundness and future `con-leche` integration
   ([Soundness](../../../Soundness/README.md)):** We plan to integrate this
   decision VM engine into the verified external checker
   [`con-leche`](https://github.com/leanprover/con-leche) in the future, so
   verified independent checking can also accelerate closed Boolean decisions
   rather than replaying them through slow reduction. The `src/Soundness`
   directory is the formal path to achieve this:
   * `Semantics` extracts `con-leche`'s set-theoretic semantics (`Expr.eval`,
     `IsModel`, `SetTheory`) and adds `ReductionModel` for constructor
     projections.
   * [`Soundness.lean`](../../../Soundness/Soundness.lean) proves
     `evalBool_sound`, `vm_sound`, `decision_sound`, and `cached_sound`, showing
     that under `Agreement` on the environment and projections, any Boolean
     returned by `Spec.evalBool`—and hence by the VM—denotes that exact Boolean
     in the set-theoretic model.
   * The companion `con-leche-nbe` bridge connects `Agreement` directly to
     `con-leche`'s `EnvModel` and `checkDeclsPure`.

## 4. Why It Is Fast

At a high level, performance comes from four mechanisms:

1. **Erasure and specialized representations (`ScalarType`):** The compiler
   infers compact representations (`ScalarType`), erases proofs and unused
   types, and lowers data to native Lean runtime values inside `Value`: `Nat`,
   `Int`, `Bool`, `String`, `ByteArray`, `Array Value` (`Array`/`Vector`),
   fixed-width integers (`UInt8`..`UInt64`, `BitVec`), and compact
   constructor/chunk values. Standard operations compile directly to native
   builtins and tight loop primitives (`Scalar`, `Arrays`, `ListSum`, `Find`,
   `Traversal`, `Division`, fused `Formula` callbacks).
2. **Eager call-by-value with targeted laziness:** While `Spec.evalBool` is
   call-by-name, [Run.lean](Run.lean) evaluates arguments eagerly in a flat
   `Array Value` environment. Soundness relative to call-by-name holds because
   `Value.stuck` is permitted in unused slots without affecting the final
   Boolean. Where laziness is essential—such as structural recursion histories
   (`brecOn` / `.below`) or short-circuiting recursive calls—the compiler emits
   suspended thunks (`Slot.delayed`) that are forced on demand and memoized
   locally.
3. **Deferred (on-demand) compilation ([Core/Deferred.lean](Core/Deferred.lean)):**
   Cold branches of large `match` tables and interpreters are emitted as
   `.pending` placeholders and compiled lazily on first execution inside
   `executeLive`. A strict rank discipline ensures deferred loading terminates
   while allowing sibling branches to share compiled helpers.
   [Refinement/Freeze.lean](Refinement/Freeze.lean) proves that a successful
   dynamic run agrees with a static replay where all loaded blocks are present
   from the start.
4. **Dynamic symbolic rule verification ([Symbolic.lean](Symbolic.lean)):**
   Library shortcuts (`List.foldl`, `Array.forIn'`, `BitVec`, `Int`, etc.) are
   not trusted blindly by name. Instead, `Derive.run` symbolically evaluates the
   environment's actual definitions over `Pattern`s with holes to verify they
   implement the expected primitive or loop step before emitting the fast path.

## 5. Session Reuse and Cross-Declaration Persistence

Real Lean modules often check many `decide` theorems in sequence against the
same helper definitions. Recompiling helpers on every `decide`—or discarding a
compiled table whenever a single `decide` fails to compile—would erase much of
the VM's advantage.

* **Non-destructive compile misses (`compileOrKeep` in [Core.lean](Core.lean)):**
  A `Session` owns its declaration table (`decls`, `blocks`, `bodies`) linearly
  so updates happen in place (`evalDecisionCached` swaps the `IO.Ref` with
  `none` while running). `compileOrKeep` returns a sum (`Session.State ⊕ Program`)
  so that compilation failures hand back the existing `decls`, `blocks`, and
  `bodies` intact rather than wiping the session.
* **Verified reuse across proof additions ([Core/Snapshot.lean](Core/Snapshot.lean)):**
  Adding a theorem whose type does not return `Prop` directly as a sort-valued
  function cannot alter the computational behavior of previously compiled code.
  `Snapshot a b` captures this relation, and `Session.evalSliced_snapshot`
  proves that a session compiled for `origin` remains sound on any later
  environment `env` satisfying `Snapshot origin env`.
* **Incremental checking:** [`evalDecisionCached`](../VM.lean) maintains a
  `SavedSession` carrying `(origin, latest, snap : Snapshot origin latest, session)`.
  When a new environment arrives with the same imported map (`map₁`),
  `Snapshot.checkStep` diffs only the modified subtrees of the local
  `PersistentHashMap` (`map₂`), short-circuiting on pointer-equal HAMT nodes so
  checking a new theorem is $O(\log N)$ in the diff. If all additions are
  admissible theorems, the warm session is reused directly; if a definition,
  inductive, or axiom was added (or if a warm session misses on a term that may
  reference a newly added theorem), the cache cleanly rebases to a fresh session
  on `env`.
* **Lifetime scoping ([type_checker.cpp](../../../kernel/type_checker.cpp)):**
  Environments with permanent imports (`importsPermanent == true`) keep one
  thread-local `SavedSession` keyed by `map₁` across `type_checker` instances;
  transient environments (`importsPermanent == false`) scope their session to a
  single `type_checker` instance so no references outlive unmapped `.olean`
  regions.

## 6. Runtime Hardening

Running the VM by default inside the compiler, kernel, and language server
requires defending against stack overflow, unbounded execution, interactive
cancellation, and concurrent multi-environment access:

* **Dynamic stack budgeting:** Before compiling or executing, [VM.lean](../VM.lean)
  queries `lean_kernel_vm_available_stack`
  ([stackinfo.cpp](../../../runtime/stackinfo.cpp)) and scales both
  `compileDepth` (capped at `4096`) and runtime call depth `maxDepth` to the
  remaining C stack, returning `.undef` cleanly instead of aborting on
  constrained stacks (e.g., 8 MiB).
* **Stack-safe structural comparisons:** `Closed.compare`
  ([Closed.lean](Closed.lean)) uses fast direct recursion up to depth 512 and
  switches to an equivalent tail-recursive explicit-worklist loop (`rawWork`)
  for deep `Expr` spines. `Memo.spineEq` ([ValueEq.lean](ValueEq.lean)) compares
  `List.cons` and `Value.chunk` spines tail-recursively without recursing on the
  C stack.
* **Cooperative cancellation and `maxHeartbeats` via fuel slicing:** Rather than
  polling interrupts on every interpreter step, `Session.evalSliced`
  ([Core.lean](Core.lean)) runs in progressive fuel slices
  (`524,288` → `4,194,304` → `maxFuel`) and calls a `shouldStop` hook between
  slices—checking `lean_kernel_vm_interrupted`
  ([interrupt.cpp](../../../runtime/interrupt.cpp)) in the kernel and
  `Core.checkSystem "decide"` (both interrupts and `maxHeartbeats`) in the
  elaborator.
* **Lock-free FFI symbolic query cache ([const_cache.cpp](../../../library/const_cache.cpp)):**
  `lean_kernel_vm_query` memoizes `Derive.run` results in a lock-free,
  open-addressed, dynamically growing hash table keyed by `(map₁, Request.hash)`,
  using persistent entries for permanent imports and tracked, freed entries for
  transient environments. Soundness does not rely on C++ hash uniqueness: even
  on a cache hit, C++ passes the candidate entry to the verified Lean callback
  `Cache.answer`, which confirms exact `Request` equality and checks that no
  local declaration in `map₂` shadows a dependency.

## 7. Limitations and Compromises

### Deliberate architectural boundaries

* **Closed `Bool` decisions only:** The VM does not accelerate open-term
  `isDefEq`, type-level computation inside dependent types, or arbitrary `rfl`
  proofs unless expressed as a closed Boolean decision via `decide` /
  `decide +kernel` hints.
* **External checkers today vs. `con-leche` roadmap:** Today, paranoid and
  third-party checkers (`leanchecker --no-vm`, `leanchecker-paranoid`,
  `con-leche`, `con-ron`) still replay proofs via standard reduction, so proofs
  that rely on the VM for speed may be slow in those checkers. Integrating this
  engine into `con-leche` via `src/Soundness` is the planned path to close this
  gap for verified external checking.
* **Partial completeness and performance cliffs:** Because any unsupported
  construct, layout mismatch, or resource bound safely returns `.undef`, the VM
  proves partial correctness (*if* it returns a Boolean, it is right) rather
  than completeness. Changes in user code or `Init` definitions can silently
  cause fallback to `whnf` unless covered by regression tests.

### Engineering compromises

* **Tree-walking `Code` interpreter:** Evaluating an inductive `Code` AST in
  Lean keeps intrinsic verification tractable without unsafe low-level memory
  code, but incurs per-node dispatch and `Value` tagging overhead compared to
  native compiled code (`native_decide`). Fused `Formula` callbacks and native
  stdlib primitives recover most of the gap on common workloads.
* **Kernel-only cross-declaration session persistence:** `SavedSession` and
  `Snapshot` currently accelerate kernel checking (`decide +kernel` and final
  kernel checking of `decide`), whereas elaborator `decideVM` runs over a
  transparency-filtered `Decls.custom` view and starts a fresh session per call.
  In the kernel, any intervening non-theorem declaration (`def`, `instance`,
  `structure`) invalidates the warm session, and each OS thread caches one
  `map₁` session at a time.
* **Hint-triggered kernel entry and `have` bindings:** In `type_checker.cpp`,
  `try_vm` only triggers on `vmReduce` / `@id (decide p = true) (Eq.refl true)`
  hints and cannot unfold local non-dependent `have` bindings whose values are
  hidden in `m_lctx`.
* **Fuel slicing re-execution and latency:** Progressive fuel slicing keeps the
  inner interpreter pure and fast, at the cost of re-running from step 0 when a
  decision crosses a slice boundary (reusing already-compiled deferred blocks)
  and checking interrupts/heartbeats only between slices or after native
  primitives return.
* **Conservative threshold and numeral-size gates:** The VM defers to ordinary
  reduction whenever `LEAN_NAT_MAX_SIZE < 128 MB` (required by the refinement
  proof's `EnoughBytes` bound) or, in the elaborator, whenever
  `exponentiation.threshold < 64` or `shiftLeft.threshold < 64`.
* **Global cache retention:** Process-global `query_cache` entries pin their
  `m_tree` and `m_value` pointers until process exit so concurrent readers need
  no hazard-pointer reclamation.

### Remaining TCB and maintenance costs

* **Remaining TCB in the default Lean kernel:** Even though the VM and
  `src/Soundness` contain no `sorry`, `axiom`, `unsafe`, or `implemented_by`,
  running the VM inside Lean's default kernel still relies on (1) Lean's
  compiler and C runtime executing the verified VM faithfully, (2) the small C++
  bridge in `type_checker.cpp` and `const_cache.cpp`, and (3) agreement between
  [Spec.lean](Spec.lean) and the C++ kernel's reduction rules (mitigated by
  `src/Soundness` and differential testing under `LEAN_KERNEL_VM=check`, and
  ultimately targeted for formal end-to-end grounding via `con-leche`).
* **Intrinsic proof maintenance:** Maintaining intrinsic refinement proofs across
  specialized layouts, deferred compilation, and symbolic rule checks is
  substantially more involved than maintaining an unverified interpreter; adding
  new core primitives or recursion patterns requires extending both the
  implementation and its static refinement proofs.
