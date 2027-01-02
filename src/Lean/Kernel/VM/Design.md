<!--
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Kernel Decision VM: Design

This document describes the architecture, intrinsic verification strategy,
runtime representation, and execution model of the Lean kernel decision VM.

## 1. Purpose and One-Sided Soundness Contract

Checking `decide` and `decide +kernel` proofs requires establishing
`decide p = true` by definitional equality. General-purpose kernel reduction
(`type_checker::whnf`) operates on open dependent `Expr` trees carrying binder
types, universe levels, type parameters, and proof subterms at every step. On
large closed computations—AST traversals, ordered maps, arrays, and modular or
bitvector arithmetic—that overhead makes kernel checking orders of magnitude
slower than compiled execution.

`native_decide` avoids kernel reduction by running unverified native code and
introducing an axiom (`Lean.ofReduceBool`), expanding the trusted computing
base to the entire compiler and FFI runtime.

The kernel decision VM takes a verified middle path: **a partial, statically
verified evaluator for closed Boolean expressions** (`e : Bool` with no free
variables, metavariables, or loose bound variables).

Its contract is **one-sided soundness with graceful fallback**:

* Evaluation returns an `LBool`: `.true`, `.false`, or `.undef`.
* Whenever the VM returns `.true` or `.false`, a statically checked Lean
  theorem guarantees that the pure reference interpreter
  [`Spec.evalBool`](Spec.lean) evaluates `e` to the exact same Boolean for some
  finite fuel.
* Whenever the VM hits an unsupported construct (`axiom`, `opaque`, `partial` /
  `unsafe` definition), an execution budget (`steps`, stack depth, or numeral
  size limit), or user cancellation, it returns `.undef` and the caller falls
  back seamlessly to ordinary `whnf` reduction.

Because fallback is always sound, the VM never needs to prove termination or
completeness—only partial correctness.

## 2. Intrinsic Verification and Path to `con-leche`

The compiler and VM are **statically proved correct in Lean using intrinsic
proofs**, with zero `sorry`, `axiom`, `unsafe`, or `implemented_by` in
`src/Lean/Kernel/VM/` and `src/Soundness/`.

Crucially, running the compiler or VM **does not generate a proof term** to be
re-checked by the Lean kernel at runtime. Instead, the compiler's internal
result types carry `Prop` correctness invariants directly alongside the emitted
`Code` (intrinsic verification), rather than relying on an unverified compiler
paired with runtime certificates. Lean checks these proofs once when building
Lean itself and erases all `Prop` fields during code generation, so runtime
compilation and execution pay zero proof overhead.

Verification is organized into three layers:

```text
  con-leche / Set-Theoretic Semantics   (src/Soundness)
               ▲
               │  Soundness.evalBool_sound (and VM composition corollaries)
               │
  Spec.evalBool                         (src/Lean/Kernel/VM/Spec.lean)
               ▲                        Pure call-by-name reference evaluator over erased Terms
               │  evaluate_sound / evalDecisionCached_sound
               │
  Step-Indexed Logical Relation         (ValRep & HeapOk over thunk world W)
               ▲                        Relates universal runtime Values to Spec.Terms
               │
  Universal Eager Bytecode VM           (PArray, Basic, Cache, Run, Scalar, Arrays, Compile)
```

1. **Reference semantics ([Spec.lean](Spec.lean)):** A small, self-contained
   call-by-name interpreter over universe- and type-erased `Spec.Term`s. It
   models β/ζ reduction, safe δ-unfolding, constructor projection, recursor
   ι-rules (enforcing large-elimination and structure-η side conditions),
   η-expansion of theorems returning η-structures (`proofConstructor?`),
   `Quot.lift`, `Eq.rec` K-elimination via evaluated data comparison
   (`sameData`), and kernel literal rules.
2. **Step-indexed universal refinement (`ValRep`):** A single logical relation
   `ValRep k W v t` relates any runtime `Value` `v` to a closed `Spec.Term` `t`
   at step budget `k` under a proof-only append-only thunk table
   `W : Array Spec.Term`, paired with `HeapOk k W s.heap` (well-founded on
   `(k, phase, sizeOf v)`).
3. **Denotational soundness and `con-leche` roadmap
   ([src/Soundness](../../../Soundness/README.md)):** We plan to integrate this
   decision VM engine into the verified external kernel
   [`con-leche`](https://github.com/leanprover/con-leche) so independent
   verified checking can accelerate closed Boolean decisions as well. The
   `src/Soundness` package establishes the semantic bridge:
   * `Semantics` extracts `con-leche`'s ZFC set-theoretic model (`Expr.eval`,
     `IsModel`, `SetTheory`) and extends it with `ReductionModel` for structure
     projections.
   * [`Soundness.lean`](../../../Soundness/Soundness.lean) proves
     `evalBool_sound`: in every model satisfying `Agreement`, if
     `Spec.evalBool` returns a Boolean `b`, the source expression denotes `b`
     in the model.

End-to-end, [`ValRep.lean`](ValRep.lean) connects compilation and bytecode
execution to [`Spec.evalBool`](Spec.lean) and ZFC soundness as follows:

```text
  Expr ──► Compile.lean ──► (Code, Cache) ──► Run.execute ──► LBool (.true / .false)
                │                                  │
       proves CodeValid                   ValRep.execute_evalBool_sound
         & Cache.Valid                             │
                │                                  ▼
                └──────────────────────►  ∃ fuel, Spec.evalBool = .true / .false
                                                   │
                                          Soundness.evalBool_sound
                                                   │
                                                   ▼
                                          ⟦e⟧ = ⟦true⟧ / ⟦false⟧  (ZFC)
```

* `ValRep` relates one runtime `Value` to one `Spec.Term` (handling unboxed
  `Nat`/`Int`/`WordKind`, `PArray`, closures, memoized heap thunks, `.erased`,
  and `.stuck`).
* `ValRep.lean` hides all step-indexing and heap bookkeeping behind two
  high-level predicates that the compiler uses directly:
  1. `CodeValid env maxBytes cache code termEnv t` — running `code` produces a
     `Value` that satisfies `ValRep` for `t`.
  2. `Cache.Valid env maxBytes cache` — every declaration stored in
     `cache.decls` is sound.

## 3. Universal Untyped Runtime Representation

To achieve broad coverage across real Lean code—including nested inductives,
mutual recursion, indexed families, higher-order combinators, and polymorphic
containers (`Std.TreeMap`, `List`, `Array`, `Option`)—the VM avoids static
layout specialization (`ScalarType`) and uses **one universal runtime `Value`
type**:

```lean
inductive WordKind where
  | fin | bitvec
  | u8 | u16 | u32 | u64
  | i8 | i16 | i32 | i64

inductive Value where
  | nat (n : Nat)
  | int (i : Int)
  | word (kind : WordKind) (n : Nat)
  | array (isVec : Bool) (xs : PArray Value)
  | ctor (name : Name) (tag : Nat) (fields : Array Value)
  | fn (arity : Nat) (code : Code) (env : Array Value)
  | thunk (addr : Nat)
  | quot (v : Value)
  | type (head : Option Name) (args : Array Value)
  | erased
  | stuck (reason : Name)
```

Key design points:

* **Unboxed scalars (`nat`, `int`, `word`):** `Nat` and `Int` have dedicated
  constructors. Fixed-width and bounded wrappers (`Fin`, `BitVec`,
  `UInt8..64`, `Int8..64`) share `Value.word kind n`. Packing the 1-byte
  `WordKind` tag inline with `n : Nat` keeps words unboxed while uniquely
  identifying the underlying constructor chain (`Fin.mk`, `BitVec.ofFin`,
  `UInt*.ofBitVec`, `Int*.ofUInt*`). This allows `evaluate_sound` to hold for
  arbitrary raw `Expr` inputs without formalizing Lean's type system.
* **Total verified 32-way persistent arrays (`PArray Value`):** Functional code
  and VM stack frames frequently alias arrays (`RC ≥ 2`), where flat
  `Array.set` degrades to $O(N)$ copying. Standard `Lean.PersistentArray` relies
  on `partial` helpers that are opaque to kernel proofs. The VM therefore uses
  its own total, structurally recursive 32-way persistent radix trie with a
  32-element `tail` buffer (`VM.PArray`), verified via `PArray.toList`.
  `Value.array` backs both `Array` (`isVec = false`) and `Vector`
  (`isVec = true`), with a dedicated `Code.array` instruction for bulk literal
  initialization (and compile-time constant folding into `Code.val` when all
  elements are constants).
* **Generic `.ctor` for algebraic types, `List`, `ByteArray`, and `String`:**
  Lists, trees, options, `_root_.Thunk`, `ByteArray`, `String`, and user ASTs
  all use `Value.ctor`. String and byte-array literals are lowered once at
  compile time into pre-built `PArray`-backed constant `Value`s (`Code.val`),
  giving a single canonical representation at runtime with zero representation
  switching on updates.
* **Unified closures (`Value.fn`):** `arity ≥ 1` counts the remaining arguments
  needed before `code` runs, while `env` stores both captured lexical variables
  and already-applied arguments. Partial application simply appends arguments
  to `env` and decrements `arity`, eliminating a separate `pap` constructor.
* **Memoized thunks (`Value.thunk addr`):** `addr` indexes into
  `State.heap : Array ThunkCell` (`uneval code env | blackhole | val v`),
  providing purely functional call-by-need memoization without `IO.Ref`.
* **Erasure, η-structure theorems, `Value.type`, and `Value.stuck`:**
  * Sorts, dependent `∀`, `motive` arguments, and proofs compile to
    `Code.erased` (`Value.erased`). Because destructors and `Compare` never
    extract a Boolean from `.erased`, `ValRep` on `.erased` is simply `Closed t`
    with zero typing obligations.
  * Theorems returning η-structures (`Spec.proofConstructor?`, such as `PSigma`
    and `And` in `Std.Legacy.Range.forIn'`) compile to
    `.ctor c.name 0 #[.erased, …]` so tuple destructuring succeeds.
  * Monomorphic applied type formers (`BitVec w`, `Fin n`) and non-dependent
    arrows compile to `Value.type` carrying runtime `Value` arguments so
    `Eq.rec` / `cast` can compare computed types.
  * `Value.stuck` propagates as a value rather than aborting eagerly, so
    unerased dead proof arguments never fail computations that ignore them.

## 4. Eager Evaluation and General `.recInfo` / `brecOn` Execution

The interpreter is **strictly eager (call-by-value)** on `let` bindings,
function calls, primitive operations, and normal constructor arguments, using
targeted laziness and compile-time inlining only where eager evaluation would
diverge or over-evaluate:

1. **Compile-time beta-inlining and projection/constant folding:**
   In kernel terms, `@[macro_inline]` wrappers (`ite`, `cond`, `Ordering.then`,
   `Option.getD`, `instDecidableAnd`/`Or`/`Imp`), `Bool.and` / `Bool.or`, and
   `OfNat` / arithmetic typeclass projections appear unexpanded. After erasing
   proof fields, the compiler beta-inlines small non-recursive definitions
   (`let`-binding multi-use strict arguments and substituting single-use branch
   arguments into branches), folds `(C.mk f₀ …).i ⟹ fᵢ`, and constant-folds
   pure scalar/array literals. Conditionals short-circuit directly via
   `Code.cases`, and numeric literals like `42 : UInt8` fold at compile time to
   `Code.val (.word .u8 42)` with zero typeclass dictionary allocation.
2. **Universal `.recInfo` and `brecOn → rec` compilation:**
   Standard `brecOn`, nested/mutual `brecOn_1`, indexed `brecOn`, and `casesOn`
   unfold as ordinary definitions into `PProd.mk` and kernel `.recInfo`. Every
   `.recInfo` compiles directly from its kernel `rule.rhs`:
   * **Minor premises:** 0-argument and non-lambda minor premises are wrapped
     in `Code.delay` thunks; syntactic lambda minors are already `.fn` closures
     and need no outer thunk.
   * **Inductive hypotheses (`ih`):** Recursive `ih` arguments in `rule.rhs`
     are allocated as memoized `Value.thunk` cells in `State.heap`.
   * **Lazy `PProd.mk` fields:** `PProd.mk` delays non-value fields so `brecOn`
     `below` tuples never evaluate unvisited subtrees ($O(\log N)$ on tree
     lookups), memoize shared lookahead ($O(N)$ on multi-step pattern matches
     and `fib`), and run accumulator motives (`fun _ => Acc → R`) in $O(1)$
     stack depth.
   * **Inline `Code.cases` fast path:** When minor lambdas syntactically ignore
     their `ih` parameters (`casesOn`, `match`, `ite`, `Decidable.rec`), the
     compiler emits `Code.cases` directly with zero closures or thunks.
   * **Transparent forcing:** Pattern matching, projections, function
     application, strict constructors, `Code.array`, `Code.list`, `Eq.rec`, and
     top-level observation force `Value.thunk` transparently on demand.
3. **`WellFounded.Nat.fix`:** A compact untyped fuel loop executes
   `WellFounded.Nat.fix` tail-recursively without `State.heap` thunk allocation
   (covering `Std.Legacy.Range.forIn'` and `Nat`-measure recursion).

## 5. Persistent Environment-Owned Cache

Modules and certificate replays typically check thousands of decisions against
shared definitions. To keep both cache hits and `.undef` fallbacks cheap:

* **Pure persistent `Kernel.VM.Cache` on `Kernel.Environment`:**
  `Cache.lean` defines `Kernel.VM.Cache` using persistent data structures
  (`PArray Decl` and `PersistentHashMap Name CacheEntry`), imported directly by
  `Lean.Environment` as a `vmCache` field on `Kernel.Environment` (with zero
  `IO.Ref`, TLS globals, or `const_cache.cpp` hooks).
* **Plumbing via `environment.cpp` and `type_checker`:**
  `type_checker` remains read-only with respect to `m_env` and accepts an
  optional `vm_cache *` (mirroring `diagnostics *`), while callers in
  `environment.cpp` (`add_definition`, `add_theorem`, `add_opaque`,
  `add_inductive`, `add_mutual`) and direct Lean VM APIs thread the updated
  cache onto the returned `Kernel.Environment`.
* **Monotonicity and negative caching:**
  `Environment.add` preserves `vmCache` on every fresh declaration and resets
  it only if an unchecked caller overwrites an existing constant name.
  Unsupported constants already present in `env` (`axiom`, `opaque`,
  `partial`/`unsafe`) are negatively cached as `.unknown` so subsequent
  decisions bail out in $O(1)$ without re-probing or wiping compiled
  declarations.

## 6. Boundaries and Planned Extensions

* **Scope:** Closed `Bool` decisions entered via `decide` / `decide +kernel`
  hints (`@vmReduce` and `@id (decide p = true) (Eq.refl true)`), controlled by
  `decide -vm`, `LEAN_KERNEL_VM={on,off,check}`, and `leanchecker --no-vm`.
* **Trailing proof fields in `Eq.rec` comparison:** Normal construction,
  projection, and pattern matching support proof fields in any position,
  whereas `Eq.rec` runtime endpoint comparison (`Spec.dataFields` /
  `Compare.compareHead`) strips only trailing proof fields so the data portion
  of a constructor is a simple prefix. Dynamic `Eq.rec` transport over
  constructors with non-trailing erased proofs conservatively returns `.undef`.
* **Planned V2 extensions:** The V1 architecture is designed so verified native
  builtins for hot library functions (e.g., `String.decEq`, `String.compare`,
  `ByteArray.beq`), packed `Value.bytes` / `Value.str` buffers, an explicit
  heap-allocated `Frame` continuation stack in `Run.lean`, and `Code.delay`
  value-bypass optimizations can be added incrementally without altering
  `Spec.lean` or `src/Soundness`.
