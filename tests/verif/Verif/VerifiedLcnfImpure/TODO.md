# Open Points

## Semantics & Model Limitations

* **Panics**: `unreach` and failing runtime checks are undefined behavior at both levels. They should get their own panic postcondition instead.
* **Multi-threaded and overflowing reference counts**: the Heap level only models single-threaded `Nat` counts. `Verif/runtime/RC.lean` has a model of the actual `Int32` counts.
* **Object kinds**: thunks, tasks, promises, `ST.Ref` heap objects, external objects, and struct arrays are not modeled, and scalar arrays only hold bytes (`ST.Prim.Ref.get` / `ST.Prim.Ref.getField` are currently modeled axiomatically via builtin contracts).
* **Big numbers**: their layout is not modeled, so `lean_obj_tag` of a big number is undefined behavior in `cases`.
* **`dec x n` with `n > 1`**: the Heap level releases `n` times, but `EmitC` asserts `n == 1` and emits a single `lean_dec`.
* **Module initialization**: adequacy assumes a correctly initialized table of constants (`GlobalsOk`). Verifying the initializers run by `Heap.Init` needs to know which constants a call may read transitively, including through closures, since function contracts assume all constants are initialized.
* **Leak freedom**: adequacy only proves "every count is at least the number of references". Exact counts and a footprint in the derived contracts would rule out leaks.
* **Simple ground constants**: `detectSimpleGround` leaves the code unchanged, but `EmitC` initializes the constants it marks statically instead of running their code, which `Heap.Init` does not model.
* **Type punning**: a boxed `UInt64`, `USize` or `Float` is a constructor object with only scalar fields, so `unsafeCast` between, e.g., `Option UInt64` and `Option P` for `P.mk (a : UInt64)` works in native code, while the Impure level keeps the value a scalar and treats a `cases` on it as `P` as undefined behavior (`Val.DiscrOk`).

## Proof & Harness Cleanup

* **Axioms on C++ implementations**: `Base/Axioms.lean` states facts about `String.Internal.append`, `Expr.eqv` and `Expr.mkData`, which are `opaque` with C++ implementations. They can become lemmas once these constants have logical models, as #17716 gave the helpers of `LCNF.Basic`.
* **`PersistentHashSet` axioms**: `Base/Axioms.lean` states `contains` after `insert` and on the empty set for `PersistentHashSet FVarId`, which `insertResetReuse` uses. They can be replaced by lemmas once `PersistentHashSet` has a verified specification, or by switching the pass to `Std.HashSet`.
* **Local context checks in `Test/`**: `Decl.InLCtx` and `ToImpureStateOk.lctxFresh` assume properties of the `toImpure` local context that the differential test harness cannot currently check directly, since the dump rebuilds the local context from binders instead of recording it.
* **Unchecked `inc`/`dec` on reuse results**: `Decl.ReuseUnannotated` forbids `inc`/`dec` with `check = false` on a reuse result whose type is not `object`, because after `expandResetReuse` the result is a `reusejp` parameter whose `RcTypedTok` info no longer knows it is a pointer. A cleaner alternative is tracking a set of known pointers in `TokCtx` set for the `reusejp` parameter.
* **Objects only stored as scalar fields (compiler optimization opportunity)**: when an object is used afterwards only as the stored value of a scalar field of another object (`sset`/`uset`), `explicitBoxing` inserts an `unbox` and `explicitRc` inserts its `dec` right after, so the object is built only to be unboxed and released immediately. Storing the unboxed value directly would avoid the allocation.

## Upstream `src/` Changes to Shrink `Test/SrcDiffs/`

* **`ExpandResetReuse.lean`**: upstream the bounds-safe check `if !(mask[i]? matches some none) then` (replacing `if mask[i]!.isSome then`) in `eraseProjIncFor` and silence the unused `fvarId` binders in `remapSets`.
* **`CoalesceRC.lean`**: wrap `State` / `M` in `namespace CoalesceRC` so they do not clash when exposed.
* **`SimpleGroundExpr.lean` and `Visibility.lean`**: pass read-only `Environment` (instead of `CompilerM` / `CoreM`) to `compileToSimpleGroundExpr` and `Decl.isTemplateLike`, and run `markDeclPublicRec` in an env-only monad so state-preservation wrappers and `unsafe liftCoreM` can be dropped.
* **`ExplicitRC.lean`**: `if let ⟨[p]⟩ := ps` is needed because Lean's match-equation generator fails on array-literal pattern `if let #[p] := ps` inside a well-founded `def`.
* **`CompilerM.lean` (`Param.update`, `Param.updateBorrow`, `LetDecl.update`, `FunDecl.update`)**: replace `opaque` + `@[implemented_by]` pointer-equality fast paths with transparent model implementations (following #17716).
* **`LCtx.lean`**: make `LCtx.eraseCode` / `eraseAlts` total upstream so `LCtxModel` and `Base/LCtx.lean` can be dropped.
* **`CompilerM` base monad**: remaining `Base/` diffs (`CompilerM`, `AuxDeclCache`, `FVarUtil`, `Internalize`, `PassManager`, `PhaseExt`, `PrettyPrinter`) exist because `CompilerM` is hard-wired to `CoreM`/`EnvExtension` rather than parameterized over its base monad.
