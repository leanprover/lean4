<!--
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-->

# Reducing the cost of compiling Mathlib

**The seven changes reduced the clean stage 2 build from 47.910T to 46.899T user-space instructions.** That saves 1,010,507,282,206 instructions (2.11%) compared with an unmodified self-hosted compiler. The 40T target is still 6.899T away and requires a further 14.71% reduction. The 35T stretch target needs another 11.899T.

| Clean build | User instructions | Total instructions | Elapsed seconds |
| --- | ---: | ---: | ---: |
| Original baseline `9268a9d916` | 47,871,760,498,664 | 55,652,091,444,652 | 727.347 |
| Unmodified stage 2 `9268a9d916` | 47,909,530,511,516 | 58,772,464,823,678 | 786.471 |
| Modified stage 2 `71171a571b` | 46,899,023,229,310 | 58,333,083,213,755 | 824.135 |

The stage 2 comparison agrees with the 2.06% reduction on the 96-module replay. Total instructions fell by 0.75% even though the kernel portion rose from 10.863T to 11.434T. The modified run took 37.7 seconds longer (4.79%). These are single runs on a shared machine, so the measurements establish no wall-clock speedup.

Against the original baseline measured about ten hours earlier, the modified compiler used 972,737,269,354 fewer user instructions (2.03%) and 4.82% more total instructions. Both stage 2 runs had substantially more kernel work than the original run. All comparisons keep the same Lean base and downstream revision.

## Measurement

The count includes Lake, 8,797 Mathlib modules and 430 dependency modules. Each full run uses a separate fresh worktree of `~/downstream-lean4` at `a912ca3724ac49029e95e21658284f60bb7b2217` (Mathlib `9e61a53ae1f65fc6f9068bc98eef906f4e5b6488`). This preserves local downstream changes and avoids cached outputs.

Stage 0 generates the C for stage 1. A new pass in stage 1 affects the C produced for Mathlib, but this build does not run that C. Measuring the effect on Lean itself requires **stage 2**, with the modified stage 1 generating Lean's C.

First build Lean with `make -j$(nproc) -C build/release`. In a separate clean checkout of the same source, configure with `cmake --preset release -DSTAGE1_PREV_STAGE=/absolute/path/to/first/build/release/stage1` and run the same build command. This uses CMake's stage 1 target with a custom previous compiler. The resulting self-hosted Lean has the stage 2 generation of Lean code under the second checkout's `stage1/` directory. This configuration also rebuilds the C++ runtime. Keep the first compiler unchanged while the second builds.

All 1,506 module traces under `lib/lean/Lean/` in the control name the original stage 1 as their compiler. All 1,507 in the modified build name the modified stage 1 snapshot. The snapshot was built with the final changes before commit `71171a571b`, so its version reports the parent `122e3be3bf`. I compared the object files for `EmitC`, `CoalesceRC` and `ExclusiveArray` and the installed `lean.h` with the stage 1 build after the commit. All four matched byte for byte. The modified self-hosted Lean and Lake both report `71171a571b`.

Run the following in the new worktree's `mathlib4` directory with `LEAN_SYSROOT` pointing at the self-hosted `build/release/stage1`. The grouped counters include all child processes. Compare the `instructions:u` line with the 40T target.

```bash
export LEAN_SYSROOT
export PATH="$LEAN_SYSROOT/bin:$PATH"
export LEAN_NUM_THREADS=32 LEAN_ABORT_ON_PANIC=1
export LAKE_ARTIFACT_CACHE=0 LAKE_RESTORE_ARTIFACTS=0 LAKE_NO_CACHE=1
export LAKE_CACHE_DIR="$(mktemp -d)/lake-cache"
test -z "$(find .. -name '*.olean' -print -quit)" || exit 1
perf stat --no-big-num -e '{instructions,instructions:u}' -- \
  "$LEAN_SYSROOT/bin/lake" --no-cache build Mathlib
```

## Self-hosted measurements

Each release build used the same configuration and a separate compiler snapshot. The control used unmodified Lean `9268a9d916`. With the first two commits, the generated C under `Lean/` used exclusive variants at 6,234 push sites, 2,881 machine-index writes and 228 natural-index writes. There were 975 functions with entry checks.

The replay samples 96 modules by shuffling the sorted `Mathlib/**/*.lean` paths with Python's `random.Random(40)` and taking the first 96. It reuses the baseline Lake setup files and imports, runs up to 16 compiler processes in parallel, and directs their outputs to a separate directory. Each count covers all processes in one replay.

| Self-hosted compiler | Run 1 | Run 2 | Mean reduction vs control |
| --- | ---: | ---: | ---: |
| Control | 553,543,351,951 | 553,441,471,806 | — |
| Array changes | 552,998,046,365 | 552,939,814,475 | 0.095% |
| Through single-field transfers | 545,722,272,478 | 545,523,925,221 | 1.42% |
| Through projection chains | 544,703,922,562 | 544,888,380,327 | 1.57% |
| Through multiple-field transfers | 543,340,320,772 | 543,189,477,351 | 1.85% |
| All seven changes | 542,132,932,109 | 542,043,808,285 | 2.06% |

These results are cumulative. The reference and single-field transfer changes were measured together. The array changes produced large gains in isolated update loops and a small effect on the Mathlib replay.

All 96 `.ilean` files matched the control byte for byte. The generated C differed for 14 modules. In the rebuilt Lean library itself, 5,925 sites can borrow the value of a local reference, 52,696 can transfer constructor fields, and 976 functions distinguish loop entry from later iterations. These are static counts, so a site in a cold function counts as much as one in a hot loop.

## Initial investigation

The C emitter consumes impure LCNF directly. In `src/Lean/Compiler/LCNF/Passes.lean`, borrow inference and boxing precede `explicitRc`. Then `expandResetReuse` splits exclusive and shared paths, `coalesceRc` combines increments and recognizes array exchanges, and `pushProj` moves projections. The emitter converts direct tail calls to jumps to `_start`.

For example, `trace.Compiler.result` shows no explicit RC operation on an intermediate array between two updates. Each call nevertheless checks exclusivity inside the runtime primitive.

```text
inc a;
let _x.1 := Array.set ◾ xs i a ◾;
let _x.2 := Array.set ◾ _x.1 j a ◾;
return _x.2
```

The first write still uses `lean_array_fset`. The second uses `lean_array_fset_exclusive`. The increment of `a` must stay because two slots will own the value.

## Instruction profiles

I profiled the 96 modules with `perf record -e instructions:u -c 3000000` on both unstripped self-hosted builds. The control recorded 177,912 samples and the modified build recorded 175,847. Both runs reported zero lost samples. Percentages show the share of samples in each function, with inline checks charged to their callers.

| Function | Control | Modified |
| --- | ---: | ---: |
| `lean_alloc_small_ctor` | 7.46% | 6.95% |
| `lean_del_worklist` | 5.29% | 5.21% |
| `lean_dec_ref_cold` | 3.13% | 2.94% |
| `lean_st_ref_get` | 1.08% | 0.69% |
| `lean_copy_expand_array` | 1.00% | 1.12% |

Grouping control samples by symbol puts approximately 35.33% in generated functions, 12.50% in small-object allocation and mimalloc, 11.73% in the interpreter and 11.37% in named RC, deletion and marking routines. If every cost outside generated functions stayed constant, reaching 40T would require removing about 47% of the instructions inside those functions. Eliminating allocations and drops at their source can also reduce costs in the runtime.

The self-hosted control C under `Lean/` contains 11,819 calls to `lean_array_push`, 6,362 to `lean_array_uset` and 1,626 to `lean_array_fset`. A chain of writes checks ownership again after a successful write. A tail loop can also enter with a shared array, then pass an exclusive result on every back edge. An increment or a call that retains an alias can invalidate the fact. The zero-iteration path should keep the original array.

## Consecutive array updates · `b6e5b8026c`

The new pass in `ExclusiveArray.lean` identifies exclusive inputs to `Array.push`, `Array.set` and `Array.uset`. Generated C skips the ownership test at those sites and still grows a full array and releases overwritten elements. Unknown borrowed calls, explicit increments and join point entry invalidate the relevant facts.

The release build and 75 focused tests passed. One million calls to a non-inlined function that pushes four elements into a preallocated array went from 123,223,228 to 94,226,273 user-space instructions (−23.5%). This measures the four-push example only.

## Tail-recursive array updates · `6babcfe80a`

Intersect the exclusive arguments at every direct self tail call. Analyse the loop again under that invariant. Sites that depend on the invariant use a first-iteration flag so that the first write retains normal copy-on-write behavior. An alternative that passes an unmodified parameter prevents the optimization.

The release build and 77 focused tests passed, including mixed back edges and arrays retained in snapshots. The native and interpreted versions agree on the snapshots.

| One million iterations | Original user instructions | With the pass | Reduction |
| --- | ---: | ---: | ---: |
| Push into a preallocated array | 47,208,620 | 37,218,632 | 21.2% |
| Read, increment and replace an element | 34,478,831 | 30,592,361 | 11.3% |

## Reference field reads · `ed7270c5a0`

In the baseline C for Lean, 5,996 sites read an ST reference, project an object, increment it and immediately drop the snapshot. The C backend fuses that sequence. A local reference protects the snapshot until the field is owned. A shared or persistent reference still uses the synchronized `lean_st_ref_get` protocol.

One million reads of a numeric field in a local reference took 58,276,806 user-space instructions before and 41,203,799 after (−29.3%). All 80 focused tests passed, including concurrent reads during replacement.

## Transfer from a one-field constructor · `93cf8b2644`

The baseline C for Lean has 44,972 sequences that project one object, increment it and drop the containing constructor with a known one-object layout. On an exclusive parent the field keeps its reference and the backend frees just the shell. On a shared parent the increment must precede the decrement. Coalesced increments greater than one still require the additional references.

In a million-iteration `Except String (Array Nat)` benchmark, the count fell from 229,207,938 to 188,195,105 (−17.9%). The release build passed. Of 179 selected tests, 177 passed in the sandbox and two local socket tests passed when rerun with socket access.

## Borrow through nested projections · `4543ca8cc8`

For a chain of adjacent field reads, keep the original owner until the terminal field has been acquired or unboxed. The rewrite in `CoalesceRC.lean` removes just the intermediate increment and decrement pairs. It stops if an intermediate value remains live or a call intervenes.

The `trace.Compiler.coalesceRc` output for a nested read shows the change. The parent now keeps the intermediate object alive.

```text
Before                         After
let a := oproj[0] _x.1;        let a := oproj[0] _x.1;
inc[ref] a;                    let x := oproj[0] a;
dec[ref] _x.1;                 inc x;
let x := oproj[0] a;           dec[ref] _x.1;
inc x;                         return x
dec[ref] a;
return x
```

One million nested reads of an array inside a shared record fell from 124,595,655 to 114,647,659 user-space instructions (−8.0%). All 102 focused tests passed, as did 282 tests in a broader run. The C for this example contains two loads, one increment for the result and one decrement for the root.

## Transfer several fields · `122e3be3bf`

The C after the first four changes contained 4,141 sequences taking both fields of a known two-field constructor. Another 7,115 took two fields with no static object count. The generalization transfers a prefix of distinct fields from an exclusive parent. It drops unused fields when the layout is known and checks the object count at runtime for unknown layouts. A size mismatch or a shared parent takes the ordinary RC path. Taking a field twice still needs an increment.

One million swaps through non-inlined pair construction and deconstruction fell from 194,329,372 to 123,258,268 user-space instructions (−36.6%). The release build and 104 focused tests passed. They cover shared parents, aliased slots, repeated uses of a field, and a hidden third field.

## Read nested and scalar fields from references · `71171a571b`

Removing the intermediate increment exposed a problem with the first reference optimization. The final increment now follows several reads, so the original single-field pattern misses it. The emitter now recognizes an uninterrupted sequence of projections ending in an owned object or a scalar. It emits separate local and synchronized paths. This also avoids testing the reference mode a second time after loading the field.

One million iterations reading both a nested number and a nested byte fell from 88,190,902 to 54,212,981 user-space instructions (−38.5%). The simple local field benchmark stayed at 41.3 million. All 104 focused tests passed, along with assertion-enabled builds of the six new native tests and 20 extra runs of the concurrent reference test.

## Verification

Both stage 2 builds completed 18,477 Lake jobs with no warnings or errors. I checked the build logs against all 8,796 imports of `Mathlib.lean`, the root itself and the output files. All 8,797 Mathlib modules and all 430 dependency modules built once per run. Their traces name the expected compiler and revision. The control matches the original baseline on all 8,797 Mathlib `.ilean` and generated C hashes. With the changes, all 8,797 `.ilean` hashes still match and 1,694 generated C hashes differ.

Both the release and self-hosted builds completed. The final selection covered 385 tests, including the compile and compile benchmark suites, asynchronous compilation and LCNF regressions. Of these, 369 passed inside the sandbox and all 16 blocked by socket or subprocess restrictions passed on rerun with access. The self-hosted binary separately passed the six new native and interpreter tests and the six corresponding code generation tests.

## Remaining opportunities

The field-transfer optimization still allocates and frees the shell. In the final C under `Lean/`, 18,303 direct calls are immediately followed by a tag test whose first arm projects field zero and conditionally frees the shell. A stricter textual scan found 1,496 of these sites where every visible return in the callee directly builds a one-field result. For example, `Lean.Elab.Command.getRef` wraps a projected syntax object in a fresh success result.

The next experiment is to pass the result tag and payload separately for suitable calls. First check all return paths in LCNF, including join points, shared results and tail calls. Many candidates cross modules, so callers need a reliable summary or a specialized entry point. The ordinary entry point must still serve indirect calls. These static counts do not establish how often the pattern runs and no savings from this idea are included in the measurements.
