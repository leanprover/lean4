<!--
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-->

# Reducing the cost of compiling Mathlib

**29,497,405,403,075 user-space instructions** for a fresh Mathlib build, down **38.38%** from the original 47.87T measurement. This clears the 30T target by **502,594,596,925 instructions**. The same run retired 41,081,478,072,510 instructions including kernel work.

The ordinary stage 2 compiler at `3e319a03f3` took **34,765,875,459,673**, down 27.43% from unmodified stage 2. [Tuning the same source](#reproducing-the-85-file-build) saved a further 15.15% with host-specific CPU flags, profile feedback from 85 Lean files, remapped local profile paths and a ThinLTO import limit of 1,000. All 8,797 Mathlib C, IDE, IR, IR signature, public and server module hashes matched the ordinary build. [One private module](#checking-the-private-module-difference) differed in generated variable IDs.

Both ordinary and tuned stage 2 compilers passed **all 5,550 tests**, including verification. Rebuild native extensions with this toolchain. The boxed representations of `UInt64` and `USize` have changed, and the tuned binaries target this host CPU.

| Clean build | User instructions | Total instructions |
| --- | ---: | ---: |
| Original baseline `9268a9d916` | 47,871,760,498,664 | 55,652,091,444,652 |
| Unmodified stage 2 `9268a9d916` | 47,909,530,511,516 | 58,772,464,823,678 |
| First seven optimizations `71171a571b` | 46,899,023,229,310 | 58,333,083,213,755 |
| Seven plus small-result inlining, rejected | 46,948,348,309,766 | 60,011,012,725,101 |
| Combined compiler, ordinary release `7f35408e04` | 43,977,477,635,283 | 55,661,271,261,884 |
| Combined compiler, ordinary release `79da8cfcb9` | 42,475,294,986,279 | 51,994,881,711,945 |
| Combined compiler, ordinary release `8ea4144d29` | 41,732,830,509,323 | 51,440,009,506,540 |
| Combined compiler, ordinary release `11151cc92e` | 41,376,409,065,431 | 52,156,382,125,691 |
| Combined compiler, ordinary release `05d5ad3e1a` | 40,863,353,757,855 | 49,857,276,229,812 |
| Combined compiler, ordinary release `25999eb89c` | 39,599,816,439,477 | 52,223,731,527,817 |
| Combined compiler, ordinary release `8c55aa5b34` | 39,161,704,920,552 | 49,812,882,756,193 |
| Combined compiler, ordinary release `dca2e8d5a4` | 38,256,914,524,019 | 51,462,571,480,131 |
| Ordinary release `6af00c55a2`, before verification fix | 37,705,876,594,350 | 46,937,105,030,687 |
| Ordinary release `574cfbddd7`, verification fixed | 37,256,710,680,119 | 50,507,278,294,476 |
| Ordinary release `5475029e75`, with the boxed selector fix | 36,762,242,663,608 | 46,902,054,361,924 |
| Ordinary release `b0f96213a1` | 36,301,449,133,679 | 45,344,646,563,920 |
| Ordinary release `68eec13d18` | 35,758,425,790,395 | 46,933,626,442,627 |
| Ordinary release `c5b96d2e94` | 35,542,669,961,666 | 44,933,707,702,522 |
| Ordinary release `f6c063269e` | 35,076,264,519,406 | 45,543,297,330,635 |
| Ordinary release `3e319a03f3` | 34,765,875,459,673 | 45,278,060,980,967 |
| Original compiler with profile feedback and ThinLTO | 42,599,075,786,612 | 53,955,674,536,537 |
| Original compiler with local profile paths remapped | 41,993,690,091,815 | 52,406,269,689,505 |
| Combined compiler with profile feedback and ThinLTO `7f35408e04` | 38,501,193,941,503 | 48,514,800,750,808 |
| Combined compiler with profile feedback and ThinLTO `79da8cfcb9` | 37,276,464,452,382 | 45,924,469,353,207 |
| Combined compiler with profile feedback and ThinLTO `8ea4144d29` | 36,430,073,823,353 | 47,712,268,720,127 |
| Same build with local profile paths remapped | 36,109,835,491,854 | 44,885,088,904,650 |
| With remapping and a ThinLTO import limit of 300 | 36,037,573,324,644 | 45,745,154,124,139 |
| With remapping and a ThinLTO import limit of 1,000 | 36,000,279,940,185 | 47,252,871,769,671 |
| With remapping and a ThinLTO import limit of 300 at `11151cc92e` | 35,676,250,689,614 | 46,068,011,151,568 |
| With remapping and a ThinLTO import limit of 1,000 at `05d5ad3e1a` | 35,120,451,267,431 | 44,171,108,832,862 |
| With remapping and a ThinLTO import limit of 1,000 at `25999eb89c` | 34,050,119,278,107 | 43,491,216,819,890 |
| With remapping and a ThinLTO import limit of 1,000 at `8c55aa5b34` | 33,520,525,806,808 | 44,844,776,992,528 |
| Same compiler with 25 training files | 33,441,988,263,134 | 45,186,772,021,705 |
| With remapping and a ThinLTO import limit of 1,000 at `dca2e8d5a4` | 32,735,426,202,017 | 43,945,170,627,805 |
| With 25 training files at `6af00c55a2`, before verification fix | 32,166,037,947,216 | 42,785,800,671,558 |
| With 25 training files at `574cfbddd7` | 31,947,317,566,314 | 42,950,680,320,703 |
| With 25 training files at `a8f70e77c6` and the `5475029e75` fix in stage 2 | 31,381,287,838,115 | 40,977,197,159,829 |
| With 25 training files at `b0f96213a1` | 31,085,238,198,252 | 41,716,244,045,319 |
| With 37 training files at `b0f96213a1` | 31,004,163,140,937 | 41,501,985,101,279 |
| With 37 training files at `68eec13d18` | 30,646,560,931,024 | 40,833,085,347,729 |
| With 37 training files at `c5b96d2e94` | 30,442,284,155,176 | 39,860,297,952,584 |
| With 85 training files at `c5b96d2e94` | 30,313,824,120,678 | 40,903,299,013,264 |
| With 37 training files at `f6c063269e` | 29,899,904,976,763 | 39,665,119,426,174 |
| With 85 training files at `f6c063269e` | 29,784,642,751,643 | 40,595,208,311,203 |
| With 85 training files at `3e319a03f3` | **29,497,405,403,075** | **41,081,478,072,510** |

At `dca2e8d5a4` the ordinary release saved **9,652,615,987,497 instructions (20.15%)** against the stock stage 2 compiler. Profile feedback, native instructions and ThinLTO saved another **5,521,488,322,002 (14.43%)**.

At `8c55aa5b34` the ordinary release saved **8,747,825,590,964 instructions (18.26%)** against the stock stage 2 compiler. Profile feedback, native instructions and ThinLTO saved another **5,641,179,113,744 (14.40%)**.

At `25999eb89c` the ordinary release saved **8,309,714,072,039 instructions (17.34%)** against the stock stage 2 compiler. Profile feedback, native instructions and ThinLTO saved another **5,549,697,161,370 (14.01%)**.

At `05d5ad3e1a` the ordinary release saved **7,046,176,753,661 instructions (14.71%)** against the stock stage 2 compiler. Profile feedback, native instructions and ThinLTO saved another **5,742,902,490,424 (14.05%)**. Both clean builds completed without warnings or errors. All 5,456 tests passed with the tuned compiler.

At `11151cc92e` the ordinary release saved **6,533,121,446,085 instructions (13.64%)** against the stock stage 2 compiler. Profile feedback, native instructions and ThinLTO saved another **5,700,158,375,817 (13.78%)**. The clean build completed without warnings or errors. All 5,447 tests passed with the tuned compiler.

### Earlier comparisons at `8ea4144d29`

With profile paths remapped and LLVM's default import limit, the source changes saved **5,883,854,599,961 instructions (14.01%)**. Before remapping paths, with the same tuning on the stock compiler and `8ea4144d29`, the source changes saved **6,169,001,963,259 instructions (14.48%)**. In ordinary releases they saved **6,176,700,002,193 (12.89%)**. Tuning the combined compiler including the remapping and higher import limit saved 5,695,257,184,679 (13.65%) compared with its ordinary release. These comparisons overlap. Total instructions include kernel work as well as user-space instructions.

I checked all 18,477 jobs in each build at `8ea4144d29`. All 8,797 Mathlib modules and 430 dependency modules built once with the expected compiler. The Mathlib logs contained no warnings or errors. The ordinary and tuned builds produced identical C, IR, IR signature and `.ilean` hashes for all 8,797 Mathlib modules. **This measurement predates the visibility fix for private borrowed workers in `3787f55b61`.** All 5,440 tests passed on the 36.43T compiler, including runtime verification and the three heartbeat tests that failed at `79da8cfcb9`. The same 5,440 tests also passed on both the 36.11T and 36.04T compilers.

## Measurement

The count includes Lake, 8,797 Mathlib modules and 430 dependency modules. Each full run uses a separate fresh worktree of `~/downstream-lean4` at `a912ca3724ac49029e95e21658284f60bb7b2217` (Mathlib `9e61a53ae1f65fc6f9068bc98eef906f4e5b6488`). This preserves local downstream changes and avoids cached outputs.

Stage 0 generates the C for stage 1. A new pass in stage 1 affects the C produced for Mathlib, but this build does not run that C. Measuring the effect on Lean itself requires **stage 2**, with the modified stage 1 generating Lean's C.

First build Lean with `make -j$(nproc) -C build/release`. In a separate clean checkout of the same source, configure with `cmake --preset release -DSTAGE1_PREV_STAGE=/absolute/path/to/first/build/release/stage1` and run the same build command. This uses CMake's stage 1 target with a custom previous compiler. The resulting self-hosted Lean has the stage 2 generation of Lean code under the second checkout's `stage1/` directory. This configuration also rebuilds the C++ runtime. Keep the first compiler unchanged while the second builds.

All 1,506 module traces under `lib/lean/Lean/` in the control name the original stage 1 as their compiler. All 1,507 in the modified build name the modified stage 1 snapshot. The snapshot was built with the final changes before commit `71171a571b`, so its version reports the parent `122e3be3bf`. I compared the object files for `EmitC`, `CoalesceRC` and `ExclusiveArray` and the installed `lean.h` with the stage 1 build after the commit. All four matched byte for byte. The modified self-hosted Lean and Lake both report `71171a571b`.

Run the following in the new worktree's `mathlib4` directory with `LEAN_SYSROOT` pointing at the self-hosted `build/release/stage1`. The grouped counters include all child processes. Compare the `instructions:u` line with the target.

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

## Reproducing the 85-file build

Start at the Lean revision to measure, after the first build described above. Use Clang, LLD and matching `llvm-profdata`. The two worktrees below both use the first compiler to generate Lean's C. The [training script](script/train-lean-profile.sh) runs on Lean sources only. It weights the final 48 modules four times, combines the profiles and remaps paths for file-local functions. Keep the two checkout paths free of whitespace for LLVM's remapping file.

```bash
set -euo pipefail
prev="$PWD/build/release/stage1"
work=$(mktemp -d)
instrumented="$work/instrumented"
tuned="$work/tuned"
git worktree add --detach "$instrumented" HEAD
git worktree add --detach "$tuned" HEAD
flags="-march=native -fno-semantic-interposition"
(
  cd "$instrumented"
  export LLVM_PROFILE_FILE="$work/bootstrap-%p.profraw"
  cmake --preset release -DSTAGE1_PREV_STAGE="$prev" \
    "-DSTAGE1_LEAN_EXTRA_LEANC_FLAGS=$flags -fprofile-generate" \
    "-DSTAGE1_LEAN_EXTRA_CXX_FLAGS=$flags -fprofile-generate" \
    "-DSTAGE1_LEAN_EXTRA_LINKER_FLAGS=-fuse-ld=lld -fprofile-generate"
  make -j$(nproc) -C build/release
)
script/train-lean-profile.sh "$instrumented" "$tuned" "$work/profile"
(
  cd "$tuned"
  flags="$flags -fprofile-use=$work/profile/train.profdata"
  cmake --preset release -DSTAGE1_PREV_STAGE="$prev" \
    "-DSTAGE1_LEAN_EXTRA_LEANC_FLAGS=$flags" \
    "-DSTAGE1_LEAN_EXTRA_CXX_FLAGS=$flags" \
    -DSTAGE1_LEAN_LTO=ON \
    -DSTAGE1_LEANSHARED_LINKER_FLAGS=-Wl,--thinlto-jobs=12,-mllvm,-import-instr-limit=1000
  make -j$(nproc) -C build/release
)
export LEAN_SYSROOT="$tuned/build/release/stage1"
```

Now use the fresh downstream worktree and `perf stat` command in [Measurement](#measurement). Only this last step counts toward the target. The training logs can contain warnings that LLVM ran out of static counters for additional values at some sites. The instrumented compiler still records execution counts. During the optimized Lean build LLVM also discarded mismatched counts for five executable entry points.

Native code built with these flags depends on the host CPU. Rebuild native extensions for the new boxed `UInt64` and `USize` representations before using them with this toolchain.

## Self-hosted measurements

The first seven changes saved 1,010,507,282,206 instructions (2.11%) relative to the self-hosted control. The 96-module replay predicted a 2.06% reduction.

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

## Verification of the first seven changes

Both stage 2 builds completed 18,477 Lake jobs with no warnings or errors. I checked the build logs against all 8,796 imports of `Mathlib.lean`, the root itself and the output files. All 8,797 Mathlib modules and all 430 dependency modules built once per run. Their traces name the expected compiler and revision. The control matches the original baseline on all 8,797 Mathlib `.ilean` and generated C hashes. With the changes, all 8,797 `.ilean` hashes still match and 1,694 generated C hashes differ.

Both the release and self-hosted builds completed. The final selection covered 385 tests, including the compile and compile benchmark suites, asynchronous compilation and LCNF regressions. Of these, 369 passed inside the sandbox and all 16 blocked by socket or subprocess restrictions passed on rerun with access. The self-hosted binary separately passed the six new native and interpreter tests and the six corresponding code generation tests.

## Returning a tag and payload separately

The field-transfer optimization still allocates and frees the shell. In the final C under `Lean/`, 18,303 direct calls are immediately followed by a tag test whose first arm projects field zero and conditionally frees the shell. A stricter textual scan found 1,496 of these sites where every visible return in the callee directly builds a one-field result. For example, `Lean.Elab.Command.getRef` wraps a projected syntax object in a fresh success result.

The follow-up `Option` experiment below uses a null pointer to distinguish failure from a payload. The worker must account for all return paths in LCNF, including join points, shared results and tail calls. Many candidates cross modules, so callers need a reliable summary or a specialized entry point. The ordinary entry point must still serve indirect calls.

## Further experiments from 27 December

I use the same module set for each matched replay and count the compiler and its children with `perf stat -e instructions:u`. A replay with any failed Lean process is invalid. Three Lean processes exited without producing diagnostics in the first small-inlining replay. I discarded the run and reduced the number of concurrent Lean processes from 16 to four for the comparisons. The full-build results above come from fresh, complete builds.

### Inline a small result before inspecting it

The first experiment targets a subset of the wrapper allocations above. Immediately before a case split or projection, the simplifier can inline a saturated call ending in a constructor of the inspected type. It checks up to four straight-line bindings and honors `@[noinline]`. Normal case reduction then eliminates the wrapper. In a million calls returning and matching `Except.ok (n + 1)`, the count fell from 107,569,009 to 42,268,711 (60.7%). The release built and 116 focused tests passed.

### Infer borrowed results for projection loops · `62ba33f3f6`

A unary function that only follows object fields, splits on constructors and tail calls itself can return an object reachable from its input. The pass generates a second entry point for callers whose input stays live. The ordinary entry point still returns an owned value. A separate producer and consumer compiled with the prototype selected the borrowed entry point for a tag test and the ordinary one for a result returned to the caller. The existing computed-field IR trace exposes exactly this pattern in `getAppFn`.

### Separate code generation experiment

I built an instrumented self-hosted compiler and collected LLVM profile feedback by elaborating 14 Lean source files, with no downstream or Mathlib training input. A separate build uses this profile with ThinLTO, native CPU targeting and disabled semantic interposition. These measurements depend on the host and build settings, so I report them separately.

### Why the small-inlining replay needs fresh imports

The four-process control measured 542,045,100,241 and 542,089,777,865 instructions. Each inlining run failed on the same three modules, even at low concurrency. GDB identified the native call to `Lean.Meta.Sym.Arith.getArithState._redArg._boxed`. The old caller supplied three arguments. Inlining had enabled arity reduction, and the newly generated C takes just two. The interpreter crashed reading parameter three. I rejected all these mixed-artifact runs and started a clean build. The first of those modules, `Mathlib.Algebra.Order.Star.PartialIsometry`, has already built successfully with regenerated imports.

### Profile feedback on the seven changes

The first tuned replay measured 480,655,376,302 and 480,732,210,070 instructions, about 11.32% below the four-process release control. The same 96 modules ran with no errors. At the earlier replay-to-build ratio this still projects above 40T. The profile contained 305,425 functions. LLVM reported some exhausted value counters and dropped mismatched `main` counts in auxiliary executables. Putting these flags in `LEANC_EXTRA_CC_FLAGS` exposed them to callers of `leanc`. Commit `baf166387d` applies the private `LEAN_EXTRA_LEANC_FLAGS` setting from local commit `94a7cf0`. I checked the generated Lake flags, the wrapper script and the output of `leanc -###` for the profile-use build. The native CPU flags and profile path stay private to Lean.

### Native calls and interpreted loops

A direct call from interpreted IR can use the generated C entry point with the original borrow annotations when all arguments and the result use object representations. Closures continue to use boxed entry points. On a million iterations inspecting and constructing expressions this reduced instructions from 2,939,649,617 to 2,762,305,692 (6.03%). All 114 selected tests passed.

I also adapted the decoded interpreter from local commit `6ea70bdd44` to this branch. It caches offsets and jump destinations, resolves calls on first execution and retains the existing interpreter for cold or oversized declarations and debug builds. On the same loop it reduced the count to 1,598,274,448. All 123 selected tests passed. Neither microbenchmark measures a full build.

### Full inlining result and later tests

The clean build using the seven optimizations plus small-result inlining completed all 18,477 jobs. It retired **46,948,348,309,766** user instructions, 49,325,080,456 more than the previous 46,899,023,229,310 (0.105%). All three modules that failed in the mixed replay succeeded. I checked every module trace for the expected compiler. All 8,797 Mathlib modules and 430 dependency modules built exactly once, with no errors or warnings. Against the seven-change build, all 8,797 Mathlib `.ilean` hashes matched and 479 C hashes differed.

The projection loop worker reduced a million three-edge reads from 60,209,657 to 50,211,795 instructions (16.6%). The self-hosted C under `Lean/` contains 21 workers. There are 844 direct calls to workers, of which 621 use `Expr.getAppFn`. Another 217 calls to that function still require ordinary results. The release and self-hosted builds succeeded, including the producer/consumer test. The native and interpreted ownership tests passed.

### Recover the constructor behind a wildcard · `0bbebe8bee`

An `if let some n := x` with a wildcard fallback became an impure case with an explicit `some` and a default. The erased type no longer identified `Option`, so the emitter loaded the tag and RC insertion could treat the empty case as a possible pointer. I tested restoring the other constructor before erasure for two-constructor inductives with mixed scalar and heap representations. The generated C now branches on `lean_is_scalar`. On one million matches the count fell from 58,333,898 to 54,741,565 (6.16%). The first run passed 303 out of 304 tests. After updating the two wildcard names in the expected list trace, all 152 trace and related tests passed.

### Inline owned local reference operations · `8c684b8920`

An escaping snapshot needs its own reference. In that case the emitter can still inline the local read and increment. It also inlines take and put, including the null check on take and the release of any previous value on put. Multi-threaded and persistent references retain the synchronized runtime operations. One million iterations reading and modifying a reference fell from 86,211,479 to 65,274,145 instructions (24.3%). All 125 selected tests passed. I also ran the native reference tests with assertions enabled and repeated the concurrent snapshot test 20 times.

### Specialize interpreter primitives · `7f35408e04`

I adapted the additional primitive calls and tests from local commit `b599939dc3` and extended the decoder. Interpreted loops can now read arrays directly by natural or machine indices, and compare names and bytes without allocating boxed arguments. The opcodes distinguish a borrowed read from an owned read. Checked indexing follows the runtime panic and fallback conventions. All 126 focused tests passed.

### Matched stage 2 replays

Each row in the following table uses four concurrent Lean processes. The original downstream imports are valid for the first group. The second group uses imports regenerated with the small-result inliner, so the two additional LCNF optimizations can be evaluated individually. The second group includes the rejected inliner throughout. The combined compiler omits it.

| Compiler change | Run 1 | Run 2 | Savings vs previous row in group |
| --- | ---: | ---: | ---: |
| Seven-change reference | 542,045,100,241 | 542,089,777,865 | — |
| Direct native calls `ffe268dcee` | 541,830,443,403 | 542,002,121,872 | 0.028% |
| Decoded interpreter `3434ff3239` | 518,690,085,926 | 518,504,762,870 | 4.30% |
| Additional primitives | 514,947,156,897 | 515,060,977,632 | 0.69% |
| Small-result inlining reference | 542,504,756,174 | 542,359,562,422 | — |
| Borrowed projection loops | 540,130,656,514 | 540,735,301,379 | 0.37% |
| Wildcard refinement | 539,531,999,230 | 539,117,326,088 | 0.21% |

The decoded-interpreter measurement preceded a guard against erased operands. The primitive trial includes that guard. An alternative cache for equal but separately allocated function names took 518,700,604,671 and 518,960,552,721 instructions versus the decoded interpreter. I dropped that alternative. The small benefit of direct native calls is close to the observed variation across runs.

After removing small-result inlining, the release build and all 442 compiler, interpreter and related tests passed together. These checks preceded the additional primitive change.

## Combined compiler at `7f35408e04`

The combined compiler saved 3,932,052,876,233 instructions (8.21%) in an ordinary clean build relative to the original self-hosted compiler. It saved 2,921,545,594,027 (6.23%) relative to the first seven changes. This includes changes to the interpreter and runtime. The tuned control still exceeded 40T by 2,599,075,786,612 instructions. Both full builds compiled all modules exactly once with the intended compiler and no warnings or errors. Their 8,797 Mathlib `.ilean` hashes matched the seven-change build. The combined compiler changed 458 C hashes relative to that build.

| Stage 2 replay of 96 modules | Run 1 | Run 2 |
| --- | ---: | ---: |
| Original with native flags, profile and ThinLTO | 490,111,470,798 | 490,334,921,599 |
| Combined, ordinary release | 510,447,154,393 | 510,450,956,094 |
| Combined, native flags and profile for generated C only | 485,713,624,686 | 485,736,042,006 |
| Combined with ThinLTO alone | 480,775,586,858 | 480,936,812,201 |
| Combined with native flags, profile and ThinLTO | 446,798,121,917 | 446,807,746,868 |

Applying the profile and native flags to generated C alone saved 4.84% relative to the ordinary combined release. ThinLTO alone saved 5.80%. Using all three settings on C and C++ saved 12.47%. Within the two fully tuned configurations the source changes reduced the mean by 8.86%. Every configuration matched all 96 original `.ilean` files. The combined builds also matched one another on all 96 C files.

The suite on the combined compiler passed 5,397 tests. I ran the one test skipped by default, `verif`, separately with `LEAN_TEST_VERIF=1` on the self-hosted release. It passed. I also ran the full suite on the tuned stage 2 build with that flag enabled. **All 5,398 tests passed with zero skips.**

In a new profile of the 96 modules, 13,111 of 162,708 instruction samples (8.06%) fell in `lean_alloc_small_ctor`, 9,238 (5.68%) in `lean_del_worklist` and 5,155 (3.17%) in `lean_dec_ref_cold`. Removing short-lived objects still looks promising.

### Reproducing the LLVM profile

I used Clang, LLD and LLVM tools from LLVM 23.1.5 on Linux. The host CPU was an AMD EPYC 9455. The profile comes entirely from 14 Lean, Init and Std source files. The original compiler control has only the private CMake flag plumbing from `baf166387d`. I generated a separate profile from each compiler's own sources.

Set `prev` to the absolute path of the completed first build's `build/release/stage1`. Set `instrumented` and `tuned` to two fresh checkouts of the same Lean revision as that build. The two commands below use those checkouts to produce independent stage 2 builds. The native CPU flags apply to this machine. The ordinary release build uses neither these flags nor profile feedback.

```bash
set -eu
profile=$(mktemp -d)
flags="-march=native -fno-semantic-interposition"
(
  cd "$instrumented"
  cmake --preset release -DSTAGE1_PREV_STAGE="$prev" \
    "-DSTAGE1_LEAN_EXTRA_LEANC_FLAGS=$flags -fprofile-generate" \
    "-DSTAGE1_LEAN_EXTRA_CXX_FLAGS=$flags -fprofile-generate" \
    "-DSTAGE1_LEAN_EXTRA_LINKER_FLAGS=-fuse-ld=lld -fprofile-generate"
  make -j$(nproc) -C build/release
  export LEAN_SYSROOT="$instrumented/build/release/stage1"
  export LEAN_PATH="$LEAN_SYSROOT/lib/lean" LEAN_NUM_THREADS=4
  export LLVM_PROFILE_FILE="$profile/%m.profraw"
  cd src
  "$LEAN_SYSROOT/bin/lean" --version
  for x in Lean/Meta/ExprDefEq Lean/Meta/Basic Lean/Meta/Tactic/Simp/Main \
    Lean/Parser/Extension Lean/Elab/Term Lean/Elab/Command Lean/Elab/Tactic/Basic \
    Lean/Environment Lean/Compiler/LCNF/EmitC Init/Data/List/Lemmas \
    Init/Data/Array/Lemmas Std/Data/DHashMap/Lemmas Lean/Meta/SynthInstance Lean/Meta/WHNF
  do
    mkdir -p "$profile/$(dirname "$x")"
    "$LEAN_SYSROOT/bin/lean" "$x.lean" --setup "$LEAN_SYSROOT/lib/temp/$x.setup.json" \
      -o "$profile/$x.olean" -i "$profile/$x.ilean" -c "$profile/$x.c"
  done
  llvm-profdata merge -output="$profile/train.profdata" "$profile"/*.profraw
)
(
  cd "$tuned"
  # Match local functions in the two absolute checkout paths (without spaces).
  llvm-profdata show --all-functions "$profile/train.profdata" |
    awk -v old="$instrumented/" -v new="$tuned/" '
      index($1,old)==1 && NF==1 && /:$/ {
        key=substr($1,1,length($1)-1)
        print key, new substr(key,length(old)+1)
      }' > "$profile/paths.map"
  llvm-profdata merge --remapping-file="$profile/paths.map" \
    -o "$profile/tuned.profdata" "$profile/train.profdata"
  flags="$flags -fprofile-use=$profile/tuned.profdata"
  cmake --preset release -DSTAGE1_PREV_STAGE="$prev" \
    "-DSTAGE1_LEAN_EXTRA_LEANC_FLAGS=$flags" "-DSTAGE1_LEAN_EXTRA_CXX_FLAGS=$flags" \
    -DSTAGE1_LEAN_LTO=ON \
    -DSTAGE1_LEANSHARED_LINKER_FLAGS=-Wl,--thinlto-jobs=14,-mllvm,-import-instr-limit=1000
  make -j$(nproc) -C build/release
)
export LEAN_SYSROOT="$tuned/build/release/stage1"
```

The measured builds reused the already downloaded mimalloc, CaDiCaL and leantar dependencies. The combined profile covered 305,490 functions. LLVM warned that some static value counters filled during training. The profile merge succeeded. LLVM discarded mismatched `main` counts for five auxiliary executables, including Lake. The 1,508 Lean module traces in the ordinary, instrumented, C-only and fully tuned builds all point to the same stage 1 compiler and have matching C hashes. The private flags were present in Lean's own Lake build and absent from the final `leanc -###` output. In the original stage 2 control, all 8,797 Mathlib C, IR, IR signature and `.ilean` hashes matched between ordinary and tuned builds.

### Follow-up experiments

The following experiments are separate from `7f35408e04` and its complete Mathlib measurements.

**Direct optional results.** In the combined compiler's generated C, 3,874 calls immediately test an object and transfer its sole field, allowing up to two intervening drops on either side of the test. Of these, 628 call the same `NameMap.find?` specialization. The producer constructs a fresh `some` just before returning. The consumer extracts the payload and checks whether it can free the wrapper immediately.

I tried a private calling convention that returns the owned payload directly. It reserves C `NULL` for failure. Lean's `none`, `false` and `0` all use the non-null tagged word `lean_box(0)`, so even a successful `some none` is distinct from failure. This applies the unwrapping idea in the Motoko example to one call boundary. Nested values, escaping results, partial applications and the C++ conversions in `src/runtime/object_ref.h` retain their usual representations. A local prototype reduced a million matches from 73,346,301 to 37,224,997 instructions. All nine focused tests passed, including the generated C and native checks. I also tested the native program with assertions enabled.

The local experiment emitted 169 private workers with 245 calls under `Lean/`. It took 510,352,037,281 and 510,450,860,101 instructions on the 96 modules, a mean reduction of 0.009%. I expanded the replay to the first 384 modules of the same seeded shuffle and repeated the comparison.

| Self-hosted compiler | 384 modules, run 1 | 384 modules, run 2 |
| --- | ---: | ---: |
| Combined release reference | 1,857,784,075,492 | 1,857,146,193,609 |
| Local workers | 1,855,806,378,662 | 1,855,418,767,854 |
| Cross-module workers | — | 1,857,045,071,678 |

I kept the local variant in `16bf65250e`. It saved 0.106% and 0.093% on the larger sample. Only `Mathlib.Tactic.Bound` changed its C output in that sample. Every `.ilean` matched. The integrated release build and all 446 focused tests passed. This follow-up was measured separately from the full builds above.

The cross-module experiment adds a worker in impure LCNF. A tagged fallback parameter flows only to a return or a self tail call. The C caller passes `NULL` and branches on the result. I checked a producer and a separately compiled caller on nested options and shared arrays. All 446 selected tests passed. It took 37,208,373 instructions on the million-match loop. A scan of `Lean/` found 565 workers, with 777 calls to 59 distinct workers. Of the calls, 567 came from the same `NameMap` specialization. The 96-module totals were 510,618,034,413 and 510,666,542,558. This was slightly more expensive than the ordinary release.

**Conditional swaps.** The quicksort specialization for importing constants accounts for 1,738 samples. Some back edges skip a swap and pass the original array. On a deterministic sort of 200,000 `UInt64` values, the original took 126,035,856 instructions. A cached entry flag took 138,562,353. A separate worker skipping all checks on exclusive input took 131,308,268. The assembly showed extra index arithmetic on each iteration. In a generated C experiment, keeping the checks before jumps to join points and skipping them in the scan and final swaps took 120,899,706 instructions.

I tested this last rule in the emitter. It checks for an array passed linearly through unary joins, recursive calls and returns. It dispatches to the worker once on entry if the input is exclusive. The compiler-generated version took 120,982,338 instructions (4.01% less than the original). Shared input, zero iterations and snapshots retained their original values. All 446 selected tests passed. I rejected this variant because the 96-module counts rose to 511,421,938,700 and 511,541,867,091, a mean increase of 0.20%.

**Runtime deletion.** A new `perf record` profile of the tuned build recorded 140,389 samples. The deletion worklist accounted for 9,384 (6.68%), the decoded interpreter loop for 5,038 (3.59%) and `lean_is_expr_def_eq` for 4,363 (3.11%). Inlining can move samples from a helper to its caller.

I tried freeing the last child of a constructor directly on the next iteration of the worklist loop, avoiding a push and pop. A shared-tree test fell from 874,629,842 to 808,144,602 instructions and an expression-spine test from 878,712,859 to 857,813,899. Two 96-module replays took 515,768,711,564 and 515,805,060,513 against the earlier interpreter experiment's matched 514,947,156,897 and 515,060,977,632. I rejected this change.

A second variant kept one pending child in a register for one- and two-field constructors, preserving the order of finalization. It took 815,134,396 instructions on the shared-tree test and 835,499,990 on expression spines. I also rejected this variant after it took 516,333,732,805 and 516,648,061,121 instructions on the same 96 modules.

## The 30T goal

The next goal requires saving **8,501,193,941,504** more user instructions from the best complete build, or just over 22.08%. The clean build above remains the reference. These new measurements use the same 96 modules for screening. A replay result does not establish a new clean-build total.

### Where the work goes

I replayed the same modules with their headers and imports intact and the remaining declarations removed. I redirected the output and adjusted the source root to keep module names intact. All 96 ran successfully. With the tuned compiler this cost 52,321,753,346 instructions, 11.71% of the 446,802,934,392.5 instruction mean for full modules. The estimate includes process startup and writing the nearly empty modules. There is more work to save during elaboration, checking and compilation than during imports.

### Interpreted calls

These comparisons use the same self-hosted C output as the earlier interpreter primitive experiments. Only the C++ interpreter changed. This separates the effect of the interpreter from additional changes to the C emitter.

| Interpreter | Run 1 | Run 2 | Change from preceding mean |
| --- | ---: | ---: | ---: |
| Primitive specializations | 514,947,156,897 | 515,060,977,632 | |
| Frame allocation and argument moves · `9700409d6d` | 512,444,894,779 | 512,369,758,191 | −0.50% |
| Predecoded call arguments · `02437d15ce` | 512,050,679,788 | 512,001,736,941 | −0.07% |

The first change adapts the earlier call frame experiment from `a4237c8a2d` to the decoded interpreter. Size the frame once before copying the arguments. Keep scratch storage for overlapping tail moves and return immediate results directly outside debug builds. All 44 selected tests passed, including the five new tests.

The second change records the source slots for hot calls and self-tail calls. An erased argument gets a sentinel and the copy uses a boxed zero. A growing stack can move the caller's slots, so both source and target addresses are computed after reserving space. The 45 selected tests passed. Both versions matched all 96 control C files and all 96 control `.ilean` files.

### Sampling allocation sites

A stack profile lost 26.49% of samples and usually lacked the caller of generated code. To identify callers I used a separate instrumented copy of the ordinary stage 2 runtime. I recorded return addresses every 16,381 small constructor allocations and every 251 non-linear array copies, with counters local to each thread. Sampling starts at the 145th event. All 96 modules completed. These are approximate site frequencies. Fixed sampling intervals and short-lived threads can bias them. No timing or instruction totals from this instrumented runtime enter the comparisons.

| Tag | Object fields | Aligned bytes | Samples |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 16 | 23,078 |
| 1 | 1 | 16 | 15,514 |
| 5 | 2 | 32 | 10,269 |
| 0 | 2 | 24 | 10,097 |
| 1 | 2 | 24 | 3,883 |
| Other | | | 23,614 |

The five layouts cover 62,841 out of 86,455 samples (72.69%). The single largest identified caller was `lean_expr_mk_app` with 9,457 samples. Of 2,947,886 elements across 195,793 sampled array copies, 1,769,344 belonged to 32-element arrays. Callers with `PersistentHashMap` in their symbol accounted for 1,775,468 elements. These categories overlap.

### Release array elements in groups of four · `8e1bda36f5`

The runtime already copied arrays in groups of four when their size is a multiple of four. I tried the same loop structure for dropping elements, preserving their order on the deletion worklist. This avoids a remainder loop on the common 32-element nodes. The matched 96-module replays took 510,688,657,280 and 510,649,870,610 instructions, down 0.26% from the predecoded-call control. All 105 focused tests passed, including the new mixed-element array test, persistent copies and sticky reference counts. All 96 C and `.ilean` outputs matched.

### Constructor allocation and initialization

For these trials I used both interpreter improvements together with the ordinary self-hosted compiler including local option workers. The unmodified control and the candidates in this table all exclude the array-release change. The compiler and runtime in each candidate were built together. The control's 96 C and `.ilean` files agree with the earlier option trial.

| Ordinary stage 2 | Run 1 | Run 2 | Change from preceding mean |
| --- | ---: | ---: | ---: |
| Predecoded arguments with local option workers | 506,989,614,812 | 506,884,075,481 | |
| Five fixed constructor layouts · `d0d0dfe39f` | 504,857,732,167 | 504,886,517,259 | −0.41% |

The fixed-layout trial adapts `f23d8652b4`. The C emitter selects a dedicated allocator for the five frequent layouts. The page offset and the entire header become constants. The normal fallback still works without mimalloc and for ThreadSanitizer. All 34 selected tests passed, including repeated page refills and one heartbeat per allocation. Generated C changed in 26 modules and all 96 `.ilean` files matched.

### Fuse construction of expression applications

An experiment adapted from `95215f13c0` passed both children and the computed 64-bit metadata word directly to the allocator. It avoided saving three registers over the allocation call in `Expr.app`. The emitter required a single 64-bit scalar store at offset zero after the two object fields. All 35 focused tests passed. Both 96-module replays matched the preceding C and `.ilean` files, but the mean rose by 0.02% to 504,969,391,168.5 instructions. I dropped the change. The individual totals were 504,990,645,773 and 504,948,136,564.

### Static scalar results · `072bcf0f25`

I found 2,721 sequences where the generated C boxed zero, allocated a one-field constructor with tag zero, set the field and returned it. For example, an effectful function returning `IO Unit` may still allocate its constant success result after updating a reference. At this stage LCNF already knows which payloads are immediates. Use the same static layout as closed-term emission for a final constructor with a known immediate field. This leaves preceding effects intact and excludes allocations with any later mutation.

The stage 2 trial emitted 4,645 such static objects across 670 Lean modules. It used the expression application experiment as its control. The totals fell to 502,828,995,977 and 502,783,473,742, saving **0.43%** on the mean. Three C files changed and all 96 `.ilean` files matched.

The first version of the test omitted dependencies when asking for C code for a declaration. The resulting panic appeared on stderr with a zero exit status. The test harness caught it. I changed the test to pass the entire set returned by `collectUsedDecls`. All 50 selected stage 2 tests then passed.

### Shared copies · `d86354914f`

Increasing the shared-array copy group from four to eight reduced the two 96-module totals to 506,710,869,849 and 506,777,792,311 from 506,989,614,812 and 506,884,075,481. I repeated the comparison on 384 modules because the effect was small. The count fell from 1,841,890,107,032 to 1,841,195,371,051. Both comparisons saved about 0.038%. The 384 C files and 384 `.ilean` files matched. The 105 focused tests passed.

### Hot interpreter operations · `7f52fe52cf`

I instrumented the interpreter on a separate replay of 32 modules. Of 2,736 samples in the fallback for primitives, 467 involved substring comparison, 433 natural multiplication, 308 conversion to `USize` and 301 indexed array writes. Decoding these calls and the common machine-word masking and conversion operations reduced the 96-module totals to 510,148,735,813 and 510,062,995,910 from the grouped-release control's 510,688,657,280 and 510,649,870,610.

Releasing the previous element in an array update can run a finalizer, which can reenter the interpreter. Reloading the destination after that call protects against stack reallocation. This version took 510,002,768,646 instructions and passed 77 focused tests. All 96 C and `.ilean` files matched the control.

### Native scalar results · `3f86d3aabb`

In the same profile, 781 of 2,474 samples of boxed native calls were `Syntax.isOfKind`. Another 471 were the implementation of `Name.quickCmp`. Both take two objects and return a byte. Allow native calls with two object parameters and a byte or 32-bit result to use the unboxed function, invoking the correct C function type for the result. The restrictions for externs, renamed exports and calls through closures remain in place. The totals fell to 508,623,371,467 and 508,617,883,085 from the 510,002,768,646-instruction control. All 77 focused tests passed and the C and `.ilean` files matched.

### Decode literals and small boxes · `45bf3eb67d`

The interpreter can keep numeric literals in the decoded program, using the owning declaration to keep large naturals alive. It acquires a reference on each use of a heap literal. Small boxing operations and checks for sharing can also read the decoded source slot directly. This took 506,263,631,308 and 506,113,359,264 instructions on 96 modules, down 0.48% from the two native scalar runs. The 78 selected tests passed. All C and `.ilean` files matched.

### Copy join arguments together · `863600bcfb`

I sampled 36,471 instruction sequences in the decoded interpreter. The first two operations were consecutive moves in 1,642 samples and a move followed by a jump in 1,208. Store pairs of slot indices on the jump and iterate over the pairs in assignment order. This took 505,894,915,148 and 505,921,473,043 instructions on the same 96 modules, down 0.055% from the literal optimization. All 79 tests passed. Both sets of files matched.

### Initialize fields during allocation · `01827c31e0`

Move the stores into the specialized allocator for layouts with tag 0 or 1, one or two object fields and no scalar fields. This can keep the fields in argument registers while the allocator selects a page. The fallback for other allocators and ThreadSanitizer still initializes the fields separately. All 35 selected tests passed.

| Replay | Fixed layout | With field arguments |
| --- | ---: | ---: |
| 96, first | 504,857,732,167 | 504,671,274,141 |
| 96, second | 504,886,517,259 | 504,558,264,747 |
| 384 | 1,834,624,873,287 | 1,832,893,672,146 |

The larger sample saved 0.094%. Among its 384 modules, 124 generated C files changed and all `.ilean` files matched.

### Static byte results · `83ec16eb26`

Extend the static result optimization to a tag-zero constructor whose sole field is a boxed byte. A table of 256 immutable objects covers all bytes including Boolean results. The x86-64 lookup compiles to a shift, two address calculations and a return. In the stage 2 control with field initialization, static constant results and hot interpreter primitives, the totals were 499,801,225,625 and 499,535,218,844 instructions. Adding byte lookup reduced them to 499,110,331,120 and 498,931,136,777, a saving of 0.13%. The 55 selected tests passed, including all 256 values. Two generated C files changed and all 96 `.ilean` files matched.

### Dispatch consecutive projections together · `8b6bb48edd`

In 1,826 of the 36,471 sampled interpreter sequences, two projections occur together. In 1,118 there are at least three in a row. The decoded interpreter now evaluates consecutive projections in order without reloading its stack base. A later projection can read the result of an earlier one.

This yielded 505,920,257,743 and 505,697,688,169 instructions on 96 modules. The difference from the join change alone was small, so I checked 384 modules, where the total fell from 1,834,043,564,112 to 1,833,730,510,055 (−0.017%). All C and `.ilean` files matched and the 80 focused tests passed.

### Keep static returns through reset and reuse · `f78e2cbbee`

The reset pass can turn a fresh final result into an update on one path and a fallback allocation followed by a jump on the other. Neither path then has a final allocation that the C emitter can turn into a static result. I taught the pass to let these returns through. At this point in the pipeline the argument of a boxed byte is still a byte.

Across 1,508 generated C files under `Lean/`, constant returns rose from 4,645 to 10,156 and byte lookups from 913 to 1,894. Two runs took 498,193,162,795 and 498,278,841,955 instructions, down **0.157%** from the static byte control. Three C files changed and all 96 `.ilean` files matched. The release build and 57 tests passed after removing a redundant visibility modifier flagged by the build.

### Return unchanged constructors · `79da8cfcb9`

In a bind, the success type can change while the failure alternative returns the same error. Before erasure the types can prevent the simplifier from returning the original value. After erasure the alternative often reads all its fields and immediately rebuilds the same constructor in the same order. Return the discriminant directly when the tag, layout and complete ordered list of object fields match. Exclude constructors containing scalar data. This removes the reuse branch and its fallback allocation together.

The 1,508 Lean C files contained 96,793 negated exclusivity tests before this change and 57,219 after it. That is a large static difference. The execution profile gives a smaller gain because many eliminated branches deal with errors. The two measured totals were 497,653,709,302 and 497,825,208,681, down 0.100% from the static reuse variant. Five generated C files changed and all 96 `.ilean` files matched. All 61 focused tests passed, including cases with changed tags, repeated fields and swapped fields.

### Combined candidate for the next clean build

I pinned `79da8cfcb93c7d59ad1b56e83ccf690722a5df92` for the next combined measurement. The interpreter and C emission experiments above used separate controls. Their percentages cannot be added to infer a clean build result. The ordinary and profile-guided builds both use the same snapshot of the new stage 1 compiler.

The combined ordinary release at `79da8cfcb9` took 493,861,567,567 and 493,922,655,798 user instructions on the 96 modules, **3.24% below** the two ordinary `7f35408e04` totals of 510,447,154,393 and 510,450,956,094. The 96 `.ilean` files matched and 26 generated C files differed.

### Eliminate successful IO wrappers · `2a7389835b`

After erasure, an IO call that cannot fail can still heap-allocate its single result field. Sometimes the caller no longer tests the tag but still increments the payload and drops the wrapper. I added a private entry point for functions where all normal exits construct a fresh `EST.Out.ok` or tail-call themselves. It returns the owned payload. A local caller uses the entry point only if it immediately takes that field and drops the parent. The normal entry point remains available for escaping results and indirect callers.

The C under `Lean/` has 2,608 calls to 1,345 such workers. Compared with the unchanged-constructor experiment, the totals fell from 497,653,709,302 and 497,825,208,681 to 494,423,939,543 and 494,856,091,770 (−0.62%). The comparison uses the interpreter from `7f52fe52cf` on both sides. It is separate from the combined `79da8cfcb9` build. All 64 focused tests passed and all 96 `.ilean` files matched. Four C files differed.

### Skip unchanged tail arguments · `341dfeda33`

In interpreted tail calls an argument often stays in its current slot. Record just the changed moves when no destination overwrites a source needed by a later move. Keep the temporary frame for overlaps, including cycles. This preserves the calling convention for existing modules.

The 96-module results were 505,611,401,614 and 505,839,594,885 user instructions. The previous two counts were 505,920,257,743 and 505,697,688,169. To distinguish this small gain from run-to-run variation, I compared 384 modules. The total fell from 1,833,730,510,055 to 1,832,193,394,438 (−0.084%). The C and `.ilean` files matched on both samples. All 81 selected tests passed.

### Fuse expression application allocation and metadata · `79b7830227`

The earlier allocator that took a computed metadata argument did not help. Computing the metadata inside the allocator lets it keep just the two expression pointers live across allocation. The emitter checks the full body of the computed field implementation in impure LCNF, including operand order, scalar layout and the final return. The runtime and kernel now use the same inline calculation. In the generated `Lean/Expr.c`, `l_Lean_Expr_app___override` directly returns `lean_mk_expr_app(fn, arg)`.

The ordinary stage 2 experiment based on `79da8cfcb9` took 492,397,408,962 and 492,467,950,999 instructions for 96 modules, down **0.30%**. All 73 focused tests passed. The 96 Mathlib C and `.ilean` files were identical. The change is to the C used to build Lean itself.

### Projection types and direct IO calls across imports

A polymorphic field must accept both pointers and tagged values. At some projection sites the instantiated field type lets the compiler specialize the RC operation. The initial implementation passed 475 selected tests but panicked during the bootstrap of `Lean.Fmt.Core.Basic`. I reduced the failure to a polymorphic tree with a computed field and derived `Repr`. Synthesized case fields can still contain loose type variables. Keeping the original layout for unresolved types fixed both reproductions. Native execution, interpreted execution and the 475 tests passed after the change.

For cross-module IO calls I tested recording a certificate for public definitions that always return fresh success values. The caller keeps its ordinary call when the certificate is absent. A producer and a separate consumer exercised direct calls, closures and failure propagation. All 61 selected tests passed. The cross-module experiment still needs a matched stage 2 comparison.

With the guard for unresolved types, the projection change (`ffa251bfe3`) took 490,863,241,015 and 490,750,434,359 instructions for the 96 modules, **0.33% less** than the expression allocation experiment. All 96 `.ilean` files matched and seven C files differed. The two last experiments here use the ordinary release without either direct IO payloads or changed-slot-only tail calls.

### Put join bodies after their continuations · `8fa016656e`

A join declaration used to execute an unconditional jump over its body, even on paths that never reached the join. Decode the continuation first and link the incoming jumps using their destination fields until the target is known. The interpreter still executes jumps that actually enter the join with their argument moves. The test exercises three nested join points and different incoming branches.

The 96-module totals were 505,240,167,024 and 505,359,645,148 instructions, down 0.084% from the changed-slot tail-call variant. On 384 modules the total fell from 1,832,193,394,438 to 1,831,361,861,283 (−0.045%). C and `.ilean` outputs matched at both sample sizes. All 82 selected tests passed.

### Full ordinary build at `79da8cfcb9`

The new ordinary stage 2 compiler built Mathlib from scratch in **42,475,294,986,279 user instructions**, saving 1,502,182,649,004 (3.42%) over the 43.977T ordinary build at `7f35408e04` and 5,434,235,525,237 (11.34%) over the stock self-hosted compiler. Including kernel work, `perf` counted 51,994,881,711,945 instructions. Lake completed all 18,477 jobs. I checked all 8,797 Mathlib modules and 430 dependencies for a single successful build with the expected compiler. There were no warnings or errors. All 8,797 Mathlib `.ilean` hashes matched the previous ordinary build. The C hashes differed for 2,903 modules and all IR and IR signature hashes differed.

The profile-guided stage 2 build at the same commit used the same stage 1 snapshot. The generated C for Lean was compiled with the profile trained on the 14 Lean repository files listed above. The 96-module totals were 433,581,611,879 and 433,698,368,780, down 2.95% from 446,798,121,917 and 446,807,746,868 with the previous tuned compiler. All 96 `.ilean` files matched and 26 C files changed.

### Matched control for the next experiments

I combined direct local IO payloads, changed-slot tail calls, expression application allocation and projection specialization on top of `79da8cfcb9`. The stage 1 snapshot uses `341dfeda33` plus the two compiler patches now in `79b7830227` and `ffa251bfe3`. This excludes the interpreter join layout change. The ordinary self-hosted compiler took 487,229,634,053 and 487,136,804,855 instructions for 96 modules. The mean is 1.36% below the ordinary `79da8cfcb9` build. All 96 `.ilean` files matched, and seven C files differed.

### Full tuned build at `79da8cfcb9`

The fresh build started with zero `.olean` files. It used **37,276,464,452,382 user instructions**, saving 1,224,729,489,121 (3.18%) over the previous tuned compiler. The grouped `perf stat` counter including kernel work recorded 45,924,469,353,207 instructions. All 8,797 Mathlib `.ilean` hashes also matched the prior tuned build. The ordinary and tuned stage 2 builds both used the compiler snapshot from the same stage 1 build. Neither includes the later direct IO, expression application or projection changes.

### Reject the cross-module success worker

The ordinary 96-module counts rose to 487,297,538,216 and 487,264,839,330 from the matched control above. On 384 modules the total rose from 1,768,876,515,941 to 1,769,155,383,803 (+0.016%). Both sample sizes produced identical C and `.ilean` files. This extension to the local success worker did not earn its cost. I kept the local version.

### Dispatch a comparison together with its branch · `84002a847a`

The interpreter sample contained 602 beginnings of a sequence with a machine-word equality check. All 602 were immediately followed by a branch. Store the result, then execute a following scalar branch using its actual operand. This also handles a branch on a different slot and a later use of the comparison result.

The two 96-module totals fell to 505,001,450,107 and 504,953,385,566 from the interpreter join layout trial (−0.064%). On 384 modules the count fell from 1,831,361,861,283 to 1,829,604,717,300 (−0.096%). All 83 selected tests passed. All C and `.ilean` files matched on both samples.

### Array ownership at joins · `950c6b7539`

The C for `PersistentHashMap.insertAux` made a shared array exclusive, transferred ownership of an entry while clearing its slot, then checked the array's reference count again when writing the replacement. The last write occurred in a join reached by every branch. The emitter now intersects the facts about captured arrays at incoming jumps. A borrowed call that can retain the array invalidates the fact even if only one branch makes the call.

All 110 selected tests passed. Against the matched control for the next experiments, the two 96-module counts fell to 486,760,536,913 and 486,739,049,699 (−0.089%). On 384 modules the count fell from 1,768,876,515,941 to 1,768,605,049,791 (−0.015%). All `.ilean` files matched. Two C files differed in the smaller sample and six in the larger one.

### Heartbeat regressions in the full suite

The tuned `79da8cfcb9` build passed 5,419 tests including `verif`. The three failures were reproducible. In `elab/3554.lean`, recursion depth ran out before a 100-heartbeat budget. At 50, the timeout and the separate recursion-depth test behaved as expected on six builds. I adjusted only the timeout test in `3a6202d3f7`. The ordinary stage 2 run passed all 11 heartbeat tests selected for that check.

Both Verso custom renderer tests exposed a different problem. A renderer that checked its budget 100 million times reached its final return. A smaller loop of 4,096 calls to `Core.checkSystem` consumed a total of one heartbeat on both ordinary and tuned stage 2. The C for the success path now returns a static object, so checks alone no longer allocate. I am testing a combined read and increment when a heartbeat budget is active. The renderer tests and their budgets remain unchanged. The full 37.28T measurement predates this fix.

### Keep the allocation size class during deletion · `5d7050475d`

The 64-bit deletion worklist overwrites the size field of a queued constructor with the next pointer. The low bit is free because every link points to an aligned object or is null. Save the answer to the small-page size check there and mask it out when reading the next pointer. This lets the runtime use the small-object free function for eligible queued constructors as well as roots.

With the same generated C and interpreter, the baseline took 507,319,921,611 and 507,307,930,152 instructions. The new version took 507,047,122,650 and 506,979,618,627 (−0.059%). On 384 modules the total fell from 1,842,514,465,429 to 1,841,521,199,323 (−0.054%). All C and `.ilean` files matched. All 112 selected tests passed.

### Skip the decrement on a cleared slot · `ce24ad072e`

During an array update, replacing a scalar placeholder cannot drop a reference. Remember the index of the read-and-clear operation and require the same index, the same indexing primitive and a proof of continued exclusivity at the replacement. A different index or a replacement of a non-scalar still requires the decrement.

The comparison includes `950c6b7539` on both sides. The 96-module counts rose to 486,849,062,288 and 486,754,059,521 (+0.011%). The larger samples both improved. On seed 40, 384 modules fell from 1,768,605,049,791 to 1,767,749,997,735 (−0.048%). On seed 41, 384 modules fell from 1,707,340,350,221 to 1,706,459,378,190 (−0.052%). All `.ilean` files matched. One, two and six C files changed respectively. All 111 selected tests passed.

### Charge explicit checks · `67fd56aa31`

When a heartbeat budget is active, read the old count for the comparison and increment the counter in the same runtime operation. The 4,096-check loop, both unchanged renderer tests and `3554.lean` passed. The stage 2 build based on `79da8cfcb9` with the heartbeat changes passed all 522 selected tests including verification. With the new check the 96-module totals were 493,761,484,624 and 493,556,375,489 versus 493,861,567,567 and 493,922,655,798. All C and `.ilean` files matched.

### Borrow contexts in definitional equality · `d5e8a2c903`

The recursive implementation updates the core context when it increases recursion depth. It can borrow the meta context and both state references. I gave this path an explicit calling convention, retained opacity in Lean and preserved the consuming C entry point. The regression test checks both compiled signatures and runs successful and failed comparisons under a changed transparency setting.

Against the matched 487.18B control, two 96-module runs used 486,514,625,526 and 486,391,729,428 instructions (−0.15%). On 384 modules the total fell from 1,768,876,515,941 to 1,767,267,232,184 (−0.091%). All C and `.ilean` files matched. All 89 selected tests passed.

### Transfer payloads from fallible IO calls · `8ea4144d29`

An immediate match on an IO result can avoid allocating the success constructor even if a function sometimes fails. A local worker returns either the owned payload or the complete error object. A forwarded result is unpacked only on success. Calls whose result escapes still use the ordinary entry point. In the generated Lean C I found 2,081 calls to 1,325 workers.

The two 96-module counts were 486,697,558,871 and 486,767,241,437 (−0.093%). On 384 modules the total fell from 1,768,876,515,941 to 1,767,946,768,346 (−0.053%). All `.ilean` files matched. Two and eight C files changed respectively. The 63 focused tests and all 539 tests selected for the combined stage 1 compiler passed. I started ordinary and profile-guided stage 2 builds at this commit for the next full comparison.

### Private borrowed workers across imports · `3787f55b61`

I tried letting a projection worker return a persistent default or call another certified projection worker. Both trials passed the focused stage 1 tests, then failed when compiling `Lean.Elab.BuiltinTerm` at stage 2. Specializing `elabSetOption` exposed a call to a private helper, `ctorType?`. Its declaration was exported for compilation, but the borrowed worker was missing from the imported module's executable interface.

A two-module test reproduced the same error with an ordinary projection loop at `8ea4144d29`. The compiler now checks for a visible impure signature as well as the borrowed-result certificate before choosing a worker. The reproduction emits a call to the ordinary function. All 540 selected tests passed. The stage 2 compiler passed all 72 focused tests. Its 96 C and `.ilean` files matched those at `8ea4144d29`.

### Expression replacement cache · `1abdc664a4`

Abstraction and substitution remember shared subterms by expression address and binder depth. Combining these before a single multiplication saved work on lookups, insertions and table growth. A hit still requires an exact match on both fields. The test checks sharing and the result at 192 different depths.

I used the same ordinary stage 2 control as for the deletion size flag. The two 96-module counts fell from 507,319,921,611 and 507,307,930,152 to 505,290,482,140 and 505,400,133,775 (−0.39%). On 384 modules, 1,842,514,465,429 fell to 1,837,458,615,731 (−0.27%). C and `.ilean` outputs matched throughout. All 125 selected tests passed.

Using the upper 32 bits of the same product instead gave 505,409,028,469 and 505,627,563,316. Keeping a second multiplication for the offset gave 505,888,384,115 and 505,708,885,485. Bounding the first linear search with a compile-time constant cost an extra 0.31%. Using a stack-allocated hash table immediately cost 0.54%. I kept the existing small array.

### More trials on the ordinary stage 2 compiler

* The interpreter can dispatch the projections following either arm of a tag test directly. All 84 selected tests passed. The 96-module counts fell to 504,647,830,254 and 504,808,375,111. On 384 modules they went from 1,829,604,717,300 to 1,829,665,807,104 (+0.003%). I left the extra dispatch logic out.
* I tried returning a marker for an unchanged child during expression replacement, acquiring its reference only when rebuilding a parent. This passed 126 tests. With tag dispatch held constant, the two 96-module counts rose to 506,041,829,873 and 506,156,298,871 (+0.27%). I rejected the change.
* On the matched 487.18B control, eight spare constructors per aligned size raised the counts to 490,030,628,012 and 490,046,594,634 (+0.59%). A single spare per size did better, as detailed below.
* I tried three orders of the decrement and zero tests in the deletion worklist. Against 507,047,122,650 and 506,979,618,627, subtracting first took 508,865,420,623 and 508,915,162,563. Testing for one first took 508,281,702,337 and 508,616,386,700. Testing for single-threaded objects before testing for one took 509,398,639,550 and 509,334,300,805. I left the order unchanged.

### Clean comparison at `8ea4144d29`

Both stage 2 compilers used the same stage 1 snapshot. The ordinary release used 485,042,756,772 and 485,021,668,937 instructions on 96 modules. Profile feedback with ThinLTO gave 423,192,511,373 and 423,103,198,038. Training used the same 14 files from Init, Std and Lean. LLVM reported a profile mismatch for the separate `main` functions of Leanc, LeanChecker, LeanIR, LakeMain and LeanExport when linking the tools.

The complete tuned build saved **846,390,629,029 instructions (2.27%)** over `79da8cfcb9`. Across those revisions all 8,797 Mathlib `.ilean` hashes matched. 901 C files changed and all IR and IR signature hashes changed. The total including kernel instructions increased by 1.79T. The change in user-space instructions was consistent with the 2.42% reduction on 96 modules. The three timeout failures at `79da8cfcb9` are discussed above.

Sampling the tuned compiler at one event per three million user instructions yielded 134,335 samples. The deletion worklist accounted for 8.18%, the interpreter loop 3.38%, the main definitional equality routine 2.64%, the cold decrement path 2.06% and array copying 1.92%. Inlining changes attribution, particularly for the small-object allocator.

### Single-variable abstraction · `d7cc42ab73`

When abstracting one free variable, skip other free variables with a different hash before the shared-expression cache lookup. A pointer comparison handles an exact hit. Separate objects with the same name also match.

The 96-module control used 505,001,450,107 and 504,953,385,566 instructions. The change used 503,835,666,653 and 504,160,896,142 (−0.19%). On 384 modules the count fell from 1,829,604,717,300 to 1,826,706,801,088 (−0.16%). All 127 selected tests passed. C and `.ilean` outputs matched on both samples.

### Singleton universe substitutions · `940bc426c8`

When a constant has one universe argument, substitute it directly. Return the original list if the level did not change and transfer the new level directly to a fresh list cell otherwise. This avoids a temporary buffer.

Against the same control as single-variable abstraction, the counts were 504,756,857,165 and 504,498,901,825 (−0.069%). On 384 modules the count was 1,828,664,559,892 (−0.051%). C and `.ilean` outputs matched. All 127 selected tests passed.

### Reusing small constructors · `f29f4491db`

A registered runtime thread can keep one spare per aligned constructor size up to 32 bytes. This only applies when the fields have already been released or moved and the header still records the size. The allocator initializes all header fields, still charges the heartbeat, and clears padding. The thread finalizer releases any remaining spares. The cache is inactive under allocator tracking.

Against 487,229,634,053 and 487,136,804,855 with the ordinary stage 2 compiler, this used 486,928,188,424 and 486,459,611,096 (−0.10%). On 384 modules the count fell from 1,768,876,515,941 to 1,765,946,287,611 (−0.17%). C and `.ilean` outputs matched on both samples. All 53 selected tests passed, including repeated thread initialization and finalization, different field layouts of the same aligned size, and heartbeat accounting.

### Mixed-field transfer trial

With `3787f55b61` as the control, I tried moving loads of scalar fields ahead of the ownership transfer of an object's pointer fields. This covers the context used by definitional equality. The 96-module counts were 484,735,829,468 and 485,048,364,583 against 484,918,156,215 and 484,854,244,708. On 384 modules, 1,761,237,762,880 rose to 1,761,477,622,513 (+0.014%). All 542 selected tests passed and the larger sample had identical C and `.ilean` outputs. I left this out.

### Delay field increments past a branch · `f8680e5c81`

In `isExprDefEqAuxImpl`, constructing the context for the next recursion depth acquired three extra references. The common path with tracing off immediately released them. The fresh constructor already owns the references needed to keep its fields alive. I moved the extra increments past the branch and cancelled them against matching drops at branch entry.

This runs in impure LCNF in `CoalesceRC`. It accepts single increments of the fields of a fresh constructor and scalar writes to that constructor before a two-way branch. A call, an exclusivity test or a release between construction and the branch prevents the transformation. Tests check aliased arrays, a partially retained set of fields, both branches and a call that must block the optimization.

A scan for this pattern in the first branches of generated Lean C went from 17 matching pairs to one. On 96 modules the counts fell from 484,918,156,215 and 484,854,244,708 to 484,524,925,659 and 484,613,418,483 (−0.065%). On 384 modules they fell from 1,761,237,762,880 to 1,760,704,607,045 (−0.030%). Two and three C files changed respectively. Every `.ilean` matched. All 542 selected tests passed in isolation. The combined stage 1 build through this commit passed 632 tests, including runtime verification.

### Follow-up on borrowed workers

With the visibility fix in place, projection workers with scalar or persistent defaults built successfully. They took 485,022,837,033 and 484,987,334,335 instructions on 96 modules. Allowing calls to other certified projection workers as well took 485,148,150,262 and 485,154,708,047. Both results slightly exceeded the 484.89B average of the control. Neither extension is included.

### Profile feedback for file-local functions

The earlier LLVM recipe trained in one checkout and optimized in another. LLVM includes the absolute source path in local function names. This affected 48,677 entries in the profile of `8ea4144d29`, including the deletion worklist with a maximum block count of 133,739,587. I changed only the checkout prefix in the profile, leaving the counts and the 14 training inputs unchanged. The recipe above now includes this step. For the earlier numbers use `train.profdata` directly.

On 96 modules this took 418,971,680,815 and 418,731,188,497 instructions (−1.02%). The full build used 36,109,835,491,854 user instructions, saving 320,238,331,499 (0.879%) versus the original profile. All 18,477 jobs completed. I checked the stage 2 path, compiler revision and module counts. C, IR, IR signature and `.ilean` hashes all matched the earlier tuned build on all 8,797 Mathlib modules. The five LLVM warnings for unrelated `main` functions were unchanged.

### Constructor padding on 32-bit targets · `c98f3e6f28`

On 32-bit targets the final eight-byte allocation unit may include a four-byte object pointer. Zeroing the entire unit after initializing a one-field constructor could overwrite its payload. The helper now clears only the machine words containing padding. A freestanding i386 test of the helper failed on the original version and passed with the fix. The native C allocator test also passed. The i386 check covers the layout calculation in isolation. I have not built a complete 32-bit compiler.

### Pack only the deletion link · `506ab60771`

The 64-bit deletion queue stores the next pointer in the low six bytes of a header. Storing those six bytes directly leaves the tag and field count intact. The low bit still distinguishes large allocations under mimalloc. The 32-bit path stays the same. The 66 selected tests passed, including finalizer order for deep and wide graphs with shared children.

| Worklist link | 96 modules, run 1 | Run 2 | 384 modules |
| --- | ---: | ---: | ---: |
| Original with size flag | 507,047,122,650 | 506,979,618,627 | 1,841,521,199,323 |
| Add the flag to the packed header | 506,181,895,180 | 506,250,385,791 | 1,839,320,166,050 |
| Write six bytes | 506,187,274,314 | 505,906,901,029 | 1,837,794,420,429 |

The six-byte store saved 0.20% on the larger sample. Both versions matched the original C and `.ilean` files on both samples. A version that masked the old header before replacing the link took 508,120,659,720 and 508,054,827,974 instructions. These are instruction counts. The measurements do not address the latency of reading a word after partial stores.

### Further compiler experiments

The ordinary stage 2 control through `f8680e5c81` used 481,374,535,746 and 481,504,615,933 instructions, or 1,752,027,213,023 on 384 modules. The next trials use this control. Some include the 32-bit padding correction, which leaves the native offsets unchanged.

| Trial on 96 modules | Run 1 | Run 2 | Different C files | Tests passed |
| --- | ---: | ---: | ---: | ---: |
| Allow unrelated drops between a call and a direct payload transfer | 481,619,656,122 | 481,828,311,582 | 2 | 634 |
| Initialize the four most common three-field layouts in the allocator | 481,693,712,422 | 481,341,445,809 | 19 | 633 |
| Borrow constructor arguments when an alternative immediately returns a scalar | 481,713,281,179 | 481,731,358,506 | 1 | 634 |

Every `.ilean` matched. None of these trials reduced the mean. The borrowing rule still enforced ownership for array updates, resets and tail calls. A separate equality shortcut for comparisons with a scalar natural number passed 94 tests but only reduced the 384-module count from 1,761,237,762,880 to 1,761,117,729,393 (0.007%). I omitted all four changes.

### Array and interpreter samples

* I sampled calls to copy a nonexclusive array, counting slots by representation and caller. Of 2,280,481 slots in 139,341 sampled nonpersistent arrays, 1,484,224 (65.1%) belonged to 32-slot arrays. Frequent callers included persistent hash map insertions for metavariable assignments and new local declarations. Copying all 32 pointers with `memcpy` before incrementing them took 486,791,654,882 and 486,983,882,467 instructions against 486,928,188,424 and 486,459,611,096. The 92 selected tests passed. I kept the existing interleaved copies and increments.
* Dispatching consecutive increments or decrements together in the IR interpreter took 505,543,943,339 and 505,295,897,433 on 96 modules against 505,001,450,107 and 504,953,385,566. All 86 selected tests passed. Combining a literal, a machine-word addition and a tail call took 504,945,720,068 and 504,664,500,723 and passed 85 tests. The 384-module change was only 1,829,604,717,300 to 1,829,549,948,640 (0.003%). I left both changes out.

### Use the cached module index directly · `11151cc92e`

The imported constant cache returns an index plus one, reserving zero for a miss. The kernel and public environment accessors convert this to an `Option Nat`. Inlining both accessors lets the caller branch on the encoded index and avoids an allocation. In a sample of 31,212 one-field tag-one allocations, 2,230 came from `getReducibilityStatusCore`. The new test checks that a module presence test compiles without constructing the optional value. It covers imported and local declarations, generated-looking names and both visibility modes.

All 11 selected tests passed. The 96-module counts fell to 480,806,287,379 and 480,942,260,741 (−0.12%) against the control through `f8680e5c81`. On 384 modules the count fell to 1,750,689,352,090 (−0.076%). All `.ilean` files matched and one and two C files changed respectively.

### Transferring fields at nonzero offsets

There were 3,287 sites in the generated C for Lean where the program projected a field at a nonzero index, incremented it and released a parent with at most five object fields. I extended the emitter to transfer consecutive fields starting at any index and drop the rest in order. It passed 632 tests. On 96 modules this took 481,868,645,803 and 482,069,482,903, above the same control. Four C files changed and all `.ilean` files matched. I left out the extension.

### ThinLTO import limit

I kept the compiler, training data and profile remapping from the 36.11T build and increased LLVM's function import instruction limit to 300. The 96-module counts were 417,933,568,931 and 417,972,524,360 (−0.21%). The clean build saved 72,262,167,210 user instructions (0.20%). The total including the kernel rose by 860,065,219,489. All 18,477 jobs completed and the output hashes for C, IR, IR signatures and `.ilean` files matched across all 8,797 Mathlib modules. The five LLVM profile warnings about separate `main` functions were unchanged. To reproduce the previous build, omit `,-mllvm,-import-instr-limit=1000` from the recipe.

I then raised the limit to 1,000 on the same source at `8ea4144d29`, with 12 parallel link jobs. The 96-module counts fell to 417,500,228,314 and 417,377,191,967. The clean build saved another 37,293,384,459 user instructions (0.103%). Total instructions including the kernel rose by 1,507,717,645,532. All 5,440 tests passed. All 18,477 jobs completed and C, IR, IR signature and `.ilean` hashes matched the build at 300. Use `-import-instr-limit=300` and 14 link jobs to reproduce the 35.676T measurement at `11151cc92e`.

### Decode arguments for native binary calls · `ff7f73c3cc`

For an interpreted call to a native function with two object arguments, save both stack indices during decoding. The fast path keeps the usual call frame and dispatches on the declared result type. It applies only to direct calls with both arguments present and leaves specialized primitives alone.

All 87 selected tests passed. The matched 96-module replays fell from 505,001,450,107 and 504,953,385,566 to 504,582,285,373 and 504,693,253,827. On 384 modules the count fell from 1,829,604,717,300 to 1,827,325,329,268 (−0.125%). Every C and `.ilean` file matched on both samples.

### Transferring one field from a pair

When the emitter knows the index of a projected field but lacks the layout of the parent, it can check for a two-field object at runtime. I tested transferring the live field and releasing the other one. A test returning the field twice in a pair initially triggered reset and reuse, so the final test passed it twice to a separate non-inlined function. All 633 selected tests passed. The 96-module counts rose to 482,313,019,119 and 482,193,184,880 (+0.17% against the control through `f8680e5c81`). Twenty-one C files changed and every `.ilean` file matched. I left this out.

### Converting options in C++

Both experiments constructed the C++ payload in place. The first also transferred it out of a unique Lean wrapper. The second kept the ordinary release path. A C++ test covered scalar and object payloads, absent values, borrowed reads and owned reads of both unique and shared wrappers. Each variant eliminated all 384 C++ wrapper copies in that test and passed 39 selected tests.

| Conversion | 96 modules, run 1 | Run 2 | 384 modules |
| --- | ---: | ---: | ---: |
| Control | 486,928,188,424 | 486,459,611,096 | 1,765,946,287,611 |
| In place and transfer | 486,708,230,893 | 486,548,355,760 | 1,766,575,106,706 |
| In place only | 485,970,264,989 | 485,972,990,127 | 1,766,583,291,389 |

The larger replay reversed the apparent improvement for the second variant. Both were 0.036% above the control. I left both out.

### Matched stock build with remapped profile paths

I applied only the build flag plumbing to `9268a9d916` and remapped 47,649 local function paths in its profile. The clean build fell from 42,599,075,786,612 to 41,993,690,091,815 user instructions (−1.42%). All 18,477 jobs completed with no errors or warnings in the Mathlib build. All 8,797 Mathlib modules and 430 dependency modules were built once using the expected compiler. Every Mathlib C, IR, IR signature and `.ilean` hash matched the earlier tuned stock build. Both stock runs used the default ThinLTO import limit.

### Independent projections during reference reads

I counted 1,025 sequences in Lean's generated C with two projections between the reference read and the increment of a field. The first projection can read a different object. Allowing such projections in the emitter's borrowed-read pattern passed 634 selected tests. The ordinary stage 2 control through `11151cc92e` used 479,392,479,301 and 479,597,667,108 instructions on 96 modules. With the extended pattern it used 479,595,181,050 and 479,684,666,696 (+0.03%). Four C files changed. All `.ilean` files matched. I left this out.

### Inlining module extension lookups

I tried inlining `PersistentEnvExtension.getModuleEntries` so a caller could borrow the imported array while reading it. All 12 focused tests passed. Replaying modules against older imports crashed the IR interpreter, including in `Mathlib.Algebra.Star.Module`. GDB showed an attempted reference count update at a code address. I discarded the replay. Rebuilding that module, `Mathlib.Algebra.Group.Subgroup.Order` and `Mathlib.Data.List.NatAntidiagonal` with fresh imports succeeded (2,316 jobs). This narrows the failure to the mixed build for those examples. On this fresh build the candidate used 2,819,855,698,644 instructions against 2,819,222,635,000 for the control (+0.022%). I left it out.

### Specialize universe parameter substitution · `47ef1d7bca`

`Level.substParams` requested specialization, but its recursive helper still took a closure. Specializing the helper too lets `Level.instantiateParams` call it directly without building the closure over two lists. The original sharing test incorrectly assumed that `imax t t` keeps its outer node. The control also simplifies it to `t`. The corrected test checks this simplification separately from pointer identity on unchanged levels. All 56 selected tests passed.

The 96-module samples were 479,341,708,976 and 483,098,841,349. They varied more than the signal. The 384-module count dropped from 1,752,027,213,023 to 1,745,454,904,652 (−0.375%). Both samples produced identical C and `.ilean` files.

### Reuse imported constant entries in kernel lookups · `b5c2ed7883`

The imported constant cache already holds an optional pair of the declaration and module index. The kernel used to get the first component in another optional value. A private export returns the existing entry for imports. It wraps local declarations separately, since the kernel does not use their index. The existing exported lookup still works.

All 41 selected tests passed. The counts on 96 modules were 480,556,667,650 and 481,640,700,183. On 384 modules they fell from 1,752,027,213,023 to 1,749,206,475,139 (−0.161%). All C and `.ilean` files matched.

### Alternating universe lists · `e3acafec6b`

An expression can use two different lists of universe parameters repeatedly. A traversal now remembers two substitutions. Both keys are borrowed from the input and both results remain live in the output. The regression test checks pointer sharing across distinct constants, substitutions with different arguments across calls and the case of a missing parameter.

All 55 selected tests passed. The comparison used the compiler with `ff7f73c3cc` on its original test base, before the singleton-list fast path. On 96 modules the counts fell from 504,582,285,373 and 504,693,253,827 to 504,007,569,097 and 504,071,778,913. On 384 modules the count fell from 1,827,325,329,268 to 1,824,920,879,315 (−0.132%). All C and `.ilean` files matched. The integrated version keeps the singleton fast path.

### Buffering the deletion worklist

In 40,492 sampled worklist pops, 9,837 left an empty queue and 14,221 left at least ten more entries. I tried storing 64 pending pointers on the stack, spilling to links within dead objects if that filled. I extended the finalizer-order check to cover queue lengths 31 through 257. All 53 selected tests passed, but the counts rose from 506,181,895,180 and 506,250,385,791 to 510,185,411,936 and 510,245,536,672 (+0.79%). I left the existing linked representation in place.

### Clean builds at `11151cc92e`

Both builds completed all 18,477 jobs. Each built 8,797 Mathlib modules and 430 dependencies exactly once with the expected stage 2 compiler. I checked all Mathlib trace hashes. The ordinary and tuned builds agreed on C, IR, IR signatures and `.ilean`. Relative to the earlier ordinary compiler at `8ea4144d29`, the ordinary compiler changed 82 C files and all IR and IR signature hashes. All `.ilean` hashes agreed.

The ordinary release used 41,376,409,065,431 user instructions (−0.85% from `8ea4144d29`). The tuned build used 35,676,250,689,614 (−1.00%). The tuned kernel-inclusive count increased by 322,857,027,429. The same set of 14 training modules and remapped profile paths were used with a ThinLTO import limit of 300. The tuned 96-module replays used 412,813,099,198 and 412,716,108,950 user instructions. The corresponding ordinary samples used 479,392,479,301 and 479,597,667,108. The ordinary 384-module control used 1,745,383,688,138.

### Transfer the last read of a reference · `10088a7a38`

The C emitter can move the existing value from an exclusive reference cell when the very next operation releases that cell. The shared path still synchronizes with writers and takes its own reference. I found 679 such reads in generated Lean C. All 637 selected tests passed, including the new concurrency and code generation tests.

On the ordinary control at `11151cc92e` this took 478,927,863,248 and 478,956,306,415 instructions. The larger sample fell to 1,743,064,316,746 (−0.133%). One and three C files changed respectively and every `.ilean` file matched.

### Further trials on array and option code

* I propagated exclusive ownership to join parameters by intersecting the incoming jumps. The test loop generated two exclusive pushes. All 636 selected tests passed. The two samples were 479,480,467,575 and 479,526,334,447. On 384 modules the total rose to 1,745,786,132,819 (+0.023%). One C file changed in each sample and every `.ilean` matched. I left the change out.
* An automatic specialization rule targeted small recursive workers with an unchanged callback returning an option. It preserved explicit `@[nospecialize]` and did not specialize a changing callback. It passed 660 tests and used 477,886,937,060 and 477,940,727,601 instructions. Across 2,884 generated C files the only reduction in closure allocations was in `Lean/Level.c`. I kept the targeted change in `47ef1d7bca`.
* When copying shared arrays I tried testing eight tag bits together to skip taking references to whole blocks of scalars. All 98 selected tests passed. The counts rose from 486,928,188,424 and 486,459,611,096 to 487,456,356,718 and 487,467,326,465 (+0.16%). I kept the individual tag tests.

### Read small scalar references atomically · `bd021ff45d`

When a reference read is immediately unboxed as an 8-bit or 16-bit value, the cell holds a tagged scalar. A single atomic load suffices even for shared references. An empty slot still requires the normal synchronized read. The compiler emitted eight such calls in five C files, including `Init/System/CancelToken.c`. All 685 selected tests passed.

Five million reads of a shared cancellation flag in the same executable took 247,855,860 user instructions with the original library and 162,875,441 with the new library (−34.3%). On the ordinary stage 2 control at `11151cc92e`, the two 96-module measurements were 479,470,451,718 and 479,315,364,271. The 384-module sample fell from 1,745,383,688,138 to 1,744,559,287,849 (−0.047%). All C and `.ilean` files matched.

A separate trial dynamically tested the value of any shared reference before the ordinary exchange. The loop went from 247,859,073 to 222,852,916. All 27 tests passed. On an earlier test build, the 96-module counts went from 506,181,895,180 and 506,250,385,791 to 505,953,196,493 and 505,932,192,752. On 384 modules they fell from 1,839,320,166,050 to 1,838,321,914,861 (−0.054%). I left this overlapping change out.

The kernel also read the cancellation flag through a plain pointer while another thread could update the same field. `7c5b7c3e77` uses the atomic scalar helper there as well. All 35 selected tests passed including concurrent writes to an already set token. This fix came after the stage 1 snapshot at `05d5ad3e1a`.

### Grow the expression replacement cache less often · `c2e75447ee`

The first eight entries stay on the stack. When spilling to the heap, start with 128 slots and quadruple capacity below 4,096 slots, then double it. On the test machine the first heap table grew from 768 bytes to 3 KiB. This uses more space in small traversals that spill and copies fewer entries in large traversals. The comparison used the interpreter with direct native calls and the two-entry cache of universe lists on the same earlier base. All 128 selected tests passed.

| Table growth | 96 modules, first run | Second run | 384 modules |
| --- | ---: | ---: | ---: |
| 32 slots initially | 501,976,509,879 | 502,018,215,084 | 1,821,718,595,192 |
| 64 slots, double | 501,865,985,407 | 501,786,312,398 | |
| 256 slots, double | 500,470,204,008 | 500,394,621,820 | |
| 128 slots, quadruple then double | 499,640,253,344 | 500,054,705,121 | 1,813,774,051,912 |

The larger sample saved 7,944,543,280 instructions (0.436%). All C and `.ilean` files matched. Also treating a thread-shared count of −1 as likely unshared during level substitution passed 129 tests but took 499,864,714,604 and 499,989,694,580 instructions. I kept the existing sharing test.

### Transfer list cells during substitution · `05d5ad3e1a`

When a child changes, `map_reuse` retains the unchanged suffix and moves newly produced heads and the rebuilt tail into the new list. The control here includes the dynamic shared reference experiment. All 127 tests passed. On 96 modules the counts fell to 505,650,223,109 and 505,638,946,298. On 384 modules the count fell from 1,838,321,914,861 to 1,836,625,007,486 (−0.092%). The C and `.ilean` files matched.

### Trials without a reduction

* I tried taking the first child directly during deletion of a pair when the second child remained live. It passed 52 tests and took 506,031,262,845 and 506,087,840,911 instructions (+0.023% on the dynamic shared reference control).
* Three changes to borrowing each passed 687 tests. The control included `10088a7a38`. Keeping the root alive across a tag test saved 2,417 increments in generated Lean C but added 3,292 calls to `lean_dec_ref_known`. It took 479,869,548,605 and 479,934,122,002 instructions (+0.20%). In-bounds array reads through a projection took 479,141,619,802 and 479,403,226,852. Limiting backward propagation for unchanged recursive arguments took 479,193,698,967 and 479,456,235,175. Three Mathlib C files changed with the tag test. All other C files and all `.ilean` files matched.
* Using four times as many buckets to filter duplicate candidates in the import trie passed 96 tests. Against the ordinary `11151cc92e` control it took 479,682,976,473 and 479,999,210,295 instructions (+0.07%). The C and `.ilean` files matched.

### Fixed layout for rebuilt list cells · `68af911cf8`

The rebuilt cells in `map_reuse` are always tag 1 with two object fields. The fixed-layout allocator accepts both fields with the allocation. This comparison uses an earlier compiler with the same list transfer in both builds. The samples fell from 485,966,840,384 and 485,803,267,049 to 484,307,534,897 and 484,385,130,303. The 384-module count fell from 1,764,474,519,232 to 1,759,612,645,275 (−0.276%). C and `.ilean` outputs matched in both samples. All 127 selected tests passed on the comparison build and 186 on the current branch.

### Forwarded option results

I extended the private nullable workers to cover functions returning either a fresh `some` or an existing option. For an existing option the worker returns a null pointer for `none`, moves the field from an exclusive `some`, or acquires a reference to the field of a shared `some`. This preserves `some none` because the null pointer differs from the tagged value for `none`. There were 165 calls to the helper in 65 generated C files, excluding its definitions. All 687 selected tests passed on stage 1 and 38 on stage 2.

Against the control with `10088a7a38`, the 96-module counts were 478,815,786,629 and 478,932,350,368. On 384 modules the count rose from 1,743,064,316,746 to 1,743,867,788,654 (+0.046%). Two C files changed in the larger sample and all `.ilean` files matched. I left the extension out.

### Combined stage 2 at `05d5ad3e1a`

The ordinary 96-module sample used 472,634,562,732 and 472,855,885,511 instructions (−1.41% against `11151cc92e`). All 688 selected tests passed on the stage 1 compiler. The profile for the tuned compiler used the same 14 training modules as before. I remapped 48,680 local function paths.

The ordinary 384-module control used 1,723,566,291,805 instructions. The clean ordinary build used **40,863,353,757,855 user instructions**, 513,055,307,576 fewer than `11151cc92e` (−1.24%). Total instructions including the kernel were 49,857,276,229,812. All 18,477 jobs completed with no errors or warnings, using the expected compiler for all 8,797 Mathlib modules and 430 dependencies. Relative to `11151cc92e`, 68 C files and all IR and IR signature hashes changed. All `.ilean` hashes matched.

### Decode the four frequent small constructor layouts · `957ac93382`

Of 760 sampled instructions using the generic expression evaluator in an earlier interpreter, 641 were constructors. The decoded program now records the slots for one or two object fields and directly calls the matching allocator for tag 0 or 1. Mixed layouts, erased arguments and all other tags continue to use the generic evaluator.

I held the larger import-trie table fixed across these measurements. The counts fell from 479,682,976,473 and 479,999,210,295 to 479,090,649,969 and 479,084,578,968. The larger replay fell from 1,746,386,182,904 to 1,743,636,788,558 (−0.157%). The C and `.ilean` files all matched. The comparison passed 90 tests and the integrated version passed 92.

### Combine two checks on constructor release · `ee2eb1b639`

The size limit for keeping spare constructors is zero until a thread registers its finalizer. A single comparison with the size of a released constructor now covers both conditions. The control included the trial of keeping the parent of a projection alive across a tag test. The 96-module counts fell from 479,869,548,605 and 479,934,122,002 to 479,220,066,611 and 479,096,837,817. The larger replay fell from 1,747,897,515,259 to 1,743,800,613,072 (−0.234%). All 56 selected tests passed and the C and `.ilean` files matched on both samples.

### Fold local RC adjustments into a memory instruction · `c6e855b9fd`

On x86, Clang used the count loaded for the initial comparison to increment a register and store it back to the object. An explicit reload on the single-threaded path allows it to emit a single increment or decrement with a memory operand. The thread-shared path and ThreadSanitizer builds retain the atomic updates. The test covers ordinary decrements back to one and the transition from the maximum signed count into the frozen range.

The control is the ordinary stage 2 at `05d5ad3e1a`. The 96-module counts fell to 467,714,738,223 and 467,899,150,066. The 384-module count fell to 1,703,971,151,061, saving **19,595,140,744 instructions (1.137%)**. All 56 selected tests passed. All C and `.ilean` files matched on both samples. A memory increment still performs a load and a store. The instruction reduction does not establish a reduction in elapsed time.

### Read the constructor layout independently of the deletion link · `397a10e523`

Loading the tag and field count as separate bytes avoids extracting them from a word containing a packed link. The control here includes the trial of borrowing array projections. The 96-module counts fell from 479,141,619,802 and 479,403,226,852 to 477,746,720,162 and 477,758,350,927. The 384-module count fell from 1,744,418,436,879 to 1,739,836,377,940 (−0.263%). All C and `.ilean` files matched. Using a six-byte `memcpy` for the link also helped, though less, at 478,550,620,063 and 478,367,509,020. Both variants passed 58 tests.

### Compare local reference counts in memory · `65e400be7e`

After `c6e855b9fd`, Clang still kept the loaded count in a register because it was used on the slow path. A relaxed atomic load on the slow path lets x86 compare directly against memory on the local path. ThreadSanitizer keeps the original stronger ordering. On the 96-module sample this took 464,898,343,257 and 464,830,592,878. The 384-module count fell from 1,703,971,151,061 to 1,695,974,517,782 (−0.469%). All 57 selected tests passed. The larger replay had identical C and `.ilean` files.

### Saturated calls to persistent closures · `6513967d7c` and `5ea22897a1`

I sampled one in 2,053 applications per thread during a 96-module replay. Of 121,100 observations, 82,155 fell outside the existing direct cases. Among these, 14,722 applied one argument to a persistent closure with two fixed arguments. Two lambdas in `Lean.Parser.andthenInfo` accounted for most of those calls. Another 8,045 and 4,747 applied four and two arguments respectively to persistent closures without captures.

The generated application routines now check both arity and capture count and tail-call the target on an exact match. A persistent closure's fixed arguments are permanently live. For a locally shared closure with one capture we still acquire the callee's reference. Partial application, overapplication and thread-shared closures retain their ordinary handling. I measured the changes separately without the sampling code.

| Case | Control on 384 modules | With change | Reduction | Tests passed |
| --- | ---: | ---: | ---: | ---: |
| Two or four arguments, no captures | 1,747,897,515,259 | 1,743,716,379,732 | 0.239% | 46 |
| One argument, one or two captures | 1,814,377,556,173 | 1,810,109,477,518 | 0.235% | 45 |

The first control includes the projection lifetime trial. The second uses the earlier compiler from the universe substitution experiment. All 384 C and `.ilean` files matched their respective controls.

### Short constant byte comparisons · `738f1b5e1d`

For string slice equality the C emitter calls an inline helper. GCC and Clang can lower comparisons of up to 16 known bytes to loads and compares, including slices with embedded zero bytes. Other lengths use the existing runtime entry point. With `05d5ad3e1a` as the control the 96-module counts were 472,514,995,825 and 472,566,308,109. The 384-module count fell from 1,723,566,291,805 to 1,721,608,303,814 (−0.114%). All 690 selected tests passed. The C and `.ilean` files in the larger sample matched.

### Small boxed machine words · `25999eb89c`

LCNF and IR both classify a boxed `USize` as a possible reference. That lets the runtime use a tagged immediate for a value up to `LEAN_MAX_SMALL_NAT`, keeping the heap representation above it. Unboxing accepts either form at any size. This is a representation change. A native extension compiled with an old `lean_unbox_usize` must be rebuilt before it can receive the immediate form. This does not change the representation of unboxed fields. In contrast, the compiler treats a boxed `UInt64` as a definite pointer, so the same change to its boxing function alone would be unsafe.

A C regression test checks both sides of the cutoff, the largest word and explicitly constructed heap boxes. The Lean test passes them through polymorphic functions, arrays and closures. All 691 selected tests passed. The 96-module counts were 471,882,788,495 and 471,702,424,222. On 384 modules the count fell from 1,723,566,291,805 to 1,718,072,865,964 (−0.319%). All C and `.ilean` files matched on both samples.

### Additional experiments after `05d5ad3e1a`

* When transferring fields of a persistent constructor, skipping the increments of its persistent or frozen children added a test for every nonexclusive parent. All 689 tests passed but the ordinary replay rose to 473,401,418,016 and 473,261,766,923 (+0.12%). I removed the extra test.
* On the compiler used for the fixed projection trial, fully unrolling copies of 32 slots passed 34 tests and used 478,902,562,822 and 479,245,004,735 instructions. The larger sample was essentially unchanged at 1,743,228,373,325 against 1,743,255,747,894. Filtering pointer slots with AVX-512 compression instead took 479,073,307,095 and 479,137,078,192, then 1,742,174,013,254 (−0.062%) on 384 modules. A second vector variant iterating the set bits in the mask took 479,370,384,910 and 479,573,982,151. Both vector variants passed 39 tests.
* Compacting the offset out of the expression replacement cache key when it is always zero passed 130 tests. The 96-module counts were 476,524,313,394 and 476,598,668,133 against 476,592,943,423 and 476,581,533,002. The change is within the variation between runs.
* Raising the LLVM inline threshold to 500 on the earlier build at `8ea4144d29` with an import limit of 1,000 raised the 96-module count from 417,500,228,314 and 417,377,191,967 to 418,123,810,372 and 418,129,236,782 (+0.16%).

### Clean tuned build at `05d5ad3e1a`

The tuned stage 2 compiler used remapped profile paths for 48,680 local functions and a ThinLTO import limit of 1,000. The 96-module replays used 405,755,337,241 and 405,561,691,538 instructions. The clean Mathlib build used **35,120,451,267,431** user instructions and **44,171,108,832,862** instructions including the kernel. This saves 555,799,422,183 user instructions (1.56%) against the previous tuned build at `11151cc92e`. That comparison includes the change to the ThinLTO import limit.

All 18,477 jobs completed. The expected compiler built all 8,797 Mathlib modules and 430 dependencies exactly once. All 8,797 C, IR, IR signature and `.ilean` hashes agreed with the ordinary build at the same revision. A separate 96-module run under `perf record` attributed 8.80% of samples to the deletion worklist, 3.53% to the IR interpreter loop, 2.80% to `isExprDefEqAuxImpl` and 1.33% to the specialized quicksort used when checking imports for duplicate declarations.

### Next combined build at `25999eb89c`

The stage 1 compiler passed 729 selected tests. Its ordinary and profile-guided stage 2 builds include the changes through tagged machine words. The vector, swap and worklist comparison experiments are separate.

### Clean ordinary build at `25999eb89c`

The new stage 2 release used **39,599,816,439,477** user instructions, down 1,263,537,318,378 (3.09%) from the ordinary release at `05d5ad3e1a`. The total including the kernel rose to 52,223,731,527,817. The two 96-module replays used 457,781,752,208 and 457,689,601,018 instructions. On 384 modules the control for the next set of experiments is 1,669,513,616,725.

All 18,477 jobs completed with no warnings or errors. I verified the compiler path and revision, all 8,797 Mathlib modules and 430 dependencies. Every Mathlib `.ilean` file matched the previous ordinary release. The `.ir` and `.ir.sig` files embed the compiler revision in their first 80 bytes. Across all 8,797 modules every byte following the header matched in both file types. The only changes to generated C were 52 calls in 15 files that now use `lean_string_memcmp_inline`.

### Compare a scalar constructor directly · `2a569e43e1`

When one side of a two-way match is a scalar constructor, its complete representation is known. The emitter can compare the value against `lean_box(tag)` without loading the tag of a possible heap object. This also works for a match with several other constructors sharing the fallback. The change replaced 1,724 tag reads in 477 generated C files, including 33 in `Lean/ConstTrie.c`. All 729 selected tests passed.

The ordinary stage 2 counts fell to 456,079,102,534 and 456,035,297,705 on 96 modules and 1,662,777,700,702 on 384 (−0.403%). Every `.ilean` matched. The only changes in those 384 C files were 14 replacements of tag tests across nine modules.

### Other stage 2 trials

* I extended the array ownership analysis to handle skipped swaps and recursive calls. An entry flag used 473,479,823,317 and 473,279,407,853 instructions. A separate exclusive worker used 474,320,945,357 and 474,427,953,532. Both exceeded the 472,634,562,732 and 472,855,885,511 control at `05d5ad3e1a`. The two versions passed 704 and 725 tests respectively. I left both out.
* Inlining `Array.contains` removed 30 calls to the generic function but added 18 closure allocations in generated C. The counts rose to 458,180,454,808 and 458,094,867,565. Of 737 tests, 736 passed and one expected a different compiler trace for the membership loop. I discarded this trial.
* Inlining `EnvExtension.modifyStateImpl` passed all 123 selected tests. The two measurements straddled the control at 457,876,134,358 and 457,489,243,839. There was no clear benefit.
* Compressing the pointer slots of a 32-element array with AVX-512 before decrementing them passed 57 tests. The 96-module measurements of 479,065,962,605 and 479,145,394,811 looked promising. On 384 modules the count rose slightly from 1,743,255,747,894 to 1,743,864,296,413. I kept the current deletion loop.

### Arithmetic on tagged naturals · `303a128242`, `fa3e2833c0`, `80856a9aa5`

A heap natural is larger than every small natural. When either side of an equality test is small, a word comparison suffices. For addition, keep the tag on the first operand and clear the low bit on the second. A carry out of the word signals that the result needs a heap object. Subtraction cancels both tags, so after guarding against underflow we just set the low bit. The original big-number operations still handle heap inputs.

I tested these independently on the ordinary stage 2 release at `25999eb89c`. The 384-module C and `.ilean` files were identical in all three trials.

| Operation | 96 modules, first run | Second run | 384 modules | Reduction on 384 | Tests passed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Control | 457,781,752,208 | 457,689,601,018 | 1,669,513,616,725 | | |
| Equality | 457,307,365,989 | 457,160,383,469 | 1,666,440,029,401 | 0.184% | 178 |
| Addition and successor | 457,483,525,713 | 457,472,488,207 | 1,667,481,187,248 | 0.122% | 179 |
| Subtraction | 457,406,503,383 | 457,398,667,255 | 1,666,184,788,601 | 0.199% | 179 |

A C test counts calls to the big-number equality routine for mixed operands. I also ran the small arithmetic paths against direct integer arithmetic on six million input pairs each on i386 and x86-64, including sums on both sides of the carry boundary. Those standalone tests substitute a recorder for heap allocation. The Lean tests run the actual allocator and big-number library on x86-64.

### Borrow array fields across size tests · `4e009c4d5c`

I found 215 occurrences of a projection followed by acquiring the array, releasing the parent and testing a bound. In impure LCNF the pass moves the ownership transfer through the size read and comparison into each alternative. An immediate drop of the array cancels the acquisition. In that alternative it suffices to release the parent. Any branch updating the array gets its own reference before releasing the parent, preserving copy-on-write behavior.

With `2a569e43e1` as the control, 96 modules took 455,517,245,399 and 455,422,451,489 instructions. On 384 modules the count fell from 1,662,777,700,702 to 1,660,189,036,546 (−0.156%). All 731 selected tests passed, including empty arrays and retained parents. The larger replay had identical C and `.ilean` files.

### Packed application metadata · `ca234c2504`

For x86-64 targets with SSE4.1, the small constructor allocator combines the range, flags and depth of the two children of an `Expr.app` with packed integer operations. An unsigned maximum of bytes followed by a saturating addition computes the depth. Taking the maximum of entire unsigned words before masking gives the larger range. The short code path keeps the scalar hash and the same packed layout. Other targets use the scalar formula.

I built both versions with native CPU flags on the C++ part of the same earlier stage 2 build, leaving generated Lean C unchanged. The two 96-module counts fell from 463,694,676,309 and 463,604,459,638 to 461,341,893,563 and 461,227,689,521. The 384-module count went from 1,689,647,082,584 to 1,683,035,174,280 (−0.391%). The C and `.ilean` files matched. Both versions passed all 58 selected tests, including a comparison against the scalar formula over all 65,536 pairs of child depths with varying flags, ranges, hashes and field counts.

### Small boxed 64-bit integers · `0b351eabca`

The C backend now classifies a boxed `UInt64` as a possible pointer. This lets it use a tagged immediate up to `LEAN_MAX_SMALL_NAT`. The old `lean_box_uint64` still allocates for callers that assume it returns a heap pointer. The emitter uses a separate entry point and unboxing accepts both representations. Rebuild native clients that unbox these values or assume a definite pointer. Unboxed fields are unchanged.

Compared with `2a569e43e1` the emitter changed 711 boxing calls across 182 files and replaced 1,648 unconditional pointer drops with checked drops. The 96-module counts were 455,518,707,690 and 455,609,935,283. On 384 modules the count fell to 1,660,816,391,604 (−0.118%). All `.ilean` files matched and two C files changed. Seven of 813 stage 1 tests reported outdated LCNF or IR expectations. I reviewed those diffs and updated the expected type and drop operations. The seven cases and three boxing tests passed on rerun. All 356 selected stage 2 tests passed.

### Ordering the deletion tests

On the earlier ordinary stage 2 build used to test local RC comparisons, a single x86 comparison with separate branches for the last reference and the slow path reduced the 384-module count from 1,695,974,517,782 to 1,693,505,726,956 (−0.146%). The C++ variant with a fresh load to check for one took 1,695,649,550,904. Reloading only before the sticky check raised the 96-module counts to 465,462,576,535 and 465,650,226,460.

With native CPU flags on C++, the assembly version instead used 463,922,774,945 and 464,151,329,455 versus 463,694,676,309 and 463,604,459,638. Decrementing before checking for zero used 464,457,210,952 and 464,430,741,706. Checking for one first in C++ looked slightly better on 96 modules but used 1,692,467,293,699 on 384 against 1,689,647,082,584. Each variant passed 57 tests. I kept the original branch order.

### Other arithmetic and cache trials

* I specialized natural-number ordering for inputs known to be small, including comparisons with zero and one. Clang eliminated the calls to the big-number routine in the C probe, but on the ordinary release at `25999eb89c` the 96-module counts rose to 458,383,503,294 and 458,199,866,996. All 178 selected tests passed.
* Reducing the initial linear search in the expression replacement cache from eight slots to four raised the 96-module counts to 464,421,128,265 and 464,361,557,275 on the native C++ control used for application metadata. All 132 tests passed. The earlier spill to the heap did not pay for the shorter search.

### Clean tuned stage 2 build at `25999eb89c`

Training remapped 48,682 local functions. The 96-module sample took 393,095,121,194 and 393,207,679,011 instructions. The full build used **34,050,119,278,107** user instructions, saving **1,070,331,989,324** over the preceding tuned build. The 18,477 jobs completed without warnings or errors. The expected compiler built all 8,797 Mathlib modules and 430 dependencies exactly once. All Mathlib Lake hashes for C, IDE data, IR and IR signatures matched the ordinary release at this revision.

Of 254,658 sampled user instructions, 8.74% were in the deletion worklist, 3.78% in the decoded interpreter loop, 2.48% in definitional equality, 1.95% in the slow reference release, 1.92% in array copying and 1.90% in application construction. Sorting children during duplicate checking accounted for 1.36%.

All **5,462 tests passed**, including verification, on the tuned compiler. Two further linker experiments used the `8ea4144d29` compiler trained with local function paths remapped. Lowering the inline threshold to 70 used 417,487,064,506 and 417,682,809,136 instructions. Raising the import limit from 1,000 to 3,000 instead used 417,577,825,053 and 417,503,045,344. The corresponding 1,000 limit with default inlining used 417,500,228,314 and 417,377,191,967. I kept those defaults.

### Defer field ownership for borrowed temporaries · `4316ef7597`

Consider a function that constructs a temporary reader context from two fields of a borrowed context and an updated depth. Its caller holds a reference to the original throughout. If the temporary is passed only as a borrowed argument and released on every path, it need not acquire the two fields on construction. When its last local reference is dropped there are two cases.

* If the temporary is exclusive, release just the fields it owns and free the constructor.
* Otherwise a callee may have kept a reference to the temporary. Acquire a reference to each deferred field before dropping the temporary, including when the callee has shared it across threads.

The C emitter checks this on impure LCNF after RC insertion. It accepts direct arguments and immediate projections of borrowed parameters, with distinct incremented slots and a bounded scan to an explicit release. It rules out a return, field transfer, reset, aliasing increment or jump before the drop. The runtime test checks exclusive, retained and shared objects. All 734 selected tests passed.

Against `2a569e43e1`, the generated Lean C used 1,149 deferred releases in 386 files and contained 1,154 fewer `lean_inc_ref` and 1,894 fewer `lean_inc` calls. The two 96-module counts were 455,522,926,420 and 455,435,208,135. On 384 modules the count fell from 1,662,777,700,702 to 1,659,315,712,159 (−0.208%). All 384 IDE outputs matched and seven C files changed.

### Interpreter dispatch and storage

I tested each variant on a separate ordinary stage 2 compiler. Each row compares the same library and flags before and after replacing just the interpreter. All C and IDE files matched on the 384-module runs for the three retained changes.

| Change | 96 modules | Second run | Control on 384 | Trial on 384 | Tests passed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bound decoded opcode · `80d6688755` | 456,561,227,688 | 456,474,648,780 | 1,666,887,965,028 | 1,662,412,112,711 | 94 |
| Reuse frame base · `ee08e6575e` | 456,973,002,643 | 456,786,254,340 | 1,667,858,285,669 | 1,664,207,387,463 | 95 |
| Share constant and callee storage · `60bb9072de` | 457,421,090,614 | 457,431,845,986 | 1,667,481,187,248 | 1,666,967,009,010 | 94 |
| Use pointers as jump targets, rejected | 457,286,829,808 | 457,280,952,650 | 1,666,184,788,601 | 1,666,636,152,804 | 94 |

The decoder constructs every opcode, so the dispatch range check can become a debug assertion. The loop now reuses its base until a callout could grow the stack. This includes decrements and array writes that may run finalizers. Calls with no arguments load a constant. Only calls with arguments use the callee pointer, so the two cases can occupy the same word. This reduces an instruction on x86-64 from 40 to 32 bytes. The drop in executed instructions from that last change was just 0.031%.

### Borrow names in reducibility queries · `b5f47b11f3`

The lookup can borrow the declaration name through local overrides, module resolution and binary search in imported entries. Both 96-module replays (457,596,589,078 and 457,624,921,224) were slightly below the ordinary release at `25999eb89c`. The 384-module count fell from 1,669,513,616,725 to 1,667,691,313,647 (−0.109%). All C and IDE files matched and 151 tests passed.

### Interpreter warmup

Decoding on invocation two instead of five raised the 96-module counts to 458,516,520,587 and 458,403,013,706 on a control at 457,876,134,358 and 457,489,243,839. Waiting until invocation 32 also regressed to 458,771,321,823 and 458,740,145,566. Both passed all 95 selected tests. On a separate control (458,180,454,808 and 458,094,867,565), waiting until invocation 12 reduced the counts to 457,687,459,170 and 457,691,034,613. It passed 96 tests but the 384-module result rose from 1,667,858,285,669 to 1,668,370,256,936. I kept the threshold at five.

### Combined build at `8c55aa5b34`

The stage 1 build completed. A combined test filter exceeded the regular expression limit of CTest, so I split it into two groups and checked that both actually ran. The groups passed all 744 and 425 tests respectively, with some overlap.

### Small expression cache · `8aa2f69075`

A traversal checks up to eight keys before creating a hash table. Keep those expression pointers contiguous and, on AVX-512 targets, compare them all in a single instruction. For matching pointers, check each candidate's binder offset. The same expression at two depths can have different answers. This does not use a hash or compare uninitialized memory.

The native experiment used the same ordinary stage 2 build as the application metadata experiment, with native CPU instructions enabled for C++. The initial vector implementation took 462,908,347,072 and 463,050,523,194 user instructions on 96 files. Two different samples of 384 files saved instructions.

| Seed | Control | Vector lookup | Reduction |
| --- | ---: | ---: | ---: |
| 40 | 1,689,647,082,584 | 1,688,764,042,260 | 0.052% |
| 41 | 1,634,846,261,709 | 1,633,313,024,733 | 0.094% |

All C and IDE outputs matched in both samples. With the final feature guard, the native build used 463,329,731,832 and 462,986,616,903 versus 463,694,676,309 and 463,604,459,638. The scalar path on a separate ordinary stage 2 build used 458,012,757,467 and 457,748,775,025 versus 458,180,454,808 and 458,094,867,565. The scalar 384-module result was essentially unchanged at 1,667,954,062,318 versus 1,667,858,285,669 (+0.006%). Both variants passed all 132 tests.

### Other measurements

* Growing the first expression hash table from 128 to 512 slots and increasing the early growth factor from four to eight gave 463,648,151,179 and 463,517,547,439 on the native control above. This small difference did not warrant the extra memory. All 132 selected tests passed.
* Raising the link-time optimization level to three on the remapped `8ea4144d29` build gave 417,520,798,422 and 417,665,934,772. I kept the default.
* In duplicate checking, allocating four times as many one-byte buckets before sorting gave 457,615,565,604 and 457,654,184,161 on the ordinary release at `25999eb89c`. The 384-module samples went from 1,669,513,616,725 to 1,668,446,945,559 and from 1,612,973,776,914 to 1,612,917,188,771. The second saving was only 0.004%. All 128 tests passed, including the duplicate checks and verification. I left the bucket size unchanged.
* Borrowing the core context in the opaque entry point for definitional equality gave 457,988,030,596 and 457,736,276,913. Of 172 tests, the new signature check caught a remaining owned argument in the recursive implementation. The compiler protects tail calls that pass a modified context. Even an explicit borrow annotation on that argument did not remove the increment in the wrapper. I discarded the change.

### Clean ordinary stage 2 build at `8c55aa5b34`

The new stage 1 compiler built Lean again. The two 96-module counts were 453,201,792,875 and 453,334,368,798. The 384-module control for the next trials was 1,650,485,446,325.

| Clean build | User instructions | Including kernel |
| --- | ---: | ---: |
| Ordinary stage 2 at `25999eb89c` | 39,599,816,439,477 | 52,223,731,527,817 |
| Ordinary stage 2 at `8c55aa5b34` | 39,161,704,920,552 | 49,812,882,756,193 |

The ordinary compiler saved 438,111,518,925 user instructions (1.11%). The detached checkout started with zero `.olean` files. Lake completed 18,477 jobs, including all 8,797 Mathlib modules exactly once and 430 dependency modules. No warnings, errors or toolchain mismatches occurred. The IDE hashes agreed for all Mathlib modules. There were 287 changes in C. Ignoring the first 80 bytes containing build identification, 42 IR files changed and all IR signatures agreed.

### Dispatch through labels · `a087ba3718`

On GCC and Clang the interpreter dispatches decoded instructions through a table of labels. The portable switch and the table use the same list of opcodes and the same instruction bodies. Both passed 99 tests, including a build forcing the switch. The initial experiment missed the stack refresh optimization. It improved the 384-module result from 1,666,967,009,010 to 1,657,558,546,523 on that earlier control. I retested with the refresh optimization included.

| Dispatch | 96 modules, first | 96 modules, second | 384 modules |
| --- | ---: | ---: | ---: |
| Switch | 455,793,407,264 | 456,029,854,917 | 1,659,391,162,734 |
| Labels | 454,375,860,111 | 454,405,002,272 | 1,654,049,953,972 |

The larger sample saved 0.322% with matching generated C and IDE files. A separate run with the portable switch forced used 455,678,565,651.

### Expression replacement · `90a16a4d4c`

Of 72,493 constructor allocations sampled, 9,453 were expression applications, many in substitution or abstraction. The recursive replacement worker now returns an owned pointer in a register. The caller wraps it again for automatic cleanup. On a matched build with an unrelated module state inlining trial, the two counts went from 457,876,134,358 and 457,489,243,839 to 456,699,946,334 and 456,656,290,549. The 384-module result fell from 1,666,887,965,028 to 1,665,728,802,187 (0.070%). All 133 tests passed and all C and IDE files matched.

I separately tried this in the level replacement visitors. The results of 457,757,429,314 and 457,962,934,573 were slightly better than the control of 458,180,454,808 and 458,094,867,565. However the 384-module count rose from 1,667,858,285,669 to 1,668,425,952,990. I discarded the change. All 133 selected tests passed.

### Slow reference counts on x86 · `9c41409c9f`

A relaxed load followed by an unsigned comparison on the cold path can be one memory instruction. GNU assembly flag outputs express that comparison without hand-written branch targets. The portable and thread sanitizer paths retain the atomic reads. The sticky-count test now covers both comparisons at the boundaries and across positive, negative and zero counts. The assembly probes compiled with Clang and GCC in C and C++, with Intel and AT&T syntax. All 58 selected tests passed.

Against ordinary `25999eb89c`, this used 454,406,974,202 and 454,319,010,970 user instructions on 96 files. On 384 it went from 1,669,513,616,725 to 1,655,627,493,992 (−0.832%). All generated C and IDE files matched.

### Decoded reference count updates · `332bffbbc7`

Splitting the single-update case out of counted increments and decrements used 453,819,761,528 and 453,750,060,314 on 96 files against the label dispatch above. The larger sample went from 1,654,049,953,972 to 1,650,781,286,362 (−0.198%). All 384 pairs of C and IDE files matched and 100 tests passed. A decrement still refreshes the stack base because finalizers can reenter the interpreter.

### Looking up asynchronous declarations

Inlining `Environment.findAsync?` and the conversions in `AsyncConstantInfo` eliminated 155 references to that lookup but added 171 references to `lean_task_pure`. In the C for a type lookup, the imported branch produces a completed task and a join point immediately extracts its payload. The existing constant folder sees the pair only in a single block. A proposed regression test caught this, while the other 214 tests passed.

Ten modules crashed when using old dependencies for the replay. A debugger stopped in `Environment.header` through an interpreted call in `Mathlib.CategoryTheory.CommSq`. A fresh build of that module and `Mathlib.Algebra.Group.Subgroup.Order` completed all 1,540 jobs. I excluded the replay from performance comparisons. This provides a reason to test with fresh dependencies whenever an inlining change affects generated code in imports.

### Combine a projection with its increment · `c8bb9d4b47`

The interpreter can read a field and acquire its reference in a single decoded instruction. The decoder checks the next operation, destination and count. All other increments still use their own instructions. This used 453,369,157,577 and 453,533,824,604 on 96 modules against the single-update interpreter at `332bffbbc7`. All 100 tests passed. Both larger samples produced identical C and IDE output.

| 384 modules | Single updates | Combined projection | Reduction |
| --- | ---: | ---: | ---: |
| Seed 40 | 1,650,781,286,362 | 1,649,963,777,346 | 0.050% |
| Seed 41 | 1,595,691,958,834 | 1,595,054,226,347 | 0.040% |

### Skip application prefixes without metavariables · `45c48ac679`

The first traversal in metavariable instantiation used to walk a long application twice, even if just its final argument contained a metavariable. Stop the search for an assigned head when a prefix contains neither expression nor universe metavariables. Reuse that prefix, taking a new reference only if the application must be rebuilt. The delayed-substitution traversal still visits free variables.

On the same build as the separate level replacement trial, the 96-module counts fell to 457,148,116,408 and 457,283,519,594. On 384 modules they fell from 1,667,858,285,669 to 1,666,849,441,132 (−0.060%). All C and IDE files matched. All 134 tests passed, including a 4,096-argument application with assigned and unassigned metavariables, a level assignment and beta reduction.

### Local IO workers returning options · `90956f5313`

A direct match on both the IO result and its option can bypass both wrappers. An error returns the intact IO error. On success the private worker uses a null C pointer for `none`, and the payload for `some x`. Even `some none` is unambiguous because the inner Lean `none` is a non-null tagged scalar. Shared or forwarded results retain the payload as needed. The public ABI and calls that return or store the option still use ordinary Lean objects.

The ordinary stage 2 control at `8c55aa5b34` used 453,201,792,875 and 453,334,368,798 on 96 modules. The option worker used 453,045,308,476 and 453,035,171,189. All 748 selected stage 1 tests and eight selected stage 2 tests passed. Generated Lean C had 102 references to the new worker suffix across 26 files, including definitions and prototypes. All Mathlib IDE files matched. The only C difference across the two larger samples was `Mathlib.Tactic.Hint` in the second sample, which now uses the worker.

| 384 modules | Control | Option worker | Reduction |
| --- | ---: | ---: | ---: |
| Seed 40 | 1,650,485,446,325 | 1,650,261,209,368 | 0.014% |
| Seed 41 | 1,595,552,817,889 | 1,594,797,898,529 | 0.047% |

### Tuned stage 2 at `8c55aa5b34`

The build used 48,782 remapped profile entries and the same 14 Lean source files, ThinLTO import limit of 1,000 and 14 link jobs. Both the private compiler flags and the public `leanc` flags passed their checks. Replaying 96 modules took 386,605,063,185 and 386,632,589,289 instructions. Out of approximately 249,000 instruction samples, 8.84% fell in the deletion worklist, 3.42% in decoded dispatch, 2.72% in the main definitional equality implementation, 1.93% in the slow decrement, 1.92% in copying shared arrays, and 1.76% in application construction.

All 5,475 tests passed, including verification. The clean build used **33,520,525,806,808 user-space instructions** and 44,844,776,992,528 including kernel work. That saves 529,593,471,299 (1.56%) over the preceding tuned build and 29.98% against the original 47.872T measurement. Another 10.50% would take us to 30T. I verified all 18,477 jobs and the compiler traces for the 8,797 Mathlib modules and 430 dependencies, each built once. All Mathlib C, IR, IR signature and IDE hashes matched the ordinary build at the same commit.

### Take the payload of an exclusive IO success · `44b5b703e4`

Transfer ownership of the value when consuming an exclusive IO success. Shared results still require a separate reference. This also avoids incrementing a child into the sticky range just before releasing the wrapper. All 59 selected tests passed, including the sticky count boundary. The ordinary stage 2 counts at `25999eb89c` fell to 457,062,600,560 and 457,221,450,871 on 96 modules, and from 1,669,513,616,725 to 1,666,681,092,293 on 384 (−0.170%). All C and IDE files matched.

### Reuse 40-byte constructors · `1e0adfe4be`

I extended the single spare per size per registered thread through 40 bytes. On a build with the same unrelated environment extension change in both variants, the control used 457,876,134,358 and 457,489,243,839 instructions. The 40-byte limit took 456,752,688,439 and 456,763,618,112. The larger sample fell from 1,666,887,965,028 to 1,666,217,601,847 (−0.040%) with identical C and IDE hashes. Extending the limit again to 48 bytes took 457,240,130,877 and 457,355,957,018. Both limits passed the same 57 tests.

### Trials that increased instruction counts

* Comparing the count with one on x86 and using two signed branches to single out the last reference took 460,261,770,496 and 460,396,922,149 against 454,406,974,202 and 454,319,010,970. All 57 tests passed.
* Borrowing the core context in the first step of definitional equality, before switching to the owned tail-recursive worker, took 457,915,420,467 and 457,987,943,407 against 457,781,752,208 and 457,689,601,018. All 154 tests passed.
* Returning an owned pointer directly from the first metavariable instantiation traversal took 457,667,176,790 and 457,507,864,182 against 457,148,116,408 and 457,283,519,594. All 134 tests passed.

### Completed tasks at join points · `082e1a17c5` and `dca2e8d5a4`

Inlining asynchronous lookups exposes which fields of an imported declaration the caller needs. The extra case splits sometimes pass a completed task to a join point that immediately reads it. Inline that edge when the join body has at most 16 nodes and starts with the read, possibly after one case split. The simplifier can then return the value directly, leaving the other edge to read the real task. The new compiler passed 52 focused tests, and 251 selected tests passed in stage 2.

These counts use fresh imports. Each incremental run started from its own compiler's 1,540-job build. The 4,314 jobs include those initial jobs.

| Ordinary stage 2 | First 1,540 jobs | Additional work through 4,314 jobs |
| --- | ---: | ---: |
| Control at `25999eb89c` | 1,638,941,498,738 | 4,822,428,971,091 |
| Inlining alone | 1,633,059,500,907 | — |
| Inlining and join simplification | 1,631,363,869,147 | 4,793,788,545,461 |

The expanded check includes all ten modules that failed with old imports. The two matching builds agreed on all 1,853 Mathlib IDE files and IR signatures. Twenty generated C and IR files changed. I am using fresh dependencies for both combined builds at `dca2e8d5a4`.

### Scalar field copies · `be24f852e1`

During C emission I looked for runs of at least three adjacent scalar stores that reproduce projections with the same offsets. A borrowed source stays live and immutable. A fresh destination cannot overlap it. I stop the copy at the first gap, changed field or different source. The 97 tests include native updates that copy fields next to an object, a machine word and changed scalar fields.

Relative to the ordinary build at `25999eb89c`, there are 1,283 copies across 378 generated source files. The counts on 96 modules fell to 457,199,184,489 and 457,206,401,561. The 384-module total fell from 1,669,513,616,725 to 1,666,922,391,455 (−0.155%). All IDE files matched. The six changed Mathlib C files use the helper 21 times.

### Additional measurements

The combined stage 1 build through `dca2e8d5a4` passed both selected test groups (752 and 427 tests, with some overlap). The ordinary stage 2 built from that compiler is running a clean Mathlib build.

* Moving the atomic decrement into the caller on top of the two-branch last-reference experiment still cost 458,119,568,279 and 458,081,670,802 instructions versus 454,406,974,202 and 454,319,010,970. All 57 tests passed.
* Sampling one-field constructors with no scalar area yielded 47,023 tag-zero and 52,661 tag-one allocations. Of the 7,326 and 7,800 immediate payloads, 7,306 and 5,076 respectively fit into one byte. I tested sharing a table of 256 immutable values for each tag, preserving the heartbeat charge. All variants passed 63 tests. Using both tables took 457,512,181,859 and 457,445,447,867 versus 457,240,130,877 and 457,355,957,018 on the same build with 48-byte spares. Tag zero alone took 457,545,826,897 and 457,496,213,842. Tag one alone took 457,150,182,135 and 457,343,373,152. The small difference in the last pair was within the variation of these runs.
* Inserting the application hash into a packed SIMD register before storing both halves of the metadata used 461,574,101,180 and 461,551,874,072 against 461,087,339,397 and 461,539,304,993. I verified that the resulting assembly used a single store. All 57 tests passed.

### Duplicate detection during imports · `69259b6e56`

The quicksort used for candidate children in the constants trie showed up in 1.37% of the tuned instruction samples. When the array is exclusive, has at least 512 entries and is strictly ordered by module index and then hash, use eight stable byte passes on the hash. Equal hashes keep the earlier module first. If the input order does not imply that result, or a temporary pointer buffer is unavailable, use the original Lean comparator. The duplicate checks themselves are unchanged.

Compared with the ordinary stage 2 at `25999eb89c`, the 96-module counts fell from 457,781,752,208 and 457,689,601,018 to 454,612,720,417 and 454,515,181,599. The 384-module count fell from 1,669,513,616,725 to 1,655,913,540,723 (−0.815%). All sampled C and IDE files matched. All 144 selected tests passed, including out-of-order, repeated and large module indices.

### Reading imported declarations · `ed9b5b25bc`

A caller asking only for a declaration used to acquire the cached optional pair, extract the pair, extract the declaration, then discard the intermediates. The native lookup can project while the cache still pins the pair. It increments just the declaration. The Lean body still reduces to mapping the first projection over the entry lookup.

Against the same baseline, the native lookup took 457,036,294,800 and 456,903,208,104 instructions on 96 modules and 1,665,704,824,401 on 384 (−0.228%). All sampled C and IDE files matched. Restoring definitional equality with the original Lean body gave 456,954,075,500 on 96 modules. All 203 selected tests passed, including a proof by reflexivity and checks of both misses and hits with and without a cache.

### Additional training files

I added 11 Lean repository files to the profile at `8c55aa5b34` and merged the counts before remapping local function names. The additional files were `Std/Data/TreeMap/Lemmas`, `Std/Data/ExtTreeSet/Lemmas`, `Init/Data/Array/Erase`, `Init/Data/Range/Polymorphic/Lemmas`, `Init/Data/Nat/Lemmas`, `Lean`, `Lean/Elab/Tactic`, `Lean/Elab/Tactic/Grind/Main`, `Lean/Meta/Tactic/Grind/Main`, `Lean/Meta/Tactic/Simp/Rewrite` and `Lean/Elab/Tactic/Simp`. No Mathlib inputs were used for training. The link used 12 ThinLTO jobs.

| Training inputs | 96 modules, first run | Second run | 384 modules |
| --- | ---: | ---: | ---: |
| 14 files | 386,605,063,185 | 386,632,589,289 | 1,415,202,561,604 |
| 25 files | 385,454,131,945 | 385,876,777,115 | 1,411,590,795,289 |

This saved 0.255% on 384 modules. All C and IDE files matched.

### Further screening against `25999eb89c`

* Returning through hit and miss callbacks in binary searches by declaration name took 458,653,495,633 and 458,634,583,676 instructions. All 230 tests passed. I kept the optional result.
* Extending the field transfer pattern to tagged projections with no increment took 458,060,643,057 and 457,909,272,391. All 117 selected tests passed. The extra exclusivity check outweighed the saving.
* Combining the explicit heartbeat charge, subtraction and comparison in one runtime function took 457,867,456,459 and 457,626,744,688. The mean changed by less than 0.01%. The boundary test compared the decision and the resulting counter in 512 cases, including disabled budgets, unboxed limits and overflow. Of 122 tests, 118 passed in the sandbox and the four cancellation tests that require local sockets passed on rerun with socket access.

### Clean ordinary stage 2 at `dca2e8d5a4`

The fresh Mathlib build took **38,256,914,524,019 user instructions** and 51,462,571,480,131 including the kernel. The user count fell by 904,790,396,533 (2.31%) from `8c55aa5b34` and by 9,652,615,987,497 (20.15%) from the ordinary stock stage 2. The kernel-inclusive count increased by 1.65T from the previous ordinary run.

The build started without compiled modules and completed 18,477 jobs. All 8,797 Mathlib modules and 430 dependencies were built once with the expected compiler. No errors or warnings appeared in the build log. Compared with `8c55aa5b34`, 30 generated C files and 26 IR bodies changed. All IDE files and all IR signatures matched after ignoring the 80-byte IR header for the latter. Replays using these new imports took 442,349,362,021 and 442,069,755,522 instructions for 96 modules.

### Marking pairs · `9468e8c9f2`

Both traversals that mark persistent or thread-shared objects now visit a pair directly. They still mark children in field order and enqueue each shared child only once. A new test varies the width from one to eight, interleaves tagged values with pointers and makes every pair share one leaf.

The control included the direct lookup of imported declarations. On 96 modules, 456,954,075,500 fell to 456,556,240,065 and 456,416,836,852. The 384-module total fell from 1,665,704,824,401 to 1,663,526,529,929 (−0.131%). The control for the larger comparison used the same native lookup before restoring the original Lean body for proofs. All 57 selected tests passed and all sampled C and IDE files matched.

### First child on the deletion queue · `1d20d70bf3`

Of 21,762 sampled queued two-field constructors, 10,384 had an exclusive first child and 4,326 had a first child with a local count above one. This ordering also held for queued unary constructors. On those edges, check for the last reference first. Direct releases and second fields keep the original ordering.

On the build with the closed-prefix optimization for metavariables, 457,148,116,408 and 457,283,519,594 fell to 457,013,741,349 and 456,916,336,698. The larger count fell from 1,666,849,441,132 to 1,666,263,772,219 (−0.035%). All sampled C and IDE files matched. Both versions passed 58 tests, including checks of finalizer order with local and thread-shared children. Using x86 flag outputs to share a comparison between two branches gave 456,996,715,520 and 456,907,963,992. I kept the portable version.

### Store the two words of application data separately · `08523fdaa4`

The SSE4.1 fast path has the hash in an integer register and extracts the high word from a vector. On little-endian x86-64, writing them separately avoids shifting and combining the two. I used fixed-size byte copies and checked that the machine instructions matched the trial with direct 32-bit stores.

On the matched native C++ control the 96-module counts fell from 461,087,339,397 and 461,539,304,993 to 461,004,880,477 and 461,058,873,007. On 384 modules, 1,683,943,842,123 fell to 1,682,663,068,390 (−0.076%). All sampled C and IDE files matched. With the byte copies the 96-module count was 461,056,075,771. Both versions passed the 57 tests, including all 65,536 pairs of expression depths.

### Interpreter dispatch layout

A jump address in every decoded instruction took 1,649,516,398,373 and 1,594,394,281,400 on the two 384-module samples versus 1,649,963,777,346 and 1,595,054,226,347. This saved 0.027% and 0.041% at a cost of eight bytes per 32-byte instruction. I tried two ways to keep the original size. A separate vector of resolved symbols took 453,760,500,653 and 453,532,448,827 on 96 modules. Reusing two operand slots took 453,619,826,547 and 453,549,712,007. Both were above the 453,369,157,577 and 453,533,824,604 control. All three versions passed 101 tests. I retained the shared jump table to avoid the 25% increase in instruction storage.

### Clean build with 25 training files at `8c55aa5b34`

A clean build took **33,441,988,263,134 user instructions**, saving 78,537,543,674 (0.234%) against 14 training files at the same revision. The kernel-inclusive count rose from 44,844,776,992,528 to 45,186,772,021,705. All 8,797 Mathlib modules and 430 dependencies were built once with the expected stage 2 compiler. The C, IR, IR signature and IDE hashes all agreed with the shorter training run. The build had no warnings or errors and all **5,475 tests** passed.

### Option result for imported declarations · `3ab88375fa`

A scoped use of the optional-value representation works because every `ConstantInfo` has a payload. The private native function returns a tagged zero for absence or an owned declaration on a hit. When the caller immediately inspects the option the compiler can remove the wrapper. Ordinary callers still receive the usual `Option ConstantInfo`. The test checks that the immediate test compiles without allocating a wrapper, and that the public function still reduces to mapping over the pair lookup.

On 96 modules the counts were 456,739,230,910 and 456,678,933,566. On 384 modules the count fell from 1,665,704,824,401 for the direct projection with wrapping to 1,664,999,033,220 (−0.042%). All 203 selected tests passed. All sampled C and IDE files matched.

### Marking unary constructors · `dcba209fef`

Zero-field constructors are marked before the traversal pushes any work. That leaves at least one child on every queued constructor. Read the first slot directly for both one- and two-slot constructors. Compared with handling pairs alone, the 96-module counts fell to 456,119,954,833 and 456,084,088,808. The 384-module total fell from 1,663,526,529,929 to 1,662,246,167,235 (−0.077%). All 57 tests passed. All sampled C and IDE files matched.

### Retain expression nodes directly · `0a9cc19caa`

An expression returned by a replacement cache or a traversal shortcut must be a live heap object. Use that fact only at these sites. Generic object references still allow scalars, including moved-from values. With the owned-result optimization already enabled, the counts on 96 modules fell from 456,699,946,334 and 456,656,290,549 to 456,472,861,358 and 456,514,866,468. The larger count fell from 1,665,728,802,187 to 1,665,025,827,389 (−0.042%). The 134 tests included retaining all expression forms through instantiation, universe substitution and replacement. All sampled C and IDE files matched.

### Copy 32-slot arrays with grouped pointer increments · `a992369188`

In an earlier sample, 737,382 of the 1,484,224 slots copied from shared nonpersistent arrays of length 32 were tagged scalars. On x86-64 with AVX-512F and POPCNT, copy the slots eight at a time and compress just the pointers into a temporary buffer. Increment them in groups of eight followed by a short tail. Each slot carries its own reference even when several point to the same object. The portable path and the exclusive and persistent copy paths are unchanged.

| Stage 2 C++ settings | 96 modules, first run | Second run | 384 modules |
| --- | ---: | ---: | ---: |
| Native control with split stores | 461,004,880,477 | 461,058,873,007 | 1,682,663,068,390 |
| Native, grouped by eight | 458,933,726,621 | 458,885,986,871 | 1,674,427,271,618 |
| Native, 32-way switch | 458,834,990,270 | 458,625,393,789 | 1,674,311,602,961 |
| Ordinary control with closed prefixes | 457,148,116,408 | 457,283,519,594 | 1,666,849,441,132 |
| Ordinary, runtime CPU detection | 456,908,381,663 | 456,857,526,820 | 1,664,802,692,883 |

The grouped version saved 0.489% on the native build and 0.123% with runtime detection. The larger switch saved a further 0.007% on the native build. I kept the shorter loop. The native variants passed 57 tests each and runtime detection passed 58. All sampled C and IDE files matched for the two grouped comparisons. The integrated version passed 87 tests, including checks of every pointer count and every repeated eight-slot mask with aliases.

### More trials with generated C

* Locating a borrowed parent through nested projections took 453,344,650,568 and 453,418,175,643 instructions on 96 modules. Checking for a separate use that keeps the field live past a temporary's release took 453,548,574,267 and 453,261,527,259. Neither improved the 453,201,792,875 and 453,334,368,798 control at `8c55aa5b34`. The first experiment passed 101 stage 2 tests. The second passed 28 tests at each stage, including a retained record followed by a destructive array update.
* A range test for a tagged field already boxed before a unary result constructor allowed reusing immutable byte results. All 77 stage 2 tests passed. The totals of 457,756,452,688 and 457,686,439,210 were within 0.01% of the control at `25999eb89c`.
* In a separate runtime experiment, copying a block of eight pointers with a vector load and store before individually checking the slots took 461,134,681,836 and 461,090,983,148. This fell within the range of the two control runs. All 96 tests passed.

### Clean tuned stage 2 at `dca2e8d5a4`

With the same 14 training files as the 33.521T run, the instruction count fell by **785,099,604,791 (2.34%)**. The 25-file run on the earlier compiler cost 706,562,061,117 more instructions. This comparison includes all changes since `8c55aa5b34`. The profile remapped 48,803 local functions. The full test suite passed all 5,483 tests.

`perf stat` counted 32,735,426,202,017 instructions in user space and 43,945,170,627,805 including kernel work. All 18,477 jobs completed without warnings or errors. The trace check covered 8,797 Mathlib modules and 430 local dependency modules, each built once with the pinned compiler. The C, IDE and both IR hashes matched the ordinary build at this commit for every Mathlib module.

### Bootstrap guard · `6af00c55a2`

The bootstrap interpreter could reach the new native declaration lookup before the implementation had been linked. I reproduced the error in a file using `run_meta` to query one present and one absent name, with `-Dinterpreter.prefer_native=false`. The stage 0 branch now uses the existing cached entry and the original sort. This passed the small reproducer and rebuilt `Lean.Elab.Tactic.Config`, which had triggered the failure in the combined build.

### Skip the configuration lookup for non-let expressions · `09a826149b`

The quick equality test tries unused-let reduction on both inputs. Only a let expression can reduce here, so inspect the tag before reading the reduction settings. The new test exercises all eight settings for zeta, unused lets and nondependent lets. All 191 tests passed. The 96-module counts went from 456,119,954,833 and 456,084,088,808 to 455,876,758,104 and 455,824,239,416. The 384-module count fell from 1,662,246,167,235 to 1,660,630,003,841 (−0.097%), with identical C and IDE outputs.

### Small or inconclusive changes

* Borrowing metavariable assignments through a C++ reference to the value in an option passed 137 tests. The small sample used 457,121,947,398 and 457,126,455,167 instructions. The larger sample showed only 43,009,894 fewer instructions out of 1,666,849,441,132 (0.003%). I kept the existing lifetime rules.
* Inlining the context configuration and cache key projections took 457,649,895,401 and 457,553,594,162 instructions on 96 modules. All 223 tests passed. The savings were near the variation between runs.
* Allowing the compiler to borrow a field from the parent until a primitive comparison passed 62 tests at both stages. I excluded operations with fallbacks that could observe an intervening release. The 96-module samples took 457,794,904,320 and 457,695,217,283 against 457,781,752,208 and 457,689,601,018. I left the comparison rule out.

### Preserve the logical sort and fold the stage check · `1f6b696100` and `a65c02b04e`

The combined compiler at `6af00c55a2` built, but the verification target failed in both test groups. The two proofs of the child-group fold in `ConstTrie.Lookup` and `ConstTrie.Duplicates` expect definitional equality with a quicksort. The conditional selecting the stage 0 implementation prevented that reduction. I moved this decision into the executable implementation and kept the logical definition as quicksort. Both proofs now pass unchanged.

Extracting the stage check as a closed value inserted a `lean_uint8_once` read at each imported lookup. With `never_extract`, Clang sees the inline C definition of the check, a compile-time constant. The generated-C test failed before the change and now passes. The rebuilt stage 1 passed all 147 selected tests, including verification. The builds measuring `6af00c55a2` predate both repairs.

### Inline system checks · `ecbc8c197f`

The three existing Lean checks can share a continuation with their caller. I tried them with and without a new runtime operation that combined the heartbeat charge and limit comparison. Both retained the zero-limit behavior, exact arithmetic on large inputs and the interruption check.

| Change from `25999eb89c` | 96 modules, first run | Second run | 384 modules |
| --- | ---: | ---: | ---: |
| Control | 457,781,752,208 | 457,689,601,018 | 1,669,513,616,725 |
| Inline and fuse in C++ | 456,949,224,938 | 457,576,413,877 | 1,666,269,545,938 |
| Inline only | 456,941,000,484 | 456,988,593,204 | 1,665,946,042,672 |

Both trials passed 122 tests. All 384 IDE outputs matched. Only the C for `Mathlib.Tactic.Primality.Producers` differed with inlining alone. The simpler change saved 0.214% on this sample. I left out the primitive.

### Index the expression pair cache with one multiplication · `e76fa8ad35`

The equality and search traversals cache pairs of a pointer and a word. Add the pointer in word units to the second key, then multiply once and take the upper bits. A hit still checks both keys exactly. The test includes comparing one expression to two distinct partners that differ only in binder names. All 142 tests passed.

With the borrowed-assignment experiment held constant, the 96-module replays fell from 457,121,947,398 and 457,126,455,167 to 456,830,334,445 and 456,885,966,725. On 384 modules the count fell from 1,666,806,431,238 to 1,665,456,506,257 (−0.081%). All sampled C and IDE files matched.

### Inline the fast paths of name comparison · `00ac2d179b`

Binary search previously called the quick comparison wrapper on each probe. Inlining exposes pointer equality and the comparison of cached hashes, leaving a call to the structural comparison on ties. I checked equal hashes with distinct names as well as the order of duplicate keys. All 231 selected tests passed. On 96 modules the counts fell to 456,171,108,042 and 456,195,283,201 versus 457,781,752,208 and 457,689,601,018. On 384 modules the count fell from 1,669,513,616,725 to 1,662,690,637,050 (−0.409%). Five C files changed. All 384 IDE outputs matched.

### Check the expression shape before trying patterns and eta · `dddefd6e82`

A quick equality test can skip pattern recognition on expressions without a metadata node at the root and eta on pairs without a lambda. The tests cover marked expressions, nested inaccessible patterns, patterns with references, eta and a metavariable assignment at the head of an application. All 299 tests passed.

With the unused-let guard held constant the 96-module counts fell from 455,876,758,104 and 455,824,239,416 to 454,763,848,679 and 454,869,159,554. The 384-module count fell from 1,660,630,003,841 to 1,659,402,057,014. The C and IDE files matched. Another guard checking for a metavariable anywhere in the inputs took 454,844,315,012 and 454,964,946,739. I left that guard out.

### Grow small expression pair tables fourfold · `3bab26f2dd`

Growing more quickly reduces the number of rehashes during a traversal. Relative to the single-multiply hash, 96 modules took 456,288,156,603 and 456,618,419,406 instructions. On 384 modules the count fell from 1,665,456,506,257 to 1,664,164,981,922. All 142 tests passed. The C and IDE outputs were identical.

### Release the pointers in 32-slot arrays together · `5ee4589ace`

Compressing heap pointers in slot order also helps on release. The scalar and vector paths enqueue dead objects in the same order. The finalizer test checks all 256 masks of eight slots and exercises repeated references, shared objects and large objects. The 57 selected tests passed in each configuration and after factoring out the common decrement helper.

| Build on 384 modules | Before | After |
| --- | ---: | ---: |
| Native CPU flags | 1,674,427,271,618 | 1,671,952,314,193 |
| Runtime CPU detection | 1,645,113,762,458 | 1,643,347,808,829 |

The controls have different earlier optimizations. Each comparison produced identical C and IDE files. With native flags the two 96-module counts fell from 458,933,726,621 and 458,885,986,871 to 458,252,898,376 and 458,004,161,434. Using a masked vector store for a six-byte deletion link increased the 384-module count to 1,673,081,808,828. I retained the existing copy.

### Specialize the scoped entry import loop · `4f51f3a095`

The generated loop for the parser now calls the conversion and insertion functions directly. The generic closure allocation disappeared. With the heartbeat change held constant, the two 96-module runs took 456,786,831,968 and 456,589,267,814. The 384-module run fell from 1,665,946,042,672 to 1,663,637,399,054. All IDE and C files matched and the 200 selected tests passed.

### Ordinary stage 2 measurement at `6af00c55a2`

The fresh build used **37,705,876,594,350** user instructions and 46,937,105,030,687 including kernel work. The ordinary build at `dca2e8d5a4` used 551,037,929,669 more user instructions. All 18,477 jobs completed without warnings or errors. The trace check found exactly one build for each of 8,797 Mathlib modules and 430 dependency modules with the pinned compiler. Against `dca2e8d5a4`, all IDE files and normalized IR signatures matched. The C changed in 135 modules and normalized IR bodies in nine. The verification failure described above applies to this revision.

### Trials with older imports

Inlining `Environment.find?` passed 178 focused tests. The wider replay crashed on `Mathlib.Algebra.Order.Interval.Basic`. I found 36 changed native signatures in the generated code compared with the compiler that built those imports. The crash occurred in allocation and its cause is unconfirmed. I excluded the incomplete count and left the change out.

### Combine parser entry conversion and insertion · `1ebd4f1b54`

Inlining both functions into the specialized import loop took 455,688,403,287 and 455,667,196,858 instructions. The 384-module count fell from 1,663,637,399,054 to 1,660,273,660,261 (−0.202%) with identical C and IDE outputs. All 201 tests passed, including the check for global and scoped parser entries.

### Defer increments across a size guard · `feff1d7970`

The impure LCNF of tree balancing projects the children of the two trees before it compares their sizes. On the balanced path the parents stay live and most of the references that were acquired for a possible rotation are dropped immediately. The RC pass now crosses projections, literals, other increments and borrowed natural-number arithmetic and comparisons. It can also cross the drop of the temporary product. It stops at a release of the parent, an unknown call or an exclusivity test.

The new C check reproduced both eager increments before the change. It also checks that an opaque call keeps them in place. Both stages passed all 35 tests, including the native rotations with shared children and large sizes. Across 2,884 generated C files the trial removed a net 480 calls of `lean_dec` and 167 calls of `lean_dec_ref`. Branch duplication added a net 32 `lean_inc` and 68 `lean_inc_ref` sites. These are static counts including the compiler itself.

Against `25999eb89c`, the 96-module counts fell from 457,781,752,208 and 457,689,601,018 to 457,010,578,584 and 457,079,903,799. The 384-module count fell from 1,669,513,616,725 to 1,665,790,557,193 (−0.223%). Two C files changed and every IDE file matched.

### Check the doubled product for overflow · `574cfbddd7`

For two tagged naturals, one unboxed operand times the other tagged word minus its tag gives twice the product. This fits into a machine word exactly when the product fits into a tagged natural. GCC and Clang have an overflow builtin for this operation. In the assembly for multiplying by three, the fast path uses one multiply and a branch on overflow. Other compilers retain the division check.

The native test checks transitions at 31 and 63 bits and products that overflow the unsigned word. Separate 32-bit and 64-bit probes passed one million iterations each using double-width arithmetic. The 179 selected tests passed. The control with the tagged natural equality change used 457,307,365,989 and 457,160,383,469 instructions on 96 files. This change used 456,549,038,760 and 456,581,081,060. The larger count fell from 1,666,440,029,401 to 1,664,186,409,037 (−0.135%). All C and IDE files matched.

### Two more trials

* Inlining twelve expression kind predicates passed 262 tests. The 96-module counts were 457,911,444,556 and 457,267,333,083. The larger count fell from 1,669,513,616,725 to 1,667,020,667,903. Five C files changed and the IDE files matched. The wide variation on the small sample warrants another independent check.
* On x86, a single comparison with one can distinguish signed greater (local decrement), unsigned below (persistent) and the slow path. Direct assembly branches passed 57 tests but increased the 96-module counts from 454,406,974,202 and 454,319,010,970 to 456,947,182,353 and 456,891,456,484. I discarded a separate incomplete attempt that overlapped relinking of the shared library.

### Further experiments before the combined build

* Splitting out the uncommon suffix tests in `looksLikeCodegenName` let the caller check the initial underscore directly. I updated the test to collect the dependencies needed by the C emitter. The 126 tests passed. The small sample improved from 457,596,589,078 and 457,624,921,224 to 457,369,272,544 and 457,227,681,081. The larger sample went from 1,667,691,313,647 to 1,667,695,706,623. I left the code unchanged.
* Decoding consecutive projections from a common base to groups of two through five passed 102 tests. The generated C for the test reads consecutive fields, including a run starting at index one. The 96-module results were 451,624,710,788 and 451,695,827,597. On 384 modules the count was 1,643,956,783,923 compared with 1,643,347,808,829 before the final refactoring of grouped releases. There was no clear benefit.
* When a traversal reuses the argument of an application and has left its function unchanged, it could avoid acquiring and immediately releasing the argument. This took 460,403,904,186 and 460,071,023,809 against a control of 455,699,366,959 and 455,722,564,105. All 133 tests passed. I rejected the extra branch.
* Skipping the spare constructor check only for `Expr.app` took 455,677,359,058 and 455,714,300,709 against the same control. All 55 tests passed. I retained the common allocation path.

### Combined compiler at `574cfbddd7`

The stage 1 build completed and the two overlapping groups passed 764 and 454 tests, including verification. The new compiler is the input for both the ordinary release and a profile-guided build using the same 25 training files as the previous experiment.

### Clean tuned stage 2 at `6af00c55a2`

The 25-file training run remapped 48,867 profile entries. I used the same ThinLTO import limit of 1,000 and 12 link jobs. The full build from fresh imports measured **32,166,037,947,216 user instructions** and 42,785,800,671,558 including the kernel. That leaves 2,166,037,947,217 user instructions to save for a result strictly below 30T. It is a reduction of 569,388,254,801 from the previous tuned run, which also used a different training set.

Lake completed 18,477 jobs without warnings or errors. The expected stage 2 built all 8,797 Mathlib and 430 dependency modules once. The ordinary and tuned outputs agreed on all 8,797 C, IR, IR signature and IDE hashes. The tuned compiler passed 5,487 of 5,488 tests. The one failure was the known pair of proofs in `Verif.Lean.ConstTrie` within the verification target. The next combined revision includes `1f6b696100`, which restores the original logical definition.

A fresh profile of 238,000 samples put 8.88% in the deletion worklist, 3.08% in interpreter dispatch, 2.81% in definitional equality, 2.11% in application construction, 1.91% in copying shared arrays and 1.89% in the slow reference release path. Parts of the allocator are inlined into the loops in this build.

### Transfer projected fields through a guard before reset · `d7da8d29cd`

In `PersistentHashMap.insertAux`, the projection of the entry array precedes the bounds test. The increment and reset only occur inside the successful branch. The compiler required both the projection and its increment immediately before the reset, so the exclusive path acquired a reference to the array and dropped the same reference through the parent.

Look up the defining projection in impure LCNF and transfer at most one reference per field. Leave the remaining increments in their original order. The shared path acquires the transferred references as before. The new checks cover the bounds test, repeated projections and aliased fields. All 74 selected tests passed at each stage.

| Ordinary compiler | 96 modules, run 1 | Run 2 | 384 modules |
| --- | ---: | ---: | ---: |
| `25999eb89c` | 457,781,752,208 | 457,689,601,018 | 1,669,513,616,725 |
| Guarded reset | 456,408,974,130 | 456,354,379,556 | 1,663,626,367,889 |

The larger sample saved **5,887,248,836 instructions (0.353%)**. Two C files changed in the small sample and six in the larger one. Every IDE file matched. Across generated Lean, Lake, Init and Std C, 9,623 calls dropping an unused field disappeared in files whose size changed. The shared path also replaced 3,624 pointer-only increments with checked increments. I am testing whether preserving the flags of the original increment removes that cost.

### Further name and cache experiments

* Forcing the long-name equality loop out of line took 458,449,128,734 and 458,277,814,802 instructions against 458,252,898,376 and 458,004,161,434 on the native C++ control. Comparing up to 64 bytes of short names with a masked vector load as well took 458,390,874,143 and 458,289,670,641. Each version passed 143 tests including equal-hash strings with embedded zeros. I left the original code in place.
* Moving imported-constant cache misses out of line passed 38 tests. The small runs took 456,633,540,259 and 456,893,130,419. On the larger sample the count rose from 1,664,999,033,220 to 1,665,251,481,180. A separate fast path for identical key pointers in the first slot passed the same tests but cost 457,105,130,919 and 457,115,017,100, compared with 456,739,230,910 and 456,678,933,566. Neither version is included.

An extra comparison for identical expression pointers after the system checks in definitional equality passed 178 tests. The 96-module counts increased from 454,763,848,679 and 454,869,159,554 with the shape guards to 455,131,133,568 and 455,090,996,047. I kept the existing equality check.

### Ordinary stage 2 after the verification fix · `574cfbddd7`

The fresh build at this revision took **37,256,710,680,119 user instructions** and 50,507,278,294,476 including the kernel. The user count fell by 449,165,914,231 (1.19%) from the previous ordinary build and by 10,652,819,831,397 (22.24%) from stock stage 2. Kernel instructions increased on this run. All 18,477 jobs completed without warnings or errors. The Lake log and traces show 8,797 Mathlib modules and 430 dependencies built once each with the intended compiler.

Compared with `6af00c55a2`, all 8,797 IDE files matched. The generated C changed for 192 modules and IR bodies for 176, after ignoring the 80-byte file header. All IR signatures matched. The combined compiler passed both groups of 764 and 454 selected tests, including verification of the two affected proofs in `ConstTrie`.

### Additional ordinary stage 2 comparisons

These are paired replays using the same module imports within each pair. The controls differ, so the differences cannot be added together to predict a clean build.

| Commit | Change | 384 modules before | After | Saved |
| --- | --- | ---: | ---: | ---: |
| `5c064979b6` | Check for a let expression before zeta reduction | 1,659,402,057,014 | 1,657,111,135,999 | 2,290,921,015 |
| `433efc80bc` | Stop looking for assigned expression variables in prefixes with only universe variables | 1,664,164,981,922 | 1,663,448,984,722 | 715,997,200 |
| `bbbf8ade82` | Preserve the heap pointer flags on the shared path of a reset | 1,663,626,367,889 | 1,660,642,223,021 | 2,984,144,868 |
| `6f84977cc5` | Skip the cache for empty universe substitutions | 1,664,999,033,220 | 1,663,872,589,354 | 1,126,443,866 |
| `4a48d3d459` | Sink field increments past references acquired at the start of a branch | 1,665,946,042,672 | 1,665,098,651,225 | 847,391,447 |
| `20348c346c` | Borrow a projected value through a case split | 1,669,513,616,725 | 1,666,334,146,710 | 3,179,470,015 |

The expression changes passed 178, 135 and 227 selected tests, respectively. Both stages passed the 62 reset tests. Keeping the original increment flags removes a scalar test when the field is already known to be a pointer. The parent of a reset must also be a heap object.

With the heartbeat check inlined, the trace-disabled branch of `isExprDefEqAuxImpl` had three unnecessary pairs of increments and decrements. The branch first retained some other fields. Moving the increments past just those retentions exposed the cancellations. The two stages passed 47 and 60 tests.

In `ScopedEnvExtension.getState`, the old code retained a list from a state object, released the object, tested the list, projected through its head, retained the result and released the list. Keeping the parent through the projections saves the operations on the list. The rewrite requires both arms to have known constructors and the parent drop to have no specialized layout. In the non-scalar arm, it stops at the first operation other than a projection and requires a retain of the result followed by a drop of the discriminant. Both stages passed 52 tests.

All six comparisons matched on every IDE file. The shared reset and discriminant rewrites changed 64 and two C files respectively. The other four comparisons matched on C as well.

### Additional trials

* Allowing a release between a call and the case split on its IO result reduced the 384-module count from 1,669,513,616,725 to 1,668,132,732,623. A second sample increased from 1,612,973,776,914 to 1,613,130,415,819. The small sample also cost more. I am testing the combination with a related rewrite that avoids a reset of the wrapper.
* Reloading the object tag only on the non-constructor path passed all 57 selected tests. The 96-module counts rose from 458,252,898,376 and 458,004,161,434 to 458,207,409,975 and 458,270,018,831. I left it out.

### Tuned stage 2 measurement at `574cfbddd7`

The new compiler took **31,947,317,566,314 user-space instructions** and **42,950,680,320,703** including the kernel. That saves 218,720,380,902 user instructions (0.68%) from `6af00c55a2` using the same training set. The ordinary and tuned builds differ by 5,309,393,113,805 user instructions (14.25%).

The clean Lake build finished 18,477 jobs with no warnings or errors. All 8,797 Mathlib modules and 430 dependencies were built once by the expected stage 2. The ordinary and tuned builds matched on all 8,797 C, IR, IR signature and IDE hashes.

A fresh profile collected about 235,000 user-space instruction samples on the 96-module replay. The deletion worklist accounted for 8.17%, interpreter dispatch 3.13%, definitional equality 2.75%, application construction 2.10%, the slow reference release 1.96%, shared array copies 1.91% and the specialized 32-element array decrement 0.60%. Some of the change in worklist attribution comes from moving this last loop into its own function.

### Use a static size bound in the deletion queue · `b75d488e03`

The worklist used the low bit of a link to distinguish constructors above mimalloc's small allocation API limit. The bundled allocator uses a larger limit to decide which objects go on small pages. The 64-bit runtime can use the small page lookup for every queued constructor when the largest layout fits even after padding, profiling metadata and rounding to the next size class. The allocator uses its general free path on configurations where the bound or page alignment does not hold.

On the native C++ control with the grouped array release, 96 modules went from 458,252,898,376 and 458,004,161,434 to 457,292,256,438 and 457,303,568,930 instructions. The larger sample fell from 1,671,952,314,193 to 1,669,416,918,401 (−0.152%). Every C and IDE file matched. All 57 tests passed, including finalizer-order checks for every constructor field count from 0 to 255 with four sizes of scalar payload.

### Return the argument in a boxed selector · `1e0ea1b6ef`

The boxed entry point owns each argument. If the body returns a reference parameter directly, the boxed entry can forward its own reference, leaving explicit RC to drop any other arguments. This avoids calling the borrowed entry, retaining the result and dropping the input. The optimization excludes external implementations and scalar, void and erased results.

The stage 2 replay at `25999eb89c` fell from 457,781,752,208 and 457,689,601,018 to 457,197,780,720 and 457,354,187,029. On 384 modules it fell from 1,669,513,616,725 to 1,666,425,795,426 (−0.185%). All IDE files matched and 54 C files changed in the larger sample. The 35 tests passed at both stages. The native cases include heap naturals, aliased arguments and partial applications.

### Skip empty collectors in parser metadata · `a8f70e77c6`

Composing two parsers creates functions to collect tokens and syntax kinds. A collector that is the default identity can be skipped. The implementation checks pointer equality against a function proved equal to the identity. A missed match just composes the functions as usual. Returning the chosen function inside a `ULift` keeps the choice at parser construction time and avoids a closure on the empty paths.

An earlier version changed the generated arity of a parser helper, and eight modules exited with signal 11 when run with the old imports. I discarded that version. With the revised implementation, 147 tests passed and the two 96-module replays went from 455,677,359,058 and 455,714,300,709 to 454,168,225,869 and 453,959,969,656. The 384-module replay went from 1,659,846,658,093 to 1,655,558,869,838 (−0.258%). All C and IDE files matched.

### Combined stage 1 checks · `27c8fa4f54`

Two compiler trace expectations needed updates. The shared reset path uses pointer-only decrements and boxed selectors return their owned arguments directly. After checking the traces, both groups of 772 and 456 tests passed. Their coverage overlaps.

### Cross-module regression and fix · `5475029e75`

The first fresh Mathlib build at `a8f70e77c6` failed in 12 modules. I excluded its partial instruction count. The interpreter reported missing private `_boxed` declarations. A reference to a boxed function inherits meta visibility from its base declaration. Before the selector change, a call in the wrapper's body kept this dependency visible to meta inference. An identity wrapper no longer makes that call. The generated C still had both definitions, but the exported IR lacked the wrapper.

I reproduced this with a module exporting an array of selectors and a second module that imports it and calls them in `run_meta`. The compiler now includes the base declaration when it traverses the meta dependencies of a boxed function. The reproducer and 85 tests passed, including the module package and verification. The small replays used previously built imports and missed this problem. A clean downstream build is essential for changes to exported IR.

The ordinary rebuild uses the fix in both stages. The profile-instrumented training compiler was already built at `a8f70e77c6`. For the tuned experiment I applied the meta fix and the trace updates to the stage 2 sources before building them. I will compare its outputs with the ordinary rebuild.

### Array modification in loops · `6b2b104004`

The C emitter can use the original array directly for `Array.ensureExclusive` when it has proved uniqueness. In particular, `Array.modify` on an array carried round a tail-recursive loop can check on entry, and omit subsequent checks if all back edges supply exclusive arrays. Saving a snapshot in an accumulator prevents the optimization.

On the ordinary stage 2 control at `25999eb89c`, the two 96-module counts fell from 457,781,752,208 and 457,689,601,018 to 457,464,188,248 and 457,384,460,599. The larger sample fell from 1,669,513,616,725 to **1,667,545,053,377** (−0.118%). One C file changed in the small sample and three in the larger one. All IDE files matched. All 96 focused tests passed at each stage.

### Constant expression metadata · `c5f3401dc8`

While hashing a constant's universe levels, combine the cached flag bits with a bitwise OR. This avoids two extra searches for parameters and metavariables. The logical definition still uses the list hash and both searches. With the parser collector change fixed on both sides, the 96-module counts fell from 454,168,225,869 and 453,959,969,656 to 454,047,315,632 and 453,861,283,952. The larger sample fell from 1,655,558,869,838 to 1,654,682,414,779 (−0.053%). All C and IDE files matched and 197 tests passed.

### Other experiments on the ordinary compiler

* Inlining a callback on module entries saved 502,710,880 instructions on 384 modules, but the resulting C retained the array when the checked access and its panic fallback met. Splitting the fallback out of line let the success branch borrow the array. However, it allocated a closure before the bounds check. All 125 tests passed and the counts rose to 458,607,829,173 and 458,547,173,712 from 457,596,589,078 and 457,624,921,224. I excluded both versions and am testing a general change to move closure allocation into the branch that uses it.
* Updating existing parser categories in the persistent hash map took 1,663,938,641,698 instructions against 1,663,872,589,354. Taking the registry through a mutable reference update as well took 1,664,352,577,895. All 158 and 159 tests passed respectively. The larger replays matched on C and IDE outputs. I excluded both changes.

### Share small bound variables · `3f22a61ea1`

The executable implementation of `mkBVar` reuses immutable expressions for indices below 64. Larger indices go through the ordinary constructor. An equality budget test intentionally compares two separate allocations and checks that they are pointer-distinct. I switched the test inputs to the raw `Expr.bvar` constructor, retaining both the pointer and budget assertions. All 133 focused tests passed.

At `25999eb89c`, the 96-module counts fell from 457,781,752,208 and 457,689,601,018 to 457,051,919,933 and 456,976,342,412. On 384 modules the count fell from 1,669,513,616,725 to **1,665,490,122,862** (−0.241%). Every C and IDE output matched.

### Ordinary stage 2 with the boxed selector fix · `5475029e75`

The fresh Mathlib build took **36,762,242,663,608 user instructions** and 46,902,054,361,924 including the kernel. This saved 494,468,016,511 (1.33%) against the ordinary build at `574cfbddd7`. All 18,477 jobs completed with no warnings or errors. The logs and traces show 8,797 Mathlib modules and 430 dependency modules built once using the intended compiler. All 8,797 IDE files and IR signatures matched the preceding build after excluding the IR file headers. C output changed for 2,397 modules, and IR bodies changed for 2,397. The selector reproducer passed with both stages.

### Persistent closures · `71f8e18ffd`

Use a direct tail call for persistent binary functions with one or two captures, and for closed persistent ternary functions. The captures of a persistent closure stay alive. The partial and oversaturated cases still use the general dispatch code.

With IO reset forwarding enabled on both sides, the 96-module measurements fell from 457,545,769,103 and 457,587,517,868 to 457,300,496,393 and 457,274,834,236. The 384-module count fell from 1,667,889,874,176 to **1,665,751,845,198** (−0.128%). C and IDE outputs matched. All 47 tests passed, including repeated calls to persistent functions and a partially applied local function.

### Delay allocation of partial applications · `87ae87c9fc`

When only one branch needs a closure, move its allocation into that branch. A typical example is an error handler built before an IO call. Perform this transformation before the compiler assigns ownership, so it knows which captures have to remain live. Only projections adjacent to the branch can move under the existing projection rule.

Against the ordinary compiler at `25999eb89c`, two runs fell from 457,781,752,208 and 457,689,601,018 to 456,887,084,213 and 456,679,149,866. On 384 modules the count fell from 1,669,513,616,725 to **1,663,990,731,162** (−0.331%). All IDE files matched. Seven C files changed in the smaller sample and 15 in the larger one. The two stages passed 105 and 103 selected tests respectively.

### IO success values and reset tokens · `48d46b8e7b`

A local worker can return the payload of a successful IO operation directly, even if its caller had planned to reuse the result constructor. The caller can take the shared branch of an expanded reset and pass the empty reuse token to its continuation. The payload is already owned. The compiler checks that the continuation does not read the original result.

In isolation on `25999eb89c`, the two small counts fell to 457,545,769,103 and 457,587,517,868. On 384 modules the count fell from 1,669,513,616,725 to **1,667,889,874,176** (−0.097%). Seven C files changed and all IDE files matched. The 12 focused tests passed at each stage. With the other pending emitter changes, 88 tests passed including module and verification tests.

### Unwrap results across releases · `1188a00c92`

A call using a temporary borrowed argument can have its releases between the call and the result match. Keep those releases in place and use the unwrapped worker for a local IO or Option result. The tests check where the releases occur and verify success, failure and escaping values.

With reset forwarding already present, adding this rule lowered the 384-module counts from 1,667,889,874,176 to **1,667,129,275,336** and from 1,611,268,648,441 to **1,611,056,032,294** on a second sample. The smaller counts were 457,601,412,903 and 457,560,663,817. All 61 tests passed on the combined experiment. Both large comparisons against the unmodified compiler had identical IDE outputs. Seven and 11 C files changed, respectively. On its own, without forwarding through resets, this rule gave inconsistent results across the two large samples.

### Scalar copies from nested projections · `1fee1b4d62`

A sequence of projections from a borrowed parameter also has a live owner when copying scalar fields. The C emitter follows the chain back to the parameter. This added eight combined copies across four generated Lean files.

The next set of replays uses `5475029e75` for the compiler and the fresh imports at `574cfbddd7`. The two 96-module counts fell from 424,644,274,243 and 424,824,438,775 to 424,568,285,802 and 424,687,674,449. The 384-module count fell from 1,547,276,736,724 to 1,546,770,876,435 (−0.033%). A second sample went from 1,493,618,813,888 to 1,493,566,369,225 (−0.0035%). The change is small compared with run-to-run variation. All sampled C and IDE outputs matched and 89 tests passed at each stage.

### Instantiate metavariables without temporary state references · `b0f96213a1`

The primitive returns the updated metavariable context together with the expression. Reordering that pair directly removes the need for a temporary cache, state references and a closure. I discarded a separate version that also changed the monadic caller. It changed the generated arguments of `instantiateMVarsIfMVarApp`, breaking the replay against old imports. The revised version keeps the caller intact.

The test tactic in `try_heartbeats` finished within its lower budget after the change. Increasing its work from 10,000 to 15,000 iterations exercises both budgets again. The assertions still require a timeout at 100, success at 500 and the corresponding suggestions in each case. All 166 tests passed.

With the small bound variable table enabled on both sides, the counts fell from 457,051,919,933 and 456,976,342,412 to 455,133,525,425 and 454,916,094,949. The 384-module count fell from 1,665,490,122,862 to **1,658,979,663,568** (−0.391%). Every IDE file matched. Four C files changed in the small sample and nine in the large one.

### Other branch placement trials

Moving constructors with only object fields into their sole use arm saved 1,666,689,369 instructions on one 384-module sample and cost 196,613,523 on another. All 144 selected stage 2 tests passed. I left the general constructor change out of the combined compiler.

### Tuned stage 2 with the boxed selector fix

The clean build took **31,381,287,838,115 user instructions** and **40,977,197,159,829 total instructions**. The user-space count fell 566,029,728,199 (1.77%) from the previous tuned build. Tuning saved 5,380,954,825,493 instructions relative to the ordinary compiler in this round.

I trained on the same 25 files as before using `a8f70e77c6`. The stage 2 checkout reported that revision and included the meta inference fix and trace updates from `5475029e75`. LLVM discarded profile counts for the changed IR meta function and several executable entry points. The boxed selector reproducer passed. The Mathlib build completed all 18,477 jobs without warnings or errors. I checked that all 8,797 Mathlib modules and 430 dependency modules were built once using this compiler. Across all 8,797 Mathlib modules, the ordinary and tuned builds produced identical C and IDE files by Lake hash. The raw IR and signature hashes differed with the revision. Comparing the bodies after skipping the first 80 bytes gave zero differences for both file types.

The latest profile had 18,221 instruction samples (7.84%) in the deletion worklist, 3.22% in interpreter dispatch, 2.75% in definitional equality, 2.16% in application constructors, 1.93% in shared array copies and 1.80% in the slow decrement path.

### Combined builds at `b0f96213a1`

The two groups of 781 and 456 tests passed after the stage 1 build. The groups overlap. This round uses the boxed selector fix in both stages and in profile training.

### Kernel universe substitution · `a0125a29fb`

Replacing levels calls a fixed operation at every node, so a direct traversal avoids a function wrapper and an optional result for each level. The tests compare kernel types and unfolded values with Lean substitution across binders, repeated parameters, `max` and `imax`. They also check arity errors. All 206 selected tests passed, including verification.

Using the ordinary stage 2 compiler from the IO reset experiment, the 96-module counts fell from 457,545,769,103 and 457,587,517,868 to 456,699,005,594 and 456,753,940,510. The 384-module count fell from 1,667,889,874,176 to **1,664,476,405,459** (−0.205%). All sampled C and IDE outputs matched.

### Lazy delta reduction · `0b80f5706e`

The kernel already retrieved the declaration and checked its value and universe arity when choosing which side of an equality to unfold. Keeping that result avoids another environment lookup. The argument collector returns the head of the application too. Tests cover equal and unequal definitions, opaque declarations, partially applied functions and malformed universe arguments. All 285 selected tests passed, including verification.

Against the experiment that specialized persistent map insertion for names, the 96-module counts fell from 457,813,976,880 and 457,515,548,103 to 457,465,012,939 and 457,207,547,147. The 384-module count fell from 1,668,839,417,579 to **1,666,682,251,084** (−0.129%). All C and IDE files in both samples matched. The insertion change itself regressed on one sample and is excluded.

### Other measurements after the boxed selector fix

* Cancelling a retain just before a tag test and the matching drop in every heap arm saved only 57,272,961 instructions on 384 modules. Also borrowing the payload across one direct call saved 174,809,971 against the same control of 1,665,098,651,225. All 69 tests passed at each stage. The effect was too small to accept on one sample.
* Delaying the closure in the reducibility query raised the two 96-module counts from 456,887,084,213 and 456,679,149,866 to 457,890,148,052 and 457,554,300,028. All 154 selected tests passed. Borrowing the configuration when changing transparency also increased the count despite 164 passing tests.
* Inlining the state lookup in the asynchronous extension passed 126 tests but three replay processes crashed against the old imports. I discarded that comparison and left the change out.

### Ordinary stage 2 at `b0f96213a1`

The full build took **36,301,449,133,679 user instructions** and **45,344,646,563,920 total instructions**, saving 460,793,529,929 user instructions (1.25%) over the previous ordinary compiler. Lake completed all 18,477 jobs without warnings or errors. The expected compiler built each of the 8,797 Mathlib modules and 430 dependencies once. Comparing against `5475029e75`, all Mathlib IDE files matched and 430 generated C files changed. Excluding revision headers, all IR signatures matched and 359 IR bodies changed.

### Share the universe substitution visitor · `09729890ac`

The kernel and `Expr.instantiateLevelParams` can share a traversal because a substitution of universe parameters is independent of binder depth. This also lets the kernel reuse substitutions for the last two lists of levels. Each implementation keeps its own operations for compound levels. I extended the test with repeated products in multiple orders and checked both type inference and unfolding.

Adding this traversal to the trial of `a0125a29fb` took the two 96-module counts from 456,699,005,594 and 456,753,940,510 to 455,044,608,283 and 455,104,239,113. The larger count fell by **6,376,446,581** to **1,658,099,958,878** (−0.383%). All C and IDE outputs matched. The stage 2 trial passed 206 tests and the combined stage 1 passed 214, including verification.

### Forwarded and fresh optional results · `8be091bbd0`

A local function can construct `some x` in one branch and forward an existing option in another. When the caller immediately matches the result, the C worker now returns the fresh payload directly. On a forwarded result it unwraps the existing container, transferring or retaining the payload according to ownership. The worker reserves C `NULL` for absence. A boxed zero remains a valid payload, including the inner `none` of `some none`. The external convention and escaping uses keep their original representation. I restricted the additional workers to functions of at most 256 LCNF nodes with a direct `some` return.

Using the ordinary compiler at `b0f96213a1` with imports from `5475029e75`, the two 96-module counts fell from 420,069,187,288 and 419,946,299,507 to 419,861,898,527 and 419,843,768,188. The larger count fell from 1,528,480,715,791 to **1,527,296,338,422** (−0.077%). All IDE outputs matched. Four and 16 generated C files changed. The trial passed all 93 tests at both stages. The committed version explicitly checks the constructor name on the fresh paths and passed 106 stage 1 tests.

### Keep the equality cache kind separate · `c8b3813eeb`

Lookup and insertion can take the kind and key separately, avoiding an allocation and a projection of `DefEqCacheKeyInfo`. The public type remains available. The tests check both orders of the arguments, custom unfolding, transparency changes, and the isolation of transient and permanent entries. All 343 selected stage 2 tests and 353 combined stage 1 tests passed.

Against the universe visitor trial, the smaller counts fell to 454,247,373,638 and 454,248,134,000. The 384-module count fell from 1,658,099,958,878 to **1,656,236,578,811** (−0.112%). All sampled C and IDE files were identical.

### Additional screening

* Reusing the universe arity check at two internal call sites passed 285 tests, including extra checks of unsafe and malformed declarations. The larger count fell only from 1,666,682,251,084 to 1,666,644,356,408. I kept the original checks.
* For shared arrays of length 32, I tried updating unique positive local counts with AVX-512 gather and scatter, falling back on duplicate pointers or nonlocal counters. After compressing out scalar slots the savings were 644,920,442 and 64,211,768 instructions on two 384-module samples. Directly masking the scalar slots saved 970,938,277 and 353,888,886 on the same samples. Each version passed 58 tests. The gains are small relative to the cost of an extra platform-specific path, so I have kept this experimental.

### Store the persistent declaration in a global cache entry · `ba32e171db`

An entry in an owned cache needs a pointer to the next entry for destruction. The global cache never uses that list. Reuse the space to record the first projection of the cached pair when it has no reference counter. A scalar denotes absence in a constant lookup. A null pointer means that the projection still needs to be retained. The ordinary pair and module-index operations are unchanged.

On the ordinary native trial with the array copy experiment held constant, the 96-module counts fell from 424,530,767,457 and 424,640,896,160 to 424,080,427,325 and 424,044,016,712. The larger count fell from 1,545,799,938,158 to **1,544,780,645,859** (−0.066%). All sampled C and IDE files matched and all 81 tests passed. The regression uses positive and negative lookups on global and owned caches, including entries first populated by module index requests.

### Interpreter and expression comparison experiments

* A return flag in the decoded instruction let the interpreter skip dispatch of an immediate return after selected operations. All 102 tests passed. The smaller counts fell to 419,714,468,778 and 419,646,542,960, but the larger one rose from 1,527,296,338,422 to 1,527,964,360,709. I left the interpreter alone.
* Checking pointer identity on every application prefix during unbudgeted expression comparison passed 313 tests. It saved a little on 96 modules but increased the larger count from 1,666,644,356,408 to 1,666,826,564,938. The budgeted comparison stayed untouched.

### Tuned stage 2 at `b0f96213a1`

The 25-file training build used **31,085,238,198,252 user instructions** and **41,716,244,045,319 total instructions** on a fresh Mathlib build. This saves 296,049,639,863 user instructions (0.943%) over the previous best and 35.07% from the original 47.872T measurement. Getting below 30T requires another 1,085,238,198,253 user instructions (3.49%).

Lake completed all 18,477 jobs. The 8,797 Mathlib modules and 430 dependencies built once with the intended compiler, with zero warnings or errors. All 8,797 C, IDE, IR and IR signature hashes matched the ordinary build at the same revision. When linking Lean, LLVM discarded mismatched profile counts for the five executable entry points.

### Collect application arguments directly · `01186b765a`

The C for `getAppArgsAux` recursively walks to the head and appends arguments one at a time. The new native entry point counts the spine and fills the exact-size result backwards. It retains every argument once and never recurses. The logical definition stays in Lean. A stage 0 interpreter that lacks the entry point uses the Lean implementation.

On the ordinary `b0f96213a1` build, 96 modules fell from 420,069,187,288 and 419,946,299,507 to 419,379,558,098 and 419,592,096,419. The 384-module replay fell from 1,528,480,715,791 to **1,527,365,072,011** (−0.073%). All IDE files matched. C changed for one and three files respectively. All 153 stage 2 checks and 220 combined stage 1 checks passed.

### Use the heads of both applications in the quick check · `5cfda7149f`

When both sides are applications, the quick matcher can succeed by expression equality or by processing a metavariable head. If neither head is a metavariable, the rigidity check can inspect the same two heads. Keep the ordinary path for all other inputs. Both the trace and the system check precede this shortcut.

| Version | 96 modules | Repeat | 384 modules |
| --- | ---: | ---: | ---: |
| Cache kind passed separately | 454,247,373,638 | 454,248,134,000 | 1,656,236,578,811 |
| Test equality before the heads | 453,473,969,095 | 453,146,750,964 | 1,652,848,279,560 |
| Test the heads first | 453,437,576,889 | 453,649,398,508 | 1,653,852,261,585 |

The final version saves 2,384,317,226 instructions (0.144%) on the larger sample. I chose it because testing equality first can repeat an expensive comparison on metavariable-headed applications. Both trials passed 344 tests and matched all sampled C and IDE files. The combined stage 1 passed 356 tests.

### More rejected variants

* At a constant root, avoiding initialization of the comparison cache and comparing the universe lists by pointer first took 457,250,405,493 and 457,315,465,177 instructions, slightly more than the shared-prefix trial. All 314 tests passed.
* In expression replacement, returning a sentinel for unchanged children of applications avoided some references. It raised the counts to 421,737,393,683 and 421,491,865,951 from 419,379,558,098 and 419,592,096,419 with direct argument collection. All 141 checks passed.
* Using x86 flags to skip the second load when retaining a persistent object took 454,959,802,255 and 455,381,728,143 versus 454,406,974,202 and 454,319,010,970. The extra branch on local counts outweighed the saving. All 58 checks passed.

### Verify the shared bound variable · `6e323c4868`

The full tuned suite passed 5,514 of 5,515 tests with verification enabled. The remaining test, `elab/KyleAlg.lean`, counted one fewer node in each of 15 expression graphs. I counted distinct pointers by bound-variable index across these graphs. Both earlier controls had 37 nodes for index zero, compared with 22 in the isolated bound-variable trial and 22 in the combined build. Index one stayed at 21 throughout. I updated only the expected counts. Both stages passed all seven checks on rerun, including the printed expressions and their sizes.

### Additional trials

* Carrying array uniqueness to a join parameter when every jump supplies a unique array gave 63 additional exclusive pushes in 21 Lean C files and no additional exclusive sets. On 96 modules the counts went from 420,069,187,288 and 419,946,299,507 to 419,989,512,445 and 419,904,882,912. On 384, 1,528,480,715,791 became 1,528,299,489,164 (−0.012%). All 36 tests passed at both stages and all sampled outputs matched. This gain was too small to justify the analysis.
* Borrowing the inputs to free-variable collection took 424,223,196,316 and 423,979,579,849 compared with 424,080,427,325 and 424,044,016,712. Combining lookup and insertion took 424,457,517,423 and 424,399,351,156. Both trials passed all 84 tests. Neither reduced instructions consistently.

### Train on more theorem proofs in Init and Std · `b0f96213a1`

I added 12 files that exercise proof elaboration. All training inputs came from the Lean source tree. I kept the original profile for the 25 files and collected a separate profile in a fresh directory for the additional files, with the same instrumented stage 2 and the same Lean flags. The merge weights each of the additional profiles three times. After merging, remap paths as in the earlier recipe and use the same ThinLTO import limit of 1,000 with 12 link jobs.

```bash
proofs=$(mktemp -d)
(
  cd "$instrumented/src"
  export LEAN_SYSROOT="$instrumented/build/release/stage1"
  export LEAN_PATH="$LEAN_SYSROOT/lib/lean" LEAN_NUM_THREADS=4
  export LLVM_PROFILE_FILE="$proofs/%m.profraw"
  "$LEAN_SYSROOT/bin/lean" --version
  for x in Init/Data/BitVec/Lemmas Init/Data/Int/DivMod/Lemmas Init/Data/Vector/Lemmas \
    Init/Data/Rat/Lemmas Init/Data/UInt/Lemmas Init/Data/Range/Polymorphic/IntLemmas \
    Init/Data/Option/Lemmas Std/Data/ExtDHashMap/Lemmas Std/Data/DTreeMap/Internal/Lemmas \
    Std/Data/DTreeMap/Raw/Lemmas Std/Data/HashMap/Lemmas Std/Data/TreeSet/Lemmas
  do
    mkdir -p "$proofs/$(dirname "$x")"
    "$LEAN_SYSROOT/bin/lean" "$x.lean" --setup "$LEAN_SYSROOT/lib/temp/$x.setup.json" \
      -o "$proofs/$x.olean" -i "$proofs/$x.ilean" -c "$proofs/$x.c"
  done
  llvm-profdata merge -output="$proofs/proofs.profdata" "$proofs"/*.profraw
  llvm-profdata merge -output="$proofs/train.profdata" --weighted-input="3,$proofs/proofs.profdata" \
    "$profile/train.profdata"
)
profile=$proofs
```

| Training set | 96 modules | Repeat | 384 modules | Mathlib from scratch |
| --- | ---: | ---: | ---: | ---: |
| 25 files | 357,998,810,186 | 358,064,011,811 | 1,309,800,691,358 | 31,085,238,198,252 |
| 25 plus 12 proofs | 357,214,315,646 | 357,051,205,943 | 1,306,267,266,457 | **31,004,163,140,937** |

The larger training set saved 81,075,057,315 user instructions (0.261%). Including kernel execution, the fresh build took 41,501,985,101,279 instructions. Lake completed 18,477 jobs and built all 8,797 modules and 430 dependencies once with the intended compiler. There were no build warnings or errors. All sampled IDE and C outputs matched. All 8,797 C, IDE, IR and signature hashes matched the ordinary build. LLVM remapped 49,851 profile entries and discarded stale counts for five executable entry points when linking Lean.

The complete stage 2 suite passed all 5,515 tests with verification enabled. The test tree included the expected bound-variable counts from `6e323c4868`.

### Inline cached expression properties · `c9de6b0a93`

Reading the packed expression word at the call site exposes the shifts and masks to the C optimizer. For example, the generated C for `Mathlib.Tactic.Spread` now uses one `lean_expr_data` load to test both metavariable bits. All 155 isolated checks passed. The 96-module counts dropped from 419,379,558,098 and 419,592,096,419 to 417,463,368,127 and 417,633,512,221. The larger replay dropped from 1,527,365,072,011 to **1,521,023,812,148** (−0.415%). All 384 IDE outputs matched and nine C files changed.

The combined compiler exposed a dependency in the eta-contraction test. Once `hasMVar` is inlined, the function passed to `find?` contains the two bit tests and is no longer a trivial lambda. The test now supplies a local non-inlined predicate (`53c27ca7ff`). It still requires the two-instruction trace with no lifted closure.

### Skip equal arguments without metavariables · `c443c040b5`

When corresponding arguments are equal and contain no metavariables, most of the first pass over application arguments can be skipped. Instance arguments can still trigger synthesis in the second pass. Tracing also needs the original calls to report nested equalities. The first trial removed five lines from `isDefEqCheckAssignmentBug.lean`. I kept both cases on the existing path.

Against the head check at `5cfda7149f`, the 96-module results fell from 453,437,576,889 and 453,649,398,508 to 452,763,414,311 and 452,651,237,819. On 384 modules, 1,653,852,261,585 became **1,651,653,532,289** (−0.133%). All sampled outputs matched and all 345 checks passed. The two combined stage 1 groups passed 160 and 357 checks.

### Dispatch unary calls from IR · `5a939ddda3`

With a single object argument, known native functions can receive that argument in its register and return an object, byte, 32-bit word or 64-bit word directly. The interpreter still pushes a frame and checks that the signature matches. Extern functions and other signatures stay on the general path.

With the experimental array join analysis held constant, replaying 96 modules took 419,696,682,900 and 419,625,749,969 instructions versus 419,989,512,445 and 419,904,882,912. On 384 modules, 1,528,299,489,164 fell to **1,527,473,412,947** (−0.054%). All C and IDE files matched and all 101 tests passed.

### Compare short components of names · `68eec13d18`

For strings of at most seven bytes, load a word ending at the trailing zero from each string object. A shift discards the bytes belonging to the length field before the data. This handles embedded zeros without reading past the allocation and uses the existing fallback on other targets.

With the earlier native name and expression changes fixed, the 96-module counts fell from 457,250,405,493 and 457,315,465,177 to 456,734,281,677 and 456,728,982,985. On 384 modules, 1,665,677,221,026 fell to **1,664,034,431,762** (−0.099%). All sampled C and IDE outputs matched and all 81 checks passed. The combined build passed 172 checks including direct interpreter calls and native comparisons.

### Combined build at `68eec13d18`

The ordinary and profile-guided stage 2 builds use this revision with the updated eta-contraction test. The stage 1 compiler passed 792 and 462 checks in overlapping groups after the test adjustment. The profile uses all 37 files from the previous experiment.

A separate experiment shared the two expressions for `Prop` and `Type` in `mkSort`. It passed 166 checks but the implementation substitution changed the compiled symbol. Several old imports failed to resolve `Lean.mkSort` in the interpreter. I stopped that replay and excluded its counts.

The fresh ordinary build used **35,758,425,790,395** user instructions, down 543,023,343,284 (1.496%) from `b0f96213a1`. The total including kernel instructions rose from 45,344,646,563,920 to 46,933,626,442,627. The pinned compiler built each of the 8,797 Mathlib and 430 dependency modules once. All 18,477 jobs completed without warnings or errors. All IDE hashes matched. Generated C changed in 417 modules. With the revision headers excluded, all IR signatures matched and 260 IR bodies changed.

### Inline expression tag tests · `beae8100f8`

Twelve small predicates now let callers branch on the constructor directly. The generated C test checks a sequence of four tag tests. On the native build with application argument collection and inline expression flags, the two 96-module results fell from 417,463,368,127 and 417,633,512,221 to 417,150,888,323 and 417,331,330,386. The 384-module result fell from 1,521,023,812,148 to **1,519,621,601,280** (−0.092%). All IDE files matched. Two and five C files changed in the respective samples. The trial passed 179 checks, and the combined stage 1 build passed 327.

### Reuse the head checks during definitional equality · `622fe435ae`

When both inputs are known to need no core reduction, skip constructing the unchanged pair. If instantiation leaves the inputs physically unchanged, the expensive comparison can reuse the earlier decision. Reducing natural numbers, unfolding definitions and checking projections still run.

Using the same build as the equal argument experiment, 452,763,414,311 and 452,651,237,819 fell to 452,143,338,099 and 451,993,088,213. On 384 modules, 1,651,653,532,289 fell to **1,650,357,862,526** (−0.078%). All sampled C and IDE files matched. The trial passed 333 checks and the combined stage 1 build passed 344.

### Additional experiments

* Returning both fields of a fresh pair directly from a local C worker changed 140 call sites in Lean. The two small runs improved from 420,069,187,288 and 419,946,299,507 to 419,849,007,584 and 419,603,824,247. On 384 modules the count rose from 1,528,480,715,791 to 1,529,216,058,484 (+0.048%). The compiler passed 8 stage 1 and 79 stage 2 checks. I left this out.
* The following three experiments used the native unary call build with the array join trial fixed at 419,696,682,900 and 419,625,749,969. Skipping vector compression for dense blocks of pointers took 419,738,286,859 and 419,780,076,914. Deferring loads of some header bytes in the deletion loop took 419,762,372,694 and 419,670,322,951. Both passed 41 checks. Linear probing in the free variable collector took 420,531,866,090 and 420,411,318,055 and passed 59 checks. None reduced the count. All four experiments preserved the sampled C and IDE files.

### Keep two distinct universe substitutions · `1dbbc35ec3`

Alternating between two universe lists used to evict the previous answer on each call. Retain both and check the source and parameter list by identity on every hit. Access to opaque declarations is still checked. The new alternation test exposed repeated allocation in the previous version. All 389 checks passed in the main checkout.

With the local pair worker trial held fixed, the two 96-module counts fell from 419,849,007,584 and 419,603,824,247 to 419,615,910,992 and 419,497,540,854. On 384 modules, 1,529,216,058,484 fell to **1,526,723,080,137** (−0.163%). All sampled IDE and C files matched.

A four-entry list with a loop changed an internal function signature and failed against older imports. Using `find?` preserved the signature and passed 381 tests. The 96-module counts improved to 419,364,992,333 and 419,471,335,039, but the larger count rose to 1,528,432,449,530. All outputs matched. Keep two entries.

### Borrow a projected field through a direct call · `03f5ab6aac`

If a call takes both a projected field and its parent, and both references are released immediately afterwards, the parent keeps the field live. Remove the matching increment and decrement for the field in impure LCNF. The generated Lean C has 2,257 fewer ordinary increments and 2,241 fewer ordinary decrements, with 11 and 18 additional reference-only operations respectively. All 40 checks passed at both stages.

On the ordinary build at `b0f96213a1`, 420,069,187,288 and 419,946,299,507 fell to 419,704,634,660 and 419,531,200,250. The 384-module run fell from 1,528,480,715,791 to **1,527,374,229,377** (−0.072%). All IDE outputs matched. C changed for one module on the small sample and two on the large one.

### Keep declarations for heads without iota reduction · `446a96f6f3`

Use the declaration found during the iota check to decide whether a head can unfold. Cache only imports, keeping public and private views separate. An environment rollback may reuse a local name. The trial passed 336 checks. The combined compiler passed groups of 797 and 390 checks, including verification.

Against the unary interpreter dispatch trial, 419,696,682,900 and 419,625,749,969 fell to 419,360,237,912 and 419,286,945,533. The larger count fell from 1,527,473,412,947 to **1,525,219,362,818** (−0.148%). All IDE outputs matched. One generated C file changed on 96 modules and two on 384.

### Other trials

* Both a borrowed syntax kind check and a proved implementation substitution crashed while building `Lean.Elab.MacroRules`. Neither is included. The cause of the allocator failure remains unresolved.
* Returning the shared bound variable immediately on a pointer match in single-variable abstraction passed 141 checks. Both counts rose to 420,934,544,408 and 420,806,663,082 from 419,364,992,333 and 419,471,335,039 with four universe substitutions. All 96 IDE and C files matched. I left the visitor unchanged.

### Profile-guided stage 2 at `68eec13d18`

The fresh build used **30,646,560,931,024 user instructions** and **40,833,085,347,729 instructions including the kernel**. This saves 357,602,209,913 user instructions (1.153%) against the previous 37-file training build. Profile feedback, native instructions and ThinLTO together saved 5,111,864,859,371 (14.30%) against the ordinary compiler at the same revision.

The 18,477 jobs completed with zero Mathlib build warnings or errors. The 8,797 modules and 430 dependencies each built once. The compiler and revision matched on all traces. All 8,797 sets of IDE, C, IR and IR signature hashes matched the ordinary compiler. LLVM discarded mismatched profile counts for five executable entry points when building Lean. The stage 2 compiler passed the complete suite of 5,528 tests with verification enabled.

### Two metavariable experiments

* The first added an optional `modifyGetMCtx` operation to avoid retaining the old context when writing back assignments. The changed type class altered some internal function signatures, so I used fresh imports. The ordinary compiler used **36,515,130,318,578 user instructions** and **46,922,447,613,778 including the kernel** on all 18,477 jobs. This costs 756,704,528,183 additional user instructions (2.12%) against the ordinary build at `68eec13d18`. The IDE and IR signature hashes all matched. C and IR changed in 278 modules. All 416 checks passed.
* The second returned two pointers directly from the runtime when both fields of an instantiation result were immediately transferred. This covered 517 expression calls and 29 level calls in generated Lean C. It passed groups of 99 and 98 checks at the two stages. With the borrowed field change held fixed, the smaller counts were 419,671,164,868 and 419,925,662,744 versus 419,704,634,660 and 419,531,200,250. The larger count rose from 1,527,374,229,377 to 1,527,648,836,748. All IDE outputs matched. C changed in four and nine modules, respectively.

Neither experiment is in the branch.

### Inline checked array pushes · `e547cd591f`

When exclusivity is unknown, generated C can take the exclusive branch in the caller. Shared arrays use the original runtime entry point. In a loop with a proven exclusive back edge, only the first iteration uses the checked path. Both stages passed all 91 focused checks.

Against ordinary stage 2 at `68eec13d18`, the two 96-module counts fell from 412,357,911,883 and 412,351,739,063 to 412,232,521,815 and 411,820,219,654. The 384-module count fell from 1,502,711,368,740 to **1,501,721,340,051** (−0.066%). Every sampled IDE output matched. Generated C changed in 13 and 39 modules respectively.

### Tail-recursive proof classification · `86683bac80`

`isArrowProposition` used to return through every binder, passing back an intermediate result for a dependent type. Scan the binders once. If the result is headed by a bound variable, its index and the current depth identify the binder to revisit. The test checks let declarations, metadata, applied motives, levels, out parameters and an allocation bound at depth 512. The previous code failed that bound.

The stage 2 trial passed 416 checks. Against `68eec13d18`, the 96-module counts fell from 412,357,911,883 and 412,351,739,063 to 411,636,654,053 and 411,493,958,316. The larger count fell from 1,502,711,368,740 to **1,500,829,051,125** (−0.125%). All sampled IDE and C files matched.

### Specialize single-argument instantiation · `c5b96d2e94`

The visitor for `Expr.instantiate1` knows both the starting index and the substitution length at compile time. A shared open term exercises lifting the supplied expression and lowering indices above the substituted variable. All 143 checks passed after applying the bound-variable fixture from `6e323c4868` to the earlier trial tree.

With the unboxed metavariable experiment held fixed, 419,671,164,868 and 419,925,662,744 fell to 419,475,226,418 and 419,533,546,308. On 384 modules, 1,527,648,836,748 fell to **1,526,785,096,615** (−0.057%). All sampled IDE and C outputs matched.

### Trials omitted from the combined build

* Inlining only the node case of `Syntax.isOfKind` and calling the original kind accessor on the other cases allowed bootstrap to complete. The trial passed 161 checks but raised the two counts to 412,747,954,234 and 412,647,182,509. Nine of the 96 C outputs changed.
* Splitting `whnfCore` at the continuation after its easy cases also raised both counts, to 412,646,709,110 and 412,809,030,048. The new test needed a private import to access the continuation. It passed on rerun, and all 388 other tests passed. All 96 generated C files matched. Both comparisons used the ordinary compiler at `68eec13d18` and matched all IDE files.
* Specializing expression replacement on the cache flag passed 143 checks but raised the counts from 419,804,967,510 and 419,339,745,830 to 420,214,164,985 and 419,943,365,139. The control included the experimental x86 comparison for decrementing queued children. All 96 C and IDE files matched.
* An unboxed collision index in persistent hash map insertion passed 158 checks. It improved both 96-module counts to 412,103,232,115 and 412,125,410,656, but cost 1,110,453,677 extra instructions over 384 modules. One and two C files changed on the two sample sizes. All IDE outputs matched.
* Returning a module index plus one from a borrowed environment helper passed 180 checks. Both counts rose to 412,861,675,108 and 412,749,678,222. One C file changed and all 96 IDE outputs matched.
* An x86 memory comparison for decrements in the deletion queue gave mixed results. With the four-argument substitution trial held fixed, 419,364,992,333 and 419,471,335,039 became 419,804,967,510 and 419,339,745,830. The larger count fell from 1,528,432,449,530 to 1,526,858,809,762. Against the ordinary compiler at `68eec13d18` it increased from 1,502,711,368,740 to 1,504,049,935,676. Loading the tag and field count as a word on top of that comparison raised both smaller counts to 420,695,360,997 and 420,607,828,984. Each deletion experiment passed 59 checks. All sampled C and IDE outputs matched.

### Combined stage 1 at `c5b96d2e94`

All three overlapping test selections passed (797, 465 and 419 checks), including the verification tests. The two stage 2 builds at this revision include the changes through single-argument instantiation.

### Decoded join points · `19c613d45a`

Decoded jumps use instruction offsets, so only the original IR evaluator needs stack slots for join points. The interpreter now chooses the evaluator before growing that stack. The test exercises nested joins and frame growth. All 103 checks passed.

Against the ordinary build at `68eec13d18`, the two 96-module counts fell from 412,357,911,883 and 412,351,739,063 to 411,185,982,459 and 411,555,736,129. Over 384 modules, 1,502,711,368,740 fell to **1,497,665,061,220** (−0.336%). All C and IDE outputs matched on both samples.

### Interpreter call sampling and UTF-8 · `c3c1f7a7f3`

In a separate instrumented run on 48 modules, I sampled every 1,543rd call through the interpreter symbol dispatcher. Of 9,515 samples, 3,098 went through the generic native wrapper. Those included 1,458 pointer address reads, 579 calls to `String.decodeChar`, 99 to `String.Pos.next` and 212 to `ST.Prim.Ref.get`. The counts below use ordinary builds without instrumentation.

The interpreter now calls the same UTF-8 primitives as compiled code. All 139 checks passed, including advancing past an embedded zero and characters of all four widths. With the hash collision experiment held fixed, the two 96-module counts fell from 412,103,232,115 and 412,125,410,656 to 411,825,129,660 and 411,765,165,716. Over 384 modules, 1,503,821,822,417 fell to **1,500,237,086,634** (−0.238%). All C and IDE outputs matched on both samples.

### Interpreted calls with up to three arguments · `80b1999201`

In an instrumented 36-module run, 4,684 of 6,170 sampled calls to interpreted Lean code passed one to three register arguments without erased values. The decoded instruction can hold all those indices, using space previously occupied by the pointer to the unresolved call. Calls with erased arguments or larger arities still use the operand table.

All 104 checks passed. On the decoded join point control the two smaller counts fell from 411,185,982,459 and 411,555,736,129 to 411,047,782,224 and 411,072,862,552. Over 384 modules, 1,497,665,061,220 fell to **1,496,146,268,664** (−0.101%). All C and IDE outputs matched.

### UInt64 interpreter operations · `5624236b05`

Comparisons and conversion to `USize` read their register operands directly, retaining the original branch and truncation behavior. The 107 checks include unsigned boundaries at 32, 63 and 64 bits. Holding the single-argument instantiation trial fixed, the smaller counts fell from 419,475,226,418 and 419,533,546,308 to 419,085,988,140 and 419,098,952,717. The 384-module count fell from 1,526,785,096,615 to **1,525,503,656,436** (−0.084%). All C and IDE outputs matched.

### Interpreted address reads · `9232ee19dd`

The decoded instruction for `ptrAddrUnsafe` uses the borrowed argument and returns an unboxed word. Tests cover immediate values, shared arrays and distinct addresses. All 106 checks passed. Holding the experimental WHNF continuation fixed, the smaller counts fell from 412,646,709,110 and 412,809,030,048 to 411,909,055,839 and 412,077,361,776. Over 384 modules, 1,503,979,628,944 fell to **1,500,806,212,852** (−0.211%). All C and IDE outputs matched.

### Further trials

* Inlining `ScopedEnvExtension.getState` passed 313 checks. The counts against `68eec13d18` improved to 412,245,516,496 and 412,137,238,844 on 96 modules but rose to 1,502,956,337,199 on 384. All IDE and C outputs matched.
* Of 40,492 sampled queued objects, 21,762 were two-field constructors. Testing for two fields and a tag below 128 with a masked two-byte load passed 58 checks. The new test included all constructor tags and a scalar array of element size two. The 96-module counts rose to 416,942,026,943 and 416,997,302,598 against `68eec13d18`. All IDE and C outputs matched.
* Linking interpreter frames on the native stack passed 106 checks but increased the smaller counts from 412,646,709,110 and 412,809,030,048 to 412,928,541,933 and 412,982,901,255 with the WHNF continuation fixed. All IDE and C outputs matched.

I left all three out of the branch.

### Ordinary stage 2 at `c5b96d2e94`

The 96-module replays used 409,326,435,939 and 409,350,196,226 instructions. The 384-module replay used 1,493,462,709,500. The clean Mathlib build took **35,542,669,961,666 user instructions** and **44,933,707,702,522 including the kernel**. This saves 215,755,828,729 user instructions (0.603%) relative to the ordinary build at `68eec13d18`.

Lake completed 18,477 jobs with no build warnings or errors. The 8,797 Mathlib modules and 430 dependencies each built once with the expected compiler and revision. All IDE hashes matched the preceding ordinary build. The C output changed in 833 modules. After ignoring the 80-byte revision header, 164 IR bodies differed and all 8,797 IR signatures matched.

### Single-argument joins · `aa61a4066e`

A jump that passes just one live argument can store both register indices next to its target. The general move list remains available for erased and multiple arguments. All 105 checks passed. Against the short-call trial, the two 96-module totals fell from 411,047,782,224 and 411,072,862,552 to 410,844,730,286 and 410,597,078,980. The 384-module count fell from 1,496,146,268,664 to **1,495,505,236,868** (−0.043%). All sampled C and IDE outputs matched.

### Interpreted reference reads · `44cf0a2bf8`

Interpreted `ST.Prim.Ref.get` now uses the runtime helper that retains the value of a local reference and synchronizes reads of a shared reference. A test keeps each old value alive across the next write. All 107 checks passed. With the borrowed environment lookup held fixed, 412,861,675,108 and 412,749,678,222 fell to 412,257,623,015 and 412,414,588,233. On 384 modules, 1,503,406,995,528 fell to **1,502,962,706,701** (−0.030%). All sampled C and IDE outputs matched.

### Ongoing measurements

In a separate 48-module run with the interpreter changes through `9232ee19dd`, 7,879 sampled decoded instructions still invoked the general expression evaluator. I saw 4,636 constructor expressions, 2,716 scalar projections and 265 machine-word projections. The next trials separate constructors with no object fields from direct field reads.

I also started a separate profile-guided stage 2 build on the same source as `c5b96d2e94`. The training set adds 48 smaller Lean modules with many theorems, without using Mathlib. The new files have weight four and the previous 37 files have weight one. Only a fresh Mathlib build will count toward the target.

### Decoding constructors and scalar reads · `ea9ab512dc`, `e12d6182e6`

The five interpreter changes through `9232ee19dd` reduced ordinary stage 2 counts on 96 modules from 409,326,435,939 and 409,350,196,226 to 405,717,297,047 and 405,769,806,440. On 384 modules, 1,493,462,709,500 fell to **1,478,358,130,396** (−1.01%). All 108 checks passed.

The next two changes target the most common operations in the remaining general evaluator. They ran on different controls, so their counts cannot be added directly.

| Change | Control on 384 modules | Trial on 384 modules | Reduction | Checks passed |
| --- | ---: | ---: | ---: | ---: |
| Decode constructors with zero object fields, including scalar-only layouts | 1,495,505,236,868 | 1,493,020,030,607 | 0.166% | 187 |
| Decode common scalar field reads | 1,503,979,628,944 | 1,502,717,687,612 | 0.084% | 186 |

The first comparison held the single-argument jump fixed. The second held a separate weak-head reduction experiment fixed. All C and IDE files matched on both sample sizes for all three comparisons.

### One-sided core reduction · `66cc2bc230`

If only one side of a definitional equality may reduce, call `whnfCore` on that side alone. The other side has already passed the same head check that allows skipping both reductions. A test exercises projections and beta redexes in both orders against a cached constant-headed application.

All 390 checks passed. Compared with `c5b96d2e94`, the 96-module counts fell to 409,153,505,953 and 409,010,304,451. The larger count fell from 1,493,462,709,500 to **1,492,408,637,495** (−0.071%). All sampled outputs matched. A separate attempt to extend the initial application equality shortcut to constants passed 390 checks but raised the smaller counts to 409,393,173,612 and 409,423,470,137.

### Scalar copies across a release · `40062b82cf`

The emitter can save a contiguous range of at least three scalar projections before releasing the parent. It copies these bytes to a new constructor only if the field variables, order, widths and types match. The source and destination can have different numbers of object fields. On x86-64, a four-field read in `isExprDefEqAuxImpl` went from four loads to two. I found 55 snapshots and 34 copies using 31 of them in the Lean sources.

| Modules | Through `9232ee19dd` | With scalar snapshots |
| --- | ---: | ---: |
| 96, first run | 405,717,297,047 | 405,611,414,207 |
| 96, second run | 405,769,806,440 | 405,518,609,347 |
| 384 | 1,478,358,130,396 | 1,478,340,226,959 |
| Next 512 | 2,103,941,045,114 | 2,103,733,092,517 |

The first larger sample saved only 0.0012%, so I ran another 512 modules disjoint from those 384. They saved 0.0099%. All sampled C and IDE outputs matched. All 191 isolated tests passed. These small changes may be hard to distinguish in a full build.

### Application metadata on AVX-512VL · `084c3a9193`

Two ternary bit selections combine depth, flags and loose variable range on x86-64 with AVX-512VL. This removes one instruction from the previous vector sequence. The portable and SSE4.1 paths remain available. With native CPU flags for C++ and the generated C unchanged, 409,364,980,787 and 409,264,336,661 became 409,271,634,069 and 409,298,124,899. The larger sample fell from 1,493,283,101,411 to **1,492,861,739,476** (−0.028%). All 58 tests passed and the C and IDE outputs matched.

### Array reference count experiments

I tried replacing the loop over the remaining zero to seven heap pointers after vector compression with a switch. Tests scatter all possible counts through a 32-slot array. The small samples favored the change, but the larger sample reversed both results. C and IDE outputs matched in both cases. I retained the loops.

| Operation | Control on 384 modules | Switch on 384 modules | Checks passed |
| --- | ---: | ---: | ---: |
| Increment when copying | 1,502,717,687,612 | 1,503,068,551,305 | 58 |
| Decrement when deleting | 1,493,020,030,607 | 1,493,353,581,064 | 59 |

### Inline expression comparison · `5bfb20f073`

The generated C for `Expr.eqv` and `Expr.equal` now handles pointer equality and unequal cached hashes inline. Equal hashes on distinct objects still call the structural comparisons, with their original rules for binder names and annotations. The old C entry points and the budgeted functions remain available.

All 393 checks passed. The 96-module counts fell from 409,326,435,939 and 409,350,196,226 to 408,824,335,078 and 408,828,465,735. The 384-module count fell from 1,493,462,709,500 to **1,491,364,073,236** (−0.141%). All IDE files matched. The only C differences were the names of the called functions in two and five modules respectively.

### Preserving exclusive arrays through reads

I extended the ownership analysis to retain its proof through `Array.usize`, owned indexed reads and checked reads. The latter must forget the fallback value, since it can escape on the out-of-bounds path. This removed 2,159 dynamic ownership checks at distinct `USize` write sites in the generated sources, as well as six push checks and two natural-index write checks. In the common `Array.mapMUnsafe` loop it generated a flag to distinguish the initial iteration from later iterations.

All 230 combined checks and 226 isolated checks passed, including a regression that kept an old version of the array alive. However the two replays rose from 405,611,414,207 and 405,518,609,347 to 405,949,579,938 and 405,936,139,581. On 384 modules 1,478,340,226,959 rose to 1,479,494,508,329 (+0.078%). Two and six C files changed respectively, with all IDE outputs identical. I left this change out. In the generated C I also noticed a read, a literal zero and an update of the same slot. I am testing ownership transfer across this sequence separately.

### Other isolated measurements

* An immediate multiplication constant for hashing the pointer and binder depth in expression replacement passed 144 checks. The 96-module counts fell to 409,194,887,757 and 409,072,515,089 against the native control (409,364,980,787 and 409,264,336,661). The larger count rose from 1,493,283,101,411 to 1,493,545,987,543. I retained the existing multiplier.
* Processing the first two constructor fields separately for all arities during marking passed 59 checks. The smaller counts rose from 410,170,209,333 and 410,187,382,652 to 410,324,293,287 and 410,255,742,603.
* Skipping postponed instance comparison for identical constants and free variables without metavariables passed 390 checks. This raised the 96-module counts from 409,326,435,939 and 409,350,196,226 to 409,655,178,785 and 409,532,969,516.

All three trials produced identical sampled C and IDE files. The last two stopped after the smaller comparison.

### Profile-guided stage 2 at `c5b96d2e94`

The fresh build retired **30,442,284,155,176 user instructions** and **39,860,297,952,584 instructions including the kernel**. This saved 204,276,775,848 user instructions (0.667%) compared with `68eec13d18` trained on the same 37 files. The difference from the ordinary build of this revision was 5,100,385,806,490 (14.35%).

Lake completed 18,477 jobs with zero build warnings or errors. All 8,797 Mathlib modules and all 430 dependencies built once with the expected stage 2 compiler and revision. All C, IDE, IR and IR signature hashes matched the ordinary build. The earlier LLVM build of Lean reported five profile mismatches in executable `main` functions.

The two 96-module replays took 349,699,141,016 and 349,507,414,471 instructions. The 384-module count was 1,280,902,495,281. All sampled C and IDE files matched. In a fresh profile of 225,000 samples the deletion worklist accounted for 8.02%, the decoded interpreter 3.47%, definitional equality 2.32%, expression application construction 2.00% and shared array copying 1.96%.

### Additional interpreter and equality trials

* In a previous sample, 442 of 507 direct native calls with three arguments were to `String.Slice.Pos.nextn`. I added a dedicated instruction for three object parameters returning an object, with tests for multibyte strings and repeated arguments. All 108 checks passed. Against the interpreter through `9232ee19dd`, the 96-module totals moved from 405,717,297,047 and 405,769,806,440 to 405,703,594,386 and 405,772,961,769. The 384-module count increased from 1,478,358,130,396 to 1,478,874,794,420.
* For two applications, I compared the expressions before walking the heads and passed both heads to the metavariable solver. All 390 checks passed. The one-sided reduction control took 409,153,505,953 and 409,010,304,451 on 96 modules. The new version took 409,248,244,706 and 409,441,614,808.

Both trials produced identical sampled C and IDE files. I left both changes out of the next build.

### Train on 48 more theorem-heavy Lean files · `c5b96d2e94`

Both the 37-file and 85-file builds passed all 5,534 Lean tests including verification. I trained a second compiler on 85 files from the same Lean checkout. The new profile weights each of the added 48 files four times and all previous files once. Mathlib was used only for evaluation.

| Training set | 96 modules | Repeat | 384 modules | Mathlib from scratch |
| --- | ---: | ---: | ---: | ---: |
| 37 files | 349,699,141,016 | 349,507,414,471 | 1,280,902,495,281 | 30,442,284,155,176 |
| 85 files | 348,406,465,829 | 348,459,645,570 | 1,276,973,933,867 | 30,313,824,120,678 |

The clean build saved **128,460,034,498 user instructions (0.422%)**. Including kernel instructions the count increased to 40,903,299,013,264. All 18,477 Lake jobs completed with no warnings or errors. All 8,797 Mathlib modules and 430 dependencies built once using the expected compiler. The sampled IDE and C outputs were identical. For the fresh builds, all C, IDE, IR and IR signature hashes matched the ordinary release. LLVM remapped 49,925 profile entries and reported five profile mismatches in executable entry points during the Lean build.

Save the 25-file profile directory as `broad` before running the 37-file recipe. Use the raw 12-file merge from that recipe to give it unit weight. Remap the resulting profile and use the same ThinLTO settings as before.

```bash
extra=$(mktemp -d)
(
  cd "$instrumented/src"
  export LEAN_SYSROOT="$instrumented/build/release/stage1"
  export LEAN_PATH="$LEAN_SYSROOT/lib/lean" LEAN_NUM_THREADS=4
  export LLVM_PROFILE_FILE="$extra/%m.profraw"
  "$LEAN_SYSROOT/bin/lean" --version
  for x in Init/Data/Bool Init/Data/Int/Gcd Init/SimpLemmas \
    Init/Data/Ord/Basic Init/Data/Slice/Array/Lemmas Init/Data/Int/Lemmas \
    Init/Sym/Lemmas Init/Data/Array/Find Init/Data/String/Lemmas/Order \
    Init/Data/String/Lemmas/FindPos Init/Data/Array/Attach Init/Data/String/Lemmas/Pattern/TakeDrop/Pred \
    Init/Data/Nat/Gcd Init/Data/ByteArray/Wide/Lemmas Init/Control/Lawful/Instances \
    Init/Data/Option/Attach Init/Data/List/Erase Init/Data/Slice/List/Lemmas \
    Init/Data/Vector/Attach Init/Data/List/Perm Init/Data/List/ToArray \
    Init/Grind/Lemmas Init/Data/List/MinMaxIdx Init/Data/List/MinMaxOn \
    Init/Data/String/Defs Init/Data/ByteArray/Lemmas Init/Data/List/Nat/TakeDrop \
    Init/Omega/IntList Std/Do/SPred/DerivedLaws Std/Tactic/BVDecide/Normalize/BitVec \
    Std/Do/WP/SimpLemmas Std/Tactic/BVDecide/Normalize/Bool Std/Internal/Sat/CNF/Basic \
    Std/Data/DHashMap/Internal/Model Std/Internal/Order/Lemmas Std/Internal/Order/Product \
    Std/Data/DHashMap/Internal/Raw Std/Internal/Order/OfProp Std/Data/Iterators/Lemmas/Producers/Range \
    Std/Data/String/ToNat Std/Internal/Sat/CNF/Sat Std/Internal/Order/PredTrans \
    Std/Data/Iterators/Lemmas/Equivalence/HetT Lean/Meta/Tactic/Grind/Attr Lean/Meta/Tactic/Grind/Arith/Linear/Proof \
    Lean/DefEqAttrib Lean/Meta/Eqns Lean/Elab/Tactic/Ext
  do
    mkdir -p "$extra/$(dirname "$x")"
    "$LEAN_SYSROOT/bin/lean" "$x.lean" --setup "$LEAN_SYSROOT/lib/temp/$x.setup.json" \
      -o "$extra/$x.olean" -i "$extra/$x.ilean" -c "$extra/$x.c"
  done
  llvm-profdata merge -output="$extra/proofs.profdata" "$extra"/*.profraw
  llvm-profdata merge -output="$extra/train.profdata" --weighted-input="4,$extra/proofs.profdata" \
    "$proofs/proofs.profdata" "$broad/train.profdata"
)
profile=$extra
```

### Combined compiler at `f6c063269e`

The ordinary bootstrap completed and passed 808, 474 and 391 checks in overlapping selections. The ordinary stage 2 replays dropped from 409,326,435,939 and 409,350,196,226 to 404,134,447,869 and 404,127,591,013. The larger replay went from 1,493,462,709,500 to 1,472,575,767,029 (−1.40%). I started clean measurements with the ordinary release and both profile recipes.

### Preserve large module indices · `5d0322b54b` and `91b7e4060f`

I reproduced a wrong answer on a synthetic imported table with module index `2^63 - 1`. The internal lookup adds one to reserve zero for misses. Boxing the incremented machine word lost the high bit. The fix uses natural number addition and covers heap naturals as well. The optimized cache stores small encoded indices in the upper four bytes formerly used for the hash. Table migration needs at most 26 bits. Larger indices still use the corrected natural number path.

| Imported constant lookup | 96 modules | Repeat | 384 modules |
| --- | ---: | ---: | ---: |
| Before the fix | 412,564,028,683 | 412,314,973,308 | 1,502,717,687,612 |
| Full natural number addition | 412,647,219,559 | 413,134,865,771 | 1,503,926,311,645 |
| Cache small encoded indices | 412,631,443,149 | 412,806,041,237 | 1,503,360,501,750 |

The cached version recovered 565,809,895 instructions in the larger sample. Both changes passed all 169 checks, including misses and hits in global and owned caches with indices up to `2^96`. All sampled C and IDE outputs matched. The faster but incorrect version is excluded from future measurements.

### Collect variables once per identifier · `d505671e2d` and `981e8cef06`

Both visitors remembered variables by expression address and then checked the identifiers separately. Using just the identifier set at leaves retains the order of first occurrence for both shared nodes and separately allocated occurrences of the same variable. The visited set continues to bound the work on compound terms.

| Stage 2 | 96 modules | Repeat | 384 modules |
| --- | ---: | ---: | ---: |
| Ordinary `c5b96d2e94` | 409,326,435,939 | 409,350,196,226 | 1,493,462,709,500 |
| Skip free variable leaves | 408,665,534,441 | 409,347,067,332 | 1,492,160,511,090 |
| Also skip metavariable leaves | 408,739,638,526 | 408,632,040,114 | 1,491,309,221,040 |

The two changes saved 1,302,198,410 and 851,290,050 instructions respectively on the larger replay. The focused groups passed 160 and 161 checks. All sampled C and IDE outputs matched. A separate attempt to borrow the input to both free variable workers passed 160 checks and was neutral at 409,350,864,069 and 409,327,073,767. I left it out.

### Transfer elements through a zero placeholder · `cf9a4c5c65`

In `Array.mapMUnsafe` the code between an owned read and the write clearing that slot can be a literal zero. The RC pass and exclusive array analysis now agree that a small natural literal is safe to cross. Large naturals can require an allocation and are excluded. The final write can skip releasing the placeholder.

Compared with the earlier array control, 439 of 2,885 generated Lean C files changed in size. There were 2,160 fewer calls to `lean_array_uget`, 1,879 fewer checked `lean_array_uset` sites, 2,095 more calls to ensure exclusive ownership and 4,177 more writes that skip the old element's decrement. The counts are static occurrences.

On 96 modules, 405,611,414,207 and 405,518,609,347 fell to 405,579,333,977 and 405,390,846,469. The 384-module count dropped from 1,478,340,226,959 to 1,477,105,010,115 (−0.084%). Two and six sampled C files changed respectively. Every IDE file matched. Both compilers passed all 227 checks, including shared and fresh arrays.

### Two rejected fast paths

* Calling `Array.push` directly from a dedicated interpreter instruction passed all 108 checks but raised 405,717,297,047 and 405,769,806,440 to 406,096,187,277 and 405,915,496,868.
* For a decrement on x86, after ruling out counts above one I tested the sign directly and dispatched the last positive reference straight to deletion. Clang and GCC compiled the C and C++ probes with both Intel and AT&T syntax. All 59 checks passed. The 96-module totals rose from 404,134,447,869 and 404,127,591,013 to 404,802,669,164 and 405,030,115,262.

The C and IDE files agreed with the corresponding controls.

### Ordinary stage 2 at `f6c063269e`

A clean Mathlib build took **35,076,264,519,406 user instructions** and **45,543,297,330,635 total instructions**. This saved 466,405,442,260 user instructions (1.31%) compared with the previous ordinary stage 2. Compared with the original unmodified stage 2 it saved 12,833,265,992,110 user instructions (26.79%).

All 18,477 jobs completed with zero warnings or errors. All 8,797 modules and 430 dependencies were built once using the expected compiler. All IDE outputs matched `c5b96d2e94`. Removing the 80-byte revision headers left identical IR and IR signatures. The generated C changed in 75 Mathlib modules.

### Borrow the expression graph while checking assignments · `1b33bd4643`

The 37-file profile attributed 0.67% of sampled instructions to the variable checks in assignments. The previous traversal allocated a Lean state reference and built a pointer set for expressions at depth four or greater. The new traversal keeps the root alive and records borrowed pointers to shared subterms. It uses the same free variable and metavariable predicates in the same order, including the occurs check on metavariable types. The shallow path and the bootstrap fallback remain available.

| Stage 2 | 96 modules | Repeat | 384 modules |
| --- | ---: | ---: | ---: |
| Ordinary `f6c063269e` | 404,134,447,869 | 404,127,591,013 | 1,472,575,767,029 |
| Borrowed traversal | 402,290,211,152 | 402,289,632,770 | 1,465,957,878,785 |

The larger sample saved **6,617,888,244 instructions (0.449%)**. The sampled C and IDE files matched on both sizes. All 394 tests passed, including #4405 and new cases with repeated subterms and invalid variables under different binders.

### Process the last dead child directly

When a constructor has two object fields, the deletion queue can go directly to the second if its count reaches zero. This saves writing the queue link to the header and immediately reading it out again. I tested a chain of repeated child pointers with pending finalizers in both local and shared mode. All 59 checks passed. With the large module index fix held constant, 412,647,219,559 and 413,134,865,771 became 412,767,471,567 and 412,558,627,158. The larger sample rose from 1,503,926,311,645 to 1,504,122,621,083. All C and IDE files matched. I left this version out.

A variant kept the first dead child available too, writing a link only when both children needed deletion. All 59 checks passed and the sampled IDE and C files matched. The two 96-module totals rose on average to 413,005,962,309 and 412,910,673,133. I excluded it.

### Skip the unchanged map of overrides · `5b7bbbaff7`

Imported reducibility overrides go into the first map. When the second map still shares the initial empty root, the lookup can go straight to the first map. All other cases use the regular lookup including local overrides. The tests exercise a local change to an imported declaration, an unrelated declaration and restoration at section end.

At `c5b96d2e94` the 96-module counts fell from 409,326,435,939 and 409,350,196,226 to 408,884,053,279 and 408,730,747,752. The 384-module count fell from 1,493,462,709,500 to **1,491,231,313,543** (−0.149%). All 160 tests passed and the C and IDE files matched.

### Borrow a selected field through a join · `3e8edcaf01`

The generated C for imported constant lookups often retained either the public or the private part of an environment and passed the selected field to a join. The environment itself remained live. I taught explicit RC to recognize a single join parameter supplied directly by a projection of the same parent in every branch. The existing liveness analysis then decides whether the parent can supply a borrow at join entry. Reset targets are excluded.

The generated Lean C had 416 fewer `lean_inc_ref` sites, including 104 for each of the two environment fields. There were 360 fewer `lean_dec_ref` sites. The two sets of 804 checks passed, including the test of retained snapshots on both sides of an update. Using the zero-placeholder trial as the control, 405,579,333,977 and 405,390,846,469 dropped to 404,871,583,584 and 404,789,663,058. The larger count fell from 1,477,105,010,115 to 1,475,768,416,210 (−0.090%). All sampled C and IDE files matched.

### Store short register moves directly · `b29d4ca685` and `778c8d125b`

The decoded interpreter already kept one live join argument in the jump instruction. I extended it to two live arguments, using the spare union slot for the second register pair. The same layout can hold one or two changed arguments for a direct self tail call. The decoder checks for overlapping moves before selecting this path. Erased arguments still use the general path and self calls retain the system check.

| Decoded moves on `f6c063269e` | 96 modules | Repeat | 384 modules |
| --- | ---: | ---: | ---: |
| Control | 404,134,447,869 | 404,127,591,013 | 1,472,575,767,029 |
| Two-argument joins | 403,631,758,670 | 403,587,621,366 | 1,469,702,221,460 |
| Short tail calls alone | 403,706,414,482 | 403,656,434,373 | 1,470,416,729,494 |
| Both, using the same fields | 403,385,903,821 | 403,294,009,157 | 1,469,170,889,374 |

The combined change saved 3,404,877,655 instructions (0.231%) on 384 modules. The individual builds passed 112 checks each and the combined build passed 113. All sampled C and IDE outputs matched. I checked the test IR for two-argument jumps with a repeated source and with both a string and an unboxed word.

### Training script cross-check

I ran the [85-file recipe](#reproducing-the-85-file-build) with the instrumented stage 2 at `f6c063269e`. The training step produced 85 each of the C, IDE and compiled module files. Both this run and the separate four-batch procedure produced profiles covering 308,455 functions and 5,221,278 blocks. The sets of 49,929 remapped names were identical. Dynamic profile counts varied between runs. LLVM reported static value counter exhaustion during both procedures.

### Put the ownership check before the loop

The zero-placeholder pass already establishes that the array is exclusive after the first trip through a mapping loop. I tried moving the initial ownership check before the loop with the same `USize` guard. The generated C lost 1,613 uses of `_first` at checks and 1,612 flag declarations. Both 229-test runs passed. I also checked that a shared, marked empty array kept the same pointer with nonlinear-use detection enabled.

| Replay with the join change | Existing flag | Guard outside the loop |
| --- | ---: | ---: |
| 96 modules | 404,871,583,584 | 405,204,119,631 |
| Same 96 again | 404,789,663,058 | 404,875,235,348 |
| 384 modules | 1,475,768,416,210 | 1,475,327,416,524 |
| Next 512 modules, disjoint | 2,100,690,259,166 | 2,100,565,423,295 |

Two, six and two C files changed respectively, with identical IDE files. The larger samples showed a combined saving of just 0.016%, with both smaller runs going the other way. In the assembly for a repeated `Array.map (· + 1)` benchmark, Clang had already separated the first iteration. Both release loops checked ownership only once. With `-O3 -DNDEBUG` and 67,108,864 mapped elements, length eight improved from 1,112,455,361 to 1,087,298,010 instructions. At length 131,072, 811,143,817 became 811,205,761. With assertions enabled the change increased the counts for both lengths. I left out the extra C generation rule.

### Combined compiler at `3e319a03f3`

The stage 1 compiler reports the exact revision and passed overlapping selections of 812 and 396 tests. This includes the module index fix, the collection changes, the zero-placeholder transfer, the new assignment visitor, the lookup shortcut, the common-owner join and both register move changes. The ordinary and 85-file stage 2 builds use a snapshot of this compiler. The tuned build uses the new training script.

### First full build under 30T · `f6c063269e`

The 37-file profile reached **29,899,904,976,763 user instructions**. The same training recipe at `c5b96d2e94` took 30,442,284,155,176. The source changes between those runs saved 542,379,178,413 instructions (1.78%) with profile feedback. In the ordinary release the accumulated source changes since stock stage 2 saved 12,833,265,992,110 (26.79%). Tuning this release saved another 5,176,359,542,643 (14.76%).

The ordinary build and both tuned compilers used a single snapshot of stage 1. I checked all 2,899 module traces in each toolchain. They name the expected compiler and the three sets of C, IDE, IR, IR signature and compiled module hashes agree. This revision predates the large module index fix in `5d0322b54b`.

| Training set and revision | 96 modules | Same 96 again | Fresh Mathlib |
| --- | ---: | ---: | ---: |
| 37 files · `c5b96d2e94` | 349,699,141,016 | 349,507,414,471 | 30,442,284,155,176 |
| 37 files · `f6c063269e` | 343,758,373,784 | 343,767,364,352 | 29,899,904,976,763 |
| 85 files · `c5b96d2e94` | 348,406,465,829 | 348,459,645,570 | 30,313,824,120,678 |
| 85 files · `f6c063269e` | 342,883,486,984 | 342,837,024,959 | 29,784,642,751,643 |

Expanding the profile to 85 files saved another 115,262,225,120 user instructions (0.39%). The total including kernel work increased by 930,088,885,029. Both runs at `f6c063269e` started with zero downstream compiled modules. Each completed all 18,477 jobs with no warnings or errors. I checked that every Mathlib module and all 430 dependencies built once with the corresponding stage 2 compiler. All 8,797 Mathlib C, IDE, IR and IR signature hashes matched the ordinary build in both runs.

Each tuned compiler passed all 5,545 tests with verification enabled. LLVM reported that some value profiling sites ran out of static counters during training and discarded mismatched profiles for five executable entry points during the toolchain builds.

### Generated C for Lean at `3e319a03f3`

These are call sites under `lib/temp/Lean/`, excluding prototypes. The control has 1,506 C files and each modified compiler has 1,509. Some loops emit two alternatives at one source location, so the columns count both sides of the first-iteration guard. They do not measure how often a path runs.

| Call | Stock stage 2 | `f6c063269e` | `3e319a03f3` |
| --- | ---: | ---: | ---: |
| `lean_array_uget` | 1,777 | 2,334 | 611 |
| `lean_array_uget_borrowed` | 8,528 | 9,609 | 11,333 |
| `lean_ensure_exclusive_array` | 971 | 986 | 2,709 |
| `lean_array_uset` | 6,362 | 4,252 | 2,529 |
| `lean_array_uset_exclusive` | 0 | 4,512 | 2,789 |
| `lean_array_uset_exclusive_no_dec` | 31 | 36 | 3,482 |
| `lean_array_push_exclusive` | 0 | 6,762 | 6,764 |
| `lean_inc_ref` | 91,025 | 232,704 | 232,286 |
| `lean_dec_ref` | 369,843 | 542,340 | 542,000 |

From `f6c063269e` to `3e319a03f3`, 1,723 owned reads disappeared and 3,446 writes gained the ability to skip a decrement. The first write transfers the old reference from the array to the reader. The second overwrites a scalar placeholder. The new code checks exclusivity before the read, which also lets the compiler skip the check on subsequent iterations. The changes in `lean_inc_ref` and `lean_dec_ref` between the two modified compilers include the common-owner join optimization. Comparing these two calls alone to stock would miss the shift from generic `lean_inc` and `lean_dec` to specialized operations.

### Ordinary stage 2 at `3e319a03f3`

The full build used **34,765,875,459,673 user instructions**, down 310,389,059,733 (0.885%) from the preceding ordinary release. The combined source changes saved 13,143,655,051,843 instructions (27.43%) compared with stock stage 2. All 18,477 jobs completed without warnings or errors. The 8,797 Mathlib modules and 430 dependencies each built once with the expected compiler.

Comparing the two ordinary releases, all IDE hashes matched. After skipping the 80-byte revision header, every IR signature matched. The same 131 modules changed in IR and C. Of these, 126 gained the array transfer and 13 changed direct increment or decrement counts, with eight modules in both groups. The generated Mathlib C replaced 355 owned reads with borrowed ones and gained 710 writes that skip the old value's decrement. It contained 68 fewer `lean_inc_ref`, 79 fewer `lean_dec_ref` and two more generic `lean_dec` calls. These changes in downstream C demonstrate where the optimization applies. The measured build runs Lean's compiled code and emits Mathlib's C without running it.

The ordinary build passed all 5,550 tests, including verification.

### Profile training at `3e319a03f3`

The committed script produced 85 sets of training outputs from Lean sources. The resulting profile covered 308,473 functions and 5,208,223 blocks, with 49,922 local names remapped. The ordinary, instrumented and tuned builds each have 2,899 toolchain module traces, all pointing at the same stage 1 snapshot at `3e319a03f3`. All C, IDE, IR, IR signature and compiled module hashes agree across the three builds. The instrumented build and ordinary release compiled without warnings. As in the preceding run, LLVM exhausted some static value counters during training and discarded mismatched profiles for five executable entry points during compilation.

### Tuned stage 2 at `3e319a03f3`

The 85-file build used **29,497,405,403,075 user instructions**, down 287,237,348,568 (0.96%) from the 85-file build at `f6c063269e`. It saved 9,003,788,538,428 instructions (23.39%) compared with the 38.501T compiler at the start of the 30T effort. The difference between ordinary and tuned builds at the final revision was 5,268,470,056,598 user instructions. This gain includes profile feedback and native code generation for Lean itself. It cannot be attributed to the RC passes alone.

The measurement started with no downstream compiled modules and all Lake caches disabled. All 18,477 jobs completed without warnings or errors. The build log and Lake traces show that the self-hosted compiler compiled all 8,797 Mathlib modules and 430 dependency modules exactly once. Every C, IDE, IR and IR signature hash matched the corresponding ordinary build. All compiled dependency module hashes matched as well. The private flags used to compile Lean did not appear in the public `leanc` command.

The tuned build passed all 5,550 tests in one run with `LEAN_TEST_VERIF=1`, including the verification test.

### Checking the private module difference

The ordinary and tuned compilers produced the same public and server module hashes for all 8,797 Mathlib modules. One private file differed, `Mathlib/Analysis/Real/Sqrt.olean.private`. I loaded both files with `Lean.readModuleDataParts` and serialized the declarations and each of the 46 persistent environment extension entries separately. Only `Lean.Compiler.LCNF.monoExt` differed.

The differing 63 of 114 monomorphized declarations had the same signatures. Their code passed `Code.alphaEqv`, which compares code up to renaming. For example, a binder in `evalNNRealSqrt._lam_1._closed_12` had ID `_uniq.10121.10989` in one build and `_uniq.10105.10989` in the other.

I recompiled the file five times per compiler with 32 threads and five times per compiler with one thread. Both compilers reproduced both of the original private files. All 20 runs matched on the public and server files and on every declaration name, universe parameter list, type and value, including proofs. The monomorphized bodies agreed up to renaming in all 20 runs.
