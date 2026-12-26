<!-- Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE. -->

# Reducing the cost of building Mathlib

[Status.md](Status.md) records the counts. The branch starts at `origin/master` revision `59bad040d4`, fetched December 26, 2026.

## Result

**38.432 trillion user-space instructions** for a clean Mathlib build at `c966af8654`. Fetched master used 52.808 trillion. The saving of 14,375,868,689,191 instructions (27.22%) includes the cost of building the shared library used by Mathlib. Both builds compiled 8,803 Mathlib modules and 427 dependency modules from source.

The largest isolated saving was 5.755 trillion instructions from compiling Mathlib.Init and its imports once. Regenerating Lean with the compiler and runtime changes saved a further 3.914 trillion. Additional optimizations and synchronous elaboration brought the trial to 40.454 trillion. Profile-guided optimization brought both subsequent builds under 40 trillion.

This result uses a bootstrapped x86-64-v3 compiler trained on Lean sources and two opt-in Lake settings. The ordinary unconfigured build has not been measured at this revision. To use the measured toolchain on this machine, set the following in the repository root, then run the clean build commands below.

```bash
export LEAN_SYSROOT="$PWD/build/optimize-40t/final/toolchain"
export PATH="$LEAN_SYSROOT/bin:$PATH"
reference="$PWD/build/optimize-40t/reference.modules"
downstream="$PWD/build/optimize-40t/base/src"
run=$(mktemp -d "$PWD/build/optimize-40t/repeat.XXXXXXXX")
```

## Measurement

Use the same downstream checkout as the earlier comparison, `83005a8953` with the existing local adaptations and package path overrides. Each clean run starts with no build artifacts and a fresh home directory. The toolchain and source checkout are prepared before measurement. Run in the Mathlib package with the release toolchain on PATH and LEAN_SYSROOT set to that toolchain.

```bash
export LEAN_NUM_THREADS=24 LAKE_ARTIFACT_CACHE=false
perf stat -x, -e instructions:u,instructions,task-clock -- "$LEAN_SYSROOT/bin/lake" --offline --no-cache build Mathlib
```

The target counter includes Lake and all descendants. Check the build exit status, module set and counter coverage. Keep the regular elaboration, kernel checking and build outputs. The total instruction counter includes kernel-space work and overlaps the user-space counter. Several runs shared the machine, so these results measure instruction counts only. Wall times are not comparable.

## Profiling

For quick comparisons, shuffle sorted Mathlib source paths under `Mathlib/` with Python's `random.Random(20261226)` and replay the first 96. Each invocation uses the original Lake setup JSON, reads existing imports and writes separate olean, ilean and C outputs. Sample user-space instructions every five million events with `perf record`.

On the earlier compiler, replacing the same files by their import headers retained 15.6% of instructions. This includes process startup and output generation. In the full replay the interpreter's eval_body, call and eval_expr accounted for 13.4% of samples, small object allocation 7.7%, lean_dec_ref_cold 7.0% and mi_free 3.1%. The new baseline already includes interpreter stack slot reuse and a specialized destructor for two-field constructors.

## Compiling heavily used metaprograms

Mathlib.Init imports the linters that run on nearly every Mathlib file. In a pilot, compiling its 103-module closure to a shared library and loading it with Lean reduced the 96-file replay by 13.9%. The interpreter's eval_body and call fell from 11.4% of samples to 3.3%. The one-time compilation would break even after about 434 files at the sample's average saving. This pilot used an existing tree and a separate C compilation step at -O1.

The Lake experiment uses `--precompile-module=Mathlib.Init` with the ordinary native object facets. Lake links the selected module and its imports once, then supplies the shared library to direct and indirect importers. Lean still runs the module initializers in import order. The clean measurement includes compiling and linking the library. The option is off by default.

## Compiler and runtime candidates

The local `perf/saga` branches predate several changes on master. The current experiment adapts the locally available `runtime-alloc`, `rc-transfers`, `borrowed-projections`, `closures` and `case-tests` changes together. They specialize common constructor layouts, transfer ownership of fields when the parent is consumed, and reduce temporary allocations. The parser changes come from `json` and `import-headers`. Regenerating Lean with the modified compiler is necessary to measure the code generator's effect on Lean itself.

The unbootstrapped compiler and runtime trial passed 24 focused tests. With the same precompiled import library it saved a further 2.7% on the 96 files. Synchronous elaboration within each file (`-DElab.async=false`) saved another 3.1% on that replay. This leaves parallelism across modules, but may cost wall time on a long dependency chain. A replay cannot establish whether every file builds with this setting.

A per-thread cache of seven freed constructors per size for sizes 16 through 48 bytes increased the pre-bootstrap replay by 1.53%. The extra size and occupancy checks on allocations and drops did not pay off. Discarded this experiment.

The bootstrap uses an independent release build directory with `STAGE1_PREV_STAGE` set to the newly built compiler. It leaves the repository's stage0 unchanged. The old shared library referenced a generated symbol that changed in the new compiler. The failed replay is excluded. Rebuilding the bundle with that compiler fixed the mismatch. The bootstrapped compiler saved 7.2% on the unbundled replay relative to fetched master, and 8.3% on the bundled replay relative to the Lake change alone. This includes the effect of bootstrapping changes already in master.

## Local measurements

The raw counts and build logs are under `build/optimize-40t/<run>/perf.csv` and `build/optimize-40t/<run>/build.log`. The source snapshot and local dependency overrides are under each run's `src` directory. The reference list of built modules is `build/optimize-40t/reference.modules`. Native object jobs and the bundle link are counted by perf and excluded from the comparison of source module names.

| Run | Source |
| --- | --- |
| `base` | Fetched master using the included stage0 |
| `bndl` | Lake precompilation alone, using the included stage0 |
| `boot` | Through `81d131d089`, rebuilt by the modified compiler |
| `xtra` | Additional optimizations and synchronous elaboration, failed |
| `sync` | Synchronous elaboration with the visibility fix |
| `pgo1` | Also fixes the proof information for synchronous linters and uses a Lean training profile |
| `pgo2` | `c966af8654` keeps the profile and CPU flags private to the build of Lean |

The clean precompilation run saved 5,755,275,857,004 user-space instructions (10.90%) after paying for all 103 extra object files and the shared library. Its 9,230 Lean source modules match the reference exactly. Both counters ran for 100% of enabled time.

The bootstrapped compiler with the same Lake settings saved another 3,914,153,198,973 instructions. This brings the reduction from fetched master to 18.31% across the same 9,230 modules.

## Additional experiments

The `xtra` build adds a fast path that skips empty module entries when importing scoped extensions. The generated inner loops had allocated an IO success result and incremented the callbacks even for empty arrays. It also uses the local `perf/saga/name-comparison`, `metavariables`, `expression-equality` and `term-sharing` changes, keeping master's short-string comparison. The C and C++ compiler flags include `-march=x86-64-v3` in this build. Together the changes saved 3.5% in the native replay with async elaboration still enabled. Individual effects are not isolated.

The Lake flag `--no-async-elab` sets `Elab.async` to false in each module's build options unless explicitly configured. This setting participates in the trace. All 49 focused tests passed, including a rebuild after toggling the setting. The separate `xtra` source build combines this option with `--precompile-module=Mathlib.Init`.

### Synchronous elaboration and private theorems

The first synchronous build failed on Mathlib.Algebra.Group.End and Mathlib.Order.BooleanAlgebra.Basic. Both the bootstrapped compiler and the additional optimization trial failed on the former with `Elab.async=false` and succeeded with `true`. The original synchronous path suppressed `backward.privateInPublic` in theorem bodies before committing the declaration. The fix publishes the signature separately, as in async mode, while running the proof action synchronously. It keeps proof-local auxiliary declarations private. The minimal regression is `tests/elab/privateInPublicSync.lean`.

The first version of the fix left a lazy proof tree in the synchronous path. Both files compiled, but the linters reported used tactics and hypotheses as unused. Synchronous linters read the information tree directly. The revised fix inserts the completed tree immediately, and the regression also checks the unused-variable linter.

The first fix finished a clean 9,230-module build at 40.454 trillion instructions with 316 warnings. That was 1.13% above the target. It is a development measurement, since that compiler still produced incorrect linter diagnostics.

Both release variants at `fcfe7e5363` passed the regression, then compiled both affected Mathlib files with `Elab.async` set to false and to true without diagnostics. The revised synchronous replay used 354.823 billion instructions. The change in the replay count from the version before the fixes was under 0.002%.

### Profile-guided optimization

Using the same native Mathlib library for both replays, Clang's profile-guided optimization reduced user-space instructions from 354.823 to 337.105 billion (4.99%). Memory management still dominates the largest individual symbols. In the optimized replay `lean_del_many` accounted for 6.83% of samples, `lean_alloc_small_ctor` 4.00% and `lean_dec_ref_cold` 3.24%. Inlining changes which symbol gets credit for a sample.

The first profile-guided experiment passed the C flags through `LEANC_EXTRA_CC_FLAGS`. That also passes the profile path to downstream packages. The `externLib` Lake test caught Clang's resulting `-Wbackend-plugin` diagnostics when it checked for an unexpected plugin load. The private flag experiment uses `LEAN_EXTRA_LEANC_FLAGS` to give Lake those flags only when building Lean. This keeps the generated toolchain independent of the profile file.

The first profile-guided clean build used 38,450,070,617,333 user-space instructions, 27.19% below fetched master. There were no warnings. Its 8,803 Mathlib modules and 427 dependency modules produced the same relative output paths for all 9,230 olean files, 9,230 ilean files and 9,230 C files as the baseline.

Restricting the profile and architecture flags to building Lean yielded 38,431,690,653,228 instructions, within 0.05% of the first profile-guided build. The repeat had zero warnings or errors and matched the same module and output lists. Both counters had 100% coverage. The repeated result shows that downstream packages can use ordinary C compiler flags.

## Validation

The private flags retained the same C arguments in the generated Lake configuration and removed the profile path from the compiler's public C flags. The `externLib` test then passed. All 5,392 tests passed on `c966af8654`, including `verif` with `LEAN_TEST_VERIF=1`. The final benchmark's Lean and Lake executables and both shared libraries matched that tested build byte for byte. The suite log is `build/optimize-40t/pgo/verified.log`.

After each profile-guided run, Lake confirmed all 18,587 jobs were up to date with `--no-build`. A separate Lean process successfully imported Mathlib and checked the rational polynomial identity below with `ring`. These checks ran after perf stopped.

```bash
LEAN_TEST_VERIF=1 CTEST_PARALLEL_LEVEL="$(nproc)" CTEST_OUTPUT_ON_FAILURE=1 \
  make -C build/release -j "$(nproc)" test
```

## Reproducing the optimized build

The revision labels describe the sources used. Several measurements ran before committing those sources, so `lean --version` can show the preceding commit. The bootstrap compiler in `pass/toolchain` was built with the code generator changes through `81d131d089`. Use that revision's release stage1 as `PREV`. Configure the current sources in a fresh directory with the following settings for the synchronous trial. The local compiler was Clang 23.1.5 on x86-64 Linux. The processor must support x86-64-v3.

```bash
flags="-march=x86-64-v3"
cmake --preset release -B "$out/build/release" -DSTAGE1_PREV_STAGE="$PREV" \
  "-DSTAGE1_LEAN_EXTRA_LEANC_FLAGS=$flags" "-DSTAGE1_LEAN_EXTRA_CXX_FLAGS=$flags"
(cd "$out" && make -j$(nproc) -C build/release)
export LEAN_SYSROOT="$out/build/release/stage1"
export PATH="$LEAN_SYSROOT/bin:$PATH"
```

For the profile-guided experiment, use two fresh output directories. First append `-fprofile-generate` to both sets of flags and pass `-DSTAGE1_LEAN_EXTRA_LINKER_FLAGS="-fuse-ld=lld -fprofile-generate"`. Set `LLVM_PROFILE_FILE` to a separate path during the build. With that instrumented stage1 on PATH, train in Lean's `src/` directory. Set `profile` to a fresh absolute directory. The training set contains only Lean, Init and Std sources.

```bash
export LEAN_PATH="$LEAN_SYSROOT/lib/lean" LEAN_NUM_THREADS=4
export LLVM_PROFILE_FILE="$profile/%m.profraw"
for x in Lean/Meta/ExprDefEq Lean/Meta/Basic Lean/Meta/Tactic/Simp/Main \
    Lean/Parser/Extension Lean/Elab/Term Lean/Elab/Command Lean/Elab/Tactic/Basic \
    Lean/Environment Lean/Compiler/LCNF/EmitC Init/Data/List/Lemmas \
    Init/Data/Array/Lemmas Std/Data/DHashMap/Lemmas Lean/Meta/SynthInstance Lean/Meta/WHNF
do
  mkdir -p "$profile/$(dirname "$x")"
  lean "$x.lean" --setup "$LEAN_SYSROOT/lib/temp/$x.setup.json" \
    -o "$profile/$x.olean" -i "$profile/$x.ilean" -c "$profile/$x.c" || exit 1
done
llvm-profdata merge -output="$profile/train.profdata" "$profile"/*.profraw
unset LLVM_PROFILE_FILE LEAN_PATH
```

The instrumented build preceded the visibility fix. LLVM reported exhausted static value counters at some sites, limiting the recorded indirect call targets. All 14 files compiled and the merged profile contained 306,307 functions. For the second build use the original bootstrap compiler and the release configuration above with `flags="-march=x86-64-v3 -fprofile-use=$profile/train.profdata -Wno-profile-instr-unprofiled -Wno-profile-instr-out-of-date"`.

Clang discarded mismatched counts for some functions, including in the changed elaborator. The original `sync` and `pgo1` experiments used `STAGE1_LEANC_EXTRA_CC_FLAGS` in place of `STAGE1_LEAN_EXTRA_LEANC_FLAGS`. All measurements include the cost of compiling the Mathlib shared library if requested.

## Clean build commands

Run the following from the repository root. The local source adaptations are recorded in `build/mathlib-perf-71e494a48f-65c26e0798/master/downstream-input.patch`. The prepared downstream tree uses local package paths. Set `downstream` to that tree and `run` to a fresh absolute directory. Measure with the selected stage1 on PATH and its `LEAN_SYSROOT`.

```bash
mkdir -p "$run/home" "$run/src"
rsync -a --exclude=.lake/build --exclude=.lake/config --exclude=.lake/packages \
  --exclude=node_modules "$downstream/" "$run/src/"
cd "$run/src/mathlib4"
test -z "$(find .. -name '*.olean' -print -quit)" || exit 1
export HOME="$run/home" LEAN_NUM_THREADS=24 LAKE_ARTIFACT_CACHE=false
perf stat -x, -o "$run/perf.csv" -e instructions:u,instructions,task-clock -- \
  "$LEAN_SYSROOT/bin/lake" --offline --no-cache --precompile-module=Mathlib.Init \
  --no-async-elab build Mathlib >"$run/build.log" 2>&1 || exit 1
sed -nE 's/.*\] Built ([^ :]+) .*/\1/p' "$run/build.log" | sort >"$run/sources"
wc -l "$run/sources"
cat "$run/perf.csv"
```

Run these checks outside the measurement. For a new checkout, create `reference` by extracting the source list from a baseline run with the same `sed` command.

```bash
cmp "$reference" "$run/sources"
grep -F ',,instructions:u,' "$run/perf.csv" | grep -F ',100.00,'
lake_opts=(--offline --no-cache --precompile-module=Mathlib.Init --no-async-elab)
"$LEAN_SYSROOT/bin/lake" "${lake_opts[@]}" --no-build build Mathlib
printf 'import Mathlib\nexample (x y : ℚ) : (x+y)^2 = x^2+2*x*y+y^2 := by ring\n' >"$run/Smoke.lean"
"$LEAN_SYSROOT/bin/lake" "${lake_opts[@]}" env lean "$run/Smoke.lean"
```
