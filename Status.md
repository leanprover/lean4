<!-- Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE. -->

# Mathlib instruction counts

The target is **fewer than 40,000,000,000,000 user-space instructions** for a fresh `lake --offline --no-cache build Mathlib`. Keep default asynchronous elaboration and interpret all Mathlib modules. See [Optimize.md](Optimize.md) for the workload and checks.

The [measured branch](https://github.com/leanprover/lean4/tree/061f8083669181255856f2414e4f7c6f9fa586a9) used master at `59bad040d4`. The review series starts at `d34fdc7168` and keeps the newer upstream interpreter primitives and stack implementation. The counts below apply to the measured revisions only.

## Comparable full builds

| Lean revision | User-space instructions | Trillions | Source modules |
| --- | ---: | ---: | ---: |
| `59bad040d4` (fetched master) | 52,807,559,342,419 | 52.808 | 9,230 |
| `cff1970973` (optimized release) | **38,813,021,929,925** | **38.813** | 9,230 |

The optimized build used **26.50% fewer instructions** than fetched master, finishing 1,186,978,070,075 below the target. Both `instructions:u` counters ran for 100% of enabled time. The separate count including kernel execution was 51,018,924,793,780 on the optimized build. The release used ThinLTO, CPU tuning and a profile collected from Lean sources.

## Development samples

These runs replay 96 files with existing imports. They exclude the cost of building the dependencies.

| Lean revision | User-space instructions |
| --- | ---: |
| `59bad040d4` | 476,568,278,667 |
| First stage1, upstream emitter and decoded IR interpreter | 416,408,725,104 |
| `cff1970973`, rebuilt with the new compiler, profile feedback and ThinLTO | 346,560,794,428 |

This first stage1 was itself compiled by the checked-in stage0. Its 12.62% reduction precedes regenerating Lean with the new compiler, profile feedback and ThinLTO. The second replay is 27.28% below the master replay. Neither replay includes the cost of building the imports.

## Projection benchmark

The 100,000-iteration variant of `tests/compile/projectedDrop.lean` used 1,430,431,098 instructions on master and 1,410,212,195 with the new compiler (1.41% fewer). Both executables used the master runtime. This isolates generated code on a small example.

## Excluded experiments

| Lean revision | User-space instructions | Trillions | Scope |
| --- | ---: | ---: | --- |
| `4460683a30` | 47,052,283,485,415 | 47.052 | Native Mathlib.Init, including compilation |
| `81d131d089` after bootstrap | 43,138,130,286,442 | 43.138 | Native Mathlib.Init, including compilation |
| Synchronous trial | failed | | Two files failed private theorem lookup. Excluded. |
| Synchronous trial with visibility fix | 40,453,888,850,611 | 40.454 | Native Mathlib.Init and x86-64-v3, 316 spurious warnings |
| `fcfe7e5363` with profile | 38,450,070,617,333 | 38.450 | Proof info fix, profile used by both Lean and downstream C builds |
| `c966af8654` | 38,431,690,653,228 | 38.432 | Profile and x86-64-v3 flags used only to build Lean |

All complete trials above used a native build of Mathlib.Init. The last three also disabled asynchronous elaboration. The two subsequent synchronous trials without a native Mathlib.Init were interrupted and have no full-build count. The branch has removed both Lake options and the changes to the C emitter.
