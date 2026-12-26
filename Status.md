<!-- Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE. -->

# Mathlib instruction counts

**38,431,690,653,228 user-space instructions** for a clean build of Mathlib and its dependencies. This is 27.22% below fetched master and 1.568 trillion below the 40 trillion target. See [Optimize.md](Optimize.md) for the workload and reproduction steps.

## Clean builds

| Lean revision | User-space instructions | Trillions | Scope |
| --- | ---: | ---: | --- |
| `71e494a48f` | 53,934,526,642,013 | 53.935 | Earlier comparison, 9,230 modules |
| `59bad040d4` | 52,807,559,342,419 | 52.808 | Fetched master, 9,230 modules |
| `4460683a30` | 47,052,283,485,415 | 47.052 | Native Mathlib.Init, including compilation |
| `81d131d089` after bootstrap | 43,138,130,286,442 | 43.138 | Native Mathlib.Init, including compilation |
| Synchronous trial | failed | | Two files failed private theorem lookup. Excluded. |
| Synchronous trial with visibility fix | 40,453,888,850,611 | 40.454 | Native Mathlib.Init and x86-64-v3, 316 spurious warnings |
| `fcfe7e5363` with profile | 38,450,070,617,333 | 38.450 | Proof info fix, profile used by both Lean and downstream C builds |
| **`c966af8654`** | **38,431,690,653,228** | **38.432** | Profile and x86-64-v3 flags used only to build Lean |

The final build used `--precompile-module=Mathlib.Init --no-async-elab`. Its `instructions:u` counter ran for 100% of enabled time. The separate `instructions` counter recorded 45,421,993,888,337 instructions including kernel-space work. Both counters include Lake and its descendants. The native build adds 103 C compilations and one link to the same 9,230 Lean modules.

## Development samples

Each replay covers the same 96 Mathlib files with prebuilt imports. These counts do not estimate the full build directly.

| Lean revision | User-space instructions | Workload |
| --- | ---: | --- |
| `71e494a48f` | 487,928,488,504 | Full files |
| `71e494a48f` | 76,118,204,542 | Import headers only |
| `71e494a48f` | 420,068,595,845 | Full files with native Mathlib.Init, compilation excluded |
| `71e494a48f` | 306,401,939,258 | One-time compilation of the 103 modules at -O1, pilot only |
| `59bad040d4` | 476,568,278,667 | Full files |
| `4460683a30` | 414,315,470,129 | Full files with the library built by Lake, compilation excluded |
| Runtime, parser and compiler trial | 403,174,560,210 | Native Mathlib.Init, before bootstrap |
| Same trial, synchronous elaboration | 390,731,763,778 | As above with `-DElab.async=false` |
| Thread-local constructor cache | 409,343,870,869 | Compared with 403,174,560,210 before bootstrap, rejected |
| `81d131d089` after bootstrap | 442,112,844,484 | Full files without precompilation |
| `81d131d089` after bootstrap | 379,895,643,638 | Native Mathlib.Init rebuilt for this compiler |
| `81d131d089` after bootstrap | 368,086,421,649 | Native Mathlib.Init and synchronous elaboration |
| Additional optimizations | 366,481,860,960 | Native Mathlib.Init, x86-64-v3 |
| Additional optimizations | 354,827,465,936 | As above with synchronous elaboration |
| `fcfe7e5363` | 354,823,158,230 | Synchronous elaboration after both fixes, native Mathlib.Init, x86-64-v3 |
| `fcfe7e5363` with profile | 337,104,776,402 | Same native library as above, profile-guided Lean |
