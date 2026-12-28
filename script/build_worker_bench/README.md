# Benchmark scripts for the shared build process prototype

These scripts compare a Lake build that starts one `lean` process per module with a build that
sends the modules to `lean --build-worker` processes (`LAKE_LEAN_WORKER=<n>`).

Set `STAGE1` to the `stage1` directory of a build of this branch.

* `gen.py <dir> [layers] [width] [module|plain] [heavy]` writes a synthetic package. Each module
  imports `Lean` and three modules of the layer below. `WB/Ext.lean` registers an environment
  extension from an `initialize` declaration. `heavy` adds that many theorems and definitions to
  each module.
* `bench.sh <package dir> <mode> <out dir> [jobs]` builds the package from scratch and records
  `perf stat` counters. The modes are `base`, `w<n>` (`n` workers), `worker` (one worker), and
  `leak` (one worker that leaks header environments).
* `runs.sh <package dir> <jobs> <repeats> <mode>...` repeats `bench.sh` and prints one line per run.
  It writes to `$LBW_OUT/out-<mode>`.
* `cmpout.sh <out dir A> <out dir B>` compares the build outputs and messages of two runs.
* `importbench.py <lean> <N> <header line>...` measures the cost of an import as a process and as
  a worker request.

## Mathlib

Set `DOWNSTREAM` to a checkout of `leanprover/downstream-lean4` whose toolchain matches the build.

* `mbench.sh <mode> <jobs> <out dir> <target>...` builds a target in `mathlib4` from scratch, with
  all dependencies. It stops the build if the anonymous memory of the control group exceeds
  `ANON_LIMIT_MB`, and writes checksums of all outputs.
* `msmoke.sh <jobs> <target> <mode>...` and `mfull.sh <jobs> <mode>...` run several modes and
  compare checksums and messages against the first mode, or against `base`.

The scripts set `LEAN_BUILD_SESSION_TCP`, the test-only transport for environments without Unix
sockets. Remove that line where Unix sockets work.

## Modes

`bench.sh` and `mbench.sh` take these modes; `<n>` is the number of workers.

* `base`: one `lean` process per module.
* `w<n>`: workers that free the data of each elaboration.
* `r<n>`: workers that keep all data (`LEAN_BUILD_WORKER_LEAK`), to measure what request heaps can gain.
* `h<n>`: workers with request heaps (`LEAN_BUILD_WORKER_HEAPS`).
* `c<n>`: workers with the header environment cache (`LEAN_BUILD_WORKER_HEADER_CACHE`).

`gen.py` takes `umbrella` as a sixth argument to give all modules of a layer the same header.
The scripts save the standard error of the workers to `worker.log` (`LAKE_LEAN_WORKER_LOG`).

## Further modes and tools

* `x<n>`: request heaps with exclusive workers (`LEAN_BUILD_WORKERS_EXCLUSIVE`): a worker serves
  one request at a time. `e<n>` and `f<n>` are the exclusive variants of `w<n>` and `r<n>`.
* `twice.sh <target> <mode>...` builds a target twice per mode and compares the runs of a mode
  with each other, to test whether the outputs are deterministic.
* `roots.py <sums A> <sums B> <downstream root>` lists the modules whose outputs differ although
  none of their direct imports differ.
* `seqcmp.sh <worker env or -> <pkg>:<module path>...` elaborates modules in sequence in one
  worker and compares the outputs of the last one with a plain process. All clients must run
  from one directory: a worker declines a request from another working directory.
* `preds.py <worker.log> <downstream root> <file>` lists the requests a worker served up to a
  file, from a log made with `LEAN_BUILD_WORKER_TRACE`.
* `traps.py <symbol table from nm> <log>...` groups the backtraces of `LEAN_REQUEST_HEAP_DEBUG`.

## Memory

* `p<n>` is `x<n>` with `LEAN_BUILD_WORKER_PURGE`: a worker returns idle memory to the system after
  each request. `a<n>` is `x<n>` with `LEAN_BUILD_WORKER_ARENA=64`: request heaps live in their own
  address range of 64 GiB. `q<n>` has both.
* `memrun.sh <target> <mode>...` prints cost, the memory peak, and the workers' memory at the end
  of the session. `memrep.sh <target> <mode>` sets `LEAN_BUILD_WORKER_HEAP_REPORT` and prints the
  largest mappings and the statistics of the allocator.
* With transparent huge pages, the allocator returns only whole free ranges of 2 MiB. Set
  `MIMALLOC_ARENA_PURGE_MIN_SIZE=64` to return smaller ranges.
