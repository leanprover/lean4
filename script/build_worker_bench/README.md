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
