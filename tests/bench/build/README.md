# The `build` benchmark

This benchmark executes a complete build of the stage3 stdlib from stage2 and
collects global and per-module metrics. This is different from most other
benchmarks, which benchmark the stage the bench suite is being executed in.

The following metrics are collected by a wrapper around the entire build process:

- `build//cycles`
- `build//instructions`
- `build//maxrss`
- `build//task-clock`
- `build//wall-clock`

The following metrics are collected from `leanc --profile` and `leanc --stat` and summed across all modules:

- `build/profile/<name>//wall-clock`
- `build/stat/<name>//amount`
- `build/stat/<name>//bytes`

The following metrics are collected from `lakeprof report`:

- `build/lakeprof/longest build path//wall-clock`
- `build/lakeprof/longest rebuild path//wall-clock`

The following metrics are collected from a combination of `lakeprof report` and the per-module instructions:

- `build/lakeprof/longest build path//instructions`
- `build/lakeprof/longest rebuild path//instructions`

The per-module metrics are collected by the shell wrappers in `fake_root/bin`, which only run
`lean` and `leanir` under `perf stat` and keep their outputs, and `process_raw.py`, which turns
those outputs into measurements after the build. As `build//*` includes the wrappers, they are
kept cheap.

The following metrics are collected individually for each module:

- `build/module/<name>//lines`
- `build/module/<name>//cycles`
- `build/module/<name>//instructions`
- `build/module/<name>//bytes .ilean`
- `build/module/<name>//bytes .olean`
- `build/module/<name>//bytes .olean.server`
- `build/module/<name>//bytes .olean.private`

If the `LAKEPROF_UPLOAD_URL` environment variable is set,
the lakeprof report will be uploaded to that URL prefix once the benchmark run concludes.
