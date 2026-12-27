# Completion latency benchmark

This benchmark measures the latency of `textDocument/completion` requests in the language server.
The server works on a synthetic environment that has the shape of Mathlib and half of its size.

## Design

`Generate.lean` builds the module `SyntheticMathlib` from the statistics in `mathlib_profile.json`.
It adds the declarations directly to an environment and writes the environment as one `.olean`
file. The run scripts compile and run the generator before the measurement.

`Client.lean` is an LSP client. It starts `lean --server`, opens `Synthetic.lean` and replays the
completion scenarios of this document. A scenario types a text at a position of the document. The
client waits for the elaboration and then sends completion requests. A sample starts when the client
writes the request and ends when the last byte of the response arrives. Thus a sample covers the
watchdog, the file worker, the serialization of the response and the transport between the
processes.

The profile contains statistics of Mathlib with its dependencies, not its declarations:

- The number of declarations of each kind, and the number that completion does not show.
- The most frequent words in names with their frequencies, and the number of words in a name.
- The 300 largest namespaces with their names, their sizes and their numbers of functions that dot
  completion shows. For the other namespaces, the profile has the distributions of size and depth.
- The distributions of the number of binders and of the kinds of binder types.

The generator samples names and types from these statistics with a fixed random seed. The profile
has more statistics, for example the type sizes and the letters in names. The generator does not use
them. They are for the comparison of the synthetic environment with the profile.

## Independence from the core library

The results change only when the server changes or when someone updates the profile:

- The module and `Synthetic.lean` import nothing, also not the core library.
- All declarations are in the namespace `Syn`. Thus no declaration has the name of a declaration
  that Lean knows, for example `Nat`.

The generator uses internal functions of Lean to build the environment. These checks find a
generator that does not fit to a new version of Lean:

- The kernel checks each declaration. Thus the environment is well-typed: a theorem states a
  proposition, and its proof is the axiom `Syn.proof`.
- A panic stops the generator.
- The client fails when a scenario has no items. One scenario completes the name of a namespace,
  which finds a module without namespaces.
- The test suite runs the generator and the client with 5 % of the environment.

`ExtractProfile.lean` also uses internal functions, but only an update of the profile needs it. The
test suite does not run it.

## Metrics

For each scenario, the benchmark reports these metrics:

- `<scenario>/request`: the latency of a completion request, the median of 5 samples.
- `<scenario>/items` and `<scenario>/bytes`: the size of the response.

`cold` is the latency of the first request in a new file worker, which must still fill its caches.
`resolve` is the latency of a `completionItem/resolve` request.

The benchmark does not measure the latency of a request that the client sends directly behind an
edit. In this document, that latency is only 6 ms higher (median), which is less than the difference
between two runs.

The metrics of the full run, for example `instructions`, cover the client and the server. They do
not cover the generator. The latencies are wall-clock times and change with the load of the
machine. The `instructions` metric is more stable, so use it to find regressions, and use the
latencies to find the scenario.

## Usage

Run the benchmark:

```sh
tests/with_stage1_bench_env.sh tests/bench/completion/run_bench.sh
```

The benchmark uses 50 % of the declarations of the profile (415,000 constants), to keep the run
short. A run takes about 45 seconds. Half of this time is the generator, which writes a module file
of 190 MB to `_tmp_env`. The percentage is the argument of `generate_environment` in `run_bench.sh`.
With 100 %, a run takes about 85 seconds.

Run the benchmark as a test with 5 % of the environment:

```sh
tests/with_stage1_test_env.sh tests/bench/completion/run_test.sh
```

## Limits of the synthetic environment

The table shows the same scenarios for Mathlib and for the synthetic environment with 100 % of the
declarations, on one server build (lean4 of 2026-11-23, Mathlib of nightly-2026-11-19). The
latencies are `request` latencies, the lower value of two runs. With the 50 % of the benchmark, the
item counts are half of the values in the table, and the latencies are a little less than half.

| Scenario | Text | Items, Mathlib | Items, synthetic | Latency, Mathlib | Latency, synthetic |
|---|---|---|---|---|---|
| `id-1char` | `a` | 250,035 | 236,924 | 1034 ms | 952 ms |
| `id-2char` | `ad` | 77,223 | 79,109 | 565 ms | 547 ms |
| `id-local` | `h` | 82,344 | 77,167 | 573 ms | 539 ms |
| `id-namespace` | `Real.` | 2,662 | 2,657 | 368 ms | 334 ms |
| `namespace-name` | `MeasureTheo` | 30 | 10 | 376 ms | 327 ms |
| `id-prefix` | `Nat.add_` | 541 | 235 | 356 ms | 324 ms |
| `id-long` | `List.map_eq` | 115 | 65 | 353 ms | 319 ms |
| `id-1char-open` | `a` | 249,504 | 235,917 | 1147 ms | 1182 ms |
| `dot-structure` | `hf.` | 357 | 338 | 226 ms | 190 ms |
| `dot-list` | `l.` | 4,947 | 4,877 | 269 ms | 237 ms |
| `dot-real` | `x.` | 1,765 | 1,567 | 293 ms | 209 ms |
| `dot-prefix` | `l.ma` | 4,947 | 4,877 | 261 ms | 227 ms |
| `dotid` | `.` | 21 | 22 | 207 ms | 178 ms |
| `dotid-prefix` | `.e` | 7 | 19 | 205 ms | 185 ms |
| `cold` | | | | 2603 ms | 2407 ms |
| `resolve` | | | | 2.1 ms | 1.5 ms |

The synthetic environment gives the item counts of Mathlib within 6 % for the scenarios without a
long prefix, and within 11 % for dot completion on `Real`. The latencies are between 16 % lower and
3 % higher than with Mathlib, but dot completion on `Real` is 29 % faster. A response of the
synthetic environment has about 10 % more bytes for each item, because of the namespace `Syn` in
each name.

The synthetic environment does not model these properties of Mathlib:

- Related names. In Mathlib, many names in one namespace start with the same words, for example
  `Nat.add_`. The generator samples each word independently. Thus a long prefix matches fewer
  declarations.
- Large types and terms that are expensive to unfold. A binder type is a type constructor with type
  variables as arguments. Dot completion unfolds the binder types of the declarations in a
  namespace, and a synthetic definition unfolds in one step. Larger types made the generator
  slower and did not change the latencies.
- The distribution over many files. All declarations are in one module file, and the theorems have
  no real proofs. Thus the memory of the declarations is more compact.
- The declarations that Lean generates for a type. The generator adds declarations with the same
  names, for example `casesOn`, but they are axioms.
- Tactic blocks. The document cannot use the tactic framework, because it does not import the core
  library. All scenarios are term-mode completions.

## Update of the profile

To follow the growth of Mathlib, extract a new profile in a Mathlib checkout:

```sh
DIR=<lean4>/tests/bench/completion
lake env lean --run $DIR/ExtractProfile.lean Mathlib $DIR/mathlib_profile.json \
  "<description of the Mathlib revision>"
```

A new profile changes all results of the benchmark.

To compare the synthetic environment with the real Mathlib, run the client on `Mathlib.lean` in a
Mathlib checkout. `Mathlib.lean` has the same scenarios as `Synthetic.lean`:

```sh
lake env lean --run <lean4>/tests/bench/completion/Client.lean \
  <lean4>/tests/bench/completion/Mathlib.lean 5 3
```

`ExtractProfile.lean` also works on the module `SyntheticMathlib`. Use it to compare the statistics
of the synthetic environment with the profile.
