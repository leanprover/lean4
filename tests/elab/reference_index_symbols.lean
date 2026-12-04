import Lean.Server.Test.ReferenceIndex

/-!
Tests the symbol search of the reference index: the split of queries into words, the matching
rules, the order of results by rank and length, also over several layers after later inserts and
deletes, a second indexer
on an existing delta, queries above the length limit or with a NUL character, and a property test
over the definition names of core artifacts against a brute-force search.
-/

open Lean Server Lsp ReferenceIndex SQLite Test System

/-- The substring that a query must be part of, if the query is of that kind. -/
def substring? (q : SymbolQuery) : Option String :=
  match q with
  | .substring s => some s
  | _ => none

/-- The words of queries, and the substring that some queries must be part of. -/
def words : IO Unit := do
  for q in #["sum_comm", "sumComm", "HTTPServer", "Fin.sum", "lt_of_le", "isLt", "α_β.γδ", "x'"] do
    IO.println s!"{q}: {splitWords q} {repr (substring? (SymbolQuery.parse q))}"

in_test_run
/--
info: sum_comm: #[sum, comm] none
sumComm: #[sum, comm] none
HTTPServer: #[http, server] none
Fin.sum: #[fin, sum] none
lt_of_le: #[lt, of, le] some "lt_of_le"
isLt: #[is, lt] some "islt"
α_β.γδ: #[α, β, γδ] some "α_β.γδ"
x': #[x] none
-/
#guard_msgs in
#eval words

/-- Whether the query `q` matches the name `n`. -/
def isMatch (q n : String) : Bool := (SymbolQuery.parse q).matches n

#guard isMatch "sum_comm" "Finset.sum_comm" && isMatch "sum_comm" "sum_add_comm"
#guard isMatch "Fin.sum" "Finset.sum_comm"
#guard isMatch "omm" "mul_comm"
-- The words must come in order.
#guard ! isMatch "comm_sum" "Finset.sum_comm"
#guard isMatch "lt_of_le" "Nat.lt_of_le" && ! isMatch "lt_of_le" "Nat.le_of_lt"
#guard isMatch "isLt" "Nat.isLt"
#guard isMatch "SUM_COMM" "Finset.sum_comm"
#guard isMatch "αβγ" "foo.αβγ" && ! isMatch "αβγ" "foo.αβδ" && isMatch "αβ" "αβ"
-- No acronyms.
#guard ! isMatch "smcm" "Finset.sum_comm"

/--
`RequestSession.findSymbols` with the settings of workspace symbols, unless the test overrides them.
-/
def symbols
    (s : RequestSession) (q : String) (k := 1000) (isPrivateIncluded := true) (cap := 100000)
    : CancellableM (Array SymbolMatch) :=
  s.findSymbols q (k := k) (isPrivateIncluded := isPrivateIncluded)
    (keep := fun _ => pure true)
    (cap := cap)

def showMatches (ms : Array SymbolMatch) : String :=
  toString (ms.map fun m => s!"{m.module}:{m.name}")

/--
Results over a base file, a delta and a live layer: the shortest names come first, and a layer hides
the definitions of the modules that a higher layer holds. `B` moves to the delta with other
definitions, `C` is new there and rewritten later, `D` is inserted later, and the live layer holds
another version of `D`.
-/
def layers : IO Unit :=
  withTestDir fun d => do
    let base := d.path / "base.db"
    writeBaseFile base #[
      definitionsIlean `A #[
        "Nat.add_comm", "Nat.mul_comm", "List.sum_comm", "Eq", "id", "ID",
        "_private.A.0.secret_comm"
      ],
      definitionsIlean `B #["Finset.sum_comm", "sum_add_comm", "Or", "comm"]
    ]
    let delta := d.path / "delta.db"
    let ix ← createLayer delta .delta
    ix.finishFirstBuild
    writeModules ix #[
      definitionsIlean `B #["Finset.sum_comm'", "zz_comm"],
      definitionsIlean `C #["c_comm", "a_very_long_name_comm"]
    ]
    writeModules ix #[
      definitionsIlean `C #["c_comm", "cc_comm"], definitionsIlean `D #["d_comm", "dddddddddd_comm"]
    ]
    let live := d.path / "live.db"
    let liveIx ← createLayer live .live
    liveIx.withBatch (liveIx.writeModule (definitionsIlean `D #["live_comm"]) none)
    liveIx.db.close
    let r ←
      d.openReader
        #[
          { kind := .live, path := live }, { kind := .delta, path := delta },
          { kind := .base, path := base }
        ]
        failOnLayerError
    withSession r fun s => do
      let all ← symbols s "comm"
      IO.println s!"comm: {showMatches all}"
      let lengths := all.map (·.userName.length)
      check "shortest first" (lengths == lengths.qsort (· ≤ ·))
      IO.println s!"comm, k = 3: {showMatches (← symbols s "comm" (k := 3))}"
      check "spaces around the query do not count"
        (showMatches (← symbols s " comm ") == showMatches all)
      IO.println s!"comm, public: {showMatches (← symbols s "comm" (isPrivateIncluded := false))}"
      IO.println s!"id: {showMatches (← symbols s "id")}"
      IO.println s!"Or: {showMatches (← symbols s "Or")}"
      let exact ←
        s.findDefinitionsNamed #["Nat.add_comm", "zz_comm", "missing"] (keep := fun _ => pure true)
      IO.println s!"exact: {showMatches exact}"
      IO.println s!"B moved: {showMatches (← symbols s "Finset")}"

in_test_run
/--
info: comm: #[C:c_comm, C:cc_comm, B:zz_comm, D:live_comm, A:_private.A.0.secret_comm, A:Nat.add_comm, A:Nat.mul_comm, A:List.sum_comm, B:Finset.sum_comm']
comm, k = 3: #[C:c_comm, C:cc_comm, B:zz_comm]
comm, public: #[C:c_comm, C:cc_comm, B:zz_comm, D:live_comm, A:Nat.add_comm, A:Nat.mul_comm, A:List.sum_comm, B:Finset.sum_comm']
id: #[A:id, A:ID]
Or: #[]
exact: #[B:zz_comm, A:Nat.add_comm]
B moved: #[B:Finset.sum_comm']
-/
#guard_msgs in
#eval layers

-- The rank: the query starts the name or a component, the same without regard to case, the rest.
#guard matchRank "map" "List.map" == 0
#guard matchRank "map" "mapM" == 0
#guard matchRank "Map" "List.map" == 1
#guard matchRank "map" "List.foldMap" == 2
#guard matchRank "Lean.Server.Test.Refs.test" "Lean.Server.Test.Refs.test10" == 0
#guard matchRank "Lean.Server.Test.Refs.test" "LeanServerTestRefsTest0" == 2

/--
A name that the query starts comes before shorter names that only contain it, also when the limit
`k` is below the number of matches: a layer goes on after its `k`-th match to find better ranks.
-/
def rankBeforeLength : IO Unit :=
  withTestDir fun d => do
    let base := d.path / "base.db"
    writeBaseFile base #[
      definitionsIlean `A
        #["a_map_x", "b_map_y", "c_map_z", "Long.Namespace.mapper", "Other.Mapper"]
    ]
    let r ← d.openReader #[{ kind := .base, path := base }] failOnLayerError
    withSession r fun s => do
      IO.println s!"k = 2: {showMatches (← symbols s "map" (k := 2))}"
      IO.println s!"k = 4: {showMatches (← symbols s "map" (k := 4))}"

in_test_run
/--
info: k = 2: #[A:Long.Namespace.mapper, A:Other.Mapper]
k = 4: #[A:Long.Namespace.mapper, A:Other.Mapper, A:a_map_x, A:b_map_y]
-/
#guard_msgs in
#eval rankBeforeLength

/--
A second indexer on an existing delta, as after a restart of the server, goes on with the symbol
counter that the delta stores. With a counter from 0, its rows of `symbol_trigram` would get the row
ids of the names of other modules with the same length (`symbolRowId`).
-/
def secondIndexer : IO Unit :=
  withTestDir fun d => do
    let delta := d.path / "delta.db"
    let first ← createLayer delta .delta
    first.finishFirstBuild
    writeModules first #[definitionsIlean `A #["a_comm", "aaa_comm"]]
    first.db.close
    let db ← openMutable delta .delta (cacheKiB := 128)
    let second ← Indexer.new db .delta
    writeModules second #[definitionsIlean `B #["b_comm", "bbb_comm"]]
    db.close
    let r ← d.openReader #[{ kind := .delta, path := delta }] failOnLayerError
    withSession r fun s => do IO.println s!"comm: {showMatches (← symbols s "comm")}"

in_test_run
/-- info: comm: #[A:a_comm, B:b_comm, A:aaa_comm, B:bbb_comm] -/
#guard_msgs in
#eval secondIndexer

/--
A query above `maxQueryLength` finds nothing. Its FTS query would be above the value limit of base
files, which counts as damage, but the base file stays usable.
-/
def longQuery : IO Unit :=
  withTestDir fun d => do
    let base := d.path / "base.db"
    writeBaseFile base #[definitionsIlean `A #["Nat.succ", "Nat.succ_le"]]
    let reports ← IO.mkRef 0
    let r ← d.openReader #[{ kind := .base, path := base }] fun _ _ => reports.modify (· + 1)
    let long ← withSession r (symbols · (String.join (List.replicate 300000 "abc ")) (k := 10))
    let later ← withSession r (symbols · "succ" (k := 10))
    IO.println s!"long query: {showMatches long}, later query: {showMatches later}, \
      reports: {← reports.get}"

in_test_run
/-- info: long query: #[], later query: #[A:Nat.succ, A:Nat.succ_le], reports: 0 -/
#guard_msgs in
#eval longQuery

/--
A query with a NUL character finds nothing, also one whose FTS query would contain it: FTS5 ends a
quoted string there.
-/
def nulQuery : IO Unit :=
  withTestDir fun d => do
    let base := d.path / "base.db"
    writeBaseFile base #[definitionsIlean `A #["Nat.succ", "Nat.succ_le"]]
    let reports ← IO.mkRef 0
    let r ← d.openReader #[{ kind := .base, path := base }] fun _ _ => reports.modify (· + 1)
    let mut results := #[]
    for q in #["a\x00b", "suc\x00c"] do
      results := results.push (showMatches (← withSession r (symbols · q (k := 10))))
    IO.println s!"with NUL: {results}, later query: \
      {showMatches (← withSession r (symbols · "succ" (k := 10)))}, reports: {← reports.get}"

in_test_run
/-- info: with NUL: #[#[], #[]], later query: #[A:Nat.succ, A:Nat.succ_le], reports: 0 -/
#guard_msgs in
#eval nulQuery

/-- A query of random words of `name`, in order. -/
def randomQuery (name : String) (gen : StdGen) : String × StdGen := Id.run do
  let cs := name.toList.toArray
  let mut gen := gen
  let mut parts := #[]
  let mut pos := 0
  let (n, g) := randNat gen 1 3
  gen := g
  for _ in [0:n] do
    if pos + 3 > cs.size then
      break
    let (start, g) := randNat gen pos (cs.size - 3)
    let (len, g) := randNat g 3 (min 6 (cs.size - start))
    gen := g
    parts := parts.push (String.ofList (cs.extract start (start + len)).toList)
    pos := start + len
  return (" ".intercalate parts.toList, gen)

/--
Random queries from the definition names of the core modules of `Init.Data.List` find exactly the
names that match them, as a brute-force search over all names finds them.
-/
def property : IO Unit :=
  withTestDir fun d => do
    let ileans ← (← readBuildModulesIn `Init.Data.List).mapM readBuildIlean
    let base := d.path / "base.db"
    writeBaseFile base ileans
    let mut defs : Array String := #[]
    for i in ileans do
      for (ident, info) in i.references do
        if let (.const m n, some _) := (ident, info.definition?) then
          if m == i.module.toString then
            defs := defs.push (userFacingName n)
    let r ← d.openReader #[{ kind := .base, path := base }] failOnLayerError
    let mut gen := mkStdGen 42
    let mut queries := 0
    for h : i in [0:defs.size] do
      if i % 37 != 0 then
        continue
      let (q, g) := randomQuery defs[i] gen
      gen := g
      if q.isEmpty then
        continue
      let found ← withSession r (symbols · q (k := 1000000) (cap := 1000000))
      let parsed := SymbolQuery.parse q
      -- Only words of 3 or more characters use the index. Otherwise, the whole query must be a
      -- substring, which a query of several parts is not.
      if (substring? parsed).isNone then
        check s!"{q} finds {defs[i]}" (found.any (·.userName == defs[i]))
      let expected := defs.filter parsed.matches |>.qsort (· < ·)
      let names := (found.map (·.userName)).qsort (· < ·)
      check s!"{q}: {names.size} results, {expected.size} expected" (names == expected)
      queries := queries + 1
    check s!"enough queries ({queries})" (queries ≥ 20)

in_test_run
#guard_msgs in
#eval property
