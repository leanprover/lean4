import Lean.Server.Test.ReferenceIndex

/-!
Uses the reader of the reference index and the SQLite binding from several threads at once, for
the sanitizer jobs of CI: sessions of one reader on several tasks while another task closes idle
connections, statements on one connection that tasks prepare, run and drop, so that they are
finalized on these tasks, an interrupt from another thread, and calls of `setTempDirectory` while
sorts write temporary files. The output only says what each part found; the sanitizers report the
races.
-/

open Lean Server Lsp ReferenceIndex SQLite Test System

/-- Runs `act` on `n` dedicated tasks at once and returns their results. -/
def onTasks {Result : Type} (n : Nat) (act : Nat → IO Result) : IO (Array Result) := do
  let tasks ← (Array.range n).mapM fun k => IO.asTask (prio := .dedicated) (act k)
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

/-- A base file at `path` of three core modules, and 64 identifiers of them. -/
def writeCoreBase (path : FilePath) : IO (Array RefIdent) := do
  let ileans ← #[`Init.Prelude, `Init.Core, `Init.Data.List.Basic].mapM readBuildIlean
  writeBaseFile path ileans
  let idents := (ileans.flatMap (·.references.keysArray)).take 64
  check "idents" (idents.size == 64)
  return idents

/-- Sessions of one reader on several tasks, while another task closes idle connections. -/
def sessionsOnTasks : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    let idents ← writeCoreBase path
    let r ← d.openReader #[{ kind := .base, path }] failOnLayerError
    let closer ←
      IO.asTask (prio := .dedicated) do
        for _ in [0:20] do
          r.layeredStore.closeIdle (maxIdleMs := 0)
          IO.sleep 1
    let found ←
      onTasks 8 fun k => do
        let mut n := 0
        for j in [0:16] do
          let ident := idents[(k * 16 + j) % idents.size]!
          n := n + (← readReferences r ident).size
        return n
    IO.ofExcept (← IO.wait closer)
    IO.println s!"references found on 8 tasks: {decide (found.sum > 0)}"

in_test_run
/-- info: references found on 8 tasks: true -/
#guard_msgs in
#eval sessionsOnTasks

/-- Statements on one connection, prepared, run and dropped on several tasks. -/
def statementsOnTasks : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    discard <| writeCoreBase path
    let db ← Connection.open path (isReadOnly := true) (isImmutable := true)
    let counts ←
      onTasks 8 fun k => do
        let mut rows := 0
        for _ in [0:16] do
          let st ← db.prepare "SELECT count(*) FROM ref WHERE module_id = ?"
          let count? ← st.firstRow? #[.int (Int64.ofNat (k % 3 + 1))] (·.columnInt64 0)
          rows := rows + (count?.getD 0).toNatClampNeg
        return rows
    db.close
    IO.println s!"rows counted on 8 tasks: {decide (counts.sum > 0)}"

in_test_run
/-- info: rows counted on 8 tasks: true -/
#guard_msgs in
#eval statementsOnTasks

/-- An interrupt from another thread stops a query that never ends by itself. -/
def interruptFromAnotherThread : IO Unit := do
  let db ← Connection.openMemory
  let long ←
    IO.asTask (prio := .dedicated) do
      db.queryInt64? "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c) \
        SELECT count(*) FROM c"
  -- SQLite ignores an interrupt while no statement runs, so the test repeats it.
  let deadline := (← IO.monoMsNow) + 60000
  while !(← IO.hasFinished long) do
    if (← IO.monoMsNow) ≥ deadline then
      throw <| .userError "timeout: the interrupt"
    db.interrupt
    IO.sleep 1
  let result :=
    match ← IO.wait long with
    | .error e => if isErrorCode e ResultCode.interrupt then "interrupted" else toString e
    | .ok _ => "finished"
  IO.println s!"query: {result}"
  db.close

in_test_run
/-- info: query: interrupted -/
#guard_msgs in
#eval interruptFromAnotherThread

/--
Calls of `setTempDirectory` while sorts write temporary files. Only the first call, before the
sort starts, has an effect. This scenario runs last: that directory goes away at its end, but stays
the temporary directory of SQLite in this process.
-/
def tempDirectoryDuringSorts : IO Unit :=
  withTestDir fun d => do
    let tmpA := d.path / "tmpA"
    let tmpB := d.path / "tmpB"
    IO.FS.createDirAll tmpA
    IO.FS.createDirAll tmpB
    setTempDirectory tmpA.toString
    let sorter ←
      IO.asTask (prio := .dedicated) do
        let db ← Connection.openMemory
        -- A small cache makes the sorter spill to temporary files.
        db.exec "PRAGMA cache_size = 8; PRAGMA temp_store = FILE"
        let st ←
          db.prepare "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c \
            WHERE x < 40000) SELECT x FROM c ORDER BY randomblob(64)"
        let mut total := 0
        for _ in [0:4] do
          while ← st.step do
            total := total + 1
          st.reset
        return total
    let mut flips := 0
    while !(← IO.hasFinished sorter) do
      setTempDirectory (if flips % 2 == 0 then tmpA else tmpB).toString
      flips := flips + 1
      IO.sleep 1
    IO.println s!"sorted rows: {← IO.ofExcept (← IO.wait sorter)}"

in_test_run
/-- info: sorted rows: 160000 -/
#guard_msgs in
#eval tempDirectoryDuringSorts
