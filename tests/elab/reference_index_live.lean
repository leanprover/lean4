import Lean.Server.Test.ReferenceIndex

/-!
Tests the live layer of the reference index: batches and final writes of document versions,
outdated writes from old reporting tasks and old workers, stable numbers of local variables, the
eager cleanup of dictionaries, the deletes after workers stop, one writer that several tasks use at
once, writes that wait for the write lock, and failed writes.
-/

open Lean Server Lsp ReferenceIndex SQLite Test System

/-- A live layer of a test, with a reader and the log of its writers. -/
structure LiveEnv where
  d : TestDir
  path : FilePath
  /-- A connection of the test, for checks. -/
  db : Connection
  r : Reader
  /-- The messages of the writers, which log from their tasks. -/
  log : Std.Mutex (Array String)

/-- Runs `act` with a new live layer, and checks that no write failed. -/
def withLiveLayer (act : LiveEnv → IO Unit) : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "live.db"
    let db := (← createLayer path .live).db
    let r ← d.openReader #[{ kind := .live, path }] failOnLayerError
    let log ← Std.Mutex.new #[]
    act { d, path, db, r, log }
    check "no failed writes" (← log.atomically get).isEmpty
    db.close

/--
Opens a writer of `module` for the worker `workerId`, which the test directory closes at its end.
-/
def LiveEnv.openWriter (e : LiveEnv) (workerId : Nat) (module : Name) : IO LiveWriter := do
  let w ← LiveWriter.open e.path ⟨workerId⟩ module fun msg => e.log.atomically (modify (·.push msg))
  -- Its open connection would keep the files of the live layer on Windows.
  e.d.onRelease w.close
  return w

/-- Whether the worker `workerId` finalized version `version` of `module` or a newer one. -/
def LiveEnv.hasFinalVersion (e : LiveEnv) (module : Name) (workerId version : Nat) : IO Bool := do
  return (← LiveStatements.readFinalizedVersion? e.db module ⟨workerId⟩).any (version ≤ ·)

/-- Whether the live layer has a module row of `module`. -/
def LiveEnv.hasModuleRow (e : LiveEnv) (module : Name) : IO Bool :=
  withSession e.r fun s => return (← s.layeredRequestSession.findOwner? module.toString).isSome

/-- A definition at `location`, without usages. -/
def definedAt (location : RefInfo.Location) : RefInfo := {
  definition? := some location
  usages := #[]
}

/-! ## Versions -/

/--
The batches of a version append rows, and a local variable keeps its number across batches. The
final write replaces all rows, and leaves no unused entries in the dictionaries. Writes of older
versions are dropped, and a new version can rename declarations.
-/
def batchesAndFinalWrite : IO Unit :=
  withLiveLayer fun e => do
    let w ← e.openWriter 1 `M
    let f := RefIdent.const "M" "M.f"
    w.startVersion 1
    w.appendBatch 1
      (mkIlean `M #[
        (f, definedAt (loc 0 4)),
        (.fvar "M" "_uniq.7", { definition? := some (loc 1 2 "M.f"), usages := #[loc 1 6 "M.f"] })
      ])
    w.appendBatch 1
      (mkIlean `M #[
        (.fvar "M" "_uniq.7", { definition? := none, usages := #[loc 2 3 "M.f"] }),
        (.fvar "M" "_uniq.9", definedAt (loc 3 2 "M.f"))
      ])
    w.flush
    let idents ← withSession e.r fun s => return (← s.findAt `M ⟨2, 3⟩).map (·.ident)
    IO.println s!"local variables at 2:3: \
      {idents.map fun
        | .fvar m n => s!"{m}/{n}"
        | .const m n => s!"{m}.{n}"}"
    IO.println s!"references of local 0: {← readReferences e.r (.fvar "M" "0")}, final: \
      {← e.hasFinalVersion `M 1 1}"
    w.writeFinal 1
      (mkIlean `M #[
        (f, { definition? := some (loc 0 4), usages := #[loc 5 0 "M.g"] }),
        (.fvar "M" "_uniq.7", definedAt (loc 1 2 "M.f"))
      ])
    w.flush
    IO.println
      s!"after the final write: {← readReferences e.r f}, {← readReferences e.r (.fvar "M" "0")}, \
        final: {← e.hasFinalVersion `M 1 1}, unused entries: {repr (← readUnusedEntries e.db)}"
    w.appendBatch 0 (mkIlean `M #[(f, { definition? := none, usages := #[loc 9 9] })])
    w.writeFinal 0 (mkIlean `M #[(f, { definition? := none, usages := #[loc 9 9] })])
    w.flush
    IO.println s!"after outdated writes: {← readReferences e.r f}"
    w.startVersion 2
    w.flush
    let isFinal ← e.hasFinalVersion `M 1 2
    w.writeFinal 2 (mkIlean `M #[(.const "M" "M.f2", definedAt (loc 0 4))])
    w.flush
    IO.println
      s!"version 2, final before its final write: {isFinal}, M.f: {← readReferences e.r f}, \
        M.f2: {← readReferences e.r (.const "M" "M.f2")}, unused entries: \
        {repr (← readUnusedEntries e.db)}"

in_test_run
/--
info: local variables at 2:3: #[M/0]
references of local 0: #[M@1:2, M@1:6, M@2:3], final: false
after the final write: #[M@0:4, M@5:0], #[M@1:2], final: true, unused entries: { names := 0, idents := 0 }
after outdated writes: #[M@0:4, M@5:0]
version 2, final before its final write: false, M.f: #[], M.f2: #[M@0:4], unused entries: { names := 0, idents := 0 }
-/
#guard_msgs in
#eval batchesAndFinalWrite

/--
A batch of an outdated version does not change the numbers of the local variables of the current
version. `_uniq.0` sorts first, so new numbers would swap the two variables.
-/
def outdatedBatchKeepsLocals : IO Unit :=
  withLiveLayer fun e => do
    let w ← e.openWriter 40 `L
    w.startVersion 2
    w.appendBatch 2 (mkIlean `L #[(.fvar "L" "_uniq.5", definedAt (loc 0 0 "L.f"))])
    w.appendBatch 1 (mkIlean `L #[(.fvar "L" "_uniq.9", definedAt (loc 9 0 "L.f"))])
    w.appendBatch 2
      (mkIlean `L #[
        (.fvar "L" "_uniq.0", definedAt (loc 1 0 "L.f")),
        (.fvar "L" "_uniq.5", { definition? := none, usages := #[loc 2 0 "L.f"] })
      ])
    w.flush
    IO.println s!"local 0: {← readReferences e.r (.fvar "L" "0")}"

in_test_run
/-- info: local 0: #[L@0:0, L@2:0] -/
#guard_msgs in
#eval outdatedBatchKeepsLocals

/--
All batches of a version have the same imports. Only the first batch after a reset of the rows
writes them, so here the second batch leaves out its different import.
-/
def importsOfBatches : IO Unit :=
  withLiveLayer fun e => do
    let w ← e.openWriter 73 `K
    w.startVersion 1
    w.appendBatch 1 (importing "KA" 0)
    w.appendBatch 1 (importing "KB" 1)
    w.flush
    IO.println
      s!"imports of KA and KB: {← readImportCount e.db "KA"}, {← readImportCount e.db "KB"}"
    w.startVersion 2
    w.appendBatch 2 (importing "KB" 0)
    w.flush
    IO.println s!"after a reset: {← readImportCount e.db "KA"}, {← readImportCount e.db "KB"}"
where
  /-- Module data of `K` with a definition on line `line` and the import of `imported`. -/
  importing (imported : String) (line : Nat) : Ilean := {
    mkIlean `K #[(.const "K" "K.f", definedAt (loc line 0))] with
    directImports := #[{ module := imported, isPrivate := false, isAll := false, isMeta := false }]
  }
  /-- The number of imports of `imported` in the live layer of `db`. -/
  readImportCount (db : Connection) (imported : String) : IO Int64 := do
    let count? ←
      db.queryInt64?
        "SELECT count(*) FROM module_import mi JOIN name n ON n.id = mi.imported_name_id \
          WHERE n.value = ?"
        #[.text imported]
    return count?.getD (-1)

in_test_run
/--
info: imports of KA and KB: 1, 0
after a reset: 0, 1
-/
#guard_msgs in
#eval importsOfBatches

/--
A version whose header setup failed is final without rows, so lower layers stay visible. A header
setup that fails while a version starts and writes its first batch leaves no module row either.
-/
def failedSetup : IO Unit :=
  withLiveLayer fun e => do
    let w ← e.openWriter 3 `F
    let fIlean := mkIlean `F #[(.const "F" "F.f", definedAt (loc 0 0))]
    w.startVersion 4
    w.appendBatch 4 fIlean
    w.failSetup
    w.startVersion 4
    w.appendBatch 4 fIlean
    w.writeFinal 4 fIlean
    w.flush
    IO.println s!"final: {← e.hasFinalVersion `F 3 4}, module row: {← e.hasModuleRow `F}"
    for i in [0:20] do
      let module := Name.mkSimple s!"G{i}"
      let w ← e.openWriter (60 + i) module
      let t ← IO.asTask (prio := .dedicated) do
        w.startVersion 1
        w.appendBatch 1 (mkIlean module #[(.const s!"G{i}" s!"G{i}.f", definedAt (loc 0 0))])
      w.failSetup
      discard <| IO.wait t
      w.flush
      check s!"no module row after a failed setup {i}" !(← e.hasModuleRow module)

in_test_run
/-- info: final: true, module row: false -/
#guard_msgs in
#eval failedSetup

/--
A late batch of an older version is dropped, also if the module has no row yet: `startVersion`
records the new version.
-/
def lateBatchOfOlderVersion : IO Unit :=
  withLiveLayer fun e => do
    let w ← e.openWriter 1 `M
    w.startVersion 2
    w.flush
    w.appendBatch 1 (mkIlean `M #[(.const "M" "M.f", definedAt (loc 0 0))])
    w.flush
    IO.println s!"module row: {← e.hasModuleRow `M}"

in_test_run
/-- info: module row: false -/
#guard_msgs in
#eval lateBatchOfOlderVersion

/--
A late batch of an older version is also dropped after a final write without rows, whose
`startVersion` a busy writer can drop (`LiveWriter.addMessage`).
-/
def lateBatchAfterFinalWithoutRows : IO Unit :=
  withLiveLayer fun e => do
    let w ← e.openWriter 1 `M
    let i := mkIlean `M #[(.const "M" "M.f", definedAt (loc 0 0))]
    w.startVersion 1
    w.appendBatch 1 i
    w.writeFinalWithoutRows 2
    w.flush
    w.appendBatch 1 i
    w.flush
    IO.println s!"module row: {← e.hasModuleRow `M}, final: {← e.hasFinalVersion `M 1 2}"

in_test_run
/-- info: module row: false, final: true -/
#guard_msgs in
#eval lateBatchAfterFinalWithoutRows

/--
A cleanup of the dictionaries that fails after a final write keeps the version of the writer,
because the final write is in the live layer by then: a late batch of an older version is still
dropped. Here, the cleanup fails because the test hides a table that only the cleanup reads.
-/
def failedSweepAfterFinalWrite : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "live.db"
    let db := (← createLayer path .live).db
    let r ← d.openReader #[{ kind := .live, path }] failOnLayerError
    let e : LiveEnv := { d, path, db, r, log := ← Std.Mutex.new #[] }
    let w ← e.openWriter 1 `M
    w.startVersion 1
    w.flush
    -- The cleanup is due at the next write.
    db.exec "UPDATE live_state SET rewrites = 5"
    db.exec "ALTER TABLE decl RENAME TO hidden"
    w.writeFinalWithoutRows 2
    w.flush
    db.exec "ALTER TABLE hidden RENAME TO decl"
    w.appendBatch 1 (mkIlean `M #[(.const "M" "M.f", definedAt (loc 0 0))])
    w.flush
    IO.println s!"failed writes: {(← e.log.atomically get).size}, final: \
      {← e.hasFinalVersion `M 1 2}, module row: {← e.hasModuleRow `M}"
    db.close

in_test_run
/-- info: failed writes: 1, final: true, module row: false -/
#guard_msgs in
#eval failedSweepAfterFinalWrite

/--
A version without rows of its own, for example of a header that does not parse, deletes the rows of
the worker, so that readers use the data of the last build, and records the version as final.
-/
def finalWithoutRows : IO Unit :=
  withLiveLayer fun e => do
    let w ← e.openWriter 1 `M
    w.writeFinal 1 (mkIlean `M #[(.const "M" "M.f", definedAt (loc 0 0))])
    w.startVersion 2
    w.writeFinalWithoutRows 2
    w.flush
    IO.println s!"module row: {← e.hasModuleRow `M}, final: {← e.hasFinalVersion `M 1 2}"

in_test_run
/-- info: module row: false, final: true -/
#guard_msgs in
#eval finalWithoutRows

/--
A new version keeps the rows of the version before it until its first batch, so that requests in
the file still get results after an edit.
-/
def olderRowsUntilFirstBatch : IO Unit :=
  withLiveLayer fun e => do
    let f := RefIdent.const "M" "M.f"
    let w ← e.openWriter 1 `M
    w.writeFinal 1 (mkIlean `M #[(f, definedAt (loc 0 4))])
    -- Otherwise, the start of version 2 removes the waiting write of version 1.
    w.flush
    w.startVersion 2
    w.flush
    IO.println s!"after the start: {← readReferences e.r f}"
    w.appendBatch 2 (mkIlean `M #[(f, definedAt (loc 1 4))])
    w.flush
    IO.println s!"after the first batch: {← readReferences e.r f}"

in_test_run
/--
info: after the start: #[M@0:4]
after the first batch: #[M@1:4]
-/
#guard_msgs in
#eval olderRowsUntilFirstBatch

/-! ## Several workers -/

/--
A new worker of a module keeps the rows of the older worker until its first batch: the data of the
module stays visible during its header setup.
-/
def newWorkerKeepsOlderRows : IO Unit :=
  withLiveLayer fun e => do
    let f := RefIdent.const "M" "M.f"
    let w1 ← e.openWriter 1 `M
    w1.writeFinal 1 (mkIlean `M #[(f, definedAt (loc 0 4))])
    w1.flush
    let w2 ← e.openWriter 2 `M
    w2.startVersion 1
    w2.flush
    IO.println s!"after the start of the new worker: {← readReferences e.r f}"
    w2.appendBatch 1 (mkIlean `M #[(f, definedAt (loc 0 5))])
    w2.flush
    IO.println s!"after its first batch: {← readReferences e.r f}"

in_test_run
/--
info: after the start of the new worker: #[M@0:4]
after its first batch: #[M@0:5]
-/
#guard_msgs in
#eval newWorkerKeepsOlderRows

/--
A restarted worker starts with the same document version, and the writes of the old worker are
dropped. Deletes for stopped workers keep the rows of running ones.
-/
def restartedWorker : IO Unit :=
  withLiveLayer fun e => do
    let f := RefIdent.const "M" "M.f"
    let w1 ← e.openWriter 1 `M
    w1.startVersion 2
    w1.writeFinal 2 (mkIlean `M #[(f, definedAt (loc 0 4))])
    w1.flush
    let w2 ← e.openWriter 2 `M
    w2.startVersion 2
    w2.flush
    w1.appendBatch 2 (mkIlean `M #[(f, { definition? := none, usages := #[loc 7 7] })])
    w1.flush
    w2.writeFinal 2 (mkIlean `M #[(f, definedAt (loc 0 0))])
    w2.flush
    IO.println s!"after the restart: {← readReferences e.r f}, final: {← e.hasFinalVersion `M 2 2}"
    deleteRowsOfStoppedWorkers e.path (nextWorkerId := ⟨3⟩) (kept := .ofList [⟨2⟩])
    IO.println s!"after worker 1 stopped: {← readReferences e.r f}"
    deleteRowsOfStoppedWorkers e.path (nextWorkerId := ⟨3⟩) (kept := {})
    IO.println s!"after worker 2 stopped: {← readReferences e.r f}, unused entries: \
      {repr (← readUnusedEntries e.db)}"

in_test_run
/--
info: after the restart: #[M@0:0], final: true
after worker 1 stopped: #[M@0:0]
after worker 2 stopped: #[], unused entries: { names := 0, idents := 0 }
-/
#guard_msgs in
#eval restartedWorker

/--
A version that starts without a module row leaves the module to the lower layers until its first
batch. The batch takes the module also from a late batch of an older worker. A late write of an
older worker does not take the module from a newer worker.
-/
def olderWorkers : IO Unit :=
  withLiveLayer fun e => do
    let fresh ← e.openWriter 72 `J
    fresh.startVersion 1
    fresh.flush
    IO.println s!"module row before the first batch: {← e.hasModuleRow `J}"
    let late ← e.openWriter 71 `J
    let j := RefIdent.const "J" "J.f"
    late.appendBatch 5 (mkIlean `J #[(j, definedAt (loc 0 5))])
    late.flush
    fresh.appendBatch 1 (mkIlean `J #[(j, definedAt (loc 0 1))])
    fresh.flush
    IO.println s!"after the first batch of the new worker: {← readReferences e.r j}"
    let older ← e.openWriter 50 `R
    let newer ← e.openWriter 51 `R
    let r := RefIdent.const "R" "R.f"
    newer.startVersion 1
    newer.writeFinal 1 (mkIlean `R #[(r, definedAt (loc 0 1))])
    newer.flush
    older.startVersion 3
    older.writeFinal 3 (mkIlean `R #[(r, definedAt (loc 0 9))])
    older.flush
    IO.println s!"after a late write of an older worker: {← readReferences e.r r}, \
      newer worker final: {← e.hasFinalVersion `R 51 1}"

in_test_run
/--
info: module row before the first batch: false
after the first batch of the new worker: #[J@0:1]
after a late write of an older worker: #[R@0:1], newer worker final: true
-/
#guard_msgs in
#eval olderWorkers

/--
After a worker exits, the watchdog deletes the rows of all stopped workers below `nextWorkerId`:
also those of a worker whose own delete failed, here worker 1, whose delete the test leaves out. A
crashed worker, which the watchdog keeps, keeps its rows and its final record, and a worker that
started after the call keeps its rows. Without the live layer, there is nothing to delete.
-/
def deletesOfStoppedWorkers : IO Unit :=
  withLiveLayer fun e => do
    for (workerId, module) in #[(1, `D), (2, `E), (3, `H), (4, `I)] do
      let w ← e.openWriter workerId module
      w.writeFinal 1 (mkIlean module #[(.const module.toString "f", definedAt (loc 0 0))])
      w.flush
    deleteRowsOfStoppedWorkers e.path (nextWorkerId := ⟨4⟩) (kept := .ofList [⟨3⟩])
    let crashedFinal? ← LiveStatements.readFinalizedVersion? e.db `H ⟨3⟩
    let laterFinal? ← LiveStatements.readFinalizedVersion? e.db `I ⟨4⟩
    let moduleRows? ← e.db.queryInt64? "SELECT count(*) FROM module"
    IO.println s!"module rows: {moduleRows?}, final record of the crashed worker: {crashedFinal?}, \
      of the later worker: {laterFinal?}"
    let missing := e.d.path / "missing.db"
    deleteRowsOfStoppedWorkers missing (nextWorkerId := ⟨1⟩) (kept := {})
    IO.println s!"without a live layer: created {← missing.pathExists}"

in_test_run
/--
info: module rows: (some 2), final record of the crashed worker: (some 1), of the later worker: (some 1)
without a live layer: created false
-/
#guard_msgs in
#eval deletesOfStoppedWorkers

/-! ## Concurrency -/

/-- Concurrent writers of different modules. -/
def concurrentWriters : IO Unit :=
  withLiveLayer fun e => do
    let tasks ←
      (List.range 8).mapM fun i =>
        IO.asTask (prio := .dedicated) do
          let module := Name.mkSimple s!"N{i}"
          let w ← e.openWriter (10 + i) module
          let x := RefIdent.const s!"N{i}" "x"
          for v in [0:20] do
            w.startVersion v
            w.appendBatch v (mkIlean module #[(x, definedAt (loc v 0))])
            w.writeFinal v (mkIlean module #[(x, definedAt (loc v 1))])
          w.startVersion 20
          w.writeFinal 20 (mkIlean module #[(x, definedAt (loc 20 1))])
          w.flush
    for t in tasks do
      IO.ofExcept t.get
    for i in [0:8] do
      check s!"writer {i}" (← e.hasFinalVersion (Name.mkSimple s!"N{i}") (10 + i) 20)

in_test_run
#guard_msgs in
#eval concurrentWriters

/--
One writer that the reporting tasks of several document versions use at the same time. The writers
sweep only once the rewrites reach the number of modules, so some unused entries can stay, but no
more than used ones.
-/
def sharedWriter : IO Unit :=
  withLiveLayer fun e => do
    let w ← e.openWriter 30 `S
    let x := RefIdent.const "S" "S.x"
    let tasks ←
      (List.range 8).mapM fun v =>
        IO.asTask (prio := .dedicated) do
          for _ in [0:10] do
            w.startVersion v
            w.appendBatch v
              (mkIlean `S
                #[(x, definedAt (loc v 0)), (.fvar "S" s!"_uniq.{v}", definedAt (loc v 2 "S.x"))])
            w.writeFinal v (mkIlean `S #[(x, definedAt (loc v 1))])
    for t in tasks do
      IO.ofExcept t.get
    w.flush
    let unused ← readUnusedEntries e.db
    let names := (← e.db.queryInt64? "SELECT count(*) FROM name").getD 0
    let idents := (← e.db.queryInt64? "SELECT count(*) FROM ident").getD 0
    check "few unused entries"
      (2 * unused.names ≤ names.toNatClampNeg && 2 * unused.idents ≤ idents.toNatClampNeg)
    IO.println s!"final: {← e.hasFinalVersion `S 30 7}, references: {← readReferences e.r x}"

in_test_run
/-- info: final: true, references: #[S@7:1] -/
#guard_msgs in
#eval sharedWriter

/--
While another connection holds the write lock, the writes wait: the first batch in its transaction,
the others in the mailbox. A final write removes the waiting writes of its version, whose rows it
replaces, and an older batch is dropped.
-/
def waitingWrites : IO Unit :=
  withLiveLayer fun e => do
    let blocker ← Connection.open e.path
    blocker.exec "BEGIN IMMEDIATE"
    let w ← e.openWriter 74 `Q
    let q := RefIdent.const "Q" "Q.f"
    w.startVersion 1
    for i in [0:100] do
      w.appendBatch 1 (mkIlean `Q #[(q, { definition? := none, usages := #[loc (i + 1) 0] })])
    let batchCount ← w.waitingMessageCount
    w.writeFinal 1 (mkIlean `Q #[(q, definedAt (loc 0 0))])
    let finalCount ← w.waitingMessageCount
    w.appendBatch 0 (mkIlean `Q #[(q, { definition? := none, usages := #[loc 9 9] })])
    let olderCount ← w.waitingMessageCount
    blocker.exec "ROLLBACK"
    blocker.close
    w.flush
    IO.println s!"waiting batches: {decide (batchCount ≥ 99)}, after the final write: \
      {finalCount}, after an older batch: {olderCount}"
    IO.println s!"references: {← readReferences e.r q}"

in_test_run
/--
info: waiting batches: true, after the final write: 1, after an older batch: 1
references: #[Q@0:0]
-/
#guard_msgs in
#eval waitingWrites

/-! ## Dictionaries and failures -/

/--
The writers sweep the dictionaries once the rewrites since the last sweep reach the number of
modules of the live layer, here three. After one rewrite of `P0`, its old identifier is unused, but
its name `f1` is not: `P1` and `P2` use it.
-/
def sweepAfterRewrites : IO Unit :=
  withLiveLayer fun e => do
    let p0 ← e.openWriter 80 `P0
    writeFunction p0 `P0 1
    for i in [1:3] do
      let module := Name.mkSimple s!"P{i}"
      writeFunction (← e.openWriter (80 + i) module) module 1
    writeFunction p0 `P0 2
    IO.println s!"after one rewrite: {repr (← readUnusedEntries e.db)}"
    writeFunction p0 `P0 3
    writeFunction p0 `P0 4
    IO.println s!"after three rewrites: {repr (← readUnusedEntries e.db)}"
where
  /-- Writes version `version` of `module` with `w`: one definition, `f<version>`. -/
  writeFunction (w : LiveWriter) (module : Name) (version : Nat) : IO Unit := do
    w.writeFinal version
      (mkIlean module #[(.const module.toString s!"f{version}", definedAt (loc 0 0))])
    w.flush

in_test_run
/--
info: after one rewrite: { names := 0, idents := 1 }
after three rewrites: { names := 0, idents := 0 }
-/
#guard_msgs in
#eval sweepAfterRewrites

/--
A failed write goes to the log, and the writer goes on with the next write. An error that stays is
logged once.
-/
def failedWrite : IO Unit :=
  withLiveLayer fun e => do
    let failed ← Std.Mutex.new (#[] : Array String)
    let w ← LiveWriter.open e.path ⟨70⟩ `E fun msg => failed.atomically (modify (·.push msg))
    e.d.onRelease w.close
    let eIlean := mkIlean `E #[(.const "E" "E.e", definedAt (loc 0 0))]
    e.db.exec "ALTER TABLE worker_final RENAME TO hidden"
    for version in #[1, 2, 3] do
      w.startVersion version
      w.writeFinal version eIlean
    w.flush
    e.db.exec "ALTER TABLE hidden RENAME TO worker_final"
    w.startVersion 4
    w.writeFinal 4 eIlean
    w.flush
    let logged := (← failed.atomically get).map fun msg => (msg.splitOn ": ")[0]!
    IO.println s!"logged after three failed writes: {logged}, next write final: \
      {← e.hasFinalVersion `E 70 4}"

in_test_run
/--
info: logged after three failed writes: #[cannot write the reference index], next write final: true
-/
#guard_msgs in
#eval failedWrite
