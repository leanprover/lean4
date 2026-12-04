import Lean.Server.Test.ReferenceIndex

/-!
Tests the reader of the reference index on small synthetic layers: a cancellation between
statements, a base file that is damaged in place, the value limit of base files, the constraints of
the schema, references over several lines, and results over the limit or without the modules that
the caller rejects.
-/

open Lean Server Lsp ReferenceIndex SQLite Test System

/--
Module data of 50 modules `M0` to `M49` with 40 definitions each, enough rows for many pages of a
base file.
-/
def manyModules : Array Ilean :=
  (Array.range 50).map fun m =>
    definitionsIlean (Name.mkSimple s!"M{m}") ((Array.range 40).map fun i => s!"M{m}.d{i}")

/-- SQLite ignores an interrupt while no statement runs, so `findReferences` checks the request. -/
def cancelBetweenStatements : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    writeBaseFile path manyModules
    let r ← d.openReader #[{ kind := .base, path }] failOnLayerError
    let tk ← RequestCancellationToken.new
    let result ←
      CancellableM.run tk <| r.withRequestSession fun s => do
        tk.cancelByCancelRequest
        let found ←
          s.findReferences (.const "M0" "M0.d0") (isDefinitionIncluded := true) (limit := 100)
            (keep := fun _ => pure true)
        return found.locations.size
    IO.println s!"findReferences after the cancellation: \
      {match result with
      | .ok n => s!"{n} results"
      | .error _ => "cancelled"}"

in_test_run
/-- info: findReferences after the cancellation: cancelled -/
#guard_msgs in
#eval cancelBetweenStatements

/--
A base file that is damaged in place, with the same size, passes the check of its size at open, but
its first use fails: the start of a session on it or a query, depending on the page that SQLite reads
first. The reader reports it once and skips it until a producer replaces it.
-/
def damagedBaseFile : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    writeBaseFile path manyModules
    let reports ← IO.mkRef 0
    let r ← d.openReader #[{ kind := .base, path }] fun _ _ => reports.modify (· + 1)
    IO.println s!"before: {← query r}"
    let bytes ← IO.FS.readBinFile path
    let pageSize :=
      match (bytes[16]!.toNat <<< 8) ||| bytes[17]!.toNat with
      | 1 => 65536
      | n => n
    -- No b-tree page after the first one is valid.
    let damaged := (bytes.extract 0 pageSize) ++ ⟨Array.replicate (bytes.size - pageSize) 0x5A⟩
    -- The reader opens the file again only if its stat differs, and the clock of a file system can
    -- stand still for some milliseconds.
    let modifiedBefore := (← path.metadata).modified
    for _ in [0:1000] do
      IO.FS.writeBinFile path damaged
      if (← path.metadata).modified != modifiedBefore then
        break
      IO.sleep 5
    IO.println s!"damaged: {← query r}, reports: {← reports.get}"
    IO.println s!"again: {← query r}, reports: {← reports.get}"
    IO.FS.writeBinFile (path.addExtension "new") bytes
    -- The reader can hold `path` open, and then only `replaceFile` works on Windows.
    IO.FS.replaceFile (path.addExtension "new") path
    IO.println s!"replaced: {← query r}, reports: {← reports.get}"
where
  /-- The references of `M7.d3`, none if the query fails. -/
  query (r : Reader) : IO (Array String) := do
    try
      readReferences r (.const "M7" "M7.d3")
    catch _ =>
      return #[]

in_test_run
/--
info: before: #[M7@3:0]
damaged: #[], reports: 1
again: #[], reports: 1
replaced: #[M7@3:0], reports: 1
-/
#guard_msgs in
#eval damagedBaseFile

/--
Writes a copy of the base file at `path` whose table `table` has a root page of an invalid type,
and replaces the file with it.
-/
def damageTable (path : FilePath) (table : String) : IO Unit := do
  let db ← Connection.open path (isReadOnly := true)
  let some root ← db.queryInt64? s!"SELECT rootpage FROM sqlite_schema WHERE name = '{table}'"
    | throw <| .userError s!"no table {table}"
  let some pageSize ← db.queryInt64? "PRAGMA page_size"
    | throw <| .userError "no page size"
  db.close
  let bytes ← IO.FS.readBinFile path
  IO.FS.writeBinFile (path.addExtension "new") (bytes.set! ((root - 1) * pageSize).toNatClampNeg 0)
  IO.FS.rename (path.addExtension "new") path

/--
Damage that a statement inside a loop over the rows of another statement finds also counts for its
layer. Here, only the table `module` is damaged, which the reader reads inside its loop over the
references.
-/
def nestedDamage : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    let x := RefIdent.const "A" "A.x"
    writeBaseFile path #[
      mkIlean `A #[(x, { definition? := some (loc 1 0), usages := #[loc 2 0] })],
      mkIlean `B #[(x, { definition? := none, usages := #[loc 3 0, loc 4 0] })]
    ]
    damageTable path "module"
    let reports ← IO.mkRef 0
    let r ← d.openReader #[{ kind := .base, path }] fun _ _ => reports.modify (· + 1)
    let first ←
      try
        pure (toString (← readReferences r x))
      catch _ =>
        pure "fails"
    IO.println s!"damaged: {first}, reports: {← reports.get}"
    IO.println s!"again: {← readReferences r x}, reports: {← reports.get}"

in_test_run
/--
info: damaged: fails, reports: 1
again: #[], reports: 1
-/
#guard_msgs in
#eval nestedDamage

/--
A base file of another format version is skipped, and the results of the session count as partial:
the session cannot know whether another layer holds the data of the file.
-/
def otherFormatVersion : IO Unit :=
  withTestDir fun d => do
    let x := RefIdent.const "A" "A.x"
    let current := d.path / "current.db"
    let other := d.path / "other.db"
    writeBaseFile current #[mkIlean `A #[(x, { definition? := some (loc 1 0), usages := #[] })]]
    writeBaseFile other #[mkIlean `B #[(x, { definition? := none, usages := #[loc 3 0] })]]
    let db ← Connection.open other
    db.exec "PRAGMA user_version = 9999"
    db.close
    let r ←
      d.openReader
        #[
          { kind := .base, path := current }, { kind := .base, path := other },
          { kind := .base, path := d.path / "missing.db" }
        ]
        ignoreLayerErrors
    let found ←
      withSession r fun s =>
        s.findReferences x (isDefinitionIncluded := true) (limit := 100)
          (keep := fun _ => pure true)
    IO.println s!"references: {found.locations.size}, partial: {found.isPartial}"
    let only ←
      d.openReader
        #[
          { kind := .base, path := current },
          { kind := .base, path := d.path / "missing.db" }
        ]
        ignoreLayerErrors
    let found ←
      withSession only fun s =>
        s.findReferences x (isDefinitionIncluded := true) (limit := 100)
          (keep := fun _ => pure true)
    IO.println s!"with only a missing base file: partial: {found.isPartial}"

in_test_run
/--
info: references: 1, partial: true
with only a missing base file: partial: false
-/
#guard_msgs in
#eval otherFormatVersion

/--
Damage that a query finds in the delta reaches `onError` in each request, and later requests still
read the delta: only its writer can repair it.
-/
def deltaDamage : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "delta.db"
    let x := RefIdent.const "A" "A.x"
    let ix ← createLayer path .delta
    ix.finishFirstBuild
    writeModules ix #[
      mkIlean `A #[(x, { definition? := some (loc 1 0), usages := #[loc 2 0] })],
      mkIlean `B #[(x, { definition? := none, usages := #[loc 3 0] })]
    ]
    ix.db.close
    damageTable path "module"
    let reports ← IO.mkRef (#[] : Array String)
    let r ←
      d.openReader #[{ kind := .delta, path }] fun spec _ =>
        reports.modify (·.push (spec.path.fileName.getD ""))
    let mut results := #[]
    for _ in [0:2] do
      let result ←
        try
          pure (toString (← readReferences r x))
        catch _ =>
          pure "fails"
      results := results.push result
    IO.println s!"requests: {results}, reports: {← reports.get}"

in_test_run
/-- info: requests: #[fails, fails], reports: #[delta.db, delta.db] -/
#guard_msgs in
#eval deltaDamage

/--
A request string longer than any name, for example a module name of more than 1 MiB from a client,
finds nothing, and the base file stays usable: above the value limit of base files, its query would
count as damage.
-/
def longRequestStrings : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    writeBaseFile path manyModules
    let reports ← IO.mkRef 0
    let r ← d.openReader #[{ kind := .base, path }] fun _ _ => reports.modify (· + 1)
    let long := String.ofList (List.replicate 1100000 'x')
    let importers ← withSession r fun s => s.findImporters (Name.mkSimple long)
    let refs ← readReferences r (.const long long)
    IO.println s!"importers: {importers.size}, references: {refs}, later query: \
      {← readReferences r (.const "M7" "M7.d3")}, reports: {← reports.get}"

in_test_run
/-- info: importers: 0, references: #[], later query: #[M7@3:0], reports: 0 -/
#guard_msgs in
#eval longRequestStrings

/--
A value above `baseValueLimit` cannot be read from a base file, which counts as damage. Without the
limit, the value can be read.
-/
def valueLimit : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    writeBaseFile path #[definitionIlean `A 0]
    let db ← Connection.open path
    db.run "INSERT INTO name (value) VALUES (?)"
      #[.text (String.ofList (List.replicate 2000000 'x'))]
    db.close
    IO.println s!"from a base file: {← readNames (← openBase path)}, without the limit: \
      {← readNames (← Connection.open path (isReadOnly := true))}, damage: \
      {Storage.isDamageCode ResultCode.tooBig}"
where
  /-- Reads all names of `db`: `read`, or `too big` for a value above the limit. -/
  readNames (db : Connection) : IO String := do
    try
      let st ← db.prepare "SELECT value FROM name"
      while ← st.step do
        discard <| st.columnText 0
      return "read"
    catch e =>
      return if errorCode? e == some ResultCode.tooBig then "too big" else toString e

in_test_run
/-- info: from a base file: too big, without the limit: read, damage: true -/
#guard_msgs in
#eval valueLimit

/--
The schema keeps each identifier once, with exactly one kind, and the selection range of a
declaration in all of its columns or in none.
-/
def schemaConstraints : IO Unit :=
  withTestDir fun d => do
    let db ← Connection.open (d.path / "constraints.db")
    createSchema db .delta
    db.exec (ident "2" "NULL")
    db.exec (ident "NULL" "3")
    IO.println s!"fails: duplicate constant {← fails db (ident "2" "NULL")}, \
      duplicate local {← fails db (ident "NULL" "3")}, no kind {← fails db (ident "NULL" "NULL")}, \
      both kinds {← fails db (ident "4" "5")}, partial selection {← fails db (decl "0, NULL, 3")}, \
      no selection {← fails db (decl "NULL, NULL, NULL")}"
    db.close
where
  /-- Whether `sql` fails on `db`. -/
  fails (db : Connection) (sql : String) : IO Bool := do
    try
      db.exec sql
      return false
    catch _ =>
      return true
  /-- An insert of an identifier with the name id `nameId` and the number `localNumber`. -/
  ident (nameId localNumber : String) : String :=
    s!"INSERT INTO ident (module_name_id, name_id, local_number) VALUES (1, {nameId}, \
      {localNumber})"
  /-- An insert of a declaration with the selection columns `selection`. -/
  decl (selection : String) : String := s!"INSERT INTO decl VALUES (1, 1, 0, 0, 1, 1, {selection})"

in_test_run
/--
info: fails: duplicate constant true, duplicate local true, no kind true, both kinds true, partial selection true, no selection false
-/
#guard_msgs in
#eval schemaConstraints

def showRange (r : Lsp.Range) : String :=
  s!"{r.start.line}:{r.start.character}-{r.end.line}:{r.end.character}"

/--
A reference over several lines, such as the one of `do c` around the identifier `c`, gets no row.
The identifier has its own reference, which answers at its position. The parent of that reference
has a selection range over several lines, beyond its range, as an auxiliary of `macro_rules` does:
the index gives back the range as its selection range.
-/
def multiLineReference : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    let usages := #[.mk ⟨⟨3, 20⟩, ⟨4, 10⟩⟩ none, .mk ⟨⟨4, 4⟩, ⟨4, 10⟩⟩ (some "Multi.gen")]
    let gen : DeclInfo := {
      rangeStartPosLine := 2
      rangeStartPosCharacter := 0
      rangeEndPosLine := 5
      rangeEndPosCharacter := 3
      selectionRangeStartPosLine := 2
      selectionRangeStartPosCharacter := 0
      selectionRangeEndPosLine := 9
      selectionRangeEndPosCharacter := 1
    }
    writeBaseFile path #[{
      mkIlean `Multi #[(.const "Other" "Other.c", { definition? := none, usages })] with
      decls := Std.TreeMap.ofList [("Multi.gen", gen)] compare
    }]
    let r ← d.openReader #[{ kind := .base, path }] failOnLayerError
    withSession r fun s => do
      let found ← s.findAt `Multi ⟨4, 6⟩
      let refs ← s.findReferences (.const "Other" "Other.c") true 10 fun _ => pure true
      IO.println s!"at the identifier: {found.map (showRange ·.range)}"
      for l in refs.locations do
        let parent :=
          match l.parent? with
          | some p => s!"{p.name} {showRange p.range}, selection {showRange p.selectionRange}"
          | none => "none"
        IO.println s!"reference: {showRange l.range} in {parent}"

in_test_run
/--
info: at the identifier: #[4:4-4:10]
reference: 4:4-4:10 in Multi.gen 2:0-5:3, selection 2:0-5:3
-/
#guard_msgs in
#eval multiLineReference

/--
A result over the limit is truncated and keeps the definition, which comes first. `AUser` has the
lower module id, so an order by module would cut the definition off. `keep` drops the results in the
modules that it rejects, and they do not count toward the limit.
-/
def limitAndKeep : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "base.db"
    let x := RefIdent.const "Trunc" "Trunc.x"
    writeBaseFile path #[
      mkIlean `AUser
        #[(x, { definition? := none, usages := (Array.range 5).map fun k => loc (k + 1) 0 })],
      mkIlean `Trunc #[(x, { definition? := some (loc 0 0), usages := #[] })]
    ]
    let r ← d.openReader #[{ kind := .base, path }] failOnLayerError
    withSession r fun s => do
      let found ← s.findReferences x true 3 fun _ => pure true
      IO.println s!"truncated: {found.isTruncated}, results: {found.locations.size}, \
        with the definition: {found.locations.any (·.isDef)}"
      let kept ← s.findReferences x true 3 fun m => pure (m != `AUser)
      IO.println s!"without AUser: truncated: {kept.isTruncated}, modules: \
        {kept.locations.map (·.module)}"

in_test_run
/--
info: truncated: true, results: 3, with the definition: true
without AUser: truncated: false, modules: #[Trunc]
-/
#guard_msgs in
#eval limitAndKeep
