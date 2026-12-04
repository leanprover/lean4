import Lean.Server.References
import Lean.Server.Test.ReferenceIndex

/-!
Differential test of the reference index: it indexes core module artifacts into SQLite layers and
compares the results of all reader queries with those of a simple in-memory oracle over the module
data, as sets. It covers base files of the first-build mode and of batches, the precedence of layers
(a live layer, a delta that shadows modules and hides one, and two base files that both hold some
modules), a delta in its first build, and the dictionary sweep after rewrites and deletes.
-/

open Lean Server Lsp ReferenceIndex SQLite Test System

/-- The core modules of the test: `Init.Prelude`, `Init.Core` and those of `Init.Data.List`. -/
def readSample : IO (Array Ilean) := do
  let modules := #[`Init.Prelude, `Init.Core] ++ (← readBuildModulesIn `Init.Data.List)
  -- The scenarios pick modules by their index.
  check "enough modules" (modules.size ≥ 12)
  modules.mapM readBuildIlean

/-- The `i`-th module of `ileans`. -/
def pick (ileans : Array Ilean) (i : Nat) : IO Ilean := do
  let some ilean := ileans[i]?
    | throw <| .userError s!"no module {i} in the sample"
  return ilean

/-! ## Changes of module data -/

def shiftRange (k : Nat) (r : Lsp.Range) : Lsp.Range :=
  ⟨⟨r.start.line + k, r.start.character⟩, ⟨r.end.line + k, r.end.character⟩⟩

def mapRefs (i : Ilean) (f : RefIdent → RefIdent) (g : RefInfo.Location → RefInfo.Location)
    : Lsp.ModuleRefs := Id.run do
  let mut m : Lsp.ModuleRefs := {}
  for (ident, info) in i.references do
    m :=
      Std.TreeMap.insert (α := RefIdent) (β := Lsp.RefInfo) m (f ident) {
        definition? := info.definition?.map g
        usages := info.usages.map g
      }
  return m

def mapDecls (i : Ilean) (f : String → String) (g : DeclInfo → DeclInfo) : Decls := Id.run do
  let mut m : Decls := {}
  for (name, d) in i.decls do
    m := Std.TreeMap.insert (α := String) (β := DeclInfo) m (f name) (g d)
  return m

/-- Moves all ranges of `i` down by `k` lines. -/
def shift (k : Nat) (i : Ilean) : Ilean := {
  i with
  references := mapRefs i id fun l => .mk (shiftRange k l.range) l.parentDecl?
  decls :=
    mapDecls i id fun d => {
      d with
      rangeStartPosLine := d.rangeStartPosLine + k
      rangeEndPosLine := d.rangeEndPosLine + k
      selectionRangeStartPosLine := d.selectionRangeStartPosLine + k
      selectionRangeEndPosLine := d.selectionRangeEndPosLine + k
    }
}

/-- Renames all declarations of the module of `i`, which gives the dictionaries new entries. -/
def rename (suffix : String) (i : Ilean) : Ilean :=
  let m := i.module.toString
  let f : RefIdent → RefIdent
    | .const m' n => if m' == m then .const m' (n ++ suffix) else .const m' n
    | ident => ident
  {
    i with
    references := mapRefs i f fun l => .mk l.range (l.parentDecl?.map (· ++ suffix))
    decls := mapDecls i (· ++ suffix) id
  }

/-! ## The in-memory oracle -/

def showIdent : RefIdent → String
  | .const m n => s!"{m}/{n}"
  | .fvar m n => s!"{m}/fvar {n}"

def showRange (r : Lsp.Range) : String :=
  s!"{r.start.line}:{r.start.character}-{r.end.line}:{r.end.character}"

def sorted (a : Array String) : Array String := a.qsort (· < ·)

/--
`i` as the index gives it back: without references over several lines, which the indexer drops, and
with the range of a declaration as its selection range if the selection range spans several lines.
-/
def asIndexed (i : Ilean) : Ilean :=
  let isOneLine (loc : Lsp.RefInfo.Location) := loc.startPosLine == loc.endPosLine
  let refs : Std.TreeMap RefIdent Lsp.RefInfo compare := i.references
  let decls : Std.TreeMap String DeclInfo compare := i.decls
  {
    i with
    references :=
      refs.map fun _ info => {
        definition? := info.definition?.filter isOneLine
        usages := info.usages.filter isOneLine
      }
    decls :=
      decls.map fun _ d =>
        if d.selectionRangeStartPosLine == d.selectionRangeEndPosLine then
          d
        else {
          d with
          selectionRangeStartPosLine := d.rangeStartPosLine
          selectionRangeStartPosCharacter := d.rangeStartPosCharacter
          selectionRangeEndPosLine := d.rangeEndPosLine
          selectionRangeEndPosCharacter := d.rangeEndPosCharacter
        }
  }

def showParentOf (decls : Decls) (parent? : Option String) : String :=
  toString <| parent?.bind fun p =>
    (Std.TreeMap.get? (α := String) (β := DeclInfo) decls p).map fun d =>
      s!"{p}@{showRange d.range}/{showRange d.selectionRange}"

/-- A reference in the oracle, with its location as `showLocation` shows the one of the index. -/
structure OracleRef where
  isDef : Bool
  shown : String

/-- The module data that the layers should give. -/
structure Oracle where
  modules : Std.TreeMap Name Ilean Name.quickCmp
  /-- The references of each identifier, in the order of the modules. -/
  refs : Std.HashMap RefIdent (Array OracleRef)

def oracle (ileans : Array Ilean) : Oracle := Id.run do
  let modules := Std.TreeMap.ofArray (ileans.map fun i => (i.module, asIndexed i)) Name.quickCmp
  let mut refs : Std.HashMap RefIdent (Array OracleRef) := {}
  for (_, i) in modules do
    for (ident, info) in i.references do
      let locs := info.definition?.toArray.map (true, ·) ++ info.usages.map (false, ·)
      for (isDef, l) in locs do
        let shown := s!"{i.module} {showRange l.range} {showParentOf i.decls l.parentDecl?}"
        refs := refs.insert ident ((refs.getD ident #[]).push { isDef, shown })
  return { modules, refs }

/-- An import with merged flags, as `module_import` stores it. -/
structure OracleImport where
  module : Name
  isPrivate : Bool
  isAll : Bool
  metaKind : LeanImportMetaKind

def mergedImports (i : Ilean) : Array OracleImport :=
  let groups := i.directImports.groupByKey (·.module)
  groups.toArray.map fun (m, imps) =>
    let kinds := imps.map (·.isMeta)
    {
      module := m.toName
      isPrivate := imps.all (·.isPrivate)
      isAll := imps.any (·.isAll)
      metaKind :=
        if kinds.all id then
          .meta
        else if kinds.all (!·) then
          .nonMeta
        else
          .full
    }

def Oracle.importedBy (o : Oracle) (m : Name) : Array OracleImport := Id.run do
  let mut result := #[]
  for (importer, i) in o.modules do
    for imp in mergedImports i do
      if imp.module == m then
        result := result.push { imp with module := importer }
  return result

def Oracle.references (o : Oracle) (ident : RefIdent) (includeDef : Bool) : Array String :=
  ((o.refs.getD ident #[]).filter (includeDef || !·.isDef)).map (·.shown)

/-- The definition in the first module that has one. -/
def Oracle.definitionOf? (o : Oracle) (ident : RefIdent) : Option String :=
  ((o.refs.getD ident #[]).find? (·.isDef)).map (·.shown)

def showLocation (r : RefLocation) : String :=
  s!"{r.module} {showRange r.range} \
    {r.parent?.map fun p => s!"{p.name}@{showRange p.range}/{showRange p.selectionRange}"}"

def showImport (m : Name) (isPrivate isAll : Bool) (kind : LeanImportMetaKind) : String :=
  s!"{m} {isPrivate} {isAll} {(toJson kind).compress}"

/--
Compares the queries for the modules of `ileans` between `o` and the reader `r`, and prints
`<label>: ok` if they agree. The queries cover every `stride`-th identifier and declaration of each
module.
-/
def checkQueries (label : String) (o : Oracle) (r : Reader) (ileans : Array Ilean) (stride : Nat)
    : IO Unit := do
  withSession r fun s => do
    for m in ileans.map (·.module) do
      -- imports and importers
      let oldImports := (o.modules.get? m).map mergedImports |>.getD #[]
      let oldImports :=
        sorted <| oldImports.map fun i => showImport i.module i.isPrivate i.isAll i.metaKind
      let newImports :=
        sorted <|
          (← s.findImports m).map fun i => showImport i.module i.isPrivate i.isAll i.metaKind
      check s!"{label}: imports of {m}" (oldImports == newImports)
      let oldBy :=
        sorted <| (o.importedBy m).map fun i => showImport i.module i.isPrivate i.isAll i.metaKind
      let newBy :=
        sorted <|
          (← s.findImporters m).map fun i => showImport i.module i.isPrivate i.isAll i.metaKind
      check s!"{label}: importers of {m}" (oldBy == newBy)
      let some i := o.modules.get? m
        | continue
      let refs := i.references
      let mut n := 0
      for (ident, info) in refs do
        n := n + 1
        if n % stride != 0 then
          continue
        let locs := info.definition?.toArray ++ info.usages
        -- `findAt` at some positions
        for h : j in [0:locs.size] do
          if (n + j) % 5 != 0 then
            continue
          let pos := locs[j].range.start
          let oldAt := sorted <| (refs.findAt pos (includeStop := true)).map showIdent
          let newAt := sorted <| (← s.findAt m pos).map (showIdent ·.ident)
          check s!"{label}: findAt {m} {pos.line}:{pos.character}: {oldAt} vs {newAt}"
            (oldAt == newAt)
        -- references and definitions of the constants of this module, and of some others
        let isLocal :=
          match ident with
          | .const m' _ => m' == m.toString
          | _ => false
        if isLocal || n % 50 == 0 then
          for includeDef in #[true, false] do
            let oldR := sorted <| o.references ident includeDef
            let newR :=
              sorted <| (← s.findReferences ident includeDef (limit := 100000)
                (keep := fun _ => pure true)).locations.map showLocation
            check
              s!"{label}: references of {showIdent ident} ({includeDef}): {oldR.size} vs \
                {newR.size}"
              (oldR == newR)
          let oldDef? := o.definitionOf? ident
          let newDef? := (← s.findDefinition? ident).map showLocation
          check s!"{label}: definition of {showIdent ident}: {oldDef?} vs {newDef?}"
            (oldDef? == newDef?)
      -- outgoing calls of the declarations
      let declNames := i.decls.keysArray
      for h : k in [0:declNames.size] do
        if k % stride != 0 then
          continue
        let d := declNames[k]
        let mut oldOut := #[]
        for (ident, info) in refs do
          for u in info.usages do
            if u.parentDecl? == some d then
              oldOut := oldOut.push s!"{showIdent ident} {showRange u.range}"
        let newOut :=
          (← s.findOutgoing m d).map fun o => s!"{showIdent o.ident} {showRange o.range}"
        check s!"{label}: outgoing calls of {d}" (sorted oldOut == sorted newOut)
  IO.println s!"{label}: ok"

/-! ## Scenarios -/

/-- Writes a base file for `ileans` at `path`, in first-build mode or in batches after it. -/
def writeBase (path : FilePath) (ileans : Array Ilean) (isFirstBuild : Bool) : IO Unit := do
  let ix ← createLayer path .base
  if !isFirstBuild then
    ix.finishFirstBuild
  writeModules ix ileans
  if isFirstBuild then
    ix.finishFirstBuild
  ix.db.close

/-- A base file in first-build mode and one written in batches after it give the same results. -/
def baseFiles : IO Unit :=
  withTestDir fun d => do
    let ileans ← readSample
    let o := oracle ileans
    for isFirstBuild in #[true, false] do
      let path := d.path / s!"{isFirstBuild}.db"
      writeBase path ileans isFirstBuild
      let r ← d.openReader #[{ kind := .base, path }] failOnLayerError
      -- The batches take the code paths of the first build only for some rows, so fewer queries
      -- cover them.
      checkQueries (if isFirstBuild then "first build" else "batches") o r ileans
        (stride := if isFirstBuild then 1 else 4)

in_test_run
/--
info: first build: ok
batches: ok
-/
#guard_msgs in
#eval baseFiles

/--
The precedence of layers: `x` is in the delta, the delta hides `y`, `z` is in the live layer, and
a second base file holds stale copies of `x` and of the first modules.
-/
def layers : IO Unit :=
  withTestDir fun d => do
    let ileans ← readSample
    let x ← pick ileans 3
    let y ← pick ileans 5
    let z ← pick ileans 7
    let base := d.path / "base.db"
    writeBase base ileans (isFirstBuild := true)
    let stale := d.path / "stale.db"
    writeBase stale ((ileans.extract 0 3).map (shift 500) |>.push (shift 3000 x))
      (isFirstBuild := true)
    let delta := d.path / "delta.db"
    let ix ← createLayer delta .delta
    ix.finishFirstBuild
    writeModules ix #[shift 1000 x]
    -- The delta holds `y` without data rows.
    writeModules ix #[mkIlean y.module #[]]
    let live := d.path / "live.db"
    let liveIx ← createLayer live .live
    liveIx.withBatch (liveIx.writeModule (shift 2000 z) none)
    liveIx.db.close
    let expected :=
      ileans.filterMap fun i =>
        if i.module == y.module then
          none
        else if i.module == x.module then
          some (shift 1000 i)
        else if i.module == z.module then
          some (shift 2000 i)
        else
          some i
    let r ←
      d.openReader
        #[
          { kind := .live, path := live }, { kind := .delta, path := delta },
          { kind := .base, path := base }, { kind := .base, path := stale }
        ]
        failOnLayerError
    checkQueries "layers" (oracle expected) r ileans (stride := 4)

in_test_run
/-- info: layers: ok -/
#guard_msgs in
#eval layers

/-- A delta in its first build counts as empty, so the base file below it gives all results. -/
def firstBuildDelta : IO Unit :=
  withTestDir fun d => do
    let ileans ← readSample
    let base := d.path / "base.db"
    writeBase base ileans (isFirstBuild := true)
    let delta := d.path / "delta.db"
    writeModules (← createLayer delta .delta) #[shift 1000 (← pick ileans 3)]
    let r ←
      d.openReader #[{ kind := .delta, path := delta }, { kind := .base, path := base }]
        failOnLayerError
    checkQueries "first build of the delta" (oracle ileans) r ileans (stride := 4)

in_test_run
/-- info: first build of the delta: ok -/
#guard_msgs in
#eval firstBuildDelta

/--
Rewrites and deletes in the delta leave entries in its dictionaries that no row uses, until the
sweep removes them. The sweep removes no entry that a row uses: the modules that stay in the delta
give the same results after it, before a rewrite writes their entries again.
-/
def sweep : IO Unit :=
  withTestDir fun d => do
    let ileans ← readSample
    let base := d.path / "base.db"
    writeBase base ileans (isFirstBuild := true)
    let delta := d.path / "delta.db"
    let ix ← createLayer delta .delta
    ix.finishFirstBuild
    let x ← pick ileans 3
    for k in [1:8] do
      writeModules ix #[rename s!"'{k}" x]
    let others := (ileans.extract 8 12).map (rename "''")
    writeModules ix others
    ix.withBatch do
      for i in others.extract 0 2 do
        discard <| ix.deleteModule i.module
    let kept := others.extract 2 4
    let before ← readUnusedEntries ix.db
    check "unused entries before the sweep" (before.names > 0 && before.idents > 0)
    ix.sweepIfDue
    IO.println s!"unused entries after the sweep: {repr (← readUnusedEntries ix.db)}, ids without \
      an entry: {← readIdsWithoutEntry ix.db}"
    let r ←
      d.openReader #[{ kind := .delta, path := delta }, { kind := .base, path := base }]
        failOnLayerError
    checkQueries "after the sweep" (oracle (withModules ileans (kept.push (rename "'7" x)))) r
      ileans (stride := 4)
    writeModules ix #[shift 1000 x]
    checkQueries "after a rewrite" (oracle (withModules ileans (kept.push (shift 1000 x)))) r
      ileans (stride := 4)
where
  /-- `ileans` with the modules of `changed` in place of the modules with the same names. -/
  withModules (ileans changed : Array Ilean) : Array Ilean :=
    ileans.map fun i => (changed.find? (·.module == i.module)).getD i

in_test_run
/--
info: unused entries after the sweep: { names := 0, idents := 0 }, ids without an entry: 0
after the sweep: ok
after a rewrite: ok
-/
#guard_msgs in
#eval sweep
