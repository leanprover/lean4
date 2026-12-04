/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.ReferenceIndex.Reader
import Lean.PrivateName
import Lean.Data.FuzzyMatching
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Data.String.Modify
import Init.Data.String.Length
import Init.Data.String.Csimp
import Init.Data.String.Iterate
import Std.Data.TreeSet.Basic
import Init.Data.Range
import Init.While

/-!
# Symbol search

A query is split into words at separators and at segment heads. A name matches if each word is a
substring of its user-facing name, in the order of the query, possibly with other text between
them. ASCII letters match without regard to case, and other characters must be equal.

The candidates come from the FTS5 table `symbol_trigram` of each layer, which holds the trigrams of
the user-facing names. FTS5 only uses words with 3 or more characters. If no word has 3 or more
characters, the whole query must be a substring of the name instead. A query with fewer than 3
characters finds only the definitions whose full name equals it, apart from the case of ASCII
letters.

The row ids of `symbol_trigram` start with the name length, so each layer returns the shortest
names first, and the `k` shortest matches of all layers are among the first `k` of each layer.
The live layer has no symbol index; its definitions are tested directly.

The entry points are `RequestSession.findSymbols` for workspace symbols and auto-import, and
`RequestSession.findDefinitionsNamed` for exact names.
-/

namespace Lean.Server.ReferenceIndex
open Lean.SQLite Lean.Lsp

/--
The type of `c` for `FuzzyMatching.charRole`. Unlike in `FuzzyMatching.charType`, separators are
only ASCII characters that are neither letters nor digits.
-/
def charType (c : Char) : FuzzyMatching.CharType :=
  if c.val < 128 && !c.isAlphanum then
    .separator
  else if c.isUpper then
    .upper
  else
    .lower

/-- A parsed symbol query, by the way that the symbol search finds its matches. -/
public inductive SymbolQuery where
  /--
  A symbol query with a word of 3 or more characters. `words` are the words of this query
  (`splitWords`), with lowercase ASCII letters.
  -/
  | words (words : Array String)
  /--
  A symbol query of 3 or more characters in which no word (`splitWords`) has 3 or more characters.
  `query` is the whole query with lowercase ASCII letters, which must be a substring of the
  user-facing name of a definition.
  -/
  | substring (query : String)
  /--
  A symbol query with fewer than 3 characters. `query` is the whole query, which must equal the
  whole full name of a definition, apart from the case of ASCII letters. So `ab` does not find
  `Demo.ab`, and it finds no private definition, because the full name of a private definition is
  longer than its user-facing name.
  -/
  | exact (query : String)
deriving Inhabited, Repr

/--
Splits `q` into words at separators and at segment heads, as `FuzzyMatching.charRole` defines them:
`sumComm` gives `sum` and `comm`, and `HTTPServer` gives `http` and `server`.
-/
public def splitWords (q : String) : Array String := Id.run do
  let cs := q.chars.toArray
  let mut words := #[]
  let mut cur := ""
  for h : i in [0:cs.size] do
    let c := cs[i]
    let prev? := if i == 0 then none else cs[i - 1]?.map charType
    let next? := cs[i + 1]?.map charType
    let role := FuzzyMatching.charRole prev? (charType c) next?
    if role matches .separator then
      if !cur.isEmpty then
        words := words.push cur
      cur := ""
      continue
    if (role matches .head) && !cur.isEmpty then
      words := words.push cur
      cur := ""
    cur := cur.push c.toLower
  if !cur.isEmpty then
    words := words.push cur
  return words

/-- Parses a symbol query. -/
public def SymbolQuery.parse (q : String) : SymbolQuery :=
  if q.length < 3 then
    .exact q
  else
    let words := splitWords q
    if words.any (·.length ≥ 3) then .words words else .substring q.toLower

/-- Whether the user-facing name `name` matches the symbol query `q`. -/
public def SymbolQuery.matches (q : SymbolQuery) (name : String) : Bool := Id.run do
  let hay := name.toLower
  match q with
  | .substring sub => return hay.contains sub
  | .exact query => return hay == query.toLower
  | .words queryWords =>
    -- The words in order, each after the match of the previous one.
    let mut rest := hay.toSlice
    for w in queryWords do
      let some p := rest.find? w
        | return false
      rest := (rest.sliceFrom p).drop w.length
    return true

/--
Whether a part of the full name `name` can match the symbol query `q`. The user-facing name of a
full name is a part of the full name, so a full name without such a part has no match
(`SymbolQuery.matches`). This test needs no parse of `name`.
-/
public def SymbolQuery.canMatchPartOf (q : SymbolQuery) (name : String) : Bool :=
  match q with
  | .exact query => name.toLower.contains query.toLower
  | .words _ | .substring _ => q.matches name

/-- The distinct trigrams of `w`. -/
def trigrams (w : String) : Array String := Id.run do
  let mut result : Std.TreeSet String := {}
  -- The two characters before `c`.
  let mut a? : Option Char := none
  let mut b? : Option Char := none
  for c in w do
    if let (some a, some b) := (a?, b?) then
      result := result.insert ((String.singleton a).push b |>.push c)
    a? := b?
    b? := some c
  return result.toArray

/--
The FTS5 query for the candidates of the symbol query `q`, or `none` if the symbol index of a layer
(the FTS5 table `symbol_trigram`) cannot find them: the trigrams of the words of `q` with 3 or more
characters, joined by `AND`. With `detail = 'none'`, FTS5 supports no phrases of several trigrams,
so the candidates are a superset of the matches, and `SymbolQuery.matches` decides.
-/
def SymbolQuery.ftsQuery? (q : SymbolQuery) : Option String :=
  let ws :=
    match q with
    | .substring sub => #[sub]
    | .words queryWords => queryWords.filter (·.length ≥ 3)
    | .exact _ => #[]
  let ts := ws.flatMap trigrams
  if ts.isEmpty then none else some (" AND ".intercalate (ts.map quoteToken).toList)
where
  /-- `t` as an FTS5 string: in double quotes, with its double quotes doubled. -/
  quoteToken (t : String) : String := "\"" ++ t.replace "\"" "\"\"" ++ "\""

/--
All spellings of `s` with other cases of ASCII letters. Their number doubles with each letter, so
`s` must be short, as an exact query is: it has fewer than 3 characters.
-/
def caseVariants (s : String) : Array String := Id.run do
  let mut variants := #[""]
  for c in s do
    if c.isAlpha then
      variants := variants.flatMap fun p => #[p.push c.toLower, p.push c.toUpper]
    else
      variants := variants.map (·.push c)
  return variants

/-- A definition that matches a symbol query. -/
public structure SymbolMatch where
  /-- The module of a definition that matches a symbol query. -/
  module : Name
  /-- The full name of a definition that matches a symbol query. -/
  name : String
  /-- The user-facing name of a definition that matches a symbol query. -/
  userName : String
  /-- The range of the defining identifier of a definition that matches a symbol query. -/
  range : Lsp.Range
  /-- Whether a definition that matches a symbol query is private. -/
  isPrivate : Bool
deriving Inhabited

/--
How well the user-facing name `name` matches the query text `query`, for the order of results, where
a smaller rank comes first: 0 if `query` starts `name` or one of its components, 1 if it does so
when the case of letters is ignored, and 2 for all other matches.
-/
public def matchRank (query name : String) : Nat :=
  if startsComponent query name then
    0
  else if startsComponent query.toLower name.toLower then
    1
  else
    2
where
  startsComponent (query name : String) : Bool :=
    name.startsWith query || name.contains ("." ++ query)

/--
The number of candidates that a layer still tests in `RequestSession.findSymbols` after its `k`-th
match, to find matches of a better rank (`matchRank`) among the longer names. `k` is the number of
results that the caller of `RequestSession.findSymbols` asks for.
-/
def rankWindow : Nat := 10000

namespace RequestSession

/--
The definitions in all layers of the request session `s` whose full name is one of `names`, after
the row filter (`RequestSession.findOwnedModuleName?`).
-/
public def findDefinitionsNamed (s : RequestSession) (names : Array String) (keep : Name → IO Bool)
    : IO (Array SymbolMatch) := do
  let mut result := #[]
  for h : layerIndex in [0:s.layers.size] do
    let c := s.layers[layerIndex].conn
    for name in names do
      if name.length > maxQueryLength then
        continue
      for { moduleId, range } in ← c.statements.readDefinitionsNamed name do
        let some module ← s.findOwnedModuleName? layerIndex moduleId
          | continue
        if !(← keep module) then
          continue
        result :=
          result.push {
            module
            name
            userName := userFacingName name
            range
            isPrivate := isPrivateName name.toName
          }
  return result

/--
The definitions of the live layer that match the symbol query `q`, after the row filter
(`RequestSession.findOwnedModuleName?`). `layerIndex` is the index of the live layer in the layers of
the request session `s`.
-/
def findLiveMatches
    (s : RequestSession) (layerIndex : Nat) (q : SymbolQuery) (isPrivateIncluded : Bool)
    (keep : Name → IO Bool)
    : IO (Array SymbolMatch) := do
  let some l := s.layers[layerIndex]?
    | return #[]
  let mut result := #[]
  for { moduleId, name, range } in ← l.conn.statements.readLiveDefinitions do
    -- Most definitions of the live layer do not match, and this test is cheaper than the parses of
    -- the name below.
    if ! q.canMatchPartOf name then
      continue
    let isPrivate := isPrivateName name.toName
    if isPrivate && !isPrivateIncluded then
      continue
    let userName := userFacingName name
    if ! q.matches userName then
      continue
    let some module ← s.findOwnedModuleName? layerIndex moduleId
      | continue
    if !(← keep module) then
      continue
    result := result.push { module, name, userName, range, isPrivate }
  return result

/-- `RequestSession.findSymbols` in `IO`. Stops early after a cancel request of `cancelTk`. -/
def scanSymbols
    (s : RequestSession) (query : String) (k : Nat) (isPrivateIncluded : Bool)
    (keep : Name → IO Bool) (cap : Nat) (cancelTk : RequestCancellationToken)
    : IO (Array SymbolMatch) := do
  -- A space at the end of the query would turn the rank of the matches off.
  let query := query.trimAscii.copy
  -- Its FTS query could get above the value limit of base files.
  if query.length > maxQueryLength then
    return #[]
  -- FTS5 ends a quoted string at a NUL character, which no name contains.
  if query.contains '\x00' then
    return #[]
  let q := SymbolQuery.parse query
  if let .exact exact := q then
    -- A full name with fewer than 3 characters is never private.
    return (← s.findDefinitionsNamed (caseVariants exact) keep).take k
  let some fts := q.ftsQuery?
    | return #[]
  -- Each match with its rank.
  let mut all : Array (Nat × SymbolMatch) := #[]
  for h : layerIndex in [0:s.layers.size] do
    if ← cancelTk.wasCancelledByCancelRequest then
      break
    let l := s.layers[layerIndex]
    if l.spec.kind == .live then
      let live ← findLiveMatches s layerIndex q isPrivateIncluded keep
      all := all ++ live.map fun m => (matchRank query m.userName, m)
      continue
    let c := l.conn
    let mut found := 0
    let mut bestFound := 0
    let mut budget := cap
    let mut window := rankWindow
    -- The candidates come with the shortest names first. Results that the row filter or `keep`
    -- drops do not count toward `k`.
    for cand in c.statements.readSymbolCandidates fts do
      if bestFound ≥ k || budget == 0 then
        break
      if found ≥ k then
        if window == 0 then
          break
        window := window - 1
      budget := budget - 1
      if budget % 256 == 0 then
        if ← cancelTk.wasCancelledByCancelRequest then
          break
      if cand.isPrivate && !isPrivateIncluded then
        continue
      let userName := userFacingName cand.name
      if ! q.matches userName then
        continue
      let rank := matchRank query userName
      -- The layer already has `k` shorter matches, so only a better rank can still count.
      if found ≥ k && rank == 2 then
        continue
      let some module ← s.findOwnedModuleName? layerIndex cand.moduleId
        | continue
      if !(← keep module) then
        continue
      let some range ← c.statements.readDefinitionRange? cand.identId cand.moduleId
        | continue
      all :=
        all.push (rank, { module, name := cand.name, userName, range, isPrivate := cand.isPrivate })
      found := found + 1
      if rank == 0 then
        bestFound := bestFound + 1
  let sorted :=
    all.qsort fun (rank1, m1) (rank2, m2) =>
      let length1 := m1.userName.length
      let length2 := m2.userName.length
      rank1 < rank2
        || (rank1 == rank2 && (length1 < length2 || (length1 == length2 && m1.name < m2.name)))
  return sorted.take k |>.map (·.2)

/--
The `k` best definitions whose user-facing names match `query`, over all layers of the request
session `s` and after the row filter (`RequestSession.findOwnedModuleName?`): by `matchRank` first, so
that names that `query` starts come before the others, and then the shortest first. Each layer gives
its candidates with the shortest names first and stops after `k` matches of the best rank. After its
`k`-th match of any rank, a layer tests only `rankWindow` more candidates, so a match of a better
rank with a much longer name can be missing. Tests at most `cap` candidates of each layer, by
default 100000, so that a rare query stays fast. A layer that reaches `cap` gives only its matches
below some name length. Only tests raise `cap`. A cancel request ends the search with
`RequestCancellation`.
-/
public def findSymbols
    (s : RequestSession) (query : String) (k : Nat) (isPrivateIncluded : Bool)
    (keep : Name → IO Bool)
    (cap : Nat := 100000)
    : CancellableM (Array SymbolMatch) := do
  let found ← (scanSymbols s query k isPrivateIncluded keep cap (← read) : IO _)
  -- `scanSymbols` stops early after a cancel request.
  CancellableM.checkCancelled
  return found
end RequestSession

end Lean.Server.ReferenceIndex
