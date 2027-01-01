module

import Lean

/-!
Test `PersistentHashMap` with the `Node.empty` root representation across lookups, insertions,
erasures, `alter`, folds, `map`, iterators, `stats`, and `foldlNewEntries`, including agreement with
non-canonical empty `Node.entries` maps.
-/

open Lean

run_meta do
  let m1 : PHashMap Nat Nat := {}
  let m2 : PHashMap Nat Nat := (m1.insert 42 99).erase 42
  let m3 : PHashMap Nat Nat := ⟨.entries (PersistentHashMap.mkEmptyEntriesArray.map id)⟩
  unless m1.root matches .empty do
    throwError "expected canonical empty PersistentHashMap to use Node.empty"
  unless m1.isEmpty && m2.isEmpty && m3.isEmpty && !(m1.insert 1 2).isEmpty do
    throwError "PersistentHashMap.isEmpty mismatch"
  unless m1.find? 42 == none && m1.findEntry? 42 == none && m1.findKeyD 42 7 == 7 && !m1.contains 42 do
    throwError "PersistentHashMap lookup on empty failed"
  unless m1[42] == none && m1.findD 42 9 == 9 do
    throwError "PersistentHashMap getElem/findD on empty failed"
  unless (m1.erase 42).root matches .empty do
    throwError "PersistentHashMap.erase on empty should preserve Node.empty"
  unless (m1.alter 42 fun _ => none).root matches .empty do
    throwError "PersistentHashMap.alter returning none on empty should preserve Node.empty"
  let mAlter := m1.alter 42 fun _ => some 99
  unless mAlter.find? 42 == some 99 && !mAlter.isEmpty do
    throwError "PersistentHashMap.alter inserting into empty failed"
  unless m1.toArray == #[] && m1.toList == [] && m1.iter.toArray == #[] do
    throwError "PersistentHashMap fold/iter on empty failed"
  unless (m1.map (· + 1)).root matches .empty do
    throwError "PersistentHashMap.map on empty should preserve Node.empty"
  unless m1.stats.numNodes == 0 && m1.stats.numNull == 0 do
    throwError "PersistentHashMap.stats on empty failed"
  let m4 := (m1.insert 1 10).insert 2 20
  let diff := PersistentHashMap.foldlNewEntries (fun acc k v => acc.push (k, v)) m4 m1 #[]
  let diffEmpty := PersistentHashMap.foldlNewEntries (fun acc k v => acc.push (k, v)) m1 m4 #[]
  let diffSelf := PersistentHashMap.foldlNewEntries (fun acc k v => acc.push (k, v)) m1 m1 #[]
  unless diff == m4.toArray && diffEmpty.isEmpty && diffSelf.isEmpty do
    throwError "PersistentHashMap.foldlNewEntries with empty map failed"
