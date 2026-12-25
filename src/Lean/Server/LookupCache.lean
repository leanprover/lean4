/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Std.Data.TreeMap.Basic
public import Std.Sync.Mutex

/-!
# Lookup cache

A lookup cache keeps the results of an expensive lookup by key, for example the source file of a
module, which takes several file system calls. A caller clears the cache when the answers of the
lookup can change. A lookup that a clear overtakes does not store its result, so the cache never
keeps an answer from before the last clear.
-/

namespace Lean.Server

/-- The entries of a `LookupCache`, with the number of clears. -/
public structure LookupCache.State (Key Value : Type) (cmp : Key → Key → Ordering) where
  -- A tree map, because several threads share it, and Lean copies a hash map that several threads
  -- can reach on each insert.
  /-- The results of the lookup of a `LookupCache` that this cache keeps, by key. -/
  entries : Std.TreeMap Key Value cmp := {}
  /--
  The number of calls of `LookupCache.clear` on a `LookupCache` so far. A lookup stores its result
  only if this number did not change since the lookup started. So the cache never keeps an answer
  from before the last clear.
  -/
  generation : Nat := 0

/-- A cache of the results of an expensive lookup by key. Safe to use from many threads. -/
public structure LookupCache (Key Value : Type) (cmp : Key → Key → Ordering) where
  /-- The entries of the lookup cache, with the number of its clears (`LookupCache.clear`). -/
  state : Std.Mutex (LookupCache.State Key Value cmp)
  /-- The number of entries above which the cache starts over. -/
  maxSize : Nat

namespace LookupCache

variable {Key Value : Type} {cmp : Key → Key → Ordering}

/-- An empty cache, which starts over once it holds more than `maxSize` entries. -/
public def new (maxSize : Nat) : BaseIO (LookupCache Key Value cmp) := do
  return { state := ← Std.Mutex.new {}, maxSize }

/--
The value of `key`: the cached one, or else `lookup key`, which the cache then keeps unless
`LookupCache.clear` came in between. Several threads can run `lookup` for the same key at once.
-/
public def find (c : LookupCache Key Value cmp) (key : Key) (lookup : Key → IO Value)
    : IO Value := do
  let (generation, cached?) ←
    c.state.atomically do
      let s ← get
      return (s.generation, s.entries[key]?)
  if let some value := cached? then
    return value
  -- Outside of the lock, so that a slow lookup does not block the other users of the cache.
  let value ← lookup key
  c.state.atomically <| modify fun s =>
    if s.generation != generation then
      s
    else
      let entries := if s.entries.size > c.maxSize then {} else s.entries
      { s with entries := entries.insert key value }
  return value

/-- Forgets all values, also those of the lookups that run at this moment. -/
public def clear (c : LookupCache Key Value cmp) : BaseIO Unit :=
  c.state.atomically <| modify fun s => { generation := s.generation + 1 }

end LookupCache

end Lean.Server
