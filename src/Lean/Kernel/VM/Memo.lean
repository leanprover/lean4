/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
public import Lean.Kernel.VM.ValueEq

/-! A bounded, per-run table for scalar calls and shared constructor traversals. -/

@[expose] public section
namespace Lean.Kernel.VM.Memo

structure Call where
  id : Nat
  args : Array Value
  value : Value
  bytes : Nat
  hash : UInt64

structure Entry where
  id : Nat
  args : Array Value
  value : Value
  reused : Bool
  recent : List Call
  rows : Array (List Call)
  seen : List UInt64
  hash : UInt64
  active : Bool

structure Table where
  slots : Array Entry := #[]
  allocated : Nat := 0
  clock : Nat := 0

def indexBits := 12

def capacity := 1 <<< indexBits

-- Include both ends of a wide integer. Shifting down to one word
-- avoids hashing every limb of a large numeral at every call.
@[inline] def natKey (n : Nat) : UInt64 :=
  if n < 2^62 then n.toUInt64 else
  let k := n.log2
  mixHash (mixHash n.toUInt64 k.toUInt64) (n >>> (k - 63)).toUInt64

@[inline] def intKey : Int → UInt64
  | .ofNat n => natKey n <<< 1
  | .negSucc n => (natKey n <<< 1) ||| 1

-- Closed functions have no captures to distinguish their keys. Look
-- through one level of currying to sample the body in constant time.
@[inline] def bodyKey (code : @& Code) : UInt64 :=
  let head := match code with
    | .lam _ b _ => b
    | _ => code
  match head with
  | .call i _ | .jump i _ | .memo i _ | .block i _ => i.toUInt64 <<< 2
  | .var i => (i.toUInt64 <<< 2) + 1
  | .lit (.natVal n) => (natKey n <<< 2) + 2
  | _ => 3

@[inline] def slot (h : UInt64) : Nat :=
  ((h ^^^ (h >>> 32)) &&& (capacity.toUInt64 - 1)).toNat

-- Count direct storage only. Charge an empty buffer one byte so it
-- remains distinct from an argument with no buffer.
def bufferBytes : Value → Nat
  | .str s => max 1 s.utf8ByteSize
  | .bytes b => max 1 b.size
  | .array a => max 1 (8 * a.size)
  | _ => 0

-- Prefixes and suffixes distinguish many equal-sized keys. Bound the
-- work even when a loop passes a large buffer at every iteration.
@[inline] def foldSample {α : Type} (n : Nat) (init : α)
    (step : α → (i : Nat) → i < n → α) : α := Id.run do
  let mut acc := init
  for hi : i in [:min 4 n] do
    acc := step acc i (Nat.lt_of_lt_of_le hi.upper (Nat.min_le_right _ _))
  for hi : i in [max 4 (n-4):n] do acc := step acc i hi.upper
  return acc

-- A frame may contain a shared tree or closures with overlapping environments.
-- Reserve a group's slots before descending so siblings share one work limit.
def sampleBudget := 384

structure Key where
  hash : UInt64
  left : Nat := sampleBudget
  bytes : Nat := 0
  deriving Inhabited

@[inline] def Key.mix (s : Key) (x : UInt64) : Key :=
  { s with hash := mixHash s.hash x }

-- Update the hash and remaining budget together so the traversal reuses the key.
@[inline] def Key.fields (s : Key) (xs : @& Array Value) (visit : Key → Value → Key)
    (h := s.hash) : Key :=
  if xs.isEmpty || xs.size > s.left then {s with hash := h} else
  xs.foldl visit {s with hash := h, left := s.left - xs.size}

-- The primary hash samples buffers and reduces the depth at branches.
-- On a collision, fullKey visits all fields of a bounded frame.
def sample (full : Bool) (depth : Nat) (s : Key) (v : @& Value) : Key :=
  match depth, v with
  | _, .nat n => s.mix (if full then Lean.Literal.natHash n else natKey n)
  | _, .int n =>
    s.mix (if full then mixHash (Lean.Literal.natHash n.natAbs) (if n < 0 then 1 else 0) else intKey n)
  | 0, _ | _, .erased | _, .stuck _ => s
  | d+1, .ctor _ i xs =>
    s.fields xs (sample full (if full || xs.size == 1 then d else d/2)) (mixHash s.hash i.toUInt64)
  | d+1, .chunk xs i tail =>
    let s := (s.mix xs.size.toUInt64).mix i.toUInt64
    if full then sample full d (s.fields xs (sample full d)) tail else
    if s.left < 2 then s else
    let s := { s with left := s.left - 2 }
    let s := if hi : i < xs.size then sample full (d/2) s xs[i] else s
    sample full (d/2) s tail
  | d+1, .type n args => s.fields args (sample full d) (mixHash s.hash (hash n))
  | d+1, .fn arity code args =>
    s.fields args (sample full d) (mixHash s.hash (bodyKey code + arity.toUInt64))
  | d+1, .pap id args => s.fields args (sample full d) (mixHash s.hash id.toUInt64)
  | _+1, .str x =>
    let h := if full || x.utf8ByteSize ≤ 64 then hash x else
      foldSample x.utf8ByteSize x.utf8ByteSize.toUInt64 fun h i hi =>
        mixHash h (x.getUTF8Byte ⟨i⟩ hi).toUInt64
    { s.mix h with bytes := s.bytes + bufferBytes v }
  | _+1, .bytes x =>
    let h := if full || x.size ≤ 64 then hash x else
      foldSample x.size x.size.toUInt64 fun h i _ => mixHash h x[i].toUInt64
    { s.mix h with bytes := s.bytes + bufferBytes v }
  | d+1, .array xs =>
    let s := { s.mix xs.size.toUInt64 with bytes := s.bytes + bufferBytes v }
    if full then s.fields xs (sample full d) else
    let n := min 8 xs.size
    if n > s.left then s else
    foldSample xs.size { s with left := s.left - n } fun s i _ => sample full (d/2) s xs[i]
  | _+1, .thunk i => s.mix i.toUInt64
termination_by depth
decreasing_by all_goals simp_wf <;> (try split) <;> omega

-- Reserve all child visits before descending into an argument. This
-- bounds the data estimate including captures, excluding Code.
def remaining : Nat → Nat → Value → Nat
  | 0, _, _ => 0
  | d+1, fuel, v =>
    match v with
    | .nat n => fuel - n.log2 / 64
    | .int n => fuel - n.natAbs.log2 / 64
    | .str s => fuel - s.utf8ByteSize
    | .bytes b => fuel - b.size
    | .ctor _ _ xs | .type _ xs | .pap _ xs | .array xs | .fn _ _ xs =>
      if xs.size ≥ fuel then 0 else
        match h : xs.size with
        | 0 => fuel
        | 1 => remaining d (fuel - 1) (xs[0]'(by omega))
        | 2 => remaining d (remaining d (fuel - 2) (xs[0]'(by omega))) (xs[1]'(by omega))
        | _ => xs.foldl (remaining d) (fuel - xs.size)
    | .chunk xs _ tail =>
      if xs.size + 1 ≥ fuel then 0 else
        remaining d (xs.foldl (remaining d) (fuel - xs.size - 1)) tail
    | _ => fuel

-- Only small arguments may vary between rows sharing an input.
-- Hash their contents within the frame budget. Sampling can miss
-- the only changing field.
def smallBudget := 16

def small (v : @& Value) := remaining 12 smallBudget v != 0

@[inline] def sampleArg (s : Key) (v : @& Value) := sample (small v) 12 s v

def key (id : Nat) (args : @& Array Value) : Key :=
  Key.fields { hash := id.toUInt64 } args sampleArg

-- Target 1 MiB per declaration at a fixed sampled size, counting one
-- frame per slot. This excludes unsampled elements, earlier calls in
-- the same slot and cached results.
def primarySlots (bytes : Nat) :=
  if bytes == 0 then capacity else min capacity (max 1 ((2^20) / bytes))

@[inline] def indexKey (id : Nat) (s : Key) : Nat :=
  if s.bytes == 0 then slot s.hash else
  let base := slot (mixHash id.toUInt64 0)
  let slots := primarySlots s.bytes
  (base + slot s.hash % slots) % capacity

@[inline] def index (id : Nat) (args : @& Array Value) (s := key id args) : Nat := Id.run do
  if 3 ≤ args.size && args.size ≤ 6 && args[0]! matches .nat _ then
    -- Small finite coordinates fit directly into one table index.
    let bits := indexBits / args.size
    let limit := 1 <<< bits
    let mut h := 0
    for x in args do
      let .nat n := x | return indexKey id s
      if n ≥ limit then return indexKey id s
      h := (h <<< bits) + n
    return ((mixHash id.toUInt64 0).toNat + h) % capacity
  return indexKey id s

-- Check cheap fields before comparing buffers or long list prefixes.
def compatible (xs ys : @& Array Value) : Bool :=
  xs.isEqv ys fun x y =>
    match x,y with
    | .nat a, .nat b | .thunk a, .thunk b => a == b
    | .int a, .int b => a == b
    | .ctor _ a _, .ctor _ b _ | .chunk _ a _, .chunk _ b _ => a == b
    | .array a, .array b => a.size == b.size
    | .str a, .str b => a.utf8ByteSize == b.utf8ByteSize
    | .bytes a, .bytes b => a.size == b.size
    | _,_ => true

def same (xs ys : @& Array Value) : Bool :=
  withPtrEq xs ys (fun _ => compatible xs ys && xs.isEqv ys sameValue) (by
    intro h
    subst ys
    simp [compatible, Array.isEqv_iff_rel, sameValue_eq]
    intro i hi
    cases xs[i] <;> simp)

-- One independent probe uses bits discarded by the primary slot hash.
def alternate (i : Nat) (h : UInt64) : Nat :=
  (i + 1 + 2 * slot (h >>> indexBits.toUInt64)) % capacity

-- All declarations share one history of large buffers. Keep at least
-- this many calls even when the buffers exceed the byte budget.
def largeCapacity := 16

def largeBytes := 16384

def largeResult (v : Value) : Bool := bufferBytes v ≥ largeBytes

-- All slots share a limit on the number of secondary buckets.
def rowLimit := 65536

def rowIndex (size : Nat) (h : UInt64) : Nat :=
  (h >>> indexBits.toUInt64).toNat % size

def row (e : Entry) (h : UInt64) : List Call :=
  if e.rows.isEmpty then [] else e.rows[rowIndex e.rows.size h]?.getD []

def findCall? (e : Entry) (id : Nat) (args : Array Value) (h : UInt64) : Option Call :=
  let check := fun p : Call => h == p.hash && id == p.id && same args p.args
  e.recent.find? check <|> (row e h).find? check

def lookup (m : Table) (i id : Nat) (args : Array Value) (h : UInt64) : Option Value := do
  let e ← m.slots[i]?
  guard (!e.args.isEmpty)
  if h == e.hash && id == e.id && same args e.args then return e.value
  return (← findCall? e id args h).value

-- If the hash does not distinguish recursive calls, keep a small
-- window of earlier calls in the same slot.
def historySize := 8

-- Only expand a shared value if its tree fits in the work budget.
def withinBudget (args : Array Value) (limit : Nat) : Bool :=
  args.size < limit && args.foldl (remaining 24) (limit - args.size) != 0

def rehashBudget (s : Key) := if s.bytes ≥ largeBytes then 131072 else 4096

def fullKey (id : Nat) (args : Array Value) (limit : Nat) :=
  Key.fields { hash := id.toUInt64, left := limit } args (sample true 24)

def selectSlot (m : Table) (i id : Nat) (args : Array Value) (s : Key) : Nat := Id.run do
  let some e := m.slots[i]? | return i
  if e.args.isEmpty && e.id != 0 then
    let j := alternate i s.hash
    return if j + 1 == e.id then i else j
  if e.id != id || e.recent.isEmpty || !e.rows.isEmpty || e.recent.length + 1 < historySize then
    return i
  -- Keep the first history intact. Spread new calls that share a
  -- sample or were assigned to the same slot by the buffer limit.
  if s.bytes ≥ largeBytes then return capacity
  if s.hash != e.hash || !withinBudget args (rehashBudget s) then return i
  let k := fullKey id args (rehashBudget s)
  if k.bytes ≥ largeBytes then return capacity
  return indexKey id k

def resultSlot (m : Table) (i id : Nat) (args : Array Value) (s : Key) (v : Value) : Nat :=
  if largeResult v then capacity else selectSlot m i id args s

-- Record the slot on a hit so touch does not repeat the search.
@[inline] def find? (m : Table) (i id : Nat) (args : Array Value) (s : Key) : Option (Nat × Value) :=
  match lookup m i id args s.hash with
  | some v => some (i,v)
  | none =>
    let j := selectSlot m i id args s
    match if j == i || j == capacity then none else lookup m j id args s.hash with
    | some v => some (j,v)
    | none => (lookup m capacity id args s.hash).map (capacity, ·)

def get? (m : Table) (i id : Nat) (args : Array Value) : Option Value :=
  (find? m i id args (key id args)).map Prod.snd

-- A useful entry may be shared many times within one iteration and
-- replaced at the next. A scan over overlapping suffixes only misses.
def touch (m : Table) (i : Nat) : Table :=
  { m with slots := m.slots.modify i fun e =>
    if e.reused && e.active then e else { e with reused := true, active := true } }

def Entry.shouldShare (e : Entry) (i previous : Nat) (s : Key) : Bool :=
  -- Retry in the overflow history when the input is large but the
  -- previous call retained less than one large buffer of its own.
  if i == capacity then s.bytes ≥ largeBytes && previous < largeBytes else
  -- Try once when the history first fills. A scan over different
  -- snapshots must not keep retrying the comparison.
  let size := e.recent.length + 2
  size ≥ historySize && (size == historySize || e.reused || !e.rows.isEmpty)

def Entry.share? (e : Entry) (id : Nat) (args : Array Value) (s : Key) (v : Value)
    (admit : Bool) : Option (Array Value) :=
  if !admit || !small v then none
  else if args.all small then
    -- Drop rows that would otherwise retain an earlier large input.
    if e.rows.isEmpty || e.args.all small then some args else none
  else if e.id != id || e.args.size != args.size || primarySlots s.bytes == capacity then none
  else
    -- Rows may vary a field only if both versions are small.
    let candidate := args.mapIdx fun j x =>
      let y := e.args[j]!
      if small x && small y then x else y
    if same args candidate then some candidate else none

def prefixSize : Nat → Nat → List Call → Nat
  | count+1, bytes, c :: cs =>
    if c.bytes > bytes then 0 else 1 + prefixSize count (bytes - c.bytes) cs
  | _, _, _ => 0

-- Doubling splits each old row in two. Preserve the order within each half.
def splitRows (rows : Array (List Call)) : Array (List Call) :=
  Array.ofFn fun i : Fin (2 * rows.size) =>
    let calls := rows[i.val % rows.size]?.getD []
    calls.filter fun x => rowIndex (2 * rows.size) x.hash == i.val

-- Estimate variable storage. Large arguments are shared with the slot.
def rowBytes := 2048

-- Splitting cannot help if the calls still collide at the maximum size.
def shouldGrow (calls : List Call) (x : Call) : Bool :=
  (calls.length ≥ historySize / 2 || calls.foldl (fun n y => n + y.bytes) x.bytes > rowBytes) &&
    calls.any (fun c => rowIndex rowLimit c.hash != rowIndex rowLimit x.hash)

def compactCost (args : Array Value) (v : Value) :=
  let cost := fun x =>
    let n := remaining 12 smallBudget x
    if n == 0 then 0 else 32 * (smallBudget - n)
  args.foldl (fun n x => n + cost x) (128 + 32 * args.size + cost v)

def updateRows (rows : Array (List Call)) (available : Nat) (x : Call) : Array (List Call) :=
  if available == 0 || x.bytes > rowBytes then rows else
  let rows := if rows.isEmpty then Array.replicate (min 4 available) [] else rows
  let bucket := rows[rowIndex rows.size x.hash]?.getD []
  let rows := if 2 * rows.size ≤ available && shouldGrow bucket x then splitRows rows else rows
  rows.modify (rowIndex rows.size x.hash) fun calls =>
    x :: calls.take (prefixSize (historySize - 1) (rowBytes - x.bytes) calls)

-- Use the same budget as key. Reset only the hash and byte count
-- so we can compare and charge each argument independently.
def samples (args : Array Value) : Array Key := Id.run do
  let mut left := sampleBudget - args.size
  let mut result := Array.emptyWithCapacity args.size
  for x in args do
    let k := sampleArg {hash := 0, left} x
    result := result.push k
    left := k.left
  return result

-- The shared history charges the new call for all its inputs. Reuse
-- equal buffers independently and charge the previous call for the rest.
def Entry.historyArgs (e : Entry) (id : Nat) (args : Array Value) (s : Key) : Array Value × Nat :=
  if e.id != id || e.args.size != args.size || s.bytes == 0 || args.size > sampleBudget then
    (args, (key e.id e.args).bytes)
  else
    let current := samples args
    let prior := samples e.args
    let pairs := args.mapIdx fun i x =>
      let a := current[i]!
      let b := prior[i]!
      let y := e.args[i]!
      if a.bytes != 0 && a.bytes == b.bytes && a.hash == b.hash && sameValue x y then (y, 0)
      else (x, b.bytes)
    let (xs, previous) := pairs.unzip
    (xs, previous.sum)

-- Preserve compact calls made before the first split.
def seedRows (available : Nat) (calls : List Call) (rows : Array (List Call)) : Array (List Call) :=
  if !rows.isEmpty then rows else
  calls.foldl (fun acc c =>
    if small c.value && c.args.all small then
      updateRows acc available {c with bytes := compactCost c.args c.value}
    else acc) rows

def Entry.recentCalls (e : Entry) (i id : Nat) (s : Key) (v : Value) (previous : Nat) : List Call :=
  -- Compact calls from different functions can share a slot. Restart the
  -- history when a collision changes a large input.
  if e.args.isEmpty || (i < capacity && id != e.id && (s.bytes ≥ largeBytes || !e.args.all small)) then
    [] else
  let cost := if i < capacity then 0 else bufferBytes e.value + previous
  let calls := ⟨e.id,e.args,e.value,cost,e.hash⟩ :: e.recent
  let count := if i < capacity then historySize - 1 else
    let bytes := if e.reused && e.id == id then 64 * 1024 * 1024 else 4 * 1024 * 1024
    let used := bufferBytes v + s.bytes
    max (largeCapacity - 1) (prefixSize 255 (bytes - used) calls)
  calls.take count

-- Unchanged arguments can be large shared inputs. Charge only the
-- first differing argument, where the comparison stopped.
def expensive (xs ys : @& Array Value) : Bool := Id.run do
  if !compatible xs ys then return false
  for x in xs, y in ys do
    if !sameValue x y then return remaining 128 256 y == 0
  return false

-- Remember the colliding secondary slot plus one. Repeated comparisons
-- of overlapping tails stay disabled. Other keys get one extra probe.
def Entry.retirement (e : Entry) (i id : Nat) (args : Array Value) (s : Key) : Nat :=
  if i ≥ capacity then 0
  else if e.args.isEmpty then e.id
  else if e.recent.length < 3 then 0
  else if !e.reused && e.id == id && e.hash == s.hash && expensive args e.args &&
      !withinBudget args (rehashBudget s) then
    alternate i s.hash + 1
  else 0

-- A traversal can revisit a subproblem after its result was evicted.
-- The last 64 hashes can justify a larger budget. Only exact matches
-- can supply a value.
@[inline] def Entry.record (e : Entry) (id : Nat) (args : Array Value) (s : Key) : Bool × List UInt64 :=
  if e.reused && e.id == id then (true, []) else
  let limit := rehashBudget s
  let h := if withinBudget args limit then (fullKey id args limit).hash else s.hash
  if e.seen.contains h then (true, []) else (false, h :: e.seen.take 63)

def Entry.inputs (e : Entry) (i id : Nat) (args : Array Value) (s : Key) : Array Value × Nat :=
  if i == capacity then e.historyArgs id args s else (args, 0)

def Entry.update (e : Entry) (available i id : Nat) (args : Array Value) (s : Key) (v : Value) : Entry :=
  let k := e.retirement i id args s
  if k != 0 then ⟨k, #[], .erased, false, [], #[], [], 0, false⟩ else
  let (args, previous) := e.inputs i id args s
  let shared := e.share? id args s v (e.shouldShare i previous s)
  let xs := shared.getD args
  let calls := e.recentCalls i id s v previous
  let record := if i == capacity then e.record id args s else (false, [])
  let hadRows := !e.rows.isEmpty
  -- Take the rows last so that the update can reuse the array.
  let rows := if !shared.isSome then #[] else
    let rows := seedRows available calls e.rows
    updateRows rows available ⟨id, xs, v, compactCost xs v, s.hash⟩
  -- Retry promotion after losing the rows or running out of space.
  let calls := if i != capacity && rows.isEmpty && (shared.isSome || hadRows) then [] else calls
  ⟨id, xs, v, record.1, calls, rows, record.2, s.hash, true⟩

def emptyEntry : Entry := ⟨0,#[],.erased,false,[],#[],[],0,false⟩

def rowsAt (slots : Array Entry) (i : Nat) : Nat :=
  match slots[i]? with
  | none => 0
  | some e => e.rows.size

-- Account for changes to one slot, including releasing its previous rows.
def Table.modify (m : Table) (i : Nat) (f : Nat → Entry → Entry) : Table :=
  let other := m.allocated - rowsAt m.slots i
  let slots := m.slots.modify i (f (rowLimit - other))
  ⟨slots, other + rowsAt slots i, m.clock⟩

def Entry.age (e : Entry) (i : Nat) : Entry :=
  if e.active then { e with active := false } else
  { e with rows := #[], recent := if i == capacity then e.recent else [] }

-- Under pressure, inspect one slot every eight insertions. Reclaim its
-- rows if no insertion or hit has used the slot since the last sweep.
def Table.sweep (m : Table) (current : Nat) : Table :=
  if m.allocated < rowLimit / 2 then m else
  let i := m.clock / historySize % (capacity + 1)
  let skip := m.clock % historySize != 0 || i == current || rowsAt m.slots i == 0
  let m := {m with clock := m.clock + 1}
  if skip then m else m.modify i fun _ e => e.age i

def insert (m : Table) (i id : Nat) (args : Array Value) (v : Value) (s := key id args) : Table :=
  let m := if m.slots.isEmpty then { slots := Array.replicate (capacity + 1) emptyEntry } else m
  let j := resultSlot m i id args s v
  (m.sweep j).modify j fun available e => e.update available j id args s v

end Lean.Kernel.VM.Memo
