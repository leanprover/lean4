/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init.Data.Array.BasicAux
public import Init.Data.UInt.Basic
public import Init.Control.Except
public import Init.Data.Array.Basic
import Init.Data.String.Defs
import Init.Data.ToString.Macro
import Init.Data.Array.Lemmas

public section

namespace Lean
universe u v w w'

namespace PersistentHashMap

inductive Entry (α : Type u) (β : Type v) (σ : Type w) where
  | entry (key : α) (val : β) : Entry α β σ
  | ref   (node : σ) : Entry α β σ
  | null  : Entry α β σ

instance {α β σ} : Inhabited (Entry α β σ) := ⟨Entry.null⟩

inductive Node (α : Type u) (β : Type v) : Type (max u v) where
  | entries   (es : Array (Entry α β (Node α β))) : Node α β
  | collision (ks : Array α) (vs : Array β) (h : ks.size = vs.size) : Node α β
  | empty     : Node α β

@[inline] private def Node.isEmptyRoot : (@& Node α β) → Bool
  | .empty => true
  | _      => false

partial def Node.isEmpty : Node α β → Bool
  | .empty        => true
  | .collision .. => false
  | .entries es   => es.all fun
    | .entry .. => false
    | .ref n    => n.isEmpty
    | .null     => true

instance {α β} : Inhabited (Node α β) := ⟨.empty⟩

abbrev shift         : USize  := 5
abbrev branching     : USize  := USize.ofNat (2 ^ shift.toNat)
abbrev maxDepth      : USize  := 7
abbrev maxCollisions : Nat    := 4

def mkEmptyEntriesArray {α β} : Array (Entry α β (Node α β)) :=
  (Array.replicate PersistentHashMap.branching.toNat PersistentHashMap.Entry.null)

end PersistentHashMap

structure PersistentHashMap (α : Type u) (β : Type v) [BEq α] [Hashable α] where
  root : PersistentHashMap.Node α β := .empty

abbrev PHashMap (α : Type u) (β : Type v) [BEq α] [Hashable α] := PersistentHashMap α β

namespace PersistentHashMap

def empty [BEq α] [Hashable α] : PersistentHashMap α β := {}

def isEmpty {_ : BEq α} {_ : Hashable α} : PersistentHashMap α β → Bool
  | { root } => root.isEmpty

instance [BEq α] [Hashable α] : Inhabited (PersistentHashMap α β) := ⟨{}⟩

def mkEmptyEntries {α β} : Node α β :=
  Node.entries mkEmptyEntriesArray

abbrev mul2Shift (i : USize) (shift : USize) : USize := i.shiftLeft shift
abbrev div2Shift (i : USize) (shift : USize) : USize := i.shiftRight shift
abbrev mod2Shift (i : USize) (shift : USize) : USize := USize.land i ((USize.shiftLeft 1 shift) - 1)

inductive IsCollisionNode : Node α β → Prop where
  | mk (keys : Array α) (vals : Array β) (h : keys.size = vals.size) : IsCollisionNode (Node.collision keys vals h)

abbrev CollisionNode (α β) := { n : Node α β // IsCollisionNode n }

inductive IsEntriesNode : Node α β → Prop where
  | mk (entries : Array (Entry α β (Node α β))) : IsEntriesNode (Node.entries entries)

abbrev EntriesNode (α β) := { n : Node α β // IsEntriesNode n }

private theorem size_set {ks : Array α} {vs : Array β} (h : ks.size = vs.size) (i : Fin ks.size) (j : Fin vs.size) (k : α) (v : β)
                           : (ks.set i k).size = (vs.set j v).size := by
  simp [h]

private theorem size_push {ks : Array α} {vs : Array β} (h : ks.size = vs.size) (k : α) (v : β) : (ks.push k).size = (vs.push v).size := by
  simp [h]

partial def insertAtCollisionNodeAux [BEq α] : CollisionNode α β → Nat → α → β → CollisionNode α β
  | n@⟨Node.collision keys vals heq, _⟩, i, k, v =>
    if h : i < keys.size then
      let k' := keys[i];
      if k == k' then
         let j : Fin vals.size := ⟨i, by rw [←heq]; assumption⟩
         ⟨Node.collision (keys.set i k) (vals.set j v) (size_set heq ⟨i, h⟩ j k v), IsCollisionNode.mk _ _ _⟩
      else insertAtCollisionNodeAux n (i+1) k v
    else
      ⟨Node.collision (keys.push k) (vals.push v) (size_push heq k v), IsCollisionNode.mk _ _ _⟩
  | ⟨Node.entries _, h⟩, _, _, _ => nomatch h
  | ⟨Node.empty, h⟩, _, _, _ => nomatch h

def insertAtCollisionNode [BEq α] : CollisionNode α β → α → β → CollisionNode α β :=
  fun n k v => insertAtCollisionNodeAux n 0 k v

def getCollisionNodeSize : CollisionNode α β → Nat
  | ⟨Node.collision keys _ _, _⟩ => keys.size
  | ⟨Node.entries _, h⟩          => nomatch h
  | ⟨Node.empty, h⟩              => nomatch h

def mkCollisionNode (k₁ : α) (v₁ : β) (k₂ : α) (v₂ : β) : Node α β :=
  let ks : Array α := Array.mkEmpty maxCollisions
  let ks := (ks.push k₁).push k₂
  let vs : Array β := Array.mkEmpty maxCollisions
  let vs := (vs.push v₁).push v₂
  Node.collision ks vs rfl

partial def insertAux [BEq α] [Hashable α] : Node α β → USize → USize → α → β → Node α β
  | Node.empty, h, _, k, v =>
    let j := (mod2Shift h shift).toNat
    Node.entries (mkEmptyEntriesArray.set! j (Entry.entry k v))
  | Node.collision keys vals heq, _, depth, k, v =>
    let newNode := insertAtCollisionNode ⟨Node.collision keys vals heq, IsCollisionNode.mk _ _ _⟩ k v
    if depth >= maxDepth || getCollisionNodeSize newNode < maxCollisions then newNode.val
    else match newNode with
      | ⟨Node.entries _, h⟩ => nomatch h
      | ⟨Node.empty, h⟩ => nomatch h
      | ⟨Node.collision keys vals heq, _⟩ =>
        let rec traverse (i : Nat) (entries : Node α β) : Node α β :=
          if h : i < keys.size then
            let k := keys[i]
            have : i < vals.size := heq ▸ h
            let v := vals[i]
            let h := hash k |>.toUSize
            let h := div2Shift h (shift * (depth - 1))
            traverse (i+1) (insertAux entries h depth k v)
          else
            entries
        traverse 0 mkEmptyEntries
  | Node.entries entries, h, depth, k, v =>
    let j     := (mod2Shift h shift).toNat
    Node.entries $ entries.modify j fun entry =>
      match entry with
      | Entry.null        => Entry.entry k v
      | Entry.ref node    => Entry.ref $ insertAux node (div2Shift h shift) (depth+1) k v
      | Entry.entry k' v' =>
        if k == k' then Entry.entry k v
        else Entry.ref $ mkCollisionNode k' v' k v

def insert {_ : BEq α} {_ : Hashable α} : PersistentHashMap α β → α → β → PersistentHashMap α β
  | { root }, k, v => { root := insertAux root (hash k |>.toUSize) 1 k v }

@[inline] private partial def lookupCollision [BEq α] (keys : Array α) (vals : Array β)
    (heq : keys.size = vals.size) (start : Nat) (k : α) (miss : γ) (hit : α → β → γ) : γ :=
  let rec @[specialize] go (i : USize) : γ :=
    if h : i < keys.usize then
      have hi : i.toNat < keys.size := Nat.lt_of_lt_of_le h (Nat.mod_le ..)
      let key := keys.uget i hi
      if k == key then hit key (vals.uget i (heq ▸ hi)) else go (i + 1)
    else miss
  -- An oversized starting index must not wrap around to a valid slot.
  let i := start.toUSize
  if i.toNat == start then go i else miss

@[inline] def findAtAux [BEq α] (keys : Array α) (vals : Array β)
    (heq : keys.size = vals.size) (i : Nat) (k : α) : Option β :=
  lookupCollision keys vals heq i k none fun _ v => some v

partial def findAux [BEq α] : @&Node α β → USize → α → Option β
  | Node.empty, _, _ => none
  | Node.entries entries, h, k =>
    let j     := (mod2Shift h shift).toNat
    match entries[j]! with
    | Entry.null       => none
    | Entry.ref node   => findAux node (div2Shift h shift) k
    | Entry.entry k' v => if k == k' then some v else none
  | Node.collision keys vals heq, _, k => findAtAux keys vals heq 0 k

def find? {_ : BEq α} {_ : Hashable α} (m : @&PersistentHashMap α β) (k : α) : Option β :=
  if m.root.isEmptyRoot then none else findAux m.root (hash k |>.toUSize) k

instance {_ : BEq α} {_ : Hashable α} : GetElem (PersistentHashMap α β) α (Option β) fun _ _ => True where
  getElem m i _ := m.find? i

@[inline] def findD {_ : BEq α} {_ : Hashable α} (m : PersistentHashMap α β) (a : α) (b₀ : β) : β :=
  (m.find? a).getD b₀

@[inline] def find! {_ : BEq α} {_ : Hashable α} [Inhabited β] (m : PersistentHashMap α β) (a : α) : β :=
  match m.find? a with
  | some b => b
  | none   => panic! "key is not in the map"

@[inline] def findEntryAtAux [BEq α] (keys : Array α) (vals : Array β)
    (heq : keys.size = vals.size) (i : Nat) (k : α) : Option (α × β) :=
  lookupCollision keys vals heq i k none fun k v => some (k, v)

partial def findEntryAux [BEq α] : @&Node α β → USize → α → Option (α × β)
  | Node.empty, _, _ => none
  | Node.entries entries, h, k =>
    let j     := (mod2Shift h shift).toNat
    match entries[j]! with
    | Entry.null       => none
    | Entry.ref node   => findEntryAux node (div2Shift h shift) k
    | Entry.entry k' v => if k == k' then some (k', v) else none
  | Node.collision keys vals heq, _, k => findEntryAtAux keys vals heq 0 k

def findEntry? {_ : BEq α} {_ : Hashable α} (m : @&PersistentHashMap α β) (k : α) : Option (α × β) :=
  if m.root.isEmptyRoot then none else findEntryAux m.root (hash k |>.toUSize) k

@[inline] def findKeyDAtAux [BEq α] (keys : Array α) (vals : Array β)
    (heq : keys.size = vals.size) (i : Nat) (k : α) (k₀ : α) : α :=
  lookupCollision keys vals heq i k k₀ fun k _ => k

partial def findKeyDAux [BEq α] : Node α β → USize → α → α → α
  | .empty, _, _, k₀ => k₀
  | .entries entries, h, k, k₀ =>
    let j     := (mod2Shift h shift).toNat
    match entries[j]! with
    | .null       => k₀
    | .ref node   => findKeyDAux node (div2Shift h shift) k k₀
    | .entry k' _ => if k == k' then k' else k₀
  | .collision keys vals heq, _, k, k₀ => findKeyDAtAux keys vals heq 0 k k₀

/--
A more efficient `m.findEntry? a |>.map (·.1) |>.getD a₀`
-/
@[inline] def findKeyD {_ : BEq α} {_ : Hashable α} (m : PersistentHashMap α β) (a : α) (a₀ : α) : α :=
  if m.root.isEmptyRoot then a₀ else findKeyDAux m.root (hash a |>.toUSize) a a₀

@[inline] def containsAtAux [BEq α] (keys : Array α) (vals : Array β)
    (heq : keys.size = vals.size) (i : Nat) (k : α) : Bool :=
  lookupCollision keys vals heq i k false fun _ _ => true

partial def containsAux [BEq α] : Node α β → USize → α → Bool
  | Node.empty, _, _ => false
  | Node.entries entries, h, k =>
    let j     := (mod2Shift h shift).toNat
    match entries[j]! with
    | Entry.null       => false
    | Entry.ref node   => containsAux node (div2Shift h shift) k
    | Entry.entry k' _ => k == k'
  | Node.collision keys vals heq, _, k => containsAtAux keys vals heq 0 k

def contains [BEq α] [Hashable α] (m : PersistentHashMap α β) (k : α) : Bool :=
  if m.root.isEmptyRoot then false else containsAux m.root (hash k |>.toUSize) k

partial def isUnaryEntries (a : Array (Entry α β (Node α β))) (i : Nat) (acc : Option (α × β)) : Option (α × β) :=
  if h : i < a.size then
    match a[i] with
    | Entry.null      => isUnaryEntries a (i+1) acc
    | Entry.ref _     => none
    | Entry.entry k v =>
      match acc with
      | none   => isUnaryEntries a (i+1) (some (k, v))
      | some _ => none
  else acc

def isUnaryNode : Node α β → Option (α × β)
  | Node.empty                   => none
  | Node.entries entries         => isUnaryEntries entries 0 none
  | Node.collision keys vals heq =>
    if h : 1 = keys.size then
      have : 0 < keys.size := by rw [←h]; decide
      have : 0 < vals.size := by rw [←heq]; assumption
      some (keys[0], vals[0])
    else
      none

partial def eraseAux [BEq α] : Node α β → USize → α → Node α β
  | Node.empty, _, _ => Node.empty
  | n@(Node.collision keys vals heq), _, k =>
    match keys.finIdxOf? k with
    | some idx =>
      let keys' := keys.eraseIdx idx
      have keq := keys.size_eraseIdx idx _
      let vals' := vals.eraseIdx (Eq.ndrec idx heq)
      have veq := vals.size_eraseIdx (Eq.ndrec idx heq) _
      have : keys.size - 1 = vals.size - 1 := by rw [heq]
      Node.collision keys' vals' (keq.trans (this.trans veq.symm))
    | none     => n
  | n@(Node.entries entries), h, k =>
    let j       := (mod2Shift h shift).toNat
    let entry   := entries[j]!
    match entry with
    | Entry.null       => n
    | Entry.entry k' _ =>
      if k == k' then Node.entries (entries.set! j Entry.null) else n
    | Entry.ref node   =>
      let entries := entries.set! j Entry.null
      let newNode := eraseAux node (div2Shift h shift) k
      match isUnaryNode newNode with
      | none        => Node.entries (entries.set! j (Entry.ref newNode))
      | some (k, v) => Node.entries (entries.set! j (Entry.entry k v))

def erase {_ : BEq α} {_ : Hashable α} (m : PersistentHashMap α β) (k : α) : PersistentHashMap α β :=
  if m.root.isEmptyRoot then m
  else
    let h := hash k |>.toUSize
    { root := eraseAux m.root h k }

@[specialize]
partial def alterAux [BEq α] [Hashable α] (f : Option β → Option β) : Node α β → USize →
    USize → α → Node α β
  | Node.empty, h, _, k =>
    match f none with
    | none   => Node.empty
    | some v =>
      let j := (mod2Shift h shift).toNat
      Node.entries (mkEmptyEntriesArray.set! j (Entry.entry k v))
  | n@(Node.collision keys vals heq), h, d, k =>
    match keys.finIdxOf? k with
    | some idx =>
      have : idx < vals.size := heq ▸ idx.isLt
      let v' := vals[idx]
      /-
      This could also be done with more `unsafe` to avoid erase then push but is hopefully not the
      bottleneck.
      -/
      let keys := keys.eraseIdx idx
      let vals := vals.eraseIdx idx
      match f (some v') with
      | some v =>
        let keys := keys.push k
        let vals := vals.push v
        Node.collision keys vals (by simp +zetaDelta [heq])
      | none   =>
        Node.collision keys vals (by simp +zetaDelta [heq])
    | none     =>
      match f none with
      | some v => insertAux n h d k v
      | none   => n
  | Node.entries entries, h, d, k =>
    let j     := (mod2Shift h shift).toNat
    Node.entries <| entries.modify j fun
      | Entry.null        =>
        match f none with
        | some v => Entry.entry k v
        | none   => Entry.null
      | Entry.entry k' v' =>
        if k == k' then
          match f (some v') with
          | some v => Entry.entry k v
          | none   => Entry.null
        else
          match f none with
          | some v => Entry.ref <| mkCollisionNode k' v' k v
          | none => Entry.entry k' v'
      | Entry.ref node    =>
        let newNode := alterAux f node (div2Shift h shift) (d + 1) k
        match isUnaryNode newNode with
        | none        => Entry.ref newNode
        | some (k, v) => Entry.entry k v

@[inline]
def alter {_ : BEq α} {_ : Hashable α} (m : PersistentHashMap α β) (k : α)
    (f : Option β → Option β) : PersistentHashMap α β :=
  if m.root.isEmptyRoot then
    match f none with
    | none   => m
    | some v =>
      let j := (mod2Shift (hash k |>.toUSize) shift).toNat
      { root := .entries (mkEmptyEntriesArray.set! j (.entry k v)) }
  else
    let h := hash k |>.toUSize
    { root := alterAux f m.root h 1 k }

section
variable {m : Type w → Type w'} [Monad m]
variable {σ : Type w}

partial def foldlMAux (f : σ → α → β → m σ) : Node α β → σ → m σ
  | Node.empty, acc => pure acc
  | Node.collision keys vals heq, acc =>
    let rec traverse (i : Nat) (acc : σ) : m σ := do
      if h : i < keys.size then
        let k := keys[i]
        have : i < vals.size := heq ▸ h
        let v := vals[i]
        traverse (i+1) (← f acc k v)
      else
        pure acc
    traverse 0 acc
  | Node.entries entries, acc => entries.foldlM (fun acc entry =>
    match entry with
    | Entry.null      => pure acc
    | Entry.entry k v => f acc k v
    | Entry.ref node  => foldlMAux f node acc)
    acc

def foldlM {_ : BEq α} {_ : Hashable α} (map : PersistentHashMap α β) (f : σ → α → β → m σ) (init : σ) : m σ :=
  foldlMAux f map.root init

def forM {_ : BEq α} {_ : Hashable α} (map : PersistentHashMap α β) (f : α → β → m PUnit) : m PUnit :=
  map.foldlM (fun _ => f) ⟨⟩

def foldl {_ : BEq α} {_ : Hashable α} (map : PersistentHashMap α β) (f : σ → α → β → σ) (init : σ) : σ :=
  Id.run <| map.foldlM (pure <| f · · ·) init

/--
Implementation of `foldlNewEntries`. `insert` copies only the nodes on the path from the root to the
modified slot and shares all other nodes and entries with the original map, so the entries of `new`
whose keys are not in `old` all lie in the parts of `new` not physically shared with `old`. The walk
skips shared nodes and entries by pointer equality and filters the rest with `old.contains`, since a
rebuilt node may also contain keys of `old`. It visits the remaining entries in the same order as
`foldl`, so it agrees with the reference implementation, and costs the number of insertions rather
than the size of the map when `new` was derived from `old` by insertions. Without such sharing it
degrades to a full traversal of `new`. In-place updates of unshared nodes cannot break this: a node
updated in place was not reachable from any other map, so it is not reachable from `old`.
-/
private unsafe def foldlNewEntriesUnsafe {_ : BEq α} {_ : Hashable α} (f : σ → α → β → σ)
    (new old : PersistentHashMap α β) (init : σ) : σ :=
  go new.root old.root init
where
  visit (acc : σ) (k : α) (v : β) : σ :=
    if old.contains k then acc else f acc k v
  goCollision (ks : Array α) (vs : Array β) (h : ks.size = vs.size) (i : Nat) (acc : σ) : σ :=
    if hi : i < ks.size then
      goCollision ks vs h (i + 1) (visit acc ks[i] (vs[i]'(h ▸ hi)))
    else
      acc
  goAll : Node α β → σ → σ
    | .empty, acc => acc
    | .collision ks vs h, acc => goCollision ks vs h 0 acc
    | .entries es, acc => es.foldl (init := acc) fun acc e => match e with
      | .null => acc
      | .entry k v => visit acc k v
      | .ref n => goAll n acc
  goEntries (nes oes : Array (Entry α β (Node α β))) (i : Nat) (acc : σ) : σ :=
    if hi : i < nes.size then
      let ne := nes[i]
      let oe := if h : i < oes.size then oes[i] else .null
      let acc :=
        if ptrEq ne oe then acc
        else match ne with
          | .null => acc
          | .entry k v => visit acc k v
          | .ref n => match oe with
            | .ref o => go n o acc
            | _ => goAll n acc
      goEntries nes oes (i + 1) acc
    else
      acc
  go (new old : Node α β) (acc : σ) : σ :=
    if ptrEq new old then acc
    else match new, old with
      | .empty, _ => acc
      | .entries nes, .entries oes => goEntries nes oes 0 acc
      | _, _ => goAll new acc

/--
Folds `f` over the entries of `new` whose keys are not in `old`, in the order of `foldl`. If `new`
was derived from `old` by insertions, the cost is proportional to the number of insertions rather
than to the size of `new`.
-/
@[implemented_by foldlNewEntriesUnsafe]
def foldlNewEntries {_ : BEq α} {_ : Hashable α} (f : σ → α → β → σ)
    (new old : PersistentHashMap α β) (init : σ) : σ :=
  new.foldl (init := init) fun acc k v => if old.contains k then acc else f acc k v

protected def forIn {_ : BEq α} {_ : Hashable α} [Monad m]
    (map : @&PersistentHashMap α β) (init : σ) (f : α × β → σ → m (ForInStep σ)) : m σ := do
  let intoError : ForInStep σ → Except σ σ
  | .done s => .error s
  | .yield s => .ok s
  let result ← foldlM (m := ExceptT σ m) map (init := init) fun s a b =>
    (intoError <$> f (a, b) s : m _)
  match result with
  | .ok s | .error s => pure s

instance {_ : BEq α} {_ : Hashable α} [Monad m] : ForIn m (PersistentHashMap α β) (α × β) where
  forIn := PersistentHashMap.forIn

end

partial def mapMAux {α : Type u} {β : Type v} {σ : Type u} {m : Type u → Type w} [Monad m] (f : β → m σ) (n : Node α β) : m (Node α σ) := do
  match n with
  | .empty => return .empty
  | .collision keys vals heq =>
    let ⟨vals', h⟩ ← vals.mapM' f
    return .collision keys vals' (h ▸ heq)
  | .entries entries =>
    let entries' ← entries.mapM fun
      | .null      => return .null
      | .entry k v => return .entry k (← f v)
      | .ref node  => return .ref (← mapMAux f node)
    return .entries entries'

def mapM {α : Type u} {β : Type v} {σ : Type u} {m : Type u → Type w} [Monad m] {_ : BEq α} {_ : Hashable α} (pm : PersistentHashMap α β) (f : β → m σ) : m (PersistentHashMap α σ) := do
  let root ← mapMAux f pm.root
  return { root }

def map {α : Type u} {β : Type v} {σ : Type u} {_ : BEq α} {_ : Hashable α} (pm : PersistentHashMap α β) (f : β → σ) : PersistentHashMap α σ :=
  Id.run <| pm.mapM (pure <| f ·)

def toList {_ : BEq α} {_ : Hashable α} (m : PersistentHashMap α β) : List (α × β) :=
  m.foldl (init := []) fun ps k v => (k, v) :: ps

def toArray {_ : BEq α} {_ : Hashable α} (m : PersistentHashMap α β) : Array (α × β) :=
  m.foldl (init := #[]) fun ps k v => ps.push (k, v)

structure Stats where
  numNodes      : Nat := 0
  numNull       : Nat := 0
  numCollisions : Nat := 0
  maxDepth      : Nat := 0

partial def collectStats : Node α β → Stats → Nat → Stats
  | Node.empty, stats, _ => stats
  | Node.collision keys _ _, stats, depth =>
    { stats with
      numNodes      := stats.numNodes + 1,
      numCollisions := stats.numCollisions + keys.size - 1,
      maxDepth      := Nat.max stats.maxDepth depth }
  | Node.entries entries, stats, depth =>
    let stats :=
      { stats with
        numNodes      := stats.numNodes + 1,
        maxDepth      := Nat.max stats.maxDepth depth }
    entries.foldl (fun stats entry =>
      match entry with
      | Entry.null      => { stats with numNull := stats.numNull + 1 }
      | Entry.ref node  => collectStats node stats (depth + 1)
      | Entry.entry _ _ => stats)
      stats

def stats {_ : BEq α} {_ : Hashable α} (m : PersistentHashMap α β) : Stats :=
  collectStats m.root {} 1

def Stats.toString (s : Stats) : String :=
  s!"\{ nodes := {s.numNodes}, null := {s.numNull}, collisions := {s.numCollisions}, depth := {s.maxDepth}}"

instance : ToString Stats := ⟨Stats.toString⟩
