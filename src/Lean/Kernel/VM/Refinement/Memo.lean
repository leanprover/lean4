/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Memo

/-! A hash selects a slot. Every hit has the exact function and arguments of a previous call. -/

namespace Lean.Kernel.VM.Memo

theorem same_eq {xs ys : Array Value} (h : same xs ys) : xs = ys := by
  simp only [same, withPtrEq, Bool.and_eq_true, Array.isEqv_iff_rel] at h
  obtain ⟨_,len,h⟩ := h
  exact Array.ext len fun i hi _ => (sameValue_eq ..).mp (h i hi)

abbrev Fact := Nat → Array Value → Value → Prop

def CallsValid (R : Fact) (xs : List Call) :=
  ∀ x ∈ xs, R x.id x.args x.value

def RowsValid (R : Fact) (rows : Array (List Call)) :=
  ∀ (i : Nat) row, rows[i]? = some row → CallsValid R row

def Entry.Valid (R : Fact) (e : Entry) :=
  (e.args.isEmpty = false → R e.id e.args e.value) ∧ CallsValid R e.recent ∧ RowsValid R e.rows

def Valid (R : Fact) (m : Table) :=
  ∀ (i : Nat) (e : Entry), m.slots[i]? = some e → e.Valid R

variable {R : Fact} {m : Table} {i id : Nat} {hsh : UInt64} {key : Key} {xs : Array Value} {v : Value}

theorem Valid.empty : Valid R {} := by simp [Valid]

theorem Entry.Valid.row {e : Entry} (h : e.Valid R) : CallsValid R (Memo.row e hsh) := by
  unfold Memo.row
  split
  · simp [CallsValid]
  · cases found : e.rows[rowIndex e.rows.size hsh]? with
    | none => simp [CallsValid]
    | some row => exact h.2.2 _ _ found

theorem Entry.Valid.findCall? {e : Entry} {x : Call} (h : e.Valid R)
    (found : Memo.findCall? e id xs hsh = some x) : R id xs x.value := by
  have check : (e.recent ++ Memo.row e hsh).find?
      (fun p => hsh == p.hash && id == p.id && same xs p.args) = some x := by
    rw [List.find?_append, Option.or_eq_orElse]
    exact found
  have eq := List.find?_some check
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  have hx : R x.id x.args x.value := by
    rcases List.mem_append.mp (List.mem_of_find?_eq_some check) with mem | mem
    · exact h.2.1 _ mem
    · exact h.row _ mem
  rw [eq.1.2, same_eq eq.2]
  exact hx

theorem Valid.lookup (hm : Valid R m) (h : Memo.lookup m i id xs hsh = some v) : R id xs v := by
  unfold Memo.lookup at h
  cases hi : m.slots[i]? with
  | none => simp [hi] at h
  | some e =>
    by_cases check : (!e.args.isEmpty) = true
    · simp only [hi, guard, check, ↓reduceIte, Option.bind, pure, bind] at h
      simp only [Bool.not_eq_true'] at check
      have valid := hm _ _ hi
      split at h
      · rename_i eq
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at eq
        rw [eq.1.2, same_eq eq.2]
        exact valid.1 check
      · cases found : findCall? e id xs hsh with
        | none => simp [found] at h
        | some x =>
          simp only [found, Option.some.injEq] at h
          rw [← h]
          exact valid.findCall? found
    · simp only [hi, bind, Option.bind, guard, check, Bool.false_eq_true, ↓reduceIte] at h
      cases h

theorem Valid.hit {j : Nat} (hm : Valid R m) (h : find? m i id xs key = some (j,v)) :
    R id xs v := by
  unfold find? at h
  split at h
  · rename_i _ hit
    cases h
    exact hm.lookup hit
  · dsimp only at h
    split at h
    · rename_i _ hit
      cases h
      split at hit
      · contradiction
      · exact hm.lookup hit
    · cases hit : Memo.lookup m capacity id xs key.hash <;> simp [hit] at h
      obtain ⟨_,rfl⟩ := h
      exact hm.lookup hit

theorem Entry.share_eq {e : Entry} {admit : Bool} : (e.share? id xs key v admit).getD xs = xs := by
  unfold Entry.share?
  split
  · rfl
  split
  · split <;> rfl
  split
  · rfl
  · dsimp only
    split
    · exact (same_eq (by assumption)).symm
    · rfl

theorem Entry.historyArgs_eq {e : Entry} : (e.historyArgs id xs key).1 = xs := by
  unfold Entry.historyArgs
  split
  · rfl
  · simp only [Array.fst_unzip]
    apply Array.ext
    · simp
    · intro j hj hj'
      simp only [Array.getElem_map, Array.getElem_mapIdx]
      split
      · rename_i eq
        exact ((sameValue_eq ..).mp (Bool.and_eq_true_iff.mp eq).2).symm
      · rfl

theorem Entry.Valid.recentCalls {e : Entry} {previous : Nat} (h : e.Valid R) :
    CallsValid R (e.recentCalls i id key v previous) := by
  intro x mem
  simp only [Entry.recentCalls] at mem
  split at mem
  · simp at mem
  next ne =>
    rcases List.mem_cons.mp (List.mem_of_mem_take mem) with rfl | tail
    · exact h.1 (by simp only [Bool.or_eq_true, not_or] at ne; simpa using ne.1)
    · exact h.2.1 _ tail

theorem Valid.modifySlots {allocated clock : Nat} (hm : Valid R m) (f : Entry → Entry)
    (ok : ∀ e, e.Valid R → (f e).Valid R) : Valid R ⟨m.slots.modify i f, allocated, clock⟩ := by
  intro j e h
  dsimp only at h
  rw [Array.getElem?_modify] at h
  split at h
  · obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok _ (hm _ _ found)
  · exact hm j e h

theorem Valid.touch (hm : Valid R m) : Valid R (touch m i) := by
  apply hm.modifySlots
  intro e he
  split <;> exact he

theorem RowsValid.splitRows {rows : Array (List Call)} (h : RowsValid R rows) :
    RowsValid R (Memo.splitRows rows) := by
  intro i row eq
  rw [Memo.splitRows, Array.getElem?_ofFn] at eq
  split at eq
  · cases eq
    intro x mem
    have old := (List.mem_filter.mp mem).1
    cases found : rows[i % rows.size]? with
    | none => simp [found] at old
    | some ys => exact h _ _ found _ (by simpa [found] using old)
  · contradiction

theorem RowsValid.update {available : Nat} {rows : Array (List Call)} {c : Call}
    (h : RowsValid R rows) (hc : R c.id c.args c.value) :
    RowsValid R (updateRows rows available c) := by
  unfold updateRows
  split
  · exact h
  let init := if rows.isEmpty then Array.replicate (min 4 available) [] else rows
  have start : RowsValid R init := by
    unfold init
    split
    · intro j row eq
      rw [Array.getElem?_replicate] at eq
      split at eq
      · cases eq; simp [CallsValid]
      · contradiction
    · exact h
  suffices ∀ rs, RowsValid R rs → RowsValid R (rs.modify (rowIndex rs.size c.hash)
      fun calls => c :: calls.take (prefixSize (historySize - 1) (rowBytes - c.bytes) calls)) by
    apply this
    unfold init at start
    generalize (if rows.isEmpty then Array.replicate (min 4 available) [] else rows) = rs at start ⊢
    split
    · exact start.splitRows
    · exact start
  intro rs hrs j row eq
  rw [Array.getElem?_modify] at eq
  split at eq
  · obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact hc
    · exact hrs _ _ found _ (List.mem_of_mem_take tail)
  · exact hrs _ _ eq

theorem RowsValid.seed {available : Nat} {rows : Array (List Call)} {calls : List Call}
    (h : RowsValid R rows) (hc : CallsValid R calls) :
    RowsValid R (seedRows available calls rows) := by
  unfold seedRows
  split
  · exact h
  refine List.foldlRecOn (motive := RowsValid R) _ _ h ?_
  intro acc ha c mem
  split
  · exact ha.update (c := {c with bytes := compactCost c.args c.value}) (hc c mem)
  · exact ha

theorem CallsValid.reset {calls : List Call} (h : CallsValid R calls) (b : Bool) :
    CallsValid R (if b then [] else calls) := by
  split
  · simp [CallsValid]
  · exact h

theorem Entry.inputs_eq {e : Entry} : (e.inputs i id xs key).1 = xs := by
  unfold Entry.inputs
  split
  · exact Entry.historyArgs_eq
  · rfl

theorem Entry.Valid.update {available : Nat} {e : Entry} (h : e.Valid R) (hv : R id xs v) :
    (e.update available i id xs key v).Valid R := by
  simp only [Entry.update]
  split
  · simp [Entry.Valid, CallsValid, RowsValid]
  · have saved (b : Bool) : R id ((e.share? id (e.inputs i id xs key).1 key v b).getD
        (e.inputs i id xs key).1) v := by
      rw [Entry.share_eq, Entry.inputs_eq]
      exact hv
    refine ⟨fun _ => saved _, h.recentCalls.reset _, ?_⟩
    dsimp only
    split
    · simp [RowsValid]
    · exact (h.2.2.seed h.recentCalls).update (c := ⟨id,_,v,_,key.hash⟩) (saved _)

theorem Valid.modify (hm : Valid R m) (f : Nat → Entry → Entry)
    (ok : ∀ n e, e.Valid R → (f n e).Valid R) : Valid R (m.modify i f) :=
  hm.modifySlots _ (ok _)

theorem Valid.sweep (hm : Valid R m) : Valid R (m.sweep i) := by
  unfold Table.sweep
  split
  · exact hm
  dsimp only
  split
  · exact hm
  apply Valid.modify (by exact hm)
  intro n e he
  unfold Entry.age
  split
  · exact he
  · refine ⟨he.1, ?_, by simp [RowsValid]⟩
    split
    · exact he.2.1
    · simp [CallsValid]

theorem Valid.replicate (n : Nat) : Valid R { slots := Array.replicate n emptyEntry } := by
  intro j e h
  dsimp only at h
  rw [Array.getElem?_replicate] at h
  split at h
  · cases h; simp [emptyEntry, Entry.Valid, CallsValid, RowsValid]
  · contradiction

theorem Valid.insert (hm : Valid R m) (hv : R id xs v) : Valid R (insert m i id xs v key) := by
  have init : Valid R (if m.slots.isEmpty then { slots := Array.replicate (capacity + 1) emptyEntry } else m) := by
    split
    · exact Valid.replicate _
    · exact hm
  exact init.sweep.modify _ fun _ _ h => h.update hv

end Lean.Kernel.VM.Memo
