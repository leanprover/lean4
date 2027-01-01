module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Heap
import all Lean.Compiler.LCNF.Basic

/-!
Further heap-level facts: protection, adding references to persistent objects, and reachability
under updates that keep children.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

theorem HeapOk.weaken
    {σ : Heap.State} {H H' M : List Addr} (hok : HeapOk S σ H) (h : H.Perm (H' ++ M))
    : HeapOk S σ H' :=
  (hok.perm h).of_append

theorem Heap.State.LiveFrom.mono
    {σ : Heap.State} {H H' : List Addr} {b : Addr} (h : σ.LiveFrom H b) (hH : ∀ a ∈ H, a ∈ H')
    : σ.LiveFrom H' b := by
  obtain ⟨r, hr, hreach⟩ := h
  exact ⟨r, hH r hr, hreach⟩

theorem Heap.State.Prot.of_mem
    {σ : Heap.State} {H : List Addr} {a : Addr} (ha : a ∈ H) (hs : (σ.heap a).isSome)
    : σ.Prot H a := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs
  exact .inr ⟨a, ha, .refl ho⟩

theorem Heap.State.Persistent.reaches
    {σ : Heap.State} {H : List Addr} {a b : Addr}
    (hok : HeapOk S σ H) (ha : σ.Persistent a) (hr : σ.Reaches (.ptr a) b)
    : σ.Persistent b :=
  hr.persistent hok.persistent (fun _ h => by cases h; exact ha)

theorem Heap.State.Persistent.ne_rc_pos
    {σ : Heap.State} {a : Addr} {o : Heap.Obj}
    (h : σ.Persistent a) (ho : σ.heap a = some o) (hrc : o.rc ≠ 0)
    : False := by
  obtain ⟨d, hd⟩ := h; rw [ho] at hd; cases hd; exact hrc rfl

theorem HeapOk.add_persistent'
    {σ : Heap.State} {H : List Addr} {a : Addr} (hok : HeapOk S σ H) (ha : σ.Persistent a)
    : HeapOk S σ (H ++ [a]) := by
  obtain ⟨d, hd⟩ := ha; exact hok.add_persistent hd

theorem HeapOk.add_persistents {σ : Heap.State} {H : List Addr}
    : ∀ {M : List Addr}, HeapOk S σ H → (∀ a ∈ M, σ.Persistent a) → HeapOk S σ (H ++ M)
  | [], hok, _ => by simpa using hok
  | a :: M, hok, hM => by
    have :=
      (hok.add_persistent' (hM a (by simp))).add_persistents (M := M)
        (fun b hb => hM b (by simp [hb]))
    simpa using this

/-- Reachability is kept by a step that keeps the children of every reachable object. -/
theorem Heap.State.Reaches.frame_children
    {σ σ' : Heap.State} {v : Heap.Val} {b : Addr} (h : σ.Reaches v b)
    (hk : ∀ a o,
      σ.Reaches v a → σ.heap a = some o
        → ∃ o', σ'.heap a = some o' ∧ o'.data.children = o.data.children)
    : σ'.Reaches v b := by
  induction h with
  | refl ho => obtain ⟨o', h', -⟩ := hk _ _ (.refl ho) ho; exact .refl h'
  | child ho hv hr ih =>
    obtain ⟨o', h', hd⟩ := hk _ _ (.refl ho) ho
    exact .child h' (hd ▸ hv) (ih fun a o' ha hb => hk a o' (.child ho hv ha) hb)

theorem Preserve.keeps
    {σ σ' : Heap.State} {H : List Addr} {a : Addr}
    (hok : HeapOk S σ H) (hp : Preserve σ σ' H) (ha : σ.Prot H a)
    : σ.Keeps σ' (.ptr a) := fun b o hr hb =>
  hp.2.2 b o hb (ha.reaches hok hr)

theorem Heap.State.Keeps.of_not_ptr {σ σ' : Heap.State} {v : Heap.Val} (hv : ∀ a, v ≠ .ptr a)
    : σ.Keeps σ' v := fun _ _ hr _ => by
  obtain ⟨x, rfl⟩ := hr.isPtr; exact absurd rfl (hv x)

theorem ValRep.of_not_ptr
    {σ σ' : Heap.State} {pv : Impure.Val} {v : Heap.Val} (h : ValRep σ pv v) (hv : ∀ a, v ≠ .ptr a)
    : ValRep σ' pv v :=
  h.frame (Heap.State.Keeps.of_not_ptr hv)

end Lean.Compiler.LCNF.Sem
