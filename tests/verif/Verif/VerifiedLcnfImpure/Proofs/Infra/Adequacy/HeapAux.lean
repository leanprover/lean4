module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs

/-!
Heap updates, reachability, the decomposition of `Heap.State.liveRefs`, and how `lean_dec_ref`
changes the heap outside of what it frees.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Heap

/-! ## Heap updates -/

namespace Heap.State

@[simp]
theorem set_heap (σ : State) (a : Addr) (o : Obj) (b : Addr)
    : (σ.set a o).heap b = if b = a then some o else σ.heap b :=
  rfl

@[simp]
theorem free_heap (σ : State) (a b : Addr) : (σ.free a).heap b = if b = a then none else σ.heap b :=
  rfl

theorem ext_heap {σ σ' : State} (h : ∀ b, σ.heap b = σ'.heap b) (hg : σ.globals = σ'.globals)
    : σ = σ' := by
  cases σ; cases σ'; cases hg; cases funext h; rfl

theorem set_set (σ : State) (a : Addr) (o o' : Obj) : (σ.set a o).set a o' = σ.set a o' :=
  ext_heap (fun b => by simp only [set_heap]; split <;> rfl) rfl

theorem set_self {σ : State} {a : Addr} {o : Obj} (h : σ.heap a = some o) : σ.set a o = σ :=
  ext_heap (fun b => by simp only [set_heap]; split <;> simp_all) rfl

theorem set_comm (σ : State) {a b : Addr} (h : a ≠ b) (o o' : Obj)
    : (σ.set a o).set b o' = (σ.set b o').set a o :=
  ext_heap (fun c => by simp only [set_heap]; split <;> split <;> simp_all) rfl

theorem set_free_comm (σ : State) {a b : Addr} (h : a ≠ b) (o : Obj)
    : (σ.free b).set a o = (σ.set a o).free b :=
  ext_heap (fun c => by simp only [set_heap, free_heap]; split <;> split <;> simp_all) rfl

theorem isSome_set {σ : State} {b : Addr} (h : (σ.heap b).isSome) (a : Addr) (o : Obj)
    : ((σ.set a o).heap b).isSome := by
  simp only [set_heap]; split <;> simp [h]

theorem Dom.set {σ : State} {D : List Addr} (hD : σ.Dom D) (a : Addr) (o : Obj)
    : (σ.set a o).Dom (if a ∈ D then D else a :: D) := by
  split
  · exact ⟨hD.1, fun b => by have := hD.2 b; by_cases b = a <;> simp_all⟩
  · exact ⟨List.nodup_cons.2 ⟨‹_›, hD.1⟩, fun b => by have := hD.2 b; by_cases b = a <;> simp_all⟩

theorem Dom.free {σ : State} {D : List Addr} (hD : σ.Dom D) (a : Addr)
    : (σ.free a).Dom (D.erase a) :=
  ⟨hD.1.erase a, fun b => by rw [hD.1.mem_erase_iff, hD.2 b]; by_cases b = a <;> simp_all⟩

end Heap.State

/-! ## Counting references -/

theorem Heap.Val.mem_flatMap_addrs {vs : List Val} {b : Addr}
    : b ∈ vs.flatMap Val.addrs ↔ .ptr b ∈ vs := by
  constructor
  · simp only [List.mem_flatMap]
    rintro ⟨v, hv, hb⟩
    cases v <;> simp_all [Val.addrs]
  · intro h; exact List.mem_flatMap.2 ⟨_, h, by simp [Val.addrs]⟩

theorem Heap.Val.count_flatMap_addrs (vs : List Val) (b : Addr)
    : (vs.flatMap Val.addrs).count b = vs.countP (·.isPtrTo b) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.countP_cons]
    cases v <;> simp [Val.addrs, Val.isPtrTo, List.count_singleton] <;> omega

/-! ## Reachability -/

namespace Heap.State.Reaches

variable {σ : State}

theorem isPtr {v : Val} {a : Addr} (h : σ.Reaches v a) : ∃ x, v = .ptr x := by
  cases h <;> exact ⟨_, rfl⟩

theorem trans {v : Val} {a b : Addr} (h₁ : σ.Reaches v a) (h₂ : σ.Reaches (.ptr a) b)
    : σ.Reaches v b := by
  induction h₁ with
  | refl _ => exact h₂
  | child ho hv _ ih => exact .child ho hv (ih h₂)

theorem alloc {v : Val} {a : Addr} (h : σ.Reaches v a) : ∃ x o, v = .ptr x ∧ σ.heap x = some o := by
  cases h <;> exact ⟨_, _, rfl, ‹_›⟩

theorem target {v : Val} {a : Addr} (h : σ.Reaches v a) : (σ.heap a).isSome := by
  induction h with
  | refl ho => simp [ho]
  | child _ _ _ ih => exact ih

/-- The last edge of a path. -/
theorem last' {v : Val} {a : Addr} (h : σ.Reaches v a)
    : v = .ptr a ∨ ∃ b o, σ.Reaches v b ∧ σ.heap b = some o ∧ .ptr a ∈ o.data.children := by
  induction h with
  | refl _ => exact .inl rfl
  | child ho hv hr ih =>
    rcases ih with rfl | ⟨b, o, hb, hob, hc⟩
    · exact .inr ⟨_, _, .refl ho, ho, hv⟩
    · exact .inr ⟨b, o, .child ho hv hb, hob, hc⟩

/-- Objects reachable from persistent objects are persistent. -/
theorem persistent
    {v : Val} {b : Addr}
    (hp : ∀ a o b, σ.heap a = some o → o.rc = 0 → Val.ptr b ∈ o.data.children → σ.Persistent b)
    (h : σ.Reaches v b) (hv : ∀ a, v = .ptr a → σ.Persistent a)
    : σ.Persistent b := by
  induction h with
  | refl _ => exact hv _ rfl
  | child ho hc hr ih =>
    obtain ⟨d, hd⟩ := hv _ rfl
    rw [ho] at hd
    cases hd
    obtain ⟨x, rfl⟩ := hr.isPtr
    exact ih fun a ha => by cases ha; exact hp _ _ _ ho rfl hc

end Heap.State.Reaches

/-- Every object reachable from `v` in `σ` exists in `σ'` with the same data. -/
def Heap.State.Keeps (σ σ' : Heap.State) (v : Val) : Prop :=
  ∀ a o, σ.Reaches v a → σ.heap a = some o → ∃ o', σ'.heap a = some o' ∧ o'.data = o.data

theorem Heap.State.Keeps.child
    {σ σ' : Heap.State} {a : Addr} {o : Obj} {v : Val}
    (hk : σ.Keeps σ' (.ptr a)) (ho : σ.heap a = some o) (hv : v ∈ o.data.children)
    : σ.Keeps σ' v := fun b o' hr hb =>
  hk b o' (.child ho hv hr) hb

theorem Heap.State.Reaches.frame
    {σ σ' : Heap.State} {v : Val} {b : Addr} (h : σ.Reaches v b) (hk : σ.Keeps σ' v)
    : σ'.Reaches v b := by
  induction h with
  | refl ho => obtain ⟨o', h', -⟩ := hk _ _ (.refl ho) ho; exact .refl h'
  | child ho hv _ ih =>
    obtain ⟨o', h', hd⟩ := hk _ _ (.refl ho) ho
    exact .child h' (hd ▸ hv) (ih (hk.child ho hv))

/-- Paths only use pointer children, so more pointer children give more paths. -/
theorem Heap.State.Reaches.mono
    {σ σ' : Heap.State} {v : Val} {b : Addr} (h : σ.Reaches v b)
    (hk : ∀ x o,
      σ.heap x = some o
        → ∃ o',
          σ'.heap x = some o' ∧ ∀ c, Val.ptr c ∈ o.data.children → Val.ptr c ∈ o'.data.children)
    : σ'.Reaches v b := by
  induction h with
  | refl ho => obtain ⟨o', h', -⟩ := hk _ _ ho; exact .refl h'
  | child ho hv hr ih =>
    obtain ⟨o', h', hc⟩ := hk _ _ ho
    obtain ⟨x, rfl⟩ := hr.isPtr
    exact .child h' (hc x hv) ih

theorem Heap.State.Reaches.of_set
    {σ : Heap.State} {a : Addr} {o : Obj} {v : Val} {b : Addr} (h : (σ.set a o).Reaches v b)
    : b = a ∨ σ.Reaches v b ∨ ∃ w ∈ o.data.children, σ.Reaches w b := by
  induction h with
  | @refl x _ hx =>
    by_cases hxa : x = a
    · exact .inl hxa
    · simp only [State.set_heap, hxa, ↓ reduceIte] at hx; exact .inr (.inl (.refl hx))
  | @child x ox w _ hx hw _ ih =>
    rcases ih with h | h | h
    · exact .inl h
    · by_cases hxa : x = a
      · grind [State.set_heap, Option.some.injEq]
      · simp only [State.set_heap, hxa, ↓ reduceIte] at hx; exact .inr (.inl (.child hx hw h))
    · exact .inr (.inr h)

theorem Heap.State.Reaches.of_set_sub
    {σ : Heap.State} {a : Addr} {o₀ o : Obj} {v : Val} {b : Addr}
    (h : (σ.set a o).Reaches v b) (ha : σ.heap a = some o₀)
    (hch : ∀ c, Val.ptr c ∈ o.data.children → Val.ptr c ∈ o₀.data.children)
    : σ.Reaches v b :=
  h.mono fun x o' hx => by grind [State.set_heap]

theorem Heap.State.LiveFrom.of_mem
    {σ : Heap.State} {H : List Addr} {a : Addr} {o : Obj} (h : a ∈ H) (ha : σ.heap a = some o)
    : σ.LiveFrom H a :=
  ⟨a, h, .refl ha⟩

theorem Heap.State.Persistent.rc
    {σ : Heap.State} {a : Addr} {o : Obj} (h : σ.Persistent a) (ha : σ.heap a = some o)
    : o.rc = 0 := by
  obtain ⟨d, hd⟩ := h; rw [ha] at hd; cases hd; rfl

theorem Heap.State.Prot.isSome {σ : Heap.State} {R : List Addr} {a : Addr} (h : σ.Prot R a)
    : (σ.heap a).isSome := by
  rcases h with ⟨d, hd⟩ | ⟨r, -, hr⟩
  · simp [hd]
  · exact hr.target

theorem Heap.State.Reaches.of_free
    {σ : Heap.State} {a : Addr} {v : Val} {b : Addr} (h : (σ.free a).Reaches v b)
    : σ.Reaches v b :=
  h.mono fun x o hx =>
    ⟨o, by simp only [State.free_heap] at hx; split at hx <;> simp_all, fun _ h => h⟩

/-! ## Live references -/

open Classical in
/-- The references to `a` from the object at `b`, if it is live and not persistent. -/
noncomputable def Heap.State.liveTerm (σ : Heap.State) (H : List Addr) (a b : Addr) : Nat :=
  match σ.heap b with
  | some o => if o.rc = 0 ∨ ¬ σ.LiveFrom H b then 0 else o.data.children.countP (·.isPtrTo a)
  | none => 0

theorem List.sum_map_le_sum_map {α : Type _} {L : List α} {f g : α → Nat} (h : ∀ x ∈ L, f x ≤ g x)
    : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    omega

namespace Heap.State

theorem liveRefs_eq (σ : State) (H D : List Addr) (a : Addr)
    : σ.liveRefs H D a = (D.map (σ.liveTerm H a)).sum :=
  rfl

theorem liveTerm_none {σ : State} {H : List Addr} {a b : Addr} (h : σ.heap b = none)
    : σ.liveTerm H a b = 0 := by
  simp [liveTerm, h]

theorem liveTerm_of_live
    {σ : State} {H : List Addr} {b : Addr} {o : Obj}
    (h : σ.heap b = some o) (hrc : 0 < o.rc) (hl : σ.LiveFrom H b)
    (a : Addr)
    : σ.liveTerm H a b = (o.data.children.flatMap Val.addrs).count a := by
  simp [liveTerm, h, Nat.pos_iff_ne_zero.1 hrc, hl, Val.count_flatMap_addrs]

theorem liveTerm_le
    {σ : State} {H : List Addr} {b : Addr} {o : Obj} (h : σ.heap b = some o) (a : Addr)
    : σ.liveTerm H a b ≤ (o.data.children.flatMap Val.addrs).count a := by
  simp only [liveTerm, h, Val.count_flatMap_addrs]; split <;> omega

theorem liveTerm_le_of
    {σ σ' : State} {H H' : List Addr} {b : Addr} (hb : σ'.heap b = σ.heap b)
    (hl : ∀ o, σ.heap b = some o → 0 < o.rc → σ'.LiveFrom H' b → σ.LiveFrom H b)
    (a : Addr)
    : σ'.liveTerm H' a b ≤ σ.liveTerm H a b := by
  simp only [liveTerm, hb]
  split
  · grind
  · exact Nat.le_refl _

theorem liveRefs_mono
    {σ : State} {H H' D : List Addr}
    (hl : ∀ x o, σ.heap x = some o → 0 < o.rc → σ.LiveFrom H' x → σ.LiveFrom H x)
    (a : Addr)
    : σ.liveRefs H' D a ≤ σ.liveRefs H D a :=
  List.sum_map_le_sum_map fun x _ => liveTerm_le_of rfl (hl x) a

theorem liveRefs_erase {σ : State} {H D : List Addr} {a : Addr} (h : a ∈ D) (b : Addr)
    : σ.liveRefs H D b = σ.liveTerm H b a + σ.liveRefs H (D.erase a) b := by
  rw [liveRefs_eq, ((List.perm_cons_erase h).map _).sum_nat]; simp [liveRefs_eq]

theorem liveTerm_le_liveRefs {σ : State} {H D : List Addr} {a : Addr} (h : a ∈ D) (b : Addr)
    : σ.liveTerm H b a ≤ σ.liveRefs H D b := by
  rw [liveRefs_erase h]; omega

theorem liveRefs_eq_zero
    {σ : State} {H D : List Addr} {a : Addr}
    (h : ∀ x o v, σ.heap x = some o → 0 < o.rc → σ.LiveFrom H x → v ∈ o.data.children → v ≠ .ptr a)
    : σ.liveRefs H D a = 0 := by
  rw [liveRefs_eq, List.sum_eq_zero_iff_forall_eq_nat]
  simp only [List.mem_map]
  rintro _ ⟨x, -, rfl⟩
  cases hx : σ.heap x with
  | none => exact liveTerm_none hx
  | some o =>
    by_cases hrc : o.rc = 0
    · simp [liveTerm, hx, hrc]
    by_cases hl : σ.LiveFrom H x
    · rw [liveTerm_of_live hx (by omega) hl, List.count_eq_zero, Val.mem_flatMap_addrs]
      exact fun hv => h x o _ hx (by omega) hl hv rfl
    · simp [liveTerm, hx, hl]

/-- Setting the object at `a`, where all other objects only lose liveness. -/
theorem liveRefs_set
    {σ : State} {H H' D : List Addr} (hD : σ.Dom D)
    (a : Addr) (o : Obj) (hl : ∀ x, x ≠ a → (σ.set a o).LiveFrom H' x → σ.LiveFrom H x)
    (b : Addr)
    : (σ.set a o).liveRefs H' (if a ∈ D then D else a :: D) b + σ.liveTerm H b a
      ≤ σ.liveRefs H D b + (σ.set a o).liveTerm H' b a := by
  have hc : ∀ L : List Addr, a ∉ L → (σ.set a o).liveRefs H' L b ≤ σ.liveRefs H L b := fun L hL =>
    List.sum_map_le_sum_map fun x hx => by
      have hxa : x ≠ a := by rintro rfl; exact hL hx
      exact liveTerm_le_of (by simp [hxa]) (fun _ _ _ h => hl x hxa h) b
  split
  · rename_i h
    have hn : a ∉ D.erase a := by rw [hD.1.mem_erase_iff]; simp
    rw [liveRefs_erase h, liveRefs_erase h b]
    have := hc _ hn
    omega
  · rename_i h
    have : σ.heap a = none := by have := hD.2 a; simp_all
    rw [liveTerm_none this]
    simp only [liveRefs_eq, List.map_cons, List.sum_cons] at hc ⊢
    have := hc _ h
    omega

/-- Freeing the object at `a`, where all other objects only lose liveness. -/
theorem liveRefs_free
    {σ : State} {H H' D : List Addr} (hD : σ.Dom D)
    (a : Addr) (hl : ∀ x, x ≠ a → (σ.free a).LiveFrom H' x → σ.LiveFrom H x)
    (b : Addr)
    : (σ.free a).liveRefs H' (D.erase a) b + σ.liveTerm H b a ≤ σ.liveRefs H D b := by
  have hc : (σ.free a).liveRefs H' (D.erase a) b ≤ σ.liveRefs H (D.erase a) b :=
    List.sum_map_le_sum_map fun x hx => by
      have hxa : x ≠ a := by rintro rfl; rw [hD.1.mem_erase_iff] at hx; exact hx.1 rfl
      exact liveTerm_le_of (by simp [hxa]) (fun _ _ _ h => hl x hxa h) b
  by_cases h : a ∈ D
  · rw [liveRefs_erase h b]; omega
  · have : σ.heap a = none := by have := hD.2 a; simp_all
    rw [liveTerm_none this, List.erase_of_not_mem h] at *
    omega

end Heap.State

/--
`σ'` arises from `σ` by changing counts, freeing, and dropping children of the objects `S` only, and
keeps the persistent objects and the constants.
-/
structure Heap.State.Changes (σ σ' : Heap.State) (S : Addr → Prop) : Prop where
  globals : σ'.globals = σ.globals
  outside : ∀ b, ¬ S b → σ'.heap b = σ.heap b
  persistent : ∀ b d, σ.heap b = some ⟨0, d⟩ → σ'.heap b = some ⟨0, d⟩
  shrink
    : ∀ b o',
      σ'.heap b = some o'
        → ∃ o, σ.heap b = some o ∧ ∀ c, Val.ptr c ∈ o'.data.children → Val.ptr c ∈ o.data.children

/-! ## Decrements outside of what they free -/

mutual

/-- `lean_dec_ref` either keeps or frees an unallocated object or an object with count one. -/
theorem DecRef.heap_le_one {σ σ' : Heap.State} {a b : Addr}
    : DecRef σ a σ' → (σ.heap b = none ∨ ∃ d, σ.heap b = some ⟨1, d⟩)
      → σ'.heap b = σ.heap b ∨ σ'.heap b = none
  | .persistent _, _ => .inl rfl
  | .shared ha, hb =>
    .inl (by
      have hba : b ≠ a := by rintro rfl; rcases hb with hb | ⟨d, hb⟩ <;> simp [ha] at hb
      simp [hba])
  | .free (a := a) _ hd, hb => by
    have h :=
      DecAll.heap_le_one hd (b := b) (by by_cases hba : b = a <;> simp [hba] at hb ⊢; exact hb)
    by_cases hba : b = a <;> simp_all

theorem DecAll.heap_le_one {σ σ' : Heap.State} {vs : List Val} {b : Addr}
    : DecAll σ vs σ' → (σ.heap b = none ∨ ∃ d, σ.heap b = some ⟨1, d⟩)
      → σ'.heap b = σ.heap b ∨ σ'.heap b = none
  | .nil, _ => .inl rfl
  | .box h, hb => DecAll.heap_le_one h hb
  | .ptr h₁ h₂, hb => by
    rcases DecRef.heap_le_one h₁ hb with e | e
    · rw [← e]; exact DecAll.heap_le_one h₂ (e ▸ hb)
    · exact .inr (by rcases DecAll.heap_le_one h₂ (.inl e) with h | h <;> simp_all)

end

theorem DecRef.heap_none {σ σ' : Heap.State} {a b : Addr} (h : DecRef σ a σ') (hb : σ.heap b = none)
    : σ'.heap b = none := by
  rcases DecRef.heap_le_one h (.inl hb) with e | e <;> simp_all

theorem DecAll.heap_none
    {σ σ' : Heap.State} {vs : List Val} {b : Addr} (h : DecAll σ vs σ') (hb : σ.heap b = none)
    : σ'.heap b = none := by
  rcases DecAll.heap_le_one h (.inl hb) with e | e <;> simp_all

mutual

/--
A decrement that leaves the object at `a` with count one untouched also runs when `a` has other
data.
-/
theorem DecRef.set_other {σ σ' : Heap.State} {x a : Addr} {d₀ d : ObjData}
    : DecRef σ x σ' → σ.heap a = some ⟨1, d₀⟩ → σ'.heap a = some ⟨1, d₀⟩
      → DecRef (σ.set a ⟨1, d⟩) x (σ'.set a ⟨1, d⟩)
  | .persistent (d := dx) hx, ha, _ => by
    have hxa : x ≠ a := by rintro rfl; simp [ha] at hx
    exact .persistent (d := dx) (by simp [hxa, hx])
  | .shared (rc := rc) (d := dx) hx, ha, _ => by
    have hxa : x ≠ a := by rintro rfl; simp [ha] at hx
    rw [State.set_comm _ hxa]
    exact .shared (rc := rc) (d := dx) (by simp [hxa, hx])
  | .free (d := dx) hx hd, ha, ha' => by
    have hxa : x ≠ a := by
      rintro rfl
      have := DecAll.heap_none hd (b := x) (by simp)
      simp [this] at ha'
    refine .free (d := dx) (by simp [hxa, hx]) ?_
    rw [← State.set_free_comm _ (Ne.symm hxa)]
    exact DecAll.set_other hd (by simp [Ne.symm hxa, ha]) ha'

theorem DecAll.set_other {σ σ' : Heap.State} {vs : List Val} {a : Addr} {d₀ d : ObjData}
    : DecAll σ vs σ' → σ.heap a = some ⟨1, d₀⟩ → σ'.heap a = some ⟨1, d₀⟩
      → DecAll (σ.set a ⟨1, d⟩) vs (σ'.set a ⟨1, d⟩)
  | .nil, _, _ => .nil
  | .box h, ha, ha' => .box (DecAll.set_other h ha ha')
  | .ptr (σ₁ := σ₁) h₁ h₂, ha, ha' => by
    have ha₁ : σ₁.heap a = some ⟨1, d₀⟩ := by
      rcases DecRef.heap_le_one h₁ (b := a) (.inr ⟨_, ha⟩) with e | e
      · exact e.trans ha
      · simp [DecAll.heap_none h₂ e] at ha'
    exact .ptr (DecRef.set_other h₁ ha ha₁) (DecAll.set_other h₂ ha₁ ha')

end

end Lean.Compiler.LCNF.Sem
