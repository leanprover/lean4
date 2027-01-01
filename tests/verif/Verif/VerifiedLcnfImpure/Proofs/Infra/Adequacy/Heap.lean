module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.HeapAux
import all Lean.Compiler.LCNF.Basic

/-!
Facts about the Heap-level state under the invariant `HeapOk`: how allocation, increments,
decrements, and in-place updates of exclusive objects change it, what they preserve, and which
objects they touch (`Heap.State.Changes`, `FootOk`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Heap (DecRef DecAll DecRefN ReleaseFields)

/-! ## Domains and reference counts -/

variable
  {S : Sigs} {σ σ' σ₀ : Heap.State} {H E : List Addr} {a : Addr} {d : Heap.ObjData}
  {vs R : List Heap.Val}

theorem Heap.State.Dom.perm {D D' : List Addr} (h : σ.Dom D) (h' : σ.Dom D') : D.Perm D' :=
  (List.perm_ext_iff_of_nodup h.1 h'.1).2 fun a => by rw [h.2, h'.2]

theorem HeapOk.perm {H' : List Addr} (h : H.Perm H') (hok : HeapOk S σ H) : HeapOk S σ H' := by
  have hl : ∀ x, σ.LiveFrom H' x ↔ σ.LiveFrom H x := fun x =>
    ⟨fun ⟨r, hr, h'⟩ => ⟨r, h.mem_iff.2 hr, h'⟩, fun ⟨r, hr, h'⟩ => ⟨r, h.mem_iff.1 hr, h'⟩⟩
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcl⟩ := hok
  refine ⟨
    ⟨D, hD, fun a o ha hrc => ?_⟩,
    fun a o v ha hl' => hch a o v ha (by rwa [← hl]),
    hp,
    fun a ha => hh a (h.mem_iff.2 ha),
    hcl
  ⟩
  have := hc a o ha hrc
  have := Heap.State.liveRefs_mono (D := D) (fun x _ _ _ => (hl x).1) a
  rw [← h.count_eq a]
  omega

theorem HeapOk.cloOk {rc : Nat} (hok : HeapOk S σ H) (ha : σ.heap a = some ⟨rc, d⟩) : d.CloOk S :=
  hok.closures a _ ha

/-- Dropping references only leaks. -/
theorem HeapOk.of_append {H' : List Addr} (hok : HeapOk S σ (H ++ H')) : HeapOk S σ H := by
  have hl : ∀ x, σ.LiveFrom H x → σ.LiveFrom (H ++ H') x := fun x ⟨r, hr, h'⟩ =>
    ⟨r, List.mem_append_left _ hr, h'⟩
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcl⟩ := hok
  refine ⟨
    ⟨D, hD, fun a o ha hrc => ?_⟩,
    fun a o v ha hl' => hch a o v ha (hl'.imp_left (hl a)),
    hp,
    fun a ha => hh a (List.mem_append_left _ ha),
    hcl
  ⟩
  have := hc a o ha hrc
  have := Heap.State.liveRefs_mono (D := D) (fun x _ _ _ => hl x) a
  rw [List.count_append] at *
  omega

/--
An object with count one that is referenced by the held references `H` is referenced by nothing
else: no live heap object points to it, and `H` holds it once.
-/
theorem HeapOk.unique (hok : HeapOk S σ H) (ha : a ∈ H) (ho : σ.heap a = some ⟨1, d⟩)
    : H.count a = 1
      ∧ ∀ b o v,
        σ.heap b = some o → 0 < o.rc → σ.LiveFrom H b → v ∈ o.data.children → v ≠ .ptr a := by
  obtain ⟨D, hD, hc⟩ := hok.counts
  have hb : _ ≤ 1 := hc a _ ho Nat.one_pos
  have hpos := List.count_pos_iff.2 ha
  refine ⟨by omega, fun b o v hb' hrc hl hv hva => ?_⟩
  have h1 := Heap.State.liveTerm_le_liveRefs (σ := σ) (H := H) ((hD.2 b).2 (by simp [hb'])) a
  rw [Heap.State.liveTerm_of_live hb' hrc hl] at h1
  have : 0 < (o.data.children.flatMap Heap.Val.addrs).count a :=
    List.count_pos_iff.2 (Heap.Val.mem_flatMap_addrs.2 (hva ▸ hv))
  omega

theorem HeapOk.not_mem (hok : HeapOk S σ (H ++ [a])) (ha : σ.heap a = some ⟨1, d⟩) : a ∉ H := by
  have := (hok.unique (by simp) ha).1
  grind

/-- An object that only the held reference `a` refers to is not protected by the others. -/
theorem HeapOk.not_prot (hok : HeapOk S σ (H ++ [a])) (ho : σ.heap a = some ⟨1, d⟩)
    : ¬ σ.Prot H a := by
  have hu := hok.unique (by simp) ho
  have haH := hok.not_mem ho
  rintro (⟨d', hd'⟩ | ⟨r, hr, hreach⟩)
  · simp [ho] at hd'
  · rcases hreach.last' with h | ⟨b, o, hrb, hb, hc⟩
    · cases h; exact haH hr
    · by_cases hrc : o.rc = 0
      · obtain ⟨d', hd'⟩ := hok.persistent b o a hb hrc hc; simp [ho] at hd'
      · exact hu.2 b o _ hb (Nat.pos_of_ne_zero hrc) ⟨r, List.mem_append_left _ hr, hrb⟩ hc rfl

/-! ## Reachability and preservation -/

theorem Heap.State.Prot.preserve (h : σ.Prot E a) (hp : Preserve σ σ' E) : σ'.Prot E a := by
  rcases h with ⟨d, hd⟩ | ⟨r, hr, hreach⟩
  · exact .inl ⟨d, hp.2.1 _ _ hd⟩
  · exact .inr ⟨r, hr, hreach.frame fun b o hb ho => hp.2.2 b o ho (.inr ⟨r, hr, hb⟩)⟩

theorem Heap.State.Prot.mono {E' : List Addr} (h : ∀ a ∈ E, a ∈ E') (hp : σ.Prot E a)
    : σ.Prot E' a := by
  rcases hp with hp | ⟨r, hr, hreach⟩
  · exact .inl hp
  · exact .inr ⟨r, h r hr, hreach⟩

theorem Preserve.refl (σ : Heap.State) (E : List Addr) : Preserve σ σ E :=
  ⟨rfl, fun _ _ h => h, fun _ o h _ => ⟨o, h, rfl⟩⟩

theorem Preserve.trans {σ₁ σ₂ σ₃ : Heap.State} (h₁ : Preserve σ₁ σ₂ E) (h₂ : Preserve σ₂ σ₃ E)
    : Preserve σ₁ σ₃ E := by
  refine ⟨h₂.1.trans h₁.1, fun a d h => h₂.2.1 _ _ (h₁.2.1 _ _ h), fun a o ha hprot => ?_⟩
  obtain ⟨o', h', hd⟩ := h₁.2.2 a o ha hprot
  obtain ⟨o'', h'', hd'⟩ := h₂.2.2 a o' h' (hprot.preserve h₁)
  exact ⟨o'', h'', hd'.trans hd⟩

/-- Everything reachable from a protected object is protected. -/
theorem Heap.State.Prot.reaches
    {b : Addr} (hok : HeapOk S σ E) (h : σ.Prot E a) (hr : σ.Reaches (.ptr a) b)
    : σ.Prot E b := by
  rcases h with hp | ⟨r, hrE, hreach⟩
  · exact .inl (hr.persistent hok.persistent fun x hx => by cases hx; exact hp)
  · exact .inr ⟨r, hrE, hreach.trans hr⟩

theorem Preserve.mono {E' : List Addr} (h : ∀ a ∈ E, a ∈ E') (hp : Preserve σ σ' E')
    : Preserve σ σ' E :=
  ⟨hp.1, hp.2.1, fun a o ha hprot => hp.2.2 a o ha (hprot.mono h)⟩

theorem Heap.State.PointsTo.frame {v : Heap.Val} (h : σ.PointsTo v d) (hk : σ.Keeps σ' v)
    : σ'.PointsTo v d := by
  obtain ⟨a, rc, rfl, ha⟩ := h
  obtain ⟨⟨rc', d'⟩, h', hd⟩ := hk a _ (.refl ha) ha
  cases hd
  exact ⟨a, rc', rfl, h'⟩

theorem Heap.State.PointsTo.keeps
    {v y : Heap.Val} (h : σ.PointsTo v d) (hk : σ.Keeps σ' v) (hy : y ∈ d.children)
    : σ.Keeps σ' y := by
  obtain ⟨a, rc, rfl, ha⟩ := h
  exact hk.child ha hy

theorem BoxRep.frame {sv : ScalarVal} {v : Heap.Val} (h : BoxRep σ sv v) (hk : σ.Keeps σ' v)
    : BoxRep σ' sv v := by
  have hb : ∀ {sv}, BoxedRep σ sv v → BoxedRep σ' sv v := fun ⟨c, hp, hc⟩ => ⟨c, hp.frame hk, hc⟩
  rcases sv with ⟨t, b⟩
  cases t <;> simp only [BoxRep] at h ⊢
  all_goals first | exact h | exact hb h | exact h.frame hk | (split at h <;> simp_all)

mutual

theorem ObjRep.frame {σ σ' : Heap.State}
    : (pv : Impure.Val) → (v : Heap.Val) → ObjRep σ pv v → σ.Keeps σ' v → ObjRep σ' pv v
  | .erased, _, h, _ => h
  | .scalar _, _, h, hk => BoxRep.frame h hk
  | .nat n, v, h, hk => by
    simp only [ObjRep] at h ⊢
    split at h
    · simp_all
    · simp only [‹¬_›, ↓ reduceIte]; exact h.frame hk
  | .int z, v, h, hk => by
    simp only [ObjRep] at h ⊢
    split at h
    · exact h
    · exact h.frame hk
  | .str _, _, h, hk =>
    Heap.State.PointsTo.frame h hk
  | .barr _, _, h, hk =>
    Heap.State.PointsTo.frame h hk
  | .arr xs, v, h, hk => by
    simp only [ObjRep] at h ⊢
    obtain ⟨ys, hp, hr⟩ := h
    exact ⟨ys, hp.frame hk, ObjsRep.frame xs ys hr fun y hy => hp.keeps hk hy⟩
  | .ctor ⟨tag, objs, usizes, scalars⟩, v, h, hk => by
    simp only [ObjRep] at h ⊢
    split at h
    · simp_all
    · simp only [‹¬_›, ↓ reduceIte]
      obtain ⟨c, hp, h1, h2, h3, h4⟩ := h
      exact ⟨c, hp.frame hk, h1, ObjsRep.frame objs c.objs h2 (fun y hy => hp.keeps hk hy), h3, h4⟩
  | .clo f ar fixed, v, h, hk => by
    simp only [ObjRep] at h ⊢
    obtain ⟨ys, hp, hr⟩ := h
    exact ⟨ys, hp.frame hk, ObjsRep.frame fixed ys hr fun y hy => hp.keeps hk hy⟩
  | .token _, _, h, hk => h.imp id fun ⟨c', hp, hr⟩ => ⟨c', hp.frame hk, hr⟩

theorem ObjsRep.frame {σ σ' : Heap.State}
    : (pvs : List Impure.Val) → (vs : List Heap.Val) → ObjsRep σ pvs vs → (∀ y ∈ vs, σ.Keeps σ' y)
      → ObjsRep σ' pvs vs
  | [], [], h, _ => h
  | p :: ps, v :: vs, h, hk => by
    simp only [ObjsRep] at h ⊢
    exact ⟨
      ObjRep.frame p v h.1 (hk v (by simp)),
      ObjsRep.frame ps vs h.2 fun y hy => hk y (by simp [hy])
    ⟩
  | [], _ :: _, h, _ => by simp [ObjsRep] at h
  | _ :: _, [], h, _ => by simp [ObjsRep] at h

end

/-- A representation only depends on the data of the objects reachable from the value. -/
theorem ValRep.frame
    {pv : Impure.Val} {v : Heap.Val} (h : ValRep σ pv v)
    (hk : ∀ a o, σ.Reaches v a → σ.heap a = some o → ∃ o', σ'.heap a = some o' ∧ o'.data = o.data)
    : ValRep σ' pv v := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (ObjRep.frame _ _ h hk)

theorem ValRep.preserve
    {pv : Impure.Val} {v : Heap.Val}
    (hok : HeapOk S σ E) (h : ValRep σ pv v) (hv : ∀ a, v = .ptr a → σ.Prot E a)
    (hp : Preserve σ σ' E)
    : ValRep σ' pv v :=
  h.frame fun a o hr ho => by
    obtain ⟨x, rfl⟩ := hr.isPtr
    exact hp.2.2 a o ho ((hv x rfl).reaches hok hr)

theorem GlobalsOk.preserve
    {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
    (hok : HeapOk S σ E) (hg : GlobalsOk σ S consts G Init)
    (hp : Preserve σ σ' E)
    : GlobalsOk σ' S consts G Init := by
  refine ⟨fun c hc => by rw [hp.1]; exact hg.1 c hc, fun c v hc => ?_⟩
  rw [hp.1] at hc
  obtain ⟨h1, h2, rt, pv, h3, h4, h5, h6, h7⟩ := hg.2 c v hc
  refine
    ⟨h1, fun a ha => ?_, rt, pv, h3, h4, h5, h6, h7.preserve hok (fun a ha => .inl (h2 a ha)) hp⟩
  obtain ⟨d, hd⟩ := h2 a ha
  exact ⟨d, hp.2.1 _ _ hd⟩

/-! ## Changes -/

theorem Heap.State.Changes.refl (σ : Heap.State) (S : Addr → Prop) : σ.Changes σ S :=
  ⟨rfl, fun _ _ => rfl, fun _ _ h => h, fun _ o h => ⟨o, h, fun _ h => h⟩⟩

theorem Heap.State.Changes.mono {S S' : Addr → Prop} (h : σ.Changes σ' S) (hS : ∀ b, S b → S' b)
    : σ.Changes σ' S' :=
  ⟨h.1, fun b hb => h.2 b (hb ∘ hS b), h.3, h.4⟩

theorem Heap.State.Changes.trans
    {σ₁ σ₂ σ₃ : Heap.State} {S : Addr → Prop} (h₁ : σ₁.Changes σ₂ S) (h₂ : σ₂.Changes σ₃ S)
    : σ₁.Changes σ₃ S := by
  refine ⟨
    h₂.1.trans h₁.1,
    fun b hb => (h₂.2 b hb).trans (h₁.2 b hb),
    fun b d hb => h₂.3 b d (h₁.3 b d hb),
    fun b o' hb => ?_
  ⟩
  obtain ⟨o₁, h1, hc1⟩ := h₂.4 b o' hb
  obtain ⟨o₀, h0, hc0⟩ := h₁.4 b o₁ h1
  exact ⟨o₀, h0, fun c hc => hc0 c (hc1 c hc)⟩

/-- A step that only changes objects does not create reachability. -/
theorem Heap.State.Changes.reaches
    {S : Addr → Prop} {v : Heap.Val} {b : Addr} (h : σ.Changes σ' S) (hr : σ'.Reaches v b)
    : σ.Reaches v b :=
  hr.mono fun x o hx => h.shrink x o hx

theorem Heap.State.Changes.set
    {o₀ o : Heap.Obj} (ha : σ.heap a = some o₀) (h₀ : 0 < o₀.rc)
    (hch : ∀ c, Heap.Val.ptr c ∈ o.data.children → Heap.Val.ptr c ∈ o₀.data.children)
    : σ.Changes (σ.set a o) (· = a) := by
  refine ⟨rfl, fun b hb => by simp [hb], fun b d hb => ?_, fun b o' hb => ?_⟩
  · have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb; simp at h₀
    simp [hba, hb]
  · simp only [Heap.State.set_heap] at hb
    split at hb
    · cases hb; subst b; exact ⟨o₀, ha, hch⟩
    · exact ⟨o', hb, fun _ h => h⟩

theorem Heap.State.Changes.free {o₀ : Heap.Obj} (ha : σ.heap a = some o₀) (h₀ : 0 < o₀.rc)
    : σ.Changes (σ.free a) (· = a) := by
  refine ⟨rfl, fun b hb => by simp [hb], fun b d hb => ?_, fun b o' hb => ?_⟩
  · have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb; simp at h₀
    simp [hba, hb]
  · simp only [Heap.State.free_heap] at hb
    split at hb
    · cases hb
    · exact ⟨o', hb, fun _ h => h⟩

/-! ## Allocation, increments, and in-place updates -/

/--
Replacing the live non-persistent object at `a` by `o` keeps the invariant if no other object
becomes live, and the references held by the new object and `H'` are covered by those of the old
object, `H`, and the change of the count.
-/
theorem HeapOk.set
    {H' : List Addr} {o₀ o : Heap.Obj}
    (hok : HeapOk S σ H) (ha : σ.heap a = some o₀) (h₀ : 0 < o₀.rc) (hpos : 0 < o.rc)
    (hla : σ.LiveFrom H a) (hlive : ∀ x, (σ.set a o).LiveFrom H' x → σ.LiveFrom H x)
    (hcnt : ∀ b,
      (o.data.children.flatMap Heap.Val.addrs).count b + H'.count b + (if b = a then o₀.rc else 0)
        ≤ (o₀.data.children.flatMap Heap.Val.addrs).count b + H.count b
          + (if b = a then o.rc else 0))
    (hobj : ∀ v ∈ o.data.children, v.isObj ∧ ∀ b, v = .ptr b → (σ.heap b).isSome)
    (hH' : ∀ b ∈ H', (σ.heap b).isSome) (hcl : o.data.CloOk S)
    : HeapOk S (σ.set a o) H' := by
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcls⟩ := hok
  refine ⟨
    ⟨_, hD.set a o, fun b ob hb hrc => ?_⟩,
    fun x ox v hx hl hv => ?_,
    fun x ox b hx hrc hb => ?_,
    fun b hb => Heap.State.isSome_set (hH' b hb) a o,
    fun x ox hx => ?_
  ⟩
  · have e := Heap.State.liveRefs_set hD a o (fun x _ h => hlive x h) b
    rw [Heap.State.liveTerm_of_live ha h₀ hla] at e
    have e2 := Heap.State.liveTerm_le (σ := σ.set a o) (H := H') (b := a) (o := o) (by simp) b
    have hcb := hcnt b
    simp only [Heap.State.set_heap] at hb
    split at hb
    · cases hb
      subst b
      have := hc a o₀ ha h₀
      simp only [↓ reduceIte] at hcb
      omega
    · rename_i hba
      have := hc b ob hb hrc
      simp only [hba, ↓ reduceIte] at hcb
      omega
  · simp only [Heap.State.set_heap] at hx
    split at hx
    · cases hx
      obtain ⟨h1, h2⟩ := hobj v hv
      exact ⟨h1, fun b hb => Heap.State.isSome_set (h2 b hb) a o⟩
    · obtain ⟨h1, h2⟩ := hch x ox v hx (hl.imp_left (hlive x)) hv
      exact ⟨h1, fun b hb => Heap.State.isSome_set (h2 b hb) a o⟩
  · simp only [Heap.State.set_heap] at hx
    split at hx
    · obtain rfl := Option.some.inj hx; omega
    · obtain ⟨d, hd⟩ := hp x ox b hx hrc hb
      have hba : b ≠ a := by rintro rfl; rw [ha] at hd; cases hd; simp at h₀
      exact ⟨d, by simp [hba, hd]⟩
  · simp only [Heap.State.set_heap] at hx
    split at hx
    · cases hx; exact hcl
    · exact hcls x ox hx

theorem Preserve.set
    {o₀ o : Heap.Obj}
    (ha : σ.heap a = some o₀) (h₀ : 0 < o₀.rc) (hd : σ.Prot E a → o.data = o₀.data)
    : Preserve σ (σ.set a o) E := by
  refine ⟨rfl, fun b d hb => ?_, fun b ob hb hprot => ?_⟩
  · have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb; simp at h₀
    simp [hba, hb]
  · by_cases hba : b = a
    · subst hba
      rw [ha] at hb
      cases hb
      exact ⟨o, by simp, hd hprot⟩
    · exact ⟨ob, by simp [hba, hb], rfl⟩

theorem Preserve.free {o₀ : Heap.Obj} (ha : σ.heap a = some o₀) (h₀ : 0 < o₀.rc) (hn : ¬ σ.Prot E a)
    : Preserve σ (σ.free a) E := by
  refine ⟨rfl, fun b d hb => ?_, fun b ob hb hprot => ?_⟩
  · have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb; simp at h₀
    simp [hba, hb]
  · have hba : b ≠ a := by rintro rfl; exact hn hprot
    exact ⟨ob, by simp [hba, hb], rfl⟩

theorem HeapOk.add_persistent (hok : HeapOk S σ H) (ha : σ.heap a = some ⟨0, d⟩)
    : HeapOk S σ (H ++ [a]) := by
  have hl : ∀ x, σ.LiveFrom (H ++ [a]) x → σ.LiveFrom H x ∨ σ.Persistent x := by
    rintro x ⟨r, hr, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact .inl ⟨r, hr, hx⟩
    · exact .inr (hx.persistent hok.persistent fun y hy => by cases hy; exact ⟨d, ha⟩)
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcl⟩ := hok
  refine ⟨
    ⟨D, hD, fun b o hb hrc => ?_⟩,
    fun x o v hx hl' hv => hch x o v hx ?_ hv,
    hp,
    fun b hb => ?_,
    hcl
  ⟩
  · have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb; simp at hrc
    have := hc b o hb hrc
    have :=
      Heap.State.liveRefs_mono (D := D) (H := H) (H' := H ++ [a])
        (fun x o hx hrc hl' =>
          (hl x hl').resolve_right fun hp => by rw [hp.rc hx] at hrc; simp at hrc)
        b
    simp [List.count_append, Ne.symm hba]
    omega
  · rcases hl' with hl' | h0
    · exact (hl x hl').imp_right fun hp => hp.rc hx
    · exact .inr h0
  · simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hh b hb
    · simp [ha]

/-- Allocation moves the references of the new object's children into the heap. -/
theorem HeapOk.alloc
    (hok : HeapOk S σ (H ++ d.children.flatMap Heap.Val.addrs)) (hobj : ∀ v ∈ d.children, v.isObj)
    (ha : σ.heap a = none) (hcl : d.CloOk S)
    : HeapOk S (σ.set a ⟨1, d⟩) (H ++ [a]) := by
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcls⟩ := hok
  have hne : ∀ b, (σ.heap b).isSome → b ≠ a := by rintro b hb rfl; simp [ha] at hb
  have hF : ∀ b, Heap.Val.ptr b ∈ d.children → (σ.heap b).isSome := fun b hb =>
    hh b (List.mem_append_right _ (Heap.Val.mem_flatMap_addrs.2 hb))
  have hlive
      : ∀ x,
        x ≠ a → (σ.set a ⟨1, d⟩).LiveFrom (H ++ [a]) x
          → σ.LiveFrom (H ++ d.children.flatMap Heap.Val.addrs) x := by
    rintro x hxa ⟨r, hr, hx⟩
    rcases hx.of_set with h | h | ⟨w, hw, h⟩
    · exact absurd h hxa
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact ⟨r, List.mem_append_left _ hr, h⟩
      · obtain ⟨_, _, h1, h2⟩ := h.alloc; cases h1; simp [ha] at h2
    · obtain ⟨y, rfl⟩ := h.isPtr
      exact ⟨y, List.mem_append_right _ (Heap.Val.mem_flatMap_addrs.2 hw), h⟩
  refine ⟨
    ⟨_, hD.set a ⟨1, d⟩, fun b o hb hrc => ?_⟩,
    fun x o v hx hl hv => ?_,
    fun x o b hx hrc hb => ?_,
    fun b hb => ?_,
    fun x o hx => ?_
  ⟩
  · have e := Heap.State.liveRefs_set hD a ⟨1, d⟩ hlive b
    rw [Heap.State.liveTerm_none ha] at e
    have e2 :=
      Heap.State.liveTerm_le (σ := σ.set a ⟨1, d⟩) (H := H ++ [a]) (b := a) (o := ⟨1, d⟩) (by simp)
        b
    simp only at e2
    simp only [Heap.State.set_heap] at hb
    split at hb
    · cases hb
      subst b
      have h0 : (σ.set a ⟨1, d⟩).liveRefs (H ++ [a]) (if a ∈ D then D else a :: D) a = 0 :=
        Heap.State.liveRefs_eq_zero fun x o v hx _ hl hv hva => by
          simp only [Heap.State.set_heap] at hx
          split at hx
          · cases hx; exact hne a (hF a (hva ▸ hv)) rfl
          · rename_i hxa
            exact hne a ((hch x o v hx (.inl (hlive x hxa hl)) hv).2 a hva) rfl
      have h1 : (H ++ d.children.flatMap Heap.Val.addrs).count a = 0 :=
        List.count_eq_zero.2 fun hm => hne a (hh a hm) rfl
      simp only [List.count_append, List.count_singleton_self] at h1 ⊢
      omega
    · rename_i hba
      have := hc b o hb hrc
      simp only [List.count_append, List.count_singleton, beq_iff_eq, Ne.symm hba, ↓ reduceIte]
        at this ⊢
      omega
  · simp only [Heap.State.set_heap] at hx
    split at hx
    · cases hx
      exact ⟨hobj v hv, fun b hb => Heap.State.isSome_set (hF b (hb ▸ hv)) a _⟩
    · rename_i hxa
      obtain ⟨h1, h2⟩ := hch x o v hx (hl.imp_left (hlive x hxa)) hv
      exact ⟨h1, fun b hb => Heap.State.isSome_set (h2 b hb) a _⟩
  · simp only [Heap.State.set_heap] at hx
    split at hx
    · cases hx; simp at hrc
    · obtain ⟨d', hd'⟩ := hp x o b hx hrc hb
      have hba : b ≠ a := hne b (by simp [hd'])
      exact ⟨d', by simp [hba, hd']⟩
  · simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact Heap.State.isSome_set (hh b (List.mem_append_left _ hb)) a _
    · simp
  · simp only [Heap.State.set_heap] at hx
    split at hx
    · cases hx; exact hcl
    · exact hcls x o hx

theorem Preserve.alloc {o : Heap.Obj} (ha : σ.heap a = none) : Preserve σ (σ.set a o) E := by
  refine ⟨rfl, fun b d hb => ?_, fun b ob hb _ => ?_⟩
  · have hba : b ≠ a := by rintro rfl; simp [ha] at hb
    simp [hba, hb]
  · have hba : b ≠ a := by rintro rfl; simp [ha] at hb
    exact ⟨ob, by simp [hba, hb], rfl⟩

theorem HeapOk.inc
    {σ : Heap.State} {H : List Addr} {a : Addr} {rc n : Nat} {d : Heap.ObjData}
    (hok : HeapOk S σ H) (ha : σ.heap a = some ⟨rc + 1, d⟩) (hl : σ.LiveFrom H a)
    : HeapOk S (σ.set a ⟨rc + 1 + n, d⟩) (H ++ List.replicate n a) := by
  refine hok.set ha (by simp) (by simp; omega) hl
    (fun x ⟨r, hr, hx⟩ => ?_)
    (fun b => ?_)
    (fun v hv => hok.children a _ v ha (.inl hl) hv)
    (fun b hb => ?_)
    (hok.cloOk ha)
  · have hx' := hx.of_set_sub ha fun _ h => h
    simp only [List.mem_append, List.mem_replicate] at hr
    rcases hr with hr | ⟨-, hra⟩
    · exact ⟨r, hr, hx'⟩
    · subst hra; obtain ⟨r', hr', h'⟩ := hl; exact ⟨r', hr', h'.trans hx'⟩
  · simp only [List.count_append, List.count_replicate, beq_iff_eq]
    by_cases hba : b = a
    · subst hba; simp; omega
    · simp [hba, Ne.symm hba]
  · simp only [List.mem_append, List.mem_replicate] at hb
    rcases hb with hb | ⟨-, rfl⟩
    · exact hok.handles b hb
    · simp [ha]

theorem Preserve.inc
    {σ : Heap.State} {E : List Addr} {a : Addr} {rc n : Nat} {d : Heap.ObjData}
    (ha : σ.heap a = some ⟨rc + 1, d⟩)
    : Preserve σ (σ.set a ⟨rc + 1 + n, d⟩) E :=
  Preserve.set ha (by simp) fun _ => rfl

/-- `lean_inc` of each of `vs`, which are protected by the held references. -/
theorem HeapOk.incAll (hok : HeapOk S σ H) (hvs : ∀ v ∈ vs, v.isObj ∧ ∀ a, v = .ptr a → σ.Prot H a)
    : ∃ σ',
      σ.incAll? vs = some σ' ∧ HeapOk S σ' (H ++ vs.flatMap Heap.Val.addrs) ∧ Preserve σ σ' H
        ∧ ∀ a d,
          σ.heap a = some ⟨1, d⟩ → a ∉ vs.flatMap Heap.Val.addrs → σ'.heap a = some ⟨1, d⟩ := by
  induction vs generalizing σ H with
  | nil => exact ⟨σ, rfl, by simpa using hok, .refl _ _, fun _ _ h _ => h⟩
  | cons v vs ih =>
    have hvs' : ∀ w ∈ vs, w.isObj ∧ ∀ a, w = .ptr a → σ.Prot H a := fun w hw => hvs w (by simp [hw])
    rcases v with sv | n | b
    · simp [Heap.Val.isObj] at hvs
    · obtain ⟨σ', h1, h2, h3, h4⟩ := ih hok hvs'
      exact ⟨
        σ',
        h1,
        by simpa [Heap.Val.addrs] using h2,
        h3,
        fun a d ha hn => h4 a d ha (by simpa [Heap.Val.addrs] using hn)
      ⟩
    · have hpb := (hvs _ (by simp)).2 b rfl
      obtain ⟨⟨rc, d⟩, hb⟩ := Option.isSome_iff_exists.1 hpb.isSome
      have hmono : ∀ a, σ.Prot H a → σ.Prot (H ++ [b]) a := fun a =>
        Heap.State.Prot.mono fun x hx => List.mem_append_left _ hx
      rcases rc with _ | rc
      · obtain ⟨σ', h1, h2, h3, h4⟩ :=
          ih (hok.add_persistent hb) fun w hw =>
            ⟨(hvs' w hw).1, fun a ha => hmono a ((hvs' w hw).2 a ha)⟩
        refine ⟨
          σ',
          by simp [Heap.State.incAll?, hb, h1],
          by simpa [Heap.Val.addrs] using h2,
          h3.mono (by simp_all),
          fun a d ha hn => h4 a d ha (by simp_all [Heap.Val.addrs])
        ⟩
      · have hlb : σ.LiveFrom H b := hpb.resolve_left fun hp => by have := hp.rc hb; simp at this
        have hok' := hok.inc hb hlb (n := 1)
        obtain ⟨σ', h1, h2, h3, h4⟩ :=
          ih hok' fun w hw => by
            obtain ⟨h1, h2⟩ := hvs' w hw
            exact ⟨
              h1,
              fun a ha => by
                exact Heap.State.Prot.mono
                  (fun x hx => List.mem_append_left _ hx)
                  ((h2 a ha).preserve (Preserve.inc hb (n := 1)))
            ⟩
        refine ⟨
          σ',
          by simpa [Heap.State.incAll?, hb] using h1,
          by simpa [Heap.Val.addrs] using h2,
          (Preserve.inc hb).trans (h3.mono (by simp_all)),
          fun a d ha hn => ?_
        ⟩
        have hab : a ≠ b := by rintro rfl; simp [Heap.Val.addrs] at hn
        exact h4 a d (by simp [hab, ha]) (by simp_all [Heap.Val.addrs])

/-- `lean_inc` of each of `vs` only changes the counts of their objects. -/
theorem Heap.State.incAll?_changes (h : σ.incAll? vs = some σ')
    : σ.Changes σ' (· ∈ vs.flatMap Heap.Val.addrs)
      ∧ ∀ a o, σ.heap a = some o → ∃ o', σ'.heap a = some o' ∧ o'.data = o.data := by
  induction vs generalizing σ with
  | nil =>
    simp only [Heap.State.incAll?, Option.some.injEq] at h
    subst h
    exact ⟨.refl _ _, fun a o h => ⟨o, h, rfl⟩⟩
  | cons v vs ih =>
    rcases v with sv | n | b
    · simp [Heap.State.incAll?] at h
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨h1.mono fun a ha => by simpa [Heap.Val.addrs] using ha, h2⟩
    · simp only [Heap.State.incAll?] at h
      split at h
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨h1.mono fun a ha => by simp [Heap.Val.addrs, ha], h2⟩
      · rename_i rc d hb
        obtain ⟨h1, h2⟩ := ih h
        refine ⟨
          ((Heap.State.Changes.set (o := ⟨rc + 2, d⟩) hb (by simp) fun _ h => h).mono fun a ha =>
            ?_).trans (h1.mono fun a ha => ?_),
          fun a o ha => ?_
        ⟩
        · simp [Heap.Val.addrs, ha]
        · simp [Heap.Val.addrs, ha]
        · by_cases hab : a = b
          · subst hab
            rw [hb] at ha
            cases ha
            exact h2 a ⟨rc + 2, d⟩ (by simp)
          · exact h2 a o (by simp [hab, ha])
      · simp at h

/--
Replacing the data of an object that only the held reference `a` refers to, without changing its
children, keeps the invariant and everything that the other references protect.
-/
theorem HeapOk.update
    {d' : Heap.ObjData}
    (hok : HeapOk S σ (H ++ [a])) (ha : σ.heap a = some ⟨1, d⟩) (hch : d'.children = d.children)
    (hcl : d'.CloOk S)
    : HeapOk S (σ.set a ⟨1, d'⟩) (H ++ [a]) ∧ Preserve σ (σ.set a ⟨1, d'⟩) H := by
  have hla := Heap.State.LiveFrom.of_mem (List.mem_append_right H (List.mem_singleton_self a)) ha
  refine ⟨
    hok.set ha Nat.one_pos Nat.one_pos hla
      (fun x ⟨r, hr, hx⟩ => ⟨r, hr, hx.of_set_sub ha fun c h => by simpa [hch] using h⟩)
      (fun b => by simp [hch])
      (fun v hv => hok.children a _ v ha (.inl hla) (hch ▸ hv))
      hok.handles hcl,
    Preserve.set ha Nat.one_pos fun hp => absurd hp (hok.not_prot ha)
  ⟩

/--
Replacing the children of an object that only the held reference `a` refers to by `vs`, whose
references are handed over, keeps the invariant: the old children's references are leaked.
-/
theorem HeapOk.replace
    {d' : Heap.ObjData} (hok : HeapOk S σ (H ++ [a] ++ d'.children.flatMap Heap.Val.addrs))
    (ha : σ.heap a = some ⟨1, d⟩) (hobj : ∀ v ∈ d'.children, v.isObj) (hcl : d'.CloOk S)
    : HeapOk S (σ.set a ⟨1, d'⟩) (H ++ [a]) ∧ Preserve σ (σ.set a ⟨1, d'⟩) H := by
  have hla :=
    Heap.State.LiveFrom.of_mem (H := H ++ [a] ++ d'.children.flatMap Heap.Val.addrs)
      (List.mem_append_left _ (List.mem_append_right H (List.mem_singleton_self a))) ha
  refine ⟨
    hok.set ha Nat.one_pos Nat.one_pos hla
      (fun x ⟨r, hr, hx⟩ => ?_)
      (fun b => ?_)
      (fun v hv => ⟨hobj v hv, ?_⟩)
      (fun b hb => hok.handles b (List.mem_append_left _ hb))
      hcl,
    Preserve.set ha Nat.one_pos fun hp => absurd hp (hok.of_append.not_prot ha)
  ⟩
  · rcases hx.of_set with h | h | ⟨w, hw, h⟩
    · subst h; exact hla
    · exact ⟨r, List.mem_append_left _ hr, h⟩
    · obtain ⟨y, rfl⟩ := h.isPtr
      exact ⟨y, List.mem_append_right _ (Heap.Val.mem_flatMap_addrs.2 hw), h⟩
  · simp only [List.count_append]; omega
  · rintro b rfl
    exact hok.handles b (List.mem_append_right _ (Heap.Val.mem_flatMap_addrs.2 hv))

/-! ## Decrements -/

/-- Freeing the object that only the held reference `a` refers to hands over its children. -/
theorem HeapOk.free_one (hok : HeapOk S σ (H ++ [a])) (ha : σ.heap a = some ⟨1, d⟩)
    : HeapOk S (σ.free a) (H ++ d.children.flatMap Heap.Val.addrs) := by
  have hla := Heap.State.LiveFrom.of_mem (List.mem_append_right H (List.mem_singleton_self a)) ha
  have hu := hok.unique (by simp) ha
  have haH := hok.not_mem ha
  have hlive
      : ∀ x,
        (σ.free a).LiveFrom (H ++ d.children.flatMap Heap.Val.addrs) x
          → σ.LiveFrom (H ++ [a]) x := by
    rintro x ⟨r, hr, hx⟩
    have hx := hx.of_free
    rcases List.mem_append.1 hr with hr | hr
    · exact ⟨r, List.mem_append_left _ hr, hx⟩
    · exact ⟨a, by simp, .child ha (Heap.Val.mem_flatMap_addrs.1 hr) hx⟩
  have hna
      : ∀ x o b,
        σ.heap x = some o → (σ.LiveFrom (H ++ [a]) x ∨ o.rc = 0) → Heap.Val.ptr b ∈ o.data.children
          → b ≠ a := by
    rintro x o b hx hl hb rfl
    by_cases hrc : o.rc = 0
    · obtain ⟨d', hd'⟩ := hok.persistent x o b hx hrc hb; simp [ha] at hd'
    · exact hu.2 x o _ hx (Nat.pos_of_ne_zero hrc) (hl.resolve_right hrc) hb rfl
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcl⟩ := hok
  refine ⟨
    ⟨_, hD.free a, fun b o hb hrc => ?_⟩,
    fun x o v hx hl hv => ?_,
    fun x o b hx hrc hb => ?_,
    fun b hb => ?_,
    fun x o hx => ?_
  ⟩
  · have e := Heap.State.liveRefs_free hD a (fun x _ h => hlive x h) b
    rw [Heap.State.liveTerm_of_live ha Nat.one_pos hla] at e
    simp only at e
    have hba : b ≠ a := by rintro rfl; simp at hb
    simp only [Heap.State.free_heap, hba, ↓ reduceIte] at hb
    have := hc b o hb hrc
    simp only [List.count_append, List.count_singleton, beq_iff_eq, Ne.symm hba, ↓ reduceIte]
      at this ⊢
    omega
  · have hxa : x ≠ a := by rintro rfl; simp at hx
    simp only [Heap.State.free_heap, hxa, ↓ reduceIte] at hx
    have hl' := hl.imp_left (hlive x)
    obtain ⟨h1, h2⟩ := hch x o v hx hl' hv
    refine ⟨h1, fun b hb => ?_⟩
    have := hna x o b hx hl' (hb ▸ hv)
    simp [this, h2 b hb]
  · have hxa : x ≠ a := by rintro rfl; simp at hx
    simp only [Heap.State.free_heap, hxa, ↓ reduceIte] at hx
    obtain ⟨d', hd'⟩ := hp x o b hx hrc hb
    exact ⟨d', by simp [hna x o b hx (.inr hrc) hb, hd']⟩
  · simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · have hba : b ≠ a := by rintro rfl; exact haH hb
      simp [hba, hh b (List.mem_append_left _ hb)]
    · have hb := Heap.Val.mem_flatMap_addrs.1 hb
      simp [hna a _ b ha (.inl hla) hb, (hch a _ _ ha (.inl hla) hb).2 b rfl]
  · have hxa : x ≠ a := by rintro rfl; simp at hx
    simp only [Heap.State.free_heap, hxa, ↓ reduceIte] at hx
    exact hcl x o hx

theorem HeapOk.perm_ptr (hok : HeapOk S σ (H ++ (Heap.Val.ptr a :: vs).flatMap Heap.Val.addrs))
    : HeapOk S σ ((H ++ vs.flatMap Heap.Val.addrs) ++ [a]) :=
  hok.perm (List.perm_iff_count.2 fun x => by
    simp [Heap.Val.addrs, List.count_append, List.count_cons])

mutual

/--
Dropping the held reference `a` keeps the invariant, everything the other references protect, and
every object with count one held by them.
-/
theorem DecRef.spec {σ σ' : Heap.State} {H : List Addr} {a : Addr}
    : HeapOk S σ (H ++ [a]) → DecRef σ a σ'
      → HeapOk S σ' H ∧ Preserve σ σ' H
        ∧ ∀ b d, b ∈ H → σ.heap b = some ⟨1, d⟩ → σ'.heap b = some ⟨1, d⟩
  | hok, .persistent _ => ⟨hok.of_append, .refl _ _, fun _ _ _ h => h⟩
  | hok, .shared ha => by
    have hla := Heap.State.LiveFrom.of_mem (List.mem_append_right H (List.mem_singleton_self a)) ha
    refine ⟨
      hok.set ha (by simp) (by simp) hla
        (fun x ⟨r, hr, hx⟩ => ⟨r, List.mem_append_left _ hr, hx.of_set_sub ha fun _ h => h⟩)
        (fun b => ?_)
        (fun v hv => hok.children a _ v ha (.inl hla) hv)
        (fun b hb => hok.handles b (List.mem_append_left _ hb))
        (hok.cloOk ha),
      Preserve.set ha (by simp) fun _ => rfl,
      fun b d' _ hb => ?_
    ⟩
    · simp only [List.count_append, List.count_singleton, beq_iff_eq]
      by_cases hba : b = a
      · subst hba; simp; omega
      · simp [hba, Ne.symm hba]
    · have hba : b ≠ a := by rintro rfl; simp [ha] at hb
      simp [hba, hb]
  | hok, .free ha hd => by
    have haH := hok.not_mem ha
    obtain ⟨h1, h2, h3⟩ := DecAll.spec (hok.free_one ha) hd
    refine ⟨
      h1,
      (Preserve.free ha Nat.one_pos (hok.not_prot ha)).trans h2,
      fun b d' hb hbd => h3 b d' hb ?_
    ⟩
    have hba : b ≠ a := by rintro rfl; exact haH hb
    simp [hba, hbd]

theorem DecAll.spec {σ σ' : Heap.State} {H : List Addr} {vs : List Heap.Val}
    : HeapOk S σ (H ++ vs.flatMap Heap.Val.addrs) → DecAll σ vs σ'
      → HeapOk S σ' H ∧ Preserve σ σ' H
        ∧ ∀ b d, b ∈ H → σ.heap b = some ⟨1, d⟩ → σ'.heap b = some ⟨1, d⟩
  | hok, .nil => ⟨by simpa using hok, .refl _ _, fun _ _ _ h => h⟩
  | hok, .box h => DecAll.spec (by simpa [Heap.Val.addrs] using hok) h
  | hok, .ptr h₁ h₂ => by
    have hok' := hok.perm_ptr
    obtain ⟨a1, a2, a3⟩ := DecRef.spec hok' h₁
    obtain ⟨b1, b2, b3⟩ := DecAll.spec a1 h₂
    exact ⟨
      b1,
      (a2.mono fun x hx => List.mem_append_left _ hx).trans b2,
      fun b d hb hbd => b3 b d hb (a3 b d (List.mem_append_left _ hb) hbd)
    ⟩

end

mutual

/-- `lean_dec_ref` only changes objects reachable from `a`. -/
theorem DecRef.changes {σ σ' : Heap.State} {a : Addr}
    : DecRef σ a σ' → σ.Changes σ' (σ.Reaches (.ptr a))
  | .persistent _ => .refl _ _
  | .shared (rc := rc) (d := d) ha =>
    (Heap.State.Changes.set (o := ⟨rc + 1, d⟩) ha (by simp) fun _ h => h).mono fun b hb => by
      subst hb; exact .refl ha
  | .free ha hd =>
    ((Heap.State.Changes.free ha Nat.one_pos).mono fun b hb => by subst hb; exact .refl ha).trans
      ((DecAll.changes hd).mono fun _ ⟨_, hv, hb⟩ => .child ha hv hb.of_free)

theorem DecAll.changes {σ σ' : Heap.State} {vs : List Heap.Val}
    : DecAll σ vs σ' → σ.Changes σ' (fun b => ∃ v ∈ vs, σ.Reaches v b)
  | .nil => .refl _ _
  | .box h => (DecAll.changes h).mono fun _ ⟨v, hv, hb⟩ => ⟨v, by simp [hv], hb⟩
  | .ptr h₁ h₂ =>
    ((DecRef.changes h₁).mono fun _ hb => ⟨_, by simp, hb⟩).trans
      ((DecAll.changes h₂).mono fun _ ⟨v, hv, hb⟩ =>
        ⟨v, by simp [hv], (DecRef.changes h₁).reaches hb⟩)

end

theorem DecAll.exists_of
    {m : Nat}
    (ih : ∀ (σ : Heap.State) (H : List Addr) (a : Addr) (D : List Addr),
      σ.Dom D → D.length ≤ m → HeapOk S σ (H ++ [a]) → ∃ σ', DecRef σ a σ')
    : ∀ (vs : List Heap.Val) (σ : Heap.State) (H D : List Addr),
      σ.Dom D → D.length ≤ m → HeapOk S σ (H ++ vs.flatMap Heap.Val.addrs) → (∀ v ∈ vs, v.isObj)
        → ∃ σ', DecAll σ vs σ'
  | [], σ, _, _, _, _, _, _ => ⟨σ, .nil⟩
  | .scalar _ :: _, _, _, _, _, _, _, hvs => by simp [Heap.Val.isObj] at hvs
  | .box _ :: vs, σ, H, D, hD, hl, hok, hvs => by
    obtain ⟨σ', h⟩ :=
      DecAll.exists_of ih vs σ H D hD hl (by simpa [Heap.Val.addrs] using hok)
        (fun v hv => hvs v (by simp [hv]))
    exact ⟨σ', .box h⟩
  | .ptr a :: vs, σ, H, D, hD, hl, hok, hvs => by
    have hok' := hok.perm_ptr
    obtain ⟨σ₁, h₁⟩ := ih σ _ a D hD hl hok'
    obtain ⟨hok₁, -, -⟩ := DecRef.spec hok' h₁
    obtain ⟨D₁, hD₁, -⟩ := hok₁.counts
    have : D₁.length ≤ D.length :=
      List.Nodup.length_le_of_subset hD₁.1 fun x hx =>
        (hD.2 x).2 (by
          have := (hD₁.2 x).1 hx
          cases hσ : σ.heap x with
          | none => simp [DecRef.heap_none h₁ hσ] at this
          | some _ => rfl)
    obtain ⟨σ', h₂⟩ :=
      DecAll.exists_of ih vs σ₁ H D₁ hD₁ (by omega) hok₁ (fun v hv => hvs v (by simp [hv]))
    exact ⟨σ', .ptr h₁ h₂⟩

theorem DecRef.exists_aux (n : Nat)
    : ∀ (σ : Heap.State) (H : List Addr) (a : Addr) (D : List Addr),
      σ.Dom D → D.length ≤ n → HeapOk S σ (H ++ [a]) → ∃ σ', DecRef σ a σ' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro σ H a D hD hl hok
    obtain ⟨⟨rc, d⟩, ha⟩ := Option.isSome_iff_exists.1 (hok.handles a (by simp))
    match rc, ha with
    | 0, ha => exact ⟨σ, .persistent ha⟩
    | rc + 2, ha => exact ⟨_, .shared ha⟩
    | 1, ha =>
      have hmem : a ∈ D := (hD.2 a).2 (by simp [ha])
      have hlt : (D.erase a).length < n := by
        have := List.length_erase_of_mem hmem
        have := List.length_pos_of_mem hmem
        omega
      have hla :=
        Heap.State.LiveFrom.of_mem (List.mem_append_right H (List.mem_singleton_self a)) ha
      obtain ⟨σ', h⟩ :=
        DecAll.exists_of
          (fun σ H a D' hD' hl' hok => ih _ hlt σ H a D' hD' hl' hok)
          d.children (σ.free a) H (D.erase a) (hD.free a) (Nat.le_refl _) (hok.free_one ha)
          (fun v hv => (hok.children a _ v ha (.inl hla) hv).1)
      exact ⟨σ', .free ha h⟩

theorem DecRef.exists (hok : HeapOk S σ (H ++ [a])) : ∃ σ', DecRef σ a σ' := by
  obtain ⟨D, hD, -⟩ := hok.counts
  exact DecRef.exists_aux _ σ H a D hD (Nat.le_refl _) hok

theorem DecAll.exists (hok : HeapOk S σ (H ++ vs.flatMap Heap.Val.addrs)) (hvs : ∀ v ∈ vs, v.isObj)
    : ∃ σ', DecAll σ vs σ' := by
  obtain ⟨D, hD, -⟩ := hok.counts
  exact DecAll.exists_of (m := D.length)
    (fun σ H a D' hD' _ hok => DecRef.exists_aux _ σ H a D' hD' (Nat.le_refl _) hok)
    vs σ H D hD (Nat.le_refl _) hok hvs

/-- `DecRefN` for `n` held references, in weakest-precondition form. -/
theorem DecRefN.of_spec
    {n : Nat} {K : Heap.State → Prop} (hok : HeapOk S σ (H ++ List.replicate n a))
    (hK : ∀ σ',
      HeapOk S σ' H → Preserve σ σ' H
        → (∀ b d, b ∈ H → σ.heap b = some ⟨1, d⟩ → σ'.heap b = some ⟨1, d⟩)
        → σ.Changes σ' (σ.Reaches (.ptr a))
        → K σ')
    : DecRefN a n σ K := by
  induction n generalizing σ with
  | zero => exact hK σ (by simpa using hok) (.refl _ _) (fun _ _ _ h => h) (.refl _ _)
  | succ n ih =>
    have hok' : HeapOk S σ ((H ++ List.replicate n a) ++ [a]) := by
      simpa [List.replicate_succ', List.append_assoc] using hok
    obtain ⟨σ₁, h₁⟩ := DecRef.exists hok'
    obtain ⟨a1, a2, a3⟩ := DecRef.spec hok' h₁
    have hc₁ := DecRef.changes h₁
    rw [DecRefN]
    exact ⟨
      σ₁,
      h₁,
      ih a1 fun σ' b1 b2 b3 b4 =>
        hK σ' b1 ((a2.mono fun x hx => List.mem_append_left _ hx).trans b2)
          (fun b d hb hbd => b3 b d hb (a3 b d (List.mem_append_left _ hb) hbd))
          (hc₁.trans (b4.mono fun _ hb => hc₁.reaches hb))
    ⟩

/-- Erasing a field of an object that only the held reference `a` refers to hands over the field. -/
theorem HeapOk.erase_field
    {c : Heap.Ctor} {i : Nat}
    (hok : HeapOk S σ (H ++ [a])) (ha : σ.heap a = some ⟨1, .ctor c⟩) (hi : i < c.objs.length)
    : HeapOk S (σ.set a ⟨1, .ctor { c with objs := c.objs.set i .erased }⟩)
      (H ++ [a] ++ [c.objs[i]].flatMap Heap.Val.addrs) := by
  have hla := Heap.State.LiveFrom.of_mem (List.mem_append_right H (List.mem_singleton_self a)) ha
  have hv := hok.children a _ _ ha (.inl hla) (List.getElem_mem hi)
  have hsub : ∀ b, Heap.Val.ptr b ∈ c.objs.set i .erased → Heap.Val.ptr b ∈ c.objs := fun b hb => by
    rcases List.mem_or_eq_of_mem_set hb with hb | hb
    · exact hb
    · simp [Heap.Val.erased] at hb
  refine hok.set ha Nat.one_pos Nat.one_pos hla
    (fun x ⟨r, hr, hx⟩ => ?_)
    (fun b => ?_)
    (fun v hv' => ?_)
    (fun b hb => ?_)
    trivial
  · have hx' := hx.of_set_sub ha hsub
    rcases List.mem_append.1 hr with hr | hr
    · exact ⟨r, hr, hx'⟩
    · rw [List.flatMap_singleton] at hr
      have : c.objs[i] = .ptr r := by cases h : c.objs[i] <;> simp_all [Heap.Val.addrs]
      exact ⟨a, by simp, .child ha (this ▸ List.getElem_mem hi) hx'⟩
  · simp only [Heap.ObjData.children, Heap.Val.count_flatMap_addrs, List.countP_set hi,
      List.count_append, List.flatMap_singleton]
    have := List.boole_getElem_le_countP (p := (·.isPtrTo b)) hi
    cases h : c.objs[i]
      <;> simp_all [Heap.Val.addrs, Heap.Val.isPtrTo, Heap.Val.erased, List.count_singleton]
      <;> omega
  · rcases List.mem_or_eq_of_mem_set hv' with hv' | rfl
    · exact hok.children a _ v ha (.inl hla) hv'
    · exact ⟨rfl, by simp [Heap.Val.erased]⟩
  · rw [List.mem_append, List.flatMap_singleton] at hb
    rcases hb with hb | hb
    · exact hok.handles b hb
    · cases h : c.objs[i] <;> simp [h, Heap.Val.addrs] at hb
      subst hb
      exact hv.2 _ h

theorem ReleaseFields.of_spec_aux {K : Heap.State → Prop}
    : ∀ (is : List Nat) (σ : Heap.State) (c : Heap.Ctor),
      HeapOk S σ (H ++ [a]) → σ.heap a = some ⟨1, .ctor c⟩ → (∀ i ∈ is, i < c.objs.length)
        → (∀ σ' c',
          HeapOk S σ' (H ++ [a]) → Preserve σ σ' H
            → (∀ b d, b ∈ H → σ.heap b = some ⟨1, d⟩ → σ'.heap b = some ⟨1, d⟩)
            → σ.Changes σ' (σ.Reaches (.ptr a)) → σ'.heap a = some ⟨1, .ctor c'⟩ → c'.tag = c.tag
            → c'.objs.length = c.objs.length → c'.usizes = c.usizes → c'.scalars = c.scalars
            → K σ')
        → ReleaseFields a is σ K
  | [], σ, c, hok, ha, _, hK =>
    hK σ c hok (.refl _ _) (fun _ _ _ h => h) (.refl _ _) ha rfl rfl rfl rfl
  | i :: is, σ, c, hok, ha, hi, hK => by
    have hi0 : i < c.objs.length := hi i (by simp)
    have haH := hok.not_mem ha
    have hla := Heap.State.LiveFrom.of_mem (List.mem_append_right H (List.mem_singleton_self a)) ha
    have hmove := hok.erase_field ha hi0
    obtain ⟨σ₁, hd⟩ :=
      DecAll.exists hmove
        (by simpa using (hok.children a _ _ ha (.inl hla) (List.getElem_mem hi0)).1)
    obtain ⟨h1, h2, h3⟩ := DecAll.spec hmove hd
    have ha₁ := h3 a (.ctor { c with objs := c.objs.set i .erased }) (by simp) (by simp)
    have hd' : DecAll σ [c.objs[i]] (σ₁.set a ⟨1, .ctor c⟩) := by
      have := DecAll.set_other (d := .ctor c) hd (by simp) ha₁
      rwa [Heap.State.set_set, Heap.State.set_self ha] at this
    have hmod : (σ₁.set a ⟨1, .ctor c⟩).modifyCtor? (.ptr a) (·.setObj? i .erased) = some σ₁ := by
      simp only [Heap.State.modifyCtor?, Heap.State.set_heap, ↓ reduceIte, Heap.Ctor.setObj?, hi0,
        Heap.Val.erased, Heap.Val.isObj, and_self, Option.map_some, Heap.State.set_set]
      exact congrArg some (Heap.State.set_self ha₁)
    have hc₀ : σ.Changes (σ.set a ⟨1, .ctor { c with objs := c.objs.set i .erased }⟩)
        (σ.Reaches (.ptr a)) :=
      (Heap.State.Changes.set ha Nat.one_pos fun b hb => by
        rcases List.mem_or_eq_of_mem_set hb with hb | hb
        · exact hb
        · simp [Heap.Val.erased] at hb).mono fun b hb => by subst hb; exact .refl ha
    have hc₁ : σ.Changes σ₁ (σ.Reaches (.ptr a)) :=
      hc₀.trans ((DecAll.changes hd).mono fun b ⟨v, hv, hb⟩ => by
        simp only [List.mem_singleton] at hv
        subst hv
        exact .child ha (List.getElem_mem hi0) (hc₀.reaches hb))
    simp only [ReleaseFields, Heap.State.ctorOf?, ha, List.getElem?_eq_getElem hi0,
      Option.Holds_bind, Option.Holds_pure, Option.some.injEq, exists_eq_left']
    refine ⟨_, hd', _, hmod, ?_⟩
    refine ReleaseFields.of_spec_aux is σ₁ _ h1 ha₁
      (fun j hj => by simpa using hi j (by simp [hj]))
      fun σ' c' b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
        hK σ' c' b1 ?_ ?_ (hc₁.trans (b4.mono fun _ hb => hc₁.reaches hb)) b5 b6 (by simpa using b7)
          b8 b9
    · have p₀ : Preserve σ (σ.set a ⟨1, .ctor { c with objs := c.objs.set i .erased }⟩) H :=
        Preserve.set ha Nat.one_pos fun hp => absurd hp (hok.not_prot ha)
      exact p₀.trans ((h2.mono fun x hx => List.mem_append_left _ hx).trans b2)
    · intro b d hb hbd
      have hba : b ≠ a := by rintro rfl; exact haH hb
      exact b3 b d hb (h3 b d (List.mem_append_left _ hb) (by simp [hba, hbd]))

/--
The release of the fields of a `reset` of an object that only the held reference `a` refers to,
in weakest-precondition form.
-/
theorem ReleaseFields.of_spec
    {c : Heap.Ctor} {n : Nat} {K : Heap.State → Prop}
    (hok : HeapOk S σ (H ++ [a])) (ha : σ.heap a = some ⟨1, .ctor c⟩) (hn : n ≤ c.objs.length)
    (hK : ∀ σ' c',
      HeapOk S σ' (H ++ [a]) → Preserve σ σ' H
        → (∀ b d, b ∈ H → σ.heap b = some ⟨1, d⟩ → σ'.heap b = some ⟨1, d⟩)
        → σ.Changes σ' (σ.Reaches (.ptr a)) → σ'.heap a = some ⟨1, .ctor c'⟩ → c'.tag = c.tag
        → c'.objs.length = c.objs.length → c'.usizes = c.usizes → c'.scalars = c.scalars
        → K σ')
    : ReleaseFields a (List.range n) σ K := by
  exact ReleaseFields.of_spec_aux _ σ c hok ha (fun i hi => by simp at hi; omega) hK

/-! ## Footprints -/

theorem Heap.State.Persistent.set {b : Addr} (h : σ.Persistent b) (hba : b ≠ a) (o : Heap.Obj)
    : (σ.set a o).Persistent b := by
  obtain ⟨d, hd⟩ := h; exact ⟨d, by simp [hba, hd]⟩

theorem Heap.State.Persistent.free {b : Addr} (h : σ.Persistent b) (hba : b ≠ a)
    : (σ.free a).Persistent b := by
  obtain ⟨d, hd⟩ := h; exact ⟨d, by simp [hba, hd]⟩

theorem FootOk.refl (σ : Heap.State) (R : List Heap.Val) : FootOk σ σ R := by
  refine ⟨fun _ _ h _ => h, fun a o b hf ha hb => ?_⟩
  rcases hf with ⟨v, hv, hr⟩ | hn
  · cases hbs : σ.heap b with
    | none => exact .inl (.inr hbs)
    | some ob => exact .inl (.inl ⟨v, hv, hr.trans (.child ha hb (.refl hbs))⟩)
  · simp [hn] at ha

/-- An address that is unallocated now is in the footprint. -/
theorem FootOk.fresh (hf : FootOk σ₀ σ R) (ha : σ.heap a = none) : Footprint σ₀ R a := by
  cases h₀ : σ₀.heap a with
  | none => exact .inr h₀
  | some o => exact Classical.byContradiction fun hn => by simp [hf.unchanged a o h₀ hn] at ha

/-- Everything reachable from the footprint is in the footprint or persistent. -/
theorem FootOk.reaches
    {b : Addr}
    (hf : FootOk σ₀ σ R) (hok : HeapOk S σ H) (ha : Footprint σ₀ R a ∨ σ.Persistent a)
    (hr : σ.Reaches (.ptr a) b)
    : Footprint σ₀ R b ∨ σ.Persistent b := by
  suffices ∀ v,
      σ.Reaches v b → (∀ x, v = .ptr x → Footprint σ₀ R x ∨ σ.Persistent x)
        → Footprint σ₀ R b ∨ σ.Persistent b from
    this _ hr fun x hx => by cases hx; exact ha
  clear hr ha
  intro v h
  induction h with
  | refl _ => exact fun hv => hv _ rfl
  | child ho hc hr ih =>
    intro hv
    obtain ⟨y, rfl⟩ := hr.isPtr
    refine ih fun x hx => ?_
    cases hx
    rcases hv _ rfl with hfa | hp
    · exact hf.closed _ _ _ hfa ho hc
    · exact .inr (hok.persistent _ _ _ ho (hp.rc ho) hc)

/-- Setting an object in the footprint (or at a fresh address, see `FootOk.fresh`). -/
theorem FootOk.of_set
    {o : Heap.Obj}
    (hf : FootOk σ₀ σ R) (ha : Footprint σ₀ R a)
    (hch : ∀ b, Heap.Val.ptr b ∈ o.data.children → Footprint σ₀ R b ∨ σ.Persistent b)
    : FootOk σ₀ (σ.set a o) R := by
  have lift
      : ∀ b,
        Footprint σ₀ R b ∨ σ.Persistent b
          → Footprint σ₀ R b ∨ (σ.set a o).Persistent b := fun b h => by
    by_cases hba : b = a
    · subst hba; exact .inl ha
    · exact h.imp_right fun hp => hp.set hba o
  refine ⟨fun b ob hb hn => ?_, fun x ox b hfx hx hb => ?_⟩
  · have hba : b ≠ a := by rintro rfl; exact hn ha
    simp [hba, hf.unchanged b ob hb hn]
  · simp only [Heap.State.set_heap] at hx
    split at hx
    · cases hx; exact lift b (hch b hb)
    · exact lift b (hf.closed x ox b hfx hx hb)

theorem FootOk.free (hf : FootOk σ₀ σ R) (ha : Footprint σ₀ R a) : FootOk σ₀ (σ.free a) R := by
  refine ⟨fun b ob hb hn => ?_, fun x ox b hfx hx hb => ?_⟩
  · have hba : b ≠ a := by rintro rfl; exact hn ha
    simp [hba, hf.unchanged b ob hb hn]
  · have hxa : x ≠ a := by rintro rfl; simp at hx
    simp only [Heap.State.free_heap, hxa, ↓ reduceIte] at hx
    by_cases hba : b = a
    · subst hba; exact .inl ha
    · exact (hf.closed x ox b hfx hx hb).imp_right fun hp => hp.free hba

/-- A step that changes only footprint and persistent objects. -/
theorem FootOk.changes
    {S : Addr → Prop}
    (hf : FootOk σ₀ σ R) (hS : ∀ b, S b → Footprint σ₀ R b ∨ σ.Persistent b) (hc : σ.Changes σ' S)
    : FootOk σ₀ σ' R := by
  refine ⟨fun b ob hb hn => ?_, fun x ox b hfx hx hb => ?_⟩
  · have h := hf.unchanged b ob hb hn
    by_cases hS' : S b
    · obtain ⟨d, hd⟩ := (hS b hS').resolve_left hn
      rw [hc.persistent b d hd, ← hd, h]
    · rw [hc.outside b hS', h]
  · obtain ⟨o, h, hsub⟩ := hc.shrink x ox hx
    exact (hf.closed x o b hfx h (hsub b hb)).imp_right fun ⟨d, hd⟩ => ⟨d, hc.persistent b d hd⟩

theorem FootOk.decRef
    (hf : FootOk σ₀ σ R) (hok : HeapOk S σ H) (ha : Footprint σ₀ R a ∨ σ.Persistent a)
    (hd : DecRef σ a σ')
    : FootOk σ₀ σ' R := by
  exact hf.changes (fun b hb => hf.reaches hok ha hb) (DecRef.changes hd)

theorem FootOk.incAll
    (hf : FootOk σ₀ σ R) (hvs : ∀ v ∈ vs, ∀ a, v = .ptr a → Footprint σ₀ R a ∨ σ.Persistent a)
    (h : σ.incAll? vs = some σ')
    : FootOk σ₀ σ' R := by
  exact hf.changes
    (fun b hb => hvs _ (Heap.Val.mem_flatMap_addrs.1 hb) b rfl)
    (Heap.State.incAll?_changes h).1

/--
A call from `σ₁` with arguments `R'` whose footprint lies in the caller's footprint or is
persistent, and that keeps the persistent objects.
-/
theorem FootOk.trans
    {σ₁ σ₂ : Heap.State} {R' : List Heap.Val} (h₁ : FootOk σ₀ σ₁ R) (h₂ : FootOk σ₁ σ₂ R')
    (hR : ∀ v ∈ R', ∀ a, σ₁.Reaches v a → Footprint σ₀ R a ∨ σ₁.Persistent a)
    (hp : ∀ a d, σ₁.heap a = some ⟨0, d⟩ → σ₂.heap a = some ⟨0, d⟩)
    : FootOk σ₀ σ₂ R := by
  have lift : ∀ b, Footprint σ₁ R' b ∨ σ₂.Persistent b → Footprint σ₀ R b ∨ σ₂.Persistent b := by
    rintro b ((⟨v, hv, hr⟩ | hn) | hp')
    · exact (hR v hv b hr).imp_right fun ⟨d, hd⟩ => ⟨d, hp b d hd⟩
    · exact .inl (h₁.fresh hn)
    · exact .inr hp'
  refine ⟨fun a o ha hn => ?_, fun a o b hfa ha hb => ?_⟩
  · have h1 := h₁.unchanged a o ha hn
    by_cases hf : Footprint σ₁ R' a
    · rcases hf with ⟨v, hv, hr⟩ | hnone
      · obtain ⟨d, hd⟩ := (hR v hv a hr).resolve_left hn
        rw [hp a d hd, ← hd, h1]
      · simp [hnone] at h1
    · exact h₂.unchanged a o h1 hf
  · by_cases hf : Footprint σ₁ R' a
    · exact lift b (h₂.closed a o b hf ha hb)
    · obtain ⟨o₁, h1⟩ : ∃ o₁, σ₁.heap a = some o₁ := by
        cases h : σ₁.heap a with
        | none => exact absurd (.inr h) hf
        | some o₁ => exact ⟨o₁, rfl⟩
      have := h₂.unchanged a o₁ h1 hf
      rw [ha] at this
      cases this
      exact (h₁.closed a o b hfa h1 hb).imp_right fun ⟨d, hd⟩ => ⟨d, hp b d hd⟩

end Lean.Compiler.LCNF.Sem
