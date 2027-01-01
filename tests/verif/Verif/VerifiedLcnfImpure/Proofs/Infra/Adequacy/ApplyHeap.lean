module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.HeapExtra
import all Lean.Compiler.LCNF.Basic

/-!
Heap-level facts for `lean_apply_n`: objects that no held reference reaches (a closure that was
just allocated, or a closure whose fixed arguments were handed to a call) do not count.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Heap

/--
Giving up the reference to an object with count one in exchange for its children's
references: the object stays allocated but becomes unreachable.
-/
theorem HeapOk.zombie
    {σ : Heap.State} {H : List Addr} {a : Addr} {d : ObjData}
    (hok : HeapOk S σ (H ++ [a])) (ha : σ.heap a = some ⟨1, d⟩)
    : HeapOk S σ (H ++ d.children.flatMap Val.addrs)
      ∧ ¬ σ.LiveFrom (H ++ d.children.flatMap Val.addrs) a := by
  have hla := State.LiveFrom.of_mem (List.mem_append_right H (List.mem_singleton_self a)) ha
  have hu := hok.unique (by simp) ha
  have haH := hok.not_mem ha
  have hlive : ∀ x, σ.LiveFrom (H ++ d.children.flatMap Val.addrs) x → σ.LiveFrom (H ++ [a]) x := by
    rintro x ⟨r, hr, hx⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact ⟨r, List.mem_append_left _ hr, hx⟩
    · exact ⟨a, by simp, .child ha (Val.mem_flatMap_addrs.1 hr) hx⟩
  have hna
      : ∀ x o b,
        σ.heap x = some o → (σ.LiveFrom (H ++ [a]) x ∨ o.rc = 0) → Val.ptr b ∈ o.data.children
          → b ≠ a := by
    rintro x o b hx hl hb rfl
    by_cases hrc : o.rc = 0
    · obtain ⟨d', hd'⟩ := hok.persistent x o b hx hrc hb; simp [ha] at hd'
    · exact hu.2 x o _ hx (Nat.pos_of_ne_zero hrc) (hl.resolve_right hrc) hb rfl
  have hnl : ¬ σ.LiveFrom (H ++ d.children.flatMap Val.addrs) a := by
    rintro ⟨r, hr, hreach⟩
    rcases hreach.last' with h | ⟨b, o, hrb, hb, hab⟩
    · cases h
      rcases List.mem_append.1 hr with hr | hr
      · exact haH hr
      · exact hna a _ a ha (.inl hla) (Val.mem_flatMap_addrs.1 hr) rfl
    · exact hna b o a hb (.inl (hlive b ⟨r, hr, hrb⟩)) hab rfl
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcl⟩ := hok
  have haD : a ∈ D := (hD.2 a).2 (by simp [ha])
  refine ⟨
    ⟨
      ⟨D, hD, fun b o hb hrc => ?_⟩,
      fun x o v hx hl hv => hch x o v hx (hl.imp_left (hlive x)) hv,
      hp,
      fun b hb => ?_,
      hcl
    ⟩,
    hnl
  ⟩
  · have e1 := State.liveRefs_erase (σ := σ) (H := H ++ d.children.flatMap Val.addrs) haD b
    have e2 := State.liveRefs_erase (σ := σ) (H := H ++ [a]) haD b
    have e3 : σ.liveTerm (H ++ d.children.flatMap Val.addrs) b a = 0 := by
      simp [State.liveTerm, ha, hnl]
    have e4 := State.liveTerm_of_live ha Nat.one_pos hla b
    have e5
        : σ.liveRefs (H ++ d.children.flatMap Val.addrs) (D.erase a) b
          ≤ σ.liveRefs (H ++ [a]) (D.erase a) b :=
      State.liveRefs_mono (fun x _ _ _ h => hlive x h) b
    have := hc b o hb hrc
    simp only [List.count_append, List.count_singleton] at this ⊢
    simp only at e4
    split at this <;> omega
  · rcases List.mem_append.1 hb with hb | hb
    · exact hh b (List.mem_append_left _ hb)
    · exact (hch a _ _ ha (.inl hla) (Val.mem_flatMap_addrs.1 hb)).2 b rfl

/-- Reachability from live objects does not see a freshly allocated object. -/
theorem Heap.State.Reaches.of_set_fresh
    {σ : Heap.State} {H : List Addr} {b : Addr} {o : Obj}
    (hok : HeapOk S σ H) (hb : σ.heap b = none)
    : ∀ {r x : Addr}, (σ.set b o).Reaches (.ptr r) x → σ.LiveFrom H r → σ.Reaches (.ptr r) x := by
  intro r x h
  generalize hv : Val.ptr r = v at h
  induction h generalizing r with
  | refl ho =>
    cases hv
    intro hl
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (by obtain ⟨r', -, hr'⟩ := hl; exact hr'.target)
    exact .refl ho'
  | @child y oy v z hy hvc hz ih =>
    cases hv
    intro hl
    have hyb : y ≠ b := by
      rintro rfl
      obtain ⟨r', -, hr'⟩ := hl
      have := hr'.target
      simp [hb] at this
    simp only [State.set_heap, hyb, ↓ reduceIte] at hy
    obtain ⟨w, rfl⟩ := hz.isPtr
    obtain ⟨ow, how⟩ := Option.isSome_iff_exists.1 ((hok.children y oy _ hy (.inl hl) hvc).2 w rfl)
    have hl' : σ.LiveFrom H w := by
      obtain ⟨r', hr', hreach⟩ := hl
      exact ⟨r', hr', hreach.trans (.child hy hvc (.refl how))⟩
    exact .child hy hvc (ih rfl hl')

/-- Allocating an object that nothing refers to and that holds references it did not take. -/
theorem HeapOk.alloc_zombie
    {σ : Heap.State} {H : List Addr} {b : Addr} {d : ObjData}
    (hok : HeapOk S σ H) (hb : σ.heap b = none) (hcl : d.CloOk S)
    : HeapOk S (σ.set b ⟨1, d⟩) H ∧ (∀ x, (σ.set b ⟨1, d⟩).LiveFrom H x → σ.LiveFrom H x) := by
  have hlive : ∀ x, (σ.set b ⟨1, d⟩).LiveFrom H x → σ.LiveFrom H x := by
    rintro x ⟨r, hr, hx⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hok.handles r hr)
    exact ⟨r, hr, hx.of_set_fresh hok hb ⟨r, hr, .refl ho⟩⟩
  have hne : ∀ c, (σ.heap c).isSome → c ≠ b := by rintro c hc rfl; simp [hb] at hc
  have hbl : ¬ (σ.set b ⟨1, d⟩).LiveFrom H b := fun h => by
    have := (hlive b h); obtain ⟨_, _, hr⟩ := this; have := hr.target; simp [hb] at this
  refine ⟨?_, hlive⟩
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcls⟩ := hok
  refine ⟨
    ⟨_, hD.set b ⟨1, d⟩, fun c o hco hrc => ?_⟩,
    fun x o v hx hl hv => ?_,
    fun x o c hx hrc hc' => ?_,
    fun c hc' => State.isSome_set (hh c hc') b _,
    fun x o hx => ?_
  ⟩
  · have e := State.liveRefs_set hD b ⟨1, d⟩ (fun x _ h => hlive x h) c
    rw [State.liveTerm_none hb] at e
    have e2 : (σ.set b ⟨1, d⟩).liveTerm H c b = 0 := by simp [State.liveTerm, hbl]
    simp only [State.set_heap] at hco
    split at hco
    · cases hco
      subst c
      have h0 : (σ.set b ⟨1, d⟩).liveRefs H (if b ∈ D then D else b :: D) b = 0 :=
        State.liveRefs_eq_zero fun x o v hx _ hl hv hvb => by grind [State.set_heap]
      have h1 : H.count b = 0 := List.count_eq_zero.2 fun hm => hne b (hh b hm) rfl
      simp only
      omega
    · have := hc c o hco hrc
      omega
  · grind [State.set_heap]
  · simp only [State.set_heap] at hx
    split at hx
    · cases hx; simp at hrc
    · obtain ⟨d', hd'⟩ := hp x o c hx hrc hc'
      exact ⟨d', by simp [hne c (by simp [hd']), hd']⟩
  · simp only [State.set_heap] at hx
    split at hx
    · cases hx; exact hcl
    · exact hcls x o hx

/--
An unreachable object with count one becomes a held reference that holds its children's
references.
-/
theorem HeapOk.adopt
    {σ : Heap.State} {H : List Addr} {b : Addr} {d : ObjData}
    (hok : HeapOk S σ (H ++ d.children.flatMap Val.addrs)) (hb : σ.heap b = some ⟨1, d⟩)
    (hnl : ¬ σ.LiveFrom (H ++ d.children.flatMap Val.addrs) b) (hobj : ∀ v ∈ d.children, v.isObj)
    (hself : Val.ptr b ∉ d.children)
    : HeapOk S σ (H ++ [b]) := by
  have hlive
      : ∀ x,
        σ.LiveFrom (H ++ [b]) x → x = b ∨ σ.LiveFrom (H ++ d.children.flatMap Val.addrs) x := by
    rintro x ⟨r, hr, hx⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact .inr ⟨r, List.mem_append_left _ hr, hx⟩
    · rw [List.mem_singleton] at hr
      subst hr
      cases hx with
      | refl _ => exact .inl rfl
      | child ho hv hz =>
        rw [hb] at ho
        cases ho
        obtain ⟨w, rfl⟩ := hz.isPtr
        exact .inr ⟨w, List.mem_append_right _ (Val.mem_flatMap_addrs.2 hv), hz⟩
  have hbH : b ∉ H := fun h => hnl ⟨b, List.mem_append_left _ h, .refl hb⟩
  have hnp
      : ∀ x o,
        σ.heap x = some o → σ.LiveFrom (H ++ d.children.flatMap Val.addrs) x
          → Val.ptr b ∉ o.data.children := fun x o hx hl hv => by
    obtain ⟨r, hr, hreach⟩ := hl
    exact hnl ⟨r, hr, hreach.trans (.child hx hv (.refl hb))⟩
  have hbl : σ.LiveFrom (H ++ [b]) b := ⟨b, by simp, .refl hb⟩
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcl⟩ := hok
  have hbD : b ∈ D := (hD.2 b).2 (by simp [hb])
  refine ⟨⟨D, hD, fun c o hco hrc => ?_⟩, fun x o v hx hl hv => ?_, hp, fun c hc' => ?_, hcl⟩
  · have e1 := State.liveRefs_erase (σ := σ) (H := H ++ [b]) hbD c
    have e2 := State.liveRefs_erase (σ := σ) (H := H ++ d.children.flatMap Val.addrs) hbD c
    have e3 : σ.liveTerm (H ++ d.children.flatMap Val.addrs) c b = 0 := by
      simp [State.liveTerm, hb, hnl]
    have e4 := State.liveTerm_of_live hb Nat.one_pos hbl c
    simp only at e4
    have e5
        : σ.liveRefs (H ++ [b]) (D.erase b) c
          ≤ σ.liveRefs (H ++ d.children.flatMap Val.addrs) (D.erase b) c :=
      List.sum_map_le_sum_map fun x hx =>
        State.liveTerm_le_of rfl
          (fun _ _ _ h => by
            rcases hlive x h with rfl | h
            · rw [hD.1.mem_erase_iff] at hx; exact absurd rfl hx.1
            · exact h)
          c
    by_cases hcb : c = b
    · subst hcb
      rw [hb] at hco
      cases hco
      have h0 : σ.liveRefs (H ++ [c]) D c = 0 :=
        State.liveRefs_eq_zero fun x o v hx _ hl hv hvc => by grind
      simp only [List.count_append, List.count_singleton_self, List.count_eq_zero.2 hbH]
      omega
    · grind
  · rcases hl with hl | hl
    · rcases hlive x hl with rfl | hl'
      · rw [hb] at hx
        cases hx
        refine ⟨hobj v hv, fun c hc' => ?_⟩
        subst hc'
        exact hh c (List.mem_append_right _ (Val.mem_flatMap_addrs.2 hv))
      · exact hch x o v hx (.inl hl') hv
    · exact hch x o v hx (.inr hl) hv
  · rcases List.mem_append.1 hc' with hc' | hc'
    · exact hh c (List.mem_append_left _ hc')
    · rw [List.mem_singleton] at hc'; subst hc'; simp [hb]

/-- Freeing an object that no held reference reaches. -/
theorem HeapOk.free_zombie
    {σ : Heap.State} {H : List Addr} {a : Addr} {o : Obj}
    (hok : HeapOk S σ H) (ha : σ.heap a = some o) (hrc : 0 < o.rc) (hnl : ¬ σ.LiveFrom H a)
    : HeapOk S (σ.free a) H := by
  have hlive : ∀ x, (σ.free a).LiveFrom H x → σ.LiveFrom H x := by
    rintro x ⟨r, hr, hx⟩; exact ⟨r, hr, hx.of_free⟩
  have haH : a ∉ H := fun h => hnl ⟨a, h, .refl ha⟩
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcl⟩ := hok
  refine ⟨
    ⟨_, hD.free a, fun c oc hco hrc' => ?_⟩,
    fun x ox v hx hl hv => ?_,
    fun x ox c hx hrc0 hc' => ?_,
    fun c hc' => ?_,
    fun x ox hx => ?_
  ⟩
  · have e := State.liveRefs_free hD a (fun x _ h => hlive x h) c
    have hca : c ≠ a := by rintro rfl; simp at hco
    simp only [State.free_heap, hca, ↓ reduceIte] at hco
    have := hc c oc hco hrc'
    omega
  · have hxa : x ≠ a := by rintro rfl; simp at hx
    simp only [State.free_heap, hxa, ↓ reduceIte] at hx
    have hl' := hl.imp_left (hlive x)
    obtain ⟨h1, h2⟩ := hch x ox v hx hl' hv
    refine ⟨h1, fun c hc' => ?_⟩
    have hca : c ≠ a := by
      intro hcae
      rw [hcae] at hc'
      rcases hl' with hl' | hl'
      · obtain ⟨r, hr, hreach⟩ := hl'
        exact hnl ⟨r, hr, hreach.trans (.child hx (hc' ▸ hv) (.refl ha))⟩
      · obtain ⟨d', hd'⟩ := hp x ox a hx hl' (hc' ▸ hv); rw [ha] at hd'; cases hd'; simp at hrc
    simp [hca, h2 c hc']
  · have hxa : x ≠ a := by rintro rfl; simp at hx
    simp only [State.free_heap, hxa, ↓ reduceIte] at hx
    obtain ⟨d', hd'⟩ := hp x ox c hx hrc0 hc'
    have hca : c ≠ a := by rintro rfl; rw [ha] at hd'; cases hd'; simp at hrc
    exact ⟨d', by simp [hca, hd']⟩
  · have hca : c ≠ a := fun h => haH (h ▸ hc')
    simp [hca, hh c hc']
  · have hxa : x ≠ a := by rintro rfl; simp at hx
    simp only [State.free_heap, hxa, ↓ reduceIte] at hx
    exact hcl x ox hx

end Lean.Compiler.LCNF.Sem
