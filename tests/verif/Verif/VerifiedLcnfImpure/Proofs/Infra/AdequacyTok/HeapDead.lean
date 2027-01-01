module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimJump
import all Lean.Compiler.LCNF.Basic

/-! Changing an object that nothing held reaches, as the in-place updates of a reused token do. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

namespace Heap.State

variable {σ : Heap.State} {a : Addr} {o : Heap.Obj}

theorem Reaches.of_set_unreached
    (ha : (σ.heap a).isSome)
    {v : Heap.Val} {b : Addr} (h : (σ.set a o).Reaches v b) (hna : ¬ σ.Reaches v a)
    : σ.Reaches v b := by
  induction h with
  | @refl x ox hx =>
    have hxa : x ≠ a := by
      rintro rfl; obtain ⟨o₀, h₀⟩ := Option.isSome_iff_exists.1 ha; exact hna (.refl h₀)
    simp only [Heap.State.set_heap, hxa, ↓ reduceIte] at hx
    exact .refl hx
  | @child x ox w _ hx hw _ ih =>
    have hxa : x ≠ a := by
      rintro rfl; obtain ⟨o₀, h₀⟩ := Option.isSome_iff_exists.1 ha; exact hna (.refl h₀)
    simp only [Heap.State.set_heap, hxa, ↓ reduceIte] at hx
    exact .child hx hw (ih fun h => hna (.child hx hw h))

theorem Reaches.to_set_unreached
    {v : Heap.Val} {b : Addr} (h : σ.Reaches v b) (hna : ¬ σ.Reaches v a)
    : (σ.set a o).Reaches v b := by
  induction h with
  | @refl x ox hx =>
    have hxa : x ≠ a := by rintro rfl; exact hna (.refl hx)
    exact .refl (show (σ.set a o).heap x = some ox by simp [hxa, hx])
  | @child x ox w _ hx hw _ ih =>
    have hxa : x ≠ a := by rintro rfl; exact hna (.refl hx)
    exact .child (show (σ.set a o).heap x = some ox by simp [hxa, hx]) hw
      (ih fun h => hna (.child hx hw h))

theorem LiveFrom.set_unreached_iff
    {H : List Addr} (ha : (σ.heap a).isSome) (hnl : ¬ σ.LiveFrom H a) (x : Addr)
    : (σ.set a o).LiveFrom H x ↔ σ.LiveFrom H x := by
  constructor
  · rintro ⟨r, hr, hx⟩; exact ⟨r, hr, hx.of_set_unreached ha fun h => hnl ⟨r, hr, h⟩⟩
  · rintro ⟨r, hr, hx⟩; exact ⟨r, hr, hx.to_set_unreached fun h => hnl ⟨r, hr, h⟩⟩

end Heap.State

/-- Changing the data of an object with a positive count that no held reference reaches. -/
theorem HeapOk.set_dead
    {σ : Heap.State} {H : List Addr} {a : Addr} {o : Heap.Obj} {d : Heap.ObjData}
    (hok : HeapOk S σ H) (ha : σ.heap a = some o) (hrc : 0 < o.rc) (hnl : ¬ σ.LiveFrom H a)
    (hcl : d.CloOk S)
    : HeapOk S (σ.set a ⟨o.rc, d⟩) H := by
  have has : (σ.heap a).isSome := by simp [ha]
  have hiff := Heap.State.LiveFrom.set_unreached_iff (o := ⟨o.rc, d⟩) has hnl
  have hnl' : ¬ (σ.set a ⟨o.rc, d⟩).LiveFrom H a := fun h => hnl ((hiff a).1 h)
  obtain ⟨⟨D, hD, hc⟩, hch, hp, hh, hcls⟩ := hok
  have haD : a ∈ D := (hD.2 a).2 has
  refine ⟨
    ⟨_, hD.set a ⟨o.rc, d⟩, fun b ob hb hrcb => ?_⟩,
    fun x ox v hx hl hv => ?_,
    fun x ox c hx hrc0 hc' => ?_,
    fun c hc' => Heap.State.isSome_set (hh c hc') a _,
    fun x ox hx => ?_
  ⟩
  · have hle :=
      Heap.State.liveRefs_set (H := H) (H' := H) hD a ⟨o.rc, d⟩ (fun x _ h => (hiff x).1 h) b
    have h0 : (σ.set a ⟨o.rc, d⟩).liveTerm H b a = 0 := by simp [Heap.State.liveTerm, hnl']
    rw [h0] at hle
    simp only [haD, ↓ reduceIte] at hle ⊢
    by_cases hba : b = a
    · grind [Heap.State.set_heap, Option.some.injEq]
    · grind [Heap.State.set_heap]
  · have hxa : x ≠ a := by
      rintro rfl
      simp only [Heap.State.set_heap, ↓ reduceIte, Option.some.injEq] at hx
      subst hx
      rcases hl with hl | hl
      · exact hnl' hl
      · simp at hl; omega
    simp only [Heap.State.set_heap, hxa, ↓ reduceIte] at hx
    obtain ⟨h1, h2⟩ := hch x ox v hx (hl.imp_left (hiff x).1) hv
    exact ⟨h1, fun c hc' => Heap.State.isSome_set (h2 c hc') a _⟩
  · have hxa : x ≠ a := by grind [Heap.State.set_heap, Option.some.injEq]
    simp only [Heap.State.set_heap, hxa, ↓ reduceIte] at hx
    obtain ⟨d', hd'⟩ := hp x ox c hx hrc0 hc'
    have hca : c ≠ a := by rintro rfl; rw [ha] at hd'; cases hd'; simp at hrc
    exact ⟨d', by simp [hca, hd']⟩
  · simp only [Heap.State.set_heap] at hx
    split at hx
    · cases hx; exact hcl
    · exact hcls x ox hx

section

variable
  {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
  {E : List Addr}

/-- Changing an object that no held reference reaches and no variable points to keeps the frame. -/
theorem FrameOk.set_dead
    (hF : FrameOk S σ Fp Γ ρp ρh E)
    {xs : List FVarId} (hc : Covers Γ xs)
    {a : Addr} {o : Heap.Obj} {d : Heap.ObjData}
    (ha : σ.heap a = some o) (hrc : 0 < o.rc) (hnl : ¬ σ.LiveFrom (E ++ frameHandles Γ ρh xs) a)
    (hnv : ∀ y j, Γ y = some j → ρh y ≠ some (.ptr a)) (hcl : d.CloOk S)
    : FrameOk S (σ.set a ⟨o.rc, d⟩) Fp Γ ρp ρh E ∧ Preserve σ (σ.set a ⟨o.rc, d⟩) E := by
  have hok := hF.heap_of_covers hc
  have hpres : Preserve σ (σ.set a ⟨o.rc, d⟩) (E ++ frameHandles Γ ρh xs) := by
    refine ⟨rfl, fun b d' hb => ?_, fun b ob hb hprot => ?_⟩
    · have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb; simp at hrc
      simp [hba, hb]
    · have hba : b ≠ a := by
        rintro rfl
        rcases hprot with ⟨d', hd'⟩ | hl
        · rw [ha] at hd'; cases hd'; simp at hrc
        · exact hnl hl
      exact ⟨ob, by simp [hba, hb], rfl⟩
  refine ⟨
    hF.step hc (hok.set_dead ha hrc hnl hcl) hpres fun x i b d' hx _ hxb hbd => ?_,
    hpres.mono fun _ h => List.mem_append_left _ h
  ⟩
  have hba : b ≠ a := by rintro rfl; exact hnv x i hx hxb
  simp [hba, hbd]

end

end Lean.Compiler.LCNF.Sem
