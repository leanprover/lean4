module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.ApplySim
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The steps of `lean_apply_n` on the held values: consuming a closure to hand over its fixed
arguments.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Heap (DecRef DecAll)

variable {v : Heap.Val} {σ : Heap.State}

theorem mem_addrs_of_mem {vs : List Heap.Val} {x : Addr} (hv : v ∈ vs) (hx : v = .ptr x)
    : x ∈ vs.flatMap Heap.Val.addrs :=
  Heap.Val.mem_flatMap_addrs.2 (hx ▸ hv)

theorem HeapOk.live_of_mem {H : List Addr} {x : Addr} (hok : HeapOk S σ H) (hx : x ∈ H)
    : σ.LiveFrom H x := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hok.handles x hx)
  exact .of_mem hx ho

theorem HeapOk.nil {H : List Addr} (hok : HeapOk S σ H) : HeapOk S σ [] :=
  hok.weaken (M := H) (by simp)

theorem keeps_of_live
    {σ' : Heap.State} {L : List Addr}
    (hp : Preserve σ σ' L) (hv : ∀ b, σ.Reaches v b → σ.LiveFrom L b)
    : σ.Keeps σ' v := fun c o hr hc =>
  hp.2.2 c o hc (.inr (hv c hr))

theorem keeps_of_handles
    {σ' : Heap.State} {L : List Addr} {vs : List Heap.Val}
    (hp : Preserve σ σ' (L ++ vs.flatMap Heap.Val.addrs))
    : ∀ v ∈ vs, σ.Keeps σ' v := by
  intro v hv
  refine keeps_of_live hp fun b hr => ?_
  obtain ⟨x, rfl⟩ := hr.isPtr
  exact ⟨x, List.mem_append_right _ (mem_addrs_of_mem hv rfl), hr⟩

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ : Heap.State} {R : List Heap.Val} {E E' U : List Addr}

variable {σ : Heap.State} {vs ys args : List Heap.Val} {a : Addr} {arity rc : Nat} {f : Name}

theorem Held.alloc_ptr
    (hh : Held S consts G Init σ₀ R E E' U σ vs)
    {v : Heap.Val} (hv : v ∈ vs)
    {x : Addr} (hx : v = .ptr x)
    : (σ.heap x).isSome :=
  hh.heap.handles x (List.mem_append_right _ (mem_addrs_of_mem hv hx))

/-- The fixed arguments of a held closure and the arguments of the application. -/
theorem Held.clo_sub
    (hh : Held S consts G Init σ₀ R E E' U σ (.ptr a :: args))
    (ha : σ.heap a = some ⟨rc, .clo f arity ys⟩)
    : ∀ v ∈ ys ++ args,
      v.isObj ∧ (∀ c, v = .ptr c → (σ.heap c).isSome)
        ∧ ∃ w ∈ Heap.Val.ptr a :: args, ∀ b, σ.Reaches v b → σ.Reaches w b := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · have hl : σ.LiveFrom (E' ++ (Heap.Val.ptr a :: args).flatMap Heap.Val.addrs) a :=
      hh.heap.live_of_mem (List.mem_append_right _ (mem_addrs_of_mem List.mem_cons_self rfl))
    obtain ⟨h1, h2⟩ := hh.heap.children a _ v ha (.inl hl) hv
    exact ⟨h1, h2, _, List.mem_cons_self, fun b hr => .child ha hv hr⟩
  · exact ⟨
      hh.obj v (List.mem_cons_of_mem _ hv),
      fun c hc => hh.alloc_ptr (List.mem_cons_of_mem _ hv) hc,
      v,
      List.mem_cons_of_mem _ hv,
      fun _ h => h
    ⟩

theorem Held.clo_reach
    (hh : Held S consts G Init σ₀ R E E' U σ (.ptr a :: args))
    (ha : σ.heap a = some ⟨rc, .clo f arity ys⟩)
    : (∀ v ∈ ys ++ args, ∀ b, σ.Reaches v b → Footprint σ₀ R b ∨ σ.Persistent b)
      ∧ ∀ t ∈ U, ∀ v ∈ ys ++ args, ¬ σ.Reaches v t := by
  refine ⟨fun v hv b hr => ?_, fun t ht v hv hr => ?_⟩
  · obtain ⟨-, -, w, hw, hwr⟩ := hh.clo_sub ha v hv
    exact hh.reach w hw b (hwr b hr)
  · obtain ⟨-, -, w, hw, hwr⟩ := hh.clo_sub ha v hv
    exact (hh.utok t ht).2.2 w hw (hwr t hr)

theorem consume_held
    {K : Heap.State → Prop}
    (hh : Held S consts G Init σ₀ R E E' U σ (.ptr a :: args))
    (ha : σ.heap a = some ⟨rc, .clo f arity ys⟩)
    (hK : ∀ σ₁,
      Held S consts G Init σ₀ R E E' U σ₁ (ys ++ args) → Preserve σ σ₁ E'
        → (∀ t ∈ U, σ₁.heap t = σ.heap t) → (∀ v ∈ ys ++ args, σ.Keeps σ₁ v)
        → σ.Changes σ₁ (σ.Reaches (.ptr a))
        → K σ₁)
    : if rc = 1 then K (σ.free a)
      else ∃ σ₁ σ₂, σ.incAll? ys = some σ₁ ∧ DecRef σ₁ a σ₂ ∧ K σ₂ := by
  have hok : HeapOk S σ ((E' ++ args.flatMap Heap.Val.addrs) ++ [a]) := hh.heap.perm_ptr
  obtain ⟨hreach, hun⟩ := hh.clo_reach ha
  refine consumeClo_spec hok ha fun σ₁ hok₁ hp₁ _ hch => ?_
  have hut : ∀ t ∈ U, σ₁.heap t = σ.heap t := fun t ht =>
    hch.outside t fun hr => (hh.utok t ht).2.2 _ List.mem_cons_self hr
  have hE : ∀ x ∈ E', x ∈ E' ++ args.flatMap Heap.Val.addrs ++ ys.flatMap Heap.Val.addrs :=
    fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)
  refine hK σ₁
    ⟨
      ?_,
      hh.sub,
      hh.foot.changes (fun b hb => hh.reach _ List.mem_cons_self b hb) hch,
      GlobalsOk.preserve hok.nil hh.glob (hp₁.mono fun _ h => by cases h),
      hh.pres.trans (hp₁.mono fun x hx => hE x (hh.sub x hx)),
      fun v hv b hr => ?_,
      fun t ht => ?_,
      fun v hv => (hh.clo_sub ha v hv).1
    ⟩
    (hp₁.mono hE) hut
    (fun v hv => ?_)
    hch
  · exact hok₁.perm (List.perm_iff_count.2 fun c => by
      simp only [List.flatMap_append, List.count_append]; omega)
  · rcases hreach v hv b (hch.reaches hr) with h | ⟨d, hd⟩
    · exact .inl h
    · exact .inr ⟨d, hch.persistent b d hd⟩
  · obtain ⟨h1, ⟨d, hd⟩, -⟩ := hh.utok t ht
    exact ⟨h1, ⟨d, (hut t ht).trans hd⟩, fun v hv hr => hun t ht v hv (hch.reaches hr)⟩
  · refine keeps_of_live hp₁ fun b hr => ?_
    obtain ⟨x, rfl⟩ := hr.isPtr
    refine ⟨x, ?_, hr⟩
    rcases List.mem_append.1 hv with hv | hv
    · exact List.mem_append_right _ (mem_addrs_of_mem hv rfl)
    · exact List.mem_append_left _ (List.mem_append_right _ (mem_addrs_of_mem hv rfl))

end

end Lean.Compiler.LCNF.Sem
