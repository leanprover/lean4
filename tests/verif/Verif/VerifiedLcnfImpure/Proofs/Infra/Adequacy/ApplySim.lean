module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.ApplyCall
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Consuming a closure, and the invariant `Held` of the values held by `lean_apply_n`. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType
open Heap (DecRef DecAll)

/-- Consuming the closure at `a`, held by the reference `a`, hands over its fixed arguments. -/
theorem consumeClo_spec
    {σ : Heap.State} {H : List Addr} {a : Addr} {rc : Nat} {f : Name} {arity : Nat}
    {ys : List Heap.Val} {K : Heap.State → Prop}
    (hok : HeapOk S σ (H ++ [a])) (ha : σ.heap a = some ⟨rc, .clo f arity ys⟩)
    (hK : ∀ σ₁,
      HeapOk S σ₁ (H ++ ys.flatMap Heap.Val.addrs) → Preserve σ σ₁ (H ++ ys.flatMap Heap.Val.addrs)
        → (∀ b d, b ∈ H → σ.heap b = some ⟨1, d⟩ → σ₁.heap b = some ⟨1, d⟩)
        → σ.Changes σ₁ (σ.Reaches (.ptr a))
        → K σ₁)
    : if rc = 1 then K (σ.free a)
      else ∃ σ₁ σ₂, σ.incAll? ys = some σ₁ ∧ DecRef σ₁ a σ₂ ∧ K σ₂ := by
  have hla : σ.LiveFrom (H ++ [a]) a := .of_mem (by simp) ha
  have hys : ∀ v ∈ ys, v.isObj ∧ ∀ c, v = .ptr c → σ.Prot (H ++ [a]) c := fun v hv => by
    obtain ⟨h1, h2⟩ := hok.children a _ v ha (.inl hla) hv
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h2 c hc)
    exact (Heap.State.Prot.of_mem (by simp) (by simp [ha])).reaches hok
      (.child ha (hc ▸ hv) (.refl ho))
  by_cases hrc : rc = 1
  · subst hrc
    simp only [↓reduceIte]
    obtain ⟨hok', hnl⟩ := hok.zombie ha
    have haH := hok.not_mem ha
    refine hK _ (hok.free_one ha) (Preserve.free ha (by simp) fun hp => ?_)
      (fun b d hb hbd => ?_)
      ((Heap.State.Changes.free ha (by simp)).mono fun b hb => by rw [hb]; exact .refl ha)
    · rcases hp with hp | hl
      · exact absurd (hp.rc ha) (by simp)
      · exact hnl hl
    · have hba : b ≠ a := by rintro rfl; exact haH hb
      simp [hba, hbd]
  · simp only [hrc, ↓reduceIte]
    obtain ⟨σ₁, hinc, hok₁, hpres₁, hrc₁⟩ := hok.incAll hys
    have hok₁' : HeapOk S σ₁ ((H ++ ys.flatMap Heap.Val.addrs) ++ [a]) :=
      hok₁.perm (List.perm_iff_count.2 fun c => by simp only [List.count_append]; omega)
    obtain ⟨σ₂, hdec⟩ := DecRef.exists hok₁'
    obtain ⟨hok₂, hpres₂, hrc₂⟩ := DecRef.spec hok₁' hdec
    obtain ⟨hch₁, hkeep₁⟩ := Heap.State.incAll?_changes hinc
    refine ⟨σ₁, σ₂, hinc, hdec, hK σ₂ hok₂ ?_ (fun b d hb hbd => ?_) ?_⟩
    · refine ⟨
        hpres₂.1.trans hpres₁.1,
        fun c d hc => hpres₂.2.1 c d (hpres₁.2.1 c d hc),
        fun c o hc hp => ?_
      ⟩
      obtain ⟨o₁, ho₁, hd₁⟩ := hkeep₁ c o hc
      have hp₁ : σ₁.Prot (H ++ ys.flatMap Heap.Val.addrs) c := by
        rcases hp with ⟨d, hd⟩ | ⟨r, hr, hreach⟩
        · exact .inl ⟨d, hpres₁.2.1 c d hd⟩
        · refine .inr ⟨r, hr, hreach.frame fun x ox _ hx => ?_⟩
          obtain ⟨o', h1, h2⟩ := hkeep₁ x ox hx
          exact ⟨o', h1, h2⟩
      obtain ⟨o₂, ho₂, hd₂⟩ := hpres₂.2.2 c o₁ ho₁ hp₁
      exact ⟨o₂, ho₂, hd₂.trans hd₁⟩
    · have hbys : b ∉ ys.flatMap Heap.Val.addrs := fun hm' => by
        have hv := Heap.Val.mem_flatMap_addrs.1 hm'
        by_cases hr0 : rc = 0
        · subst hr0
          obtain ⟨d', hd'⟩ := hok.persistent a _ b ha rfl hv
          rw [hbd] at hd'
          cases hd'
        · exact (hok.unique (List.mem_append_left _ hb) hbd).2 a _ _ ha (by simp; omega) hla hv rfl
      exact hrc₂ b d (List.mem_append_left _ hb) (hrc₁ b d hbd hbys)
    · refine (hch₁.mono fun b hb => ?_).trans ((DecRef.changes hdec).mono fun b hb => ?_)
      · obtain ⟨v, hv, rfl⟩ : ∃ v ∈ ys, v = .ptr b := by
          have := Heap.Val.mem_flatMap_addrs.1 hb; exact ⟨_, this, rfl⟩
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ((hok.children a _ _ ha (.inl hla) hv).2 b rfl)
        exact .child ha hv (.refl ho)
      · exact hch₁.reaches hb

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop}
  {σ₀ : Heap.State} {R : List Heap.Val} {E E' U : List Addr}

/--
The references `E'` are held by the callers and the rest of the frame, and the values `vs` by
the application; `U` are objects of the frame with count one that the values cannot reach.
-/
structure Held
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ : Heap.State) (R : List Heap.Val) (E E' U : List Addr) (σ : Heap.State) (vs : List Heap.Val)
    : Prop where
  heap : HeapOk S σ (E' ++ vs.flatMap Heap.Val.addrs)
  sub : ∀ a ∈ E, a ∈ E'
  foot : FootOk σ₀ σ R
  glob : GlobalsOk σ S consts G Init
  pres : Preserve σ₀ σ E
  reach : ∀ v ∈ vs, ∀ b, σ.Reaches v b → Footprint σ₀ R b ∨ σ.Persistent b
  utok : ∀ t ∈ U, t ∈ E' ∧ (∃ d, σ.heap t = some ⟨1, d⟩) ∧ ∀ v ∈ vs, ¬ σ.Reaches v t
  obj : ∀ v ∈ vs, v.isObj

/-- What holds when `lean_apply_n`, started in `σ`, returns `r` in `σ'` with the trace `t`. -/
structure ApplyPost
    (S : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (σ₀ : Heap.State) (R : List Heap.Val) (E E' U : List Addr) (σ : Heap.State) (Kp : Impure.Post)
    (t : Impure.Trace) (r : Heap.Val) (σ' : Heap.State)
    : Prop where
  held : Held S consts G Init σ₀ R E E' U σ' [r]
  val : ∃ pr, Kp t pr ∧ ValRep σ' pr r
  pres : Preserve σ σ' E'
  untouched : ∀ t ∈ U, σ'.heap t = σ.heap t

theorem ApplyPost.trans
    {σ σ₁ σ' : Heap.State} {Kp : Impure.Post} {t : Impure.Trace} {r : Heap.Val}
    (h : ApplyPost S consts G Init σ₀ R E E' U σ₁ Kp t r σ') (hp : Preserve σ σ₁ E')
    (hu : ∀ t ∈ U, σ₁.heap t = σ.heap t)
    : ApplyPost S consts G Init σ₀ R E E' U σ Kp t r σ' :=
  ⟨h.held, h.val, hp.trans h.pres, fun t ht => (h.untouched t ht).trans (hu t ht)⟩

theorem ObjsRep.append {σ : Heap.State}
    : ∀ {ps qs : List Impure.Val} {vs ws : List Heap.Val},
      ObjsRep σ ps vs → ObjsRep σ qs ws → ObjsRep σ (ps ++ qs) (vs ++ ws)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, ⟨h₁, h₂⟩, h => ⟨h₁, ObjsRep.append h₂ h⟩
  | [], _, _ :: _, _, h, _
  | _ :: _, _, [], _, h, _ =>
    h.elim

theorem ObjsRep.take {σ : Heap.State}
    : ∀ {ps : List Impure.Val} {vs : List Heap.Val} (n : Nat),
      ObjsRep σ ps vs → ObjsRep σ (ps.take n) (vs.take n)
  | [], [], n, h => by cases n <;> exact h
  | _ :: _, _ :: _, 0, _ => trivial
  | _ :: _, _ :: _, n + 1, ⟨h₁, h₂⟩ => ⟨h₁, ObjsRep.take n h₂⟩
  | [], _ :: _, _, h
  | _ :: _, [], _, h =>
    h.elim

theorem ObjsRep.drop {σ : Heap.State}
    : ∀ {ps : List Impure.Val} {vs : List Heap.Val} (n : Nat),
      ObjsRep σ ps vs → ObjsRep σ (ps.drop n) (vs.drop n)
  | [], [], n, h => by cases n <;> exact h
  | _ :: _, _ :: _, 0, h => h
  | _ :: _, _ :: _, n + 1, ⟨_, h₂⟩ => ObjsRep.drop n h₂
  | [], _ :: _, _, h
  | _ :: _, [], _, h =>
    h.elim

end

end Lean.Compiler.LCNF.Sem
