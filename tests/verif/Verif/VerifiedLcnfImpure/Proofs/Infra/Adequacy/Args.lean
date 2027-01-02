module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimLet
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The values of the arguments of an instruction at both levels. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- A relation between arguments and their values at both levels. -/
def ArgsRel (P : Arg .impure → Impure.Val → Heap.Val → Prop)
    : List (Arg .impure) → List Impure.Val → List Heap.Val → Prop
  | [], [], [] => True
  | a :: as, p :: ps, v :: vs => P a p v ∧ ArgsRel P as ps vs
  | _, _, _ => False

theorem ArgsRel.mono
    {P Q : Arg .impure → Impure.Val → Heap.Val → Prop} (h : ∀ a p v, P a p v → Q a p v)
    : ∀ {as pvs vs}, ArgsRel P as pvs vs → ArgsRel Q as pvs vs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h₁, h₂⟩ => ⟨h _ _ _ h₁, ArgsRel.mono h h₂⟩
  | [], _ :: _, _, h
  | [], [], _ :: _, h
  | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h =>
    h.elim

theorem ArgsRel.length {P : Arg .impure → Impure.Val → Heap.Val → Prop}
    : ∀ {as pvs vs}, ArgsRel P as pvs vs → pvs.length = as.length ∧ vs.length = as.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, h⟩ => by simp [h.length]
  | [], _ :: _, _, h
  | [], [], _ :: _, h
  | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h =>
    h.elim

/-- What is known about an argument and its values. -/
def ArgFacts
    (σ : Heap.State) (Fp : Addr → Prop) (Γ : RcCtx) (ρp : Impure.ValEnv) (ρh : Heap.ValEnv)
    (E : List Addr) (a : Arg .impure) (pv : Impure.Val) (v : Heap.Val)
    : Prop :=
  (a = .erased → pv = .erased ∧ v = .erased)
    ∧ ∀ y, a = .fvar y → ∃ i, Γ y = some i ∧ VarFacts σ Fp ρp ρh E y i pv v

theorem evalArgs_facts
    {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E : List Addr} (hF : FrameOk S σ Fp Γ ρp ρh E)
    : ∀ {as : List (Arg .impure)} {pvs : List Impure.Val},
      (∀ y, Arg.fvar y ∈ as → ∃ i, Γ y = some i ∧ i.IsLive) → as.mapM ρp.evalArg = some pvs
        → ∃ vs, as.mapM ρh.evalArg = some vs ∧ ArgsRel (ArgFacts σ Fp Γ ρp ρh E) as pvs vs
  | [], pvs, _, hp => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hp
    subst hp
    exact ⟨[], rfl, trivial⟩
  | a :: as, pvs, hl, hp => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq]
      at hp
    obtain ⟨p, hpa, ps, hps, rfl⟩ := hp
    obtain ⟨vs, hvs, hrel⟩ := evalArgs_facts hF (fun y hy => hl y (by simp [hy])) hps
    have : ∃ v, ρh.evalArg a = some v ∧ ArgFacts σ Fp Γ ρp ρh E a p v := by
      cases a with
      | erased =>
        simp only [Impure.ValEnv.evalArg, Option.some.injEq] at hpa
        subst hpa
        exact ⟨.erased, rfl, (fun _ => ⟨rfl, rfl⟩), fun _ h => by cases h⟩
      | fvar y =>
        obtain ⟨i, hi, hil⟩ := hl y (by simp)
        obtain ⟨pv, hv, hf⟩ := hF.facts hi hil
        simp only [Impure.ValEnv.evalArg] at hpa
        rw [hf.hp] at hpa
        cases hpa
        exact ⟨hv, hf.hh, (fun h => by cases h), fun y' h => by cases h; exact ⟨i, hi, hf⟩⟩
      | type _ h => nomatch h
    obtain ⟨v, hv, hfa⟩ := this
    refine ⟨v :: vs, ?_, hfa, hrel⟩
    simp [List.mapM_cons, hv, hvs]

theorem consumeArgs_live {Γ Γ₁ : RcCtx}
    : ∀ {as : List (Arg .impure)},
      Γ.consumeArgs as = some Γ₁ → ∀ y, Arg.fvar y ∈ as → ∃ i, Γ y = some i ∧ i.IsLive
  | [], _, y, hy => by simp at hy
  | a :: as, h, y, hy => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ₀, h₀, h₁⟩ := h
    have hW : Weak Γ Γ₀ := consumeArg_weak h₀
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [RcCtx.consumeArg, RcCtx.consume] at h₀
      obtain ⟨i, hi, ht, -⟩ := consumeN_spec h₀
      exact ⟨i, hi, by unfold VarInfo.IsLive; split <;> simp_all⟩
    · obtain ⟨i₀, hi₀, hl₀⟩ := consumeArgs_live h₁ y hy
      obtain ⟨i, hi, -, -, hle⟩ := hW y i₀ hi₀
      refine ⟨i, hi, ?_⟩
      unfold VarInfo.IsLive at hl₀ ⊢
      rcases i with ⟨m, _, _⟩
      rcases i₀ with ⟨m₀, _, _⟩
      cases m <;> cases m₀ <;> simp_all

/-- The values of object arguments: representations of objects in the footprint. -/
theorem ArgsRel.objs
    {σ : Heap.State} {Fp : Addr → Prop} {Γ : RcCtx} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv}
    {E : List Addr}
    : ∀ {as pvs vs},
      ArgsRel (ArgFacts σ Fp Γ ρp ρh E) as pvs vs → (∀ a ∈ as, Γ.ArgObj a)
        → ObjsRep σ pvs vs ∧ (∀ v ∈ vs, v.isObj) ∧ ∀ v ∈ vs, ∀ b, v = .ptr b → Fp b ∨ σ.Persistent b
  | [], [], [], _, _ => ⟨trivial, by simp, by simp⟩
  | a :: as, p :: ps, v :: vs, ⟨h₁, h₂⟩, hobj => by
    obtain ⟨r₁, r₂, r₃⟩ := ArgsRel.objs h₂ fun a ha => hobj a (by simp [ha])
    have : ObjRep σ p v ∧ v.isObj ∧ ∀ b, v = .ptr b → Fp b ∨ σ.Persistent b := by
      cases a with
      | erased =>
        obtain ⟨rfl, rfl⟩ := h₁.1 rfl
        exact ⟨rfl, rfl, fun _ h => by cases h⟩
      | fvar y =>
        obtain ⟨i, hi, hf⟩ := h₁.2 y rfl
        obtain ⟨j, hj, hjo⟩ := hobj (.fvar y) List.mem_cons_self
        rw [hi] at hj
        cases hj
        have hvo := hf.hty.kindOk.2 hjo.isObjTy
        exact ⟨(hf.rep).objRep hvo, hvo, (hf.fp)⟩
      | type _ h => nomatch h
    refine ⟨⟨this.1, r₁⟩, ?_, ?_⟩ <;> grind
  | [], _ :: _, _, h, _
  | [], [], _ :: _, h, _
  | _ :: _, [], _, h, _
  | _ :: _, _ :: _, [], h, _ =>
    h.elim

theorem Heap.State.Keeps.of_fresh
    {σ : Heap.State} {a : Addr} {o : Heap.Obj} (ha : σ.heap a = none) (v : Heap.Val)
    : σ.Keeps (σ.set a o) v := fun b o' _ hb => by
  have hba : b ≠ a := by rintro rfl; rw [ha] at hb; cases hb
  exact ⟨o', by simp [hba, hb], rfl⟩

theorem ObjsRep.frame_fresh
    {σ : Heap.State} {a : Addr} {o : Heap.Obj} (ha : σ.heap a = none)
    {pvs : List Impure.Val} {vs : List Heap.Val} (h : ObjsRep σ pvs vs)
    : ObjsRep (σ.set a o) pvs vs :=
  ObjsRep.frame pvs vs h fun v _ => Heap.State.Keeps.of_fresh ha v

theorem ArgsRel.exists_of_mem {P : Arg .impure → Impure.Val → Heap.Val → Prop}
    : ∀ {as pvs vs}, ArgsRel P as pvs vs → ∀ v ∈ vs, ∃ a ∈ as, ∃ p, P a p v
  | [], [], [], _ => by simp
  | a :: _, p :: _, v :: _, ⟨h₁, h₂⟩ => by
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨a, by simp, p, h₁⟩
    · obtain ⟨a', ha', p', h'⟩ := ArgsRel.exists_of_mem h₂ w hw
      exact ⟨a', by simp [ha'], p', h'⟩
  | [], _ :: _, _, h
  | [], [], _ :: _, h
  | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h =>
    h.elim

theorem frameHandles_count_two
    {Γ : RcCtx} {ρh : Heap.ValEnv} {a : Addr} {x y : FVarId}
    (hxy : x ≠ y) (hx : a ∈ varHandles Γ ρh x) (hy : a ∈ varHandles Γ ρh y)
    : ∀ {xs : List FVarId}, x ∈ xs → y ∈ xs → 2 ≤ (frameHandles Γ ρh xs).count a
  | [], h, _ => by simp at h
  | z :: xs, h₁, h₂ => by
    rw [frameHandles_cons, List.count_append]
    by_cases hzx : z = x
    · subst hzx
      have : y ∈ xs := (List.mem_cons.1 h₂).resolve_left (Ne.symm hxy)
      have h1 := List.count_pos_iff.2 hx
      have h2 := List.count_pos_iff.2 (mem_frameHandles this hy)
      omega
    · by_cases hzy : z = y
      · subst hzy
        have : x ∈ xs := (List.mem_cons.1 h₁).resolve_left (Ne.symm hzx)
        have h1 := List.count_pos_iff.2 hy
        have h2 := List.count_pos_iff.2 (mem_frameHandles this hx)
        omega
      · have :=
          frameHandles_count_two hxy hx hy ((List.mem_cons.1 h₁).resolve_left (Ne.symm hzx))
            ((List.mem_cons.1 h₂).resolve_left (Ne.symm hzy))
        omega

theorem ArgsRel.get {P : Arg .impure → Impure.Val → Heap.Val → Prop}
    : ∀ {as pvs vs} {i : Nat} {v : Heap.Val},
      ArgsRel P as pvs vs → vs[i]? = some v → ∃ a p, as[i]? = some a ∧ P a p v
  | [], [], [], _, _, _, h => by simp at h
  | a :: _, p :: _, w :: _, 0, v, ⟨h₁, _⟩, h => by grind
  | _ :: _, _ :: _, _ :: _, i + 1, v, ⟨_, h₂⟩, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact ArgsRel.get h₂ h
  | [], _ :: _, _, _, _, h, _
  | [], [], _ :: _, _, _, h, _
  | _ :: _, [], _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, h, _ =>
    h.elim

end Lean.Compiler.LCNF.Sem
