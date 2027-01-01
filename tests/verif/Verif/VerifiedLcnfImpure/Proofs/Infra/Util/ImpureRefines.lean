module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Basic

/-!
The shapes of the statements of the pass top files `Proofs/Infra/Passes/X.lean`: refinement at the
Impure level (`Impure.Refines`) and at the Heap level (`Heap.Refines`), passes that keep the names,
parameters and types of the declarations (`SigsKept`), and the calls without arguments of the code
of declarations (`Decls.NullaryIn`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/--
`d'` refines `d` at the Impure level for the signature `sig` and the contracts satisfying `C`.
-/
structure Impure.Refines (sig : Sigs) (C : Impure.Env → Prop) (d d' : Array (Decl .impure)) : Prop where
  plain : ∀ Δ, C Δ → Impure.ModuleOk sig Δ d → Impure.ModuleOk sig Δ d'

theorem Impure.Refines.refl (sig : Sigs) (C : Impure.Env → Prop) (d : Array (Decl .impure))
    : Impure.Refines sig C d d :=
  ⟨fun _ _ => id⟩

theorem Impure.Refines.trans
    {sig : Sigs} {C : Impure.Env → Prop} {d₁ d₂ d₃ : Array (Decl .impure)}
    (h₁ : Impure.Refines sig C d₁ d₂) (h₂ : Impure.Refines sig C d₂ d₃)
    : Impure.Refines sig C d₁ d₃ :=
  ⟨fun Δ hC h => h₂.plain Δ hC (h₁.plain Δ hC h)⟩

theorem Impure.Refines.mono
    {sig : Sigs} {C C' : Impure.Env → Prop} {d d' : Array (Decl .impure)}
    (h : Impure.Refines sig C d d') (hC : ∀ Δ, C' Δ → C Δ)
    : Impure.Refines sig C' d d' :=
  ⟨fun Δ hC' => h.plain Δ (hC Δ hC')⟩

/-- `d'` refines `d` at the Heap level. -/
structure Heap.Refines (d d' : Array (Decl .impure)) : Prop where
  plain : ∀ S (Δ : Heap.Env), Heap.ModuleOk S Δ d → Heap.ModuleOk S Δ d'

theorem Heap.Refines.trans
    {d₁ d₂ d₃ : Array (Decl .impure)} (h₁ : Heap.Refines d₁ d₂) (h₂ : Heap.Refines d₂ d₃)
    : Heap.Refines d₁ d₃ :=
  ⟨fun S Δ h => h₂.plain S Δ (h₁.plain S Δ h)⟩

/-- The calls without arguments of the code of `decls` satisfy `P`. -/
def Decls.NullaryIn (P : Name → Prop) (decls : Array (Decl .impure)) : Prop :=
  ∀ decl ∈ decls, ∀ c, decl.value = .code c → Code.NullaryIn P c

/--
`d'` has the names, parameters and types of `d`, and each constant of `d'` comes from a constant of
`d` with its name.
-/
structure SigsKept (d d' : Array (Decl .impure)) : Prop where
  sigs
    : d'.toList.map (fun x => (x.name, x.params, x.type))
      = d.toList.map (fun x => (x.name, x.params, x.type))
  consts : ∀ x' ∈ d', Decl.IsConst x' → ∃ x ∈ d, x.name = x'.name ∧ Decl.IsConst x

theorem SigsKept.trans {d₁ d₂ d₃ : Array (Decl .impure)} (h₁ : SigsKept d₁ d₂) (h₂ : SigsKept d₂ d₃)
    : SigsKept d₁ d₃ := ⟨
  h₂.sigs.trans h₁.sigs,
  fun x hx hc => by
    obtain ⟨y, hy, hn, hc⟩ := h₂.consts x hx hc
    obtain ⟨z, hz, hn', hc⟩ := h₁.consts y hy hc
    exact ⟨z, hz, hn'.trans hn, hc⟩
⟩

theorem SigsKept.exists_name
    {d d' : Array (Decl .impure)} (h : SigsKept d d') {x : Decl .impure} (hx : x ∈ d)
    : ∃ x' ∈ d', x'.name = x.name := by
  have hm : (x.name, x.params, x.type) ∈ d'.toList.map (fun x => (x.name, x.params, x.type)) := by
    rw [h.sigs]; exact List.mem_map_of_mem (Array.mem_toList_iff.2 hx)
  obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
  exact ⟨y, Array.mem_toList_iff.1 hy, congrArg Prod.fst he⟩

/-- `SigsKept` from output declarations that come from input declarations with their signature. -/
theorem SigsKept.of_decl_of
    {d d' : Array (Decl .impure)}
    (hsigs : d'.toList.map (fun x => (x.name, x.params, x.type))
      = d.toList.map (fun x => (x.name, x.params, x.type)))
    (h : ∀ x' ∈ d', ∃ x ∈ d,
      x'.name = x.name ∧ x'.params = x.params
        ∧ ((∃ c, x'.value = .code c) → ∃ c, x.value = .code c))
    : SigsKept d d' := ⟨
  hsigs,
  fun x' hx' ⟨hsz, hc⟩ => by
    obtain ⟨x, hx, hn, hp, hcd⟩ := h x' hx'
    exact ⟨x, hx, hn.symm, hp ▸ hsz, hcd hc⟩
⟩

theorem SigsKept.agrees
    {S : Sigs} {d d' : Array (Decl .impure)} (h : SigsKept d d') (hA : S.Agrees d)
    : S.Agrees d' := fun x hx => by
  have hm : (x.name, x.params, x.type) ∈ d.toList.map (fun x => (x.name, x.params, x.type)) := by
    rw [← h.sigs]; exact List.mem_map_of_mem (Array.mem_toList_iff.2 hx)
  obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨h₁, h₂, h₃⟩ := he
  rw [← h₁, ← h₂, ← h₃]
  exact hA y (Array.mem_toList_iff.1 hy)

end Lean.Compiler.LCNF.Sem

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

mutual

theorem Code.NullaryIn.mono_refs {P Q : Name → Prop}
    : ∀ {c : Code .impure},
      (∀ f, Code.Refs c f → P f → Q f) → Code.NullaryIn P c → Code.NullaryIn Q c
  | .let _ _, hPQ, h => ⟨
    fun f as hh hv has => hPQ f (.inl ⟨as, .inl hv⟩) (h.1 f as hh hv has),
    Code.NullaryIn.mono_refs (fun f hf => hPQ f (.inr hf)) h.2
  ⟩
  | .letValues _ _ _ k _, hPQ, h =>
    ⟨trivial, Code.NullaryIn.mono_refs (c := k) (fun f hf => hPQ f (.inr hf)) h.2⟩
  | .jp ⟨_, _, _, _, _⟩ _, hPQ, h => ⟨
    trivial,
    Code.NullaryIn.mono_refs (fun f hf => hPQ f (.inl hf)) h.2.1,
    Code.NullaryIn.mono_refs (fun f hf => hPQ f (.inr hf)) h.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨_⟩⟩, hPQ, h =>
    ⟨trivial, Alts.NullaryIn.mono_refs hPQ h.2⟩
  | .oset _ _ _ k _, hPQ, h
  | .uset _ _ _ k _, hPQ, h
  | .sset _ _ _ _ _ k _, hPQ, h
  | .setTag _ _ k _, hPQ, h
  | .inc _ _ _ _ k _, hPQ, h
  | .dec _ _ _ _ _ k _, hPQ, h
  | .del _ k _, hPQ, h =>
    ⟨trivial, Code.NullaryIn.mono_refs (c := k) hPQ h.2⟩
  | .jmp .., _, _
  | .return .., _, _
  | .returnValues .., _, _
  | .unreach .., _, _
  | .fun .., _, _ =>
    trivial

theorem Alts.NullaryIn.mono_refs {P Q : Name → Prop}
    : ∀ {alts : List (Alt .impure)},
      (∀ f, Alts.Refs alts f → P f → Q f) → Alts.NullaryIn P alts → Alts.NullaryIn Q alts
  | [], _, _ => trivial
  | .ctorAlt _ _ _ :: _, hPQ, h
  | .default _ :: _, hPQ, h
  | .alt _ _ _ _ :: _, hPQ, h => ⟨
    Code.NullaryIn.mono_refs (fun f hf => hPQ f (.inl hf)) h.1,
    Alts.NullaryIn.mono_refs (fun f hf => hPQ f (.inr hf)) h.2
  ⟩

end

end Lean.Compiler.LCNF.ExplicitBoxingSpec
