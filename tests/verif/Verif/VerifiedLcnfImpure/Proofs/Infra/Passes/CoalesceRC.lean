module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Lean.Compiler.LCNF.Semantics.Builtins
public import Verif.VerifiedLcnfImpure.Passes.CoalesceRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Exchange
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Correct
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.BorrowSyntax
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.BorrowTyped
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Pass
import all Lean.Compiler.LCNF.Basic

/-!
The `coalesceRC` pass (`coalesceRC_correct`): factored into
1. pure Stage 1 RC rewrites (`d_coal := d.map CoalSpec.Decl.stage1`, composing
   `borrowProjectionChain?`, `inc`/`dec` coalescing, and `borrowDiscr?`), which preserve
   `Decls.WF`, `Decl.ImpureTypesKnown`, `Decl.IndicesInBounds`, `CoalSpec.Decl.DecsDead`,
   `Decl.RcTypedTok`, `SigsKept`, `Decls.NullaryIn`, and `Impure.ModuleOk`; and
2. Stage 2 heap-level rewrites (`coalesceRefField?` and `coalesceArrayExchange?`, captured by
   `CoalSpec.DeclsExchRel`), which preserve `Decls.WF`, `Decl.ImpureTypesKnown`,
   `Decl.IndicesInBounds`, `CoalSpec.Decl.DecsDead`, `StoreEq`, `NGLe`/`NGenFresh`, declaration
   names/signatures, and refine `d_coal` at the Heap level under `Heap.Env.withBuiltins` given
   `BuiltinSigsAgree`, builtin non-multi-return layouts, and monotonicity of `Δ₀ ``ST.Prim.Ref.get`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

/--
Factored correctness summary for `coalesceRC.run d ctx s = .ok (d', s')` via the intermediate
Stage 1 module `d_coal` (after `borrowProj`, `coal`, and `borrowDiscr`, before `coalesceRefField?`
and `coalesceArrayExchange?`).
-/
structure CoalesceRCOut
    (d : Array (Decl .impure)) (s : CompilerM.State)
    (d_coal d' : Array (Decl .impure)) (s' : CompilerM.State) : Prop where
  coal_wf : Decls.WF d_coal
  coal_impureTypesKnown : ∀ x ∈ d_coal, Decl.ImpureTypesKnown x
  coal_indicesInBounds : ∀ x ∈ d_coal, Decl.IndicesInBounds x
  coal_decsDead : ∀ x ∈ d_coal, CoalSpec.Decl.DecsDead x
  coal_typed : ∀ x ∈ d_coal, Decl.RcTypedTok s.sigs x
  coal_sigsKept : SigsKept d d_coal
  coal_nullaryIn : ∀ P, Decls.NullaryIn P d → Decls.NullaryIn P d_coal
  coal_impureOk : ∀ Δ, Impure.ModuleOk s.sigs Δ d → Impure.ModuleOk s.sigs Δ d_coal
  wf : Decls.WF d'
  impureTypesKnown : ∀ x ∈ d', Decl.ImpureTypesKnown x
  indicesInBounds : ∀ x ∈ d', Decl.IndicesInBounds x
  decsDead : ∀ x ∈ d', CoalSpec.Decl.DecsDead x
  store : StoreEq s s'
  ngle : NGLe s.ngen s'.ngen
  ngenFresh : ∀ x ∈ d', NGenFresh s'.ngen x
  sigs : d'.toList.map (fun x => (x.name, x.params, x.type)) =
    d_coal.toList.map (fun x => (x.name, x.params, x.type))
  names : ∀ x ∈ d, ∃ x' ∈ d', x'.name = x.name
  heapOk : BuiltinSigsAgree s.impureSigs →
    (∀ f ∈ builtinNames, s.resultLayouts[f]? = none) →
    ∀ Δ₀, CoalSpec.HeapSpecMono (Δ₀ ``ST.Prim.Ref.get) →
      Heap.ModuleOk s.sigs (Heap.Env.withBuiltins Δ₀) d_coal →
        Heap.ModuleOk s.sigs (Heap.Env.withBuiltins Δ₀) d'

theorem heapSpecMono_ofImpure {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop}
    {Init : Name → Prop} {Δp : Impure.Env} (f : Name)
    : CoalSpec.HeapSpecMono (Heap.ofImpure S consts G Init Δp f) := by
  rintro args t σ P Q hPQ ⟨hc, ps, pargs, Qp, E, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  exact ⟨hc, ps, pargs, Qp, E, h₁, h₂, h₃, h₄, h₅, h₆, fun t' r σ' h => hPQ _ _ _ (h₇ t' r σ' h)⟩

private theorem decl_stage1_ngenFresh {g : NameGenerator} {x : Decl .impure}
    (h : NGenFresh g x) : NGenFresh g (CoalSpec.Decl.stage1 x) := by
  intro y hy i hi
  apply h y _ i hi
  simp only [Decl.vars, CoalSpec.Decl.stage1, CoalSpec.Decl.borrowDiscr, CoalSpec.Decl.coal,
    CoalSpec.Decl.borrowProj, List.mem_append] at hy ⊢
  rcases hy with hp | hb
  · exact .inl hp
  · right
    cases hv : x.value with
    | code c =>
      simp only [DeclValue.mapCode, hv] at hb
      rw [CoalSpec.Code.borrowDiscr_binders,
        (CoalSpec.coal_rel (fun _ => 0) (fun _ => 0) (CoalSpec.Code.borrowProj c)).binders,
        CoalSpec.Code.borrowProj_binders] at hb
      exact hb
    | extern e =>
      simp only [DeclValue.mapCode, hv] at hb
      exact hb

theorem coalesceRC_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : coalesceRC.run d ctx s = .ok (d', s'))
    (hwf : Decls.WF d)
    (htk : ∀ x ∈ d, Decl.ImpureTypesKnown x)
    (hib : ∀ x ∈ d, Decl.IndicesInBounds x)
    (hdd : ∀ x ∈ d, CoalSpec.Decl.DecsDead x)
    (hty : ∀ x ∈ d, Decl.RcTypedTok s.sigs x)
    (hng : ∀ x ∈ d, NGenFresh s.ngen x) :
    ∃ d_coal : Array (Decl .impure), CoalesceRCOut d s d_coal d' s' := by
  obtain ⟨hrel, hst⟩ := coalesceRC_run_exchRel h
  let d_coal := d.map CoalSpec.Decl.stage1
  have hcoal_wf : Decls.WF d_coal := by
    refine ⟨?_, fun x' hx' => ?_⟩
    · have : d_coal.toList.map (·.name) = d.toList.map (·.name) := by
        simp [d_coal, Function.comp_def, CoalSpec.Decl.stage1, CoalSpec.Decl.borrowDiscr,
          CoalSpec.Decl.coal, CoalSpec.Decl.borrowProj]
      rw [this]
      exact hwf.namesNodup
    · obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
      exact CoalSpec.Decl.borrowDiscr_wf
        (CoalSpec.Decl.coal_wf (CoalSpec.Decl.borrowProj_wf (hwf.decls x hx)))
  have hcoal_tk : ∀ x ∈ d_coal, Decl.ImpureTypesKnown x := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
    exact CoalSpec.Decl.borrowDiscr_impureTypesKnown
      (CoalSpec.Decl.coal_impureTypesKnown (CoalSpec.Decl.borrowProj_impureTypesKnown (htk x hx)))
  have hcoal_ib : ∀ x ∈ d_coal, Decl.IndicesInBounds x := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
    exact CoalSpec.Decl.borrowDiscr_indicesInBounds
      (CoalSpec.Decl.coal_indicesInBounds (CoalSpec.Decl.borrowProj_indicesInBounds (hib x hx)))
  have hcoal_dd : ∀ x ∈ d_coal, CoalSpec.Decl.DecsDead x := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
    have hwf1 := CoalSpec.Decl.borrowProj_wf (hwf.decls x hx)
    have hwf2 := CoalSpec.Decl.coal_wf hwf1
    exact CoalSpec.Decl.borrowDiscr_decsDead hwf2
      (CoalSpec.Decl.coal_decsDead
        (CoalSpec.Decl.borrowProj_decsDead (hwf.decls x hx) (hdd x hx)))
  have hcoal_ty : ∀ x ∈ d_coal, Decl.RcTypedTok s.sigs x := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
    have hwf1 := CoalSpec.Decl.borrowProj_wf (hwf.decls x hx)
    have hwf2 := CoalSpec.Decl.coal_wf hwf1
    exact CoalSpec.Decl.borrowDiscr_rcTypedTok hwf2
      (CoalSpec.Decl.coal_rcTypedTok hwf1
        (CoalSpec.Decl.borrowProj_rcTypedTok (hwf.decls x hx) (hty x hx)))
  have hcoal_ng : ∀ x ∈ d_coal, NGenFresh s.ngen x := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
    exact decl_stage1_ngenFresh (hng x hx)
  have hcoal_sigs : SigsKept d d_coal := by
    refine ⟨by
        simp [d_coal, Function.comp_def, CoalSpec.Decl.stage1, CoalSpec.Decl.borrowDiscr,
          CoalSpec.Decl.coal, CoalSpec.Decl.borrowProj],
      fun x' hx' ⟨hsz, c', hv'⟩ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
    cases hv : x.value with
    | code c => exact ⟨x, hx, rfl, hsz, c, hv⟩
    | extern e =>
      simp [CoalSpec.Decl.stage1, CoalSpec.Decl.borrowDiscr, CoalSpec.Decl.coal,
        CoalSpec.Decl.borrowProj, DeclValue.mapCode, hv] at hv'
  have hcoal_null : ∀ P, Decls.NullaryIn P d → Decls.NullaryIn P d_coal := by
    intro P hP x' hx' c' hv'
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
    cases hv : x.value with
    | extern e =>
      simp [CoalSpec.Decl.stage1, CoalSpec.Decl.borrowDiscr, CoalSpec.Decl.coal,
        CoalSpec.Decl.borrowProj, DeclValue.mapCode, hv] at hv'
    | code c =>
      simp only [CoalSpec.Decl.stage1, CoalSpec.Decl.borrowDiscr, CoalSpec.Decl.coal,
        CoalSpec.Decl.borrowProj, DeclValue.mapCode, hv, DeclValue.code.injEq] at hv'
      subst hv'
      have h1 : Code.NullaryIn P (CoalSpec.Code.borrowProj c) :=
        CoalSpec.Code.borrowProj_allH (fun _ _ _ _ _ => trivial) c (hP x hx c hv)
      have h2 : Code.NullaryIn P (CoalSpec.Code.coal (fun _ => 0) (fun _ => 0) (CoalSpec.Code.borrowProj c)) :=
        (CoalSpec.coal_rel (fun _ => 0) (fun _ => 0) (CoalSpec.Code.borrowProj c)).nullaryIn h1
      exact CoalSpec.Code.borrowDiscr_allH (fun _ _ _ _ _ => trivial) _ h2
  have hcoal_impureOk : ∀ Δ, Impure.ModuleOk s.sigs Δ d → Impure.ModuleOk s.sigs Δ d_coal := by
    intro Δ hp
    refine ⟨fun x' hx' args t Q hΔ => ?_, fun x' hx' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
      exact CoalSpec.Decl.borrowDiscr_impureWp
        (CoalSpec.Decl.coal_impureWp
          (CoalSpec.Decl.borrowProj_impureWp (hp.1 x hx args t Q hΔ)))
    · obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hx'
      exact hp.2 x hx
  obtain ⟨hwf', htk', hib', hdd', hst, hngle, hng', hsigs', hnames', hheap'⟩ :=
    hrel.correct hst hcoal_wf hcoal_tk hcoal_ib hcoal_dd hcoal_ng
  refine ⟨d_coal, {
    coal_wf := hcoal_wf
    coal_impureTypesKnown := hcoal_tk
    coal_indicesInBounds := hcoal_ib
    coal_decsDead := hcoal_dd
    coal_typed := hcoal_ty
    coal_sigsKept := hcoal_sigs
    coal_nullaryIn := hcoal_null
    coal_impureOk := hcoal_impureOk
    wf := hwf'
    impureTypesKnown := htk'
    indicesInBounds := hib'
    decsDead := hdd'
    store := hst
    ngle := hngle
    ngenFresh := hng'
    sigs := hsigs'
    names := fun x hx =>
      hnames' (CoalSpec.Decl.stage1 x) (Array.mem_map.2 ⟨x, hx, rfl⟩)
    heapOk := hheap'
  }⟩

end Lean.Compiler.LCNF
