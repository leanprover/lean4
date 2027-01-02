module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Safe
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.HeapRenames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
import all Lean.Compiler.LCNF.Basic

/-!
`pushProj` refines the Heap-level semantics, for every contract environment: this covers its second
occurrence, which runs on code with reference counting instructions. The relation `HeapRefines`
instantiates `PushClosed` of `Proofs/Infra/Passes/PushProj/Code.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec.Refine

open Sem InternalizeSpec
open Sem.Heap

/-- `c'` refines `c` at the Heap level. -/
def HeapRefines (c c' : Code .impure) : Prop :=
  ∀ S (Δ : Env) rl? J ρ t Q σ, Code.Wp S Δ rl? J ρ t Q c σ → Code.Wp S Δ rl? J ρ t Q c' σ

theorem HeapRefines.refl (c : Code .impure) : HeapRefines c c := fun _ _ _ _ _ _ _ _ => id

theorem HeapRefines.trans {a b c : Code .impure} (h₁ : HeapRefines a b) (h₂ : HeapRefines b c)
    : HeapRefines a c := fun S Δ rl? J ρ t Q σ h =>
  h₂ S Δ rl? J ρ t Q σ (h₁ S Δ rl? J ρ t Q σ h)

theorem HeapRefines.attach (d : CodeDecl .impure) {T T' : Code .impure} (h : HeapRefines T T')
    : HeapRefines (attachCodeDecl d T) (attachCodeDecl d T') := by
  intro S Δ rl? J ρ t Q σ hw
  cases d with
  | «let» decl =>
    let .let K hK hty hk := hw
    exact .let K hK hty fun t' r σ' h' => h S Δ rl? J _ t' Q σ' (hk t' r σ' h')
  | letValues ps f args =>
    let .letValues K hvs hcall hk := hw
    exact .letValues K hvs hcall fun t' rvs σ' h' => h S Δ rl? J _ t' Q σ' (hk t' rvs σ' h')
  | jp decl =>
    simp only [attachCodeDecl] at hw ⊢
    rcases decl with ⟨j, n, ps, ty, b⟩
    exact Code.Wp.jp_of_refine (fun _ _ _ _ _ _ => id) (fun Jj => h S Δ rl? _ ρ t Q σ) hw
  | oset | uset | sset | setTag | inc | dec | del =>
    cases hw <;> first
      | exact .dec _ ‹_› ‹_› fun σ' h' => h S Δ rl? J ρ t Q σ' (‹∀ _, _ → _› σ' h')
      | exact .delPtr ‹_› ‹_› (h S Δ rl? J ρ t Q _ ‹_›)
      | exact .delBox ‹_› (h S Δ rl? J ρ t Q _ ‹_›)
      | (constructor <;> first | assumption | exact h S Δ rl? J ρ t Q _ ‹_›)
  | «fun» _ h => nomatch h

theorem HeapRefines.jpBody
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {ty : Expr} {b b' k : Code .impure}
    (h : HeapRefines b b')
    : HeapRefines (.jp ⟨j, n, ps, ty, b⟩ k) (.jp ⟨j, n, ps, ty, b'⟩ k) := fun S Δ rl? _ _ _ Q _ hw =>
  Code.Wp.jp_of_refine (fun _ _ _ σ' _ _ => h S Δ rl? _ _ _ Q σ') (fun _ => id) hw

theorem HeapRefines.cases
    {cs : Cases .impure} {alts' : Array (Alt .impure)}
    (h : AltsRel (fun _ => HeapRefines) cs.alts.toList alts'.toList)
    : HeapRefines (.cases cs) (.cases (cs.updateAlts alts')) := fun S Δ rl? J ρ t Q σ hw =>
  Code.Wp.cases_of_altsRel h (fun _ _ hr => hr S Δ rl? J ρ t Q σ) hw

/-! ## Moving a projection into the alternatives -/

/-- A projection is stuck or produces a unique value, and keeps the state. -/
theorem Heap.LetValue.wp_det_of_isProj
    {S : Sigs} {Δ : Env} {ρ : ValEnv} {type : Expr} {t : Impure.Trace} {σ : Heap.State}
    {K : Impure.Trace → Val → Heap.State → Prop}
    {v : LetValue .impure} (hv : IsProj v) (h : LetValue.wp S Δ ρ type v t σ K)
    : ∃ r, K t r σ ∧ ∀ K' : Impure.Trace → Val → Heap.State → Prop,
      K' t r σ → LetValue.wp S Δ ρ type v t σ K' := by
  cases v <;> simp only [IsProj] at hv
    <;> simp only [LetValue.wp, Option.Holds_bind] at h ⊢ <;> grind

section Sink

variable {b : LetDecl .impure} {cs : Cases .impure} {alts' : Array (Alt .impure)}

theorem sink_heapWp
    {S : Sigs} {Δ : Env} {rl? : Option ResultLayout} {t : Impure.Trace} {Q : Heap.Post}
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : ∀ (K : List (CodeDecl .impure)),
      SinkPast b K → (∀ e ∈ K, ∃ d, e = .let d ∧ IsProj d.value)
        → ∀ (J : JEnv) (ρ : ValEnv) (σ : Heap.State) (r : Val),
          r.HasTy b.type
            → (∀ K' : Impure.Trace → Val → Heap.State → Prop,
              K' t r σ → LetValue.wp S Δ ρ b.type b.value t σ K')
            → Code.Wp S Δ rl? J (ρ.set b.fvarId r) t Q (K.foldr attachCodeDecl (.cases cs)) σ
            → Code.Wp S Δ rl? J ρ t Q (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) σ
  | [], _, _, J, ρ, σ, r, hrty, hv, hw => by
    simp only [List.foldr_nil] at hw ⊢
    rw [Code.Wp.cases_iff] at hw ⊢
    obtain ⟨dv, tag, k, hdv, htag, hsel, hk⟩ := hw
    obtain ⟨-, k', hsel', hr⟩ := halts.selectAlt hsel
    refine ⟨dv, tag, k', ?_, htag, by rw [Cases.alts_updateAlts]; exact hsel', ?_⟩
    · rw [Cases.discr_updateAlts]; rwa [ValEnv.set_ne _ _ hd] at hdv
    · rcases hr with rfl | ⟨rfl, hnf⟩
      · simp only [heapWp_unfold]
        exact hv (fun t' r' σ' => r'.HasTy b.type ∧ Code.Wp S Δ rl? J (ρ.set b.fvarId r') t' Q k σ')
          ⟨hrty, hk⟩
      · exact (Code.Wp.set_of_not_fv hnf r).1 hk
  | e :: K, hK, hP, J, ρ, σ, r, hrty, hv, hw => by
    obtain ⟨d, rfl, hdp⟩ := hP e List.mem_cons_self
    obtain ⟨hbind, hdv⟩ := hK (.let d) List.mem_cons_self
    obtain ⟨hne, hbv⟩ := hbind d.fvarId rfl
    simp only [List.foldr_cons, attachCodeDecl, heapWp_unfold] at hw ⊢
    rw [LetValue.wp_congr_env (ρ₂ := ρ) fun y hy => ValEnv.set_ne _ _ (by rintro rfl; exact hdv hy)]
      at hw
    obtain ⟨r', ⟨hr'ty, hk⟩, hdet⟩ := Heap.LetValue.wp_det_of_isProj hdp hw
    refine hdet _ ⟨hr'ty, ?_⟩
    rw [ValEnv.set_comm _ (Ne.symm hne)] at hk
    refine sink_heapWp hd halts K
      (fun e' he' => hK e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hP e' (List.mem_cons_of_mem _ he'))
      J _ σ r hrty
      (fun K' hK' => ?_)
      hk
    rw [LetValue.wp_congr_env (ρ₂ := ρ) fun y hy => ValEnv.set_ne _ _ (by rintro rfl; exact hbv hy)]
    exact hv K' hK'

theorem HeapRefines.sink
    (hb : IsProj b.value)
    {K : List (CodeDecl .impure)}
    (hK : SinkPast b K) (hP : ∀ e ∈ K, ∃ d, e = .let d ∧ IsProj d.value)
    (hd : cs.discr ≠ b.fvarId) (halts : AltsRel (fun _ => SinkRel b) cs.alts.toList alts'.toList)
    : HeapRefines (.let b (K.foldr attachCodeDecl (.cases cs)))
      (K.foldr attachCodeDecl (.cases (cs.updateAlts alts'))) := by
  intro S Δ rl? J ρ t Q σ hw
  simp only [heapWp_unfold] at hw
  obtain ⟨r, ⟨hrty, hk⟩, hv⟩ := Heap.LetValue.wp_det_of_isProj hb hw
  exact sink_heapWp hd halts K hK hP J ρ σ r hrty hv hk

end Sink

theorem HeapRefines.pushClosed : PushClosed false HeapRefines := ⟨
  HeapRefines.refl,
  HeapRefines.trans,
  HeapRefines.attach,
  HeapRefines.jpBody,
  HeapRefines.cases,
  fun hb hK hP hd halts =>
    HeapRefines.sink (by rcases hb with hb | ⟨hf, _⟩; exact hb; cases hf) hK (hP rfl) hd halts
⟩

theorem Code.pushProj_heapRefines
    {c : Code .impure} (hyg : Code.Hygienic c) (tc : Code.TypesClosed c)
    : HeapRefines c (PushProjSpec.Code.pushProj false c) :=
  Code.pushProj_rel HeapRefines.pushClosed hyg tc

end Lean.Compiler.LCNF.PushProjSpec.Refine

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine
open Sem.Heap

theorem Decl.pushProj_heapRefines
    {S : Sigs} {Δ : Env} {decl : Decl .impure}
    (hwf : Decl.WF decl) (htc : Decl.TypesClosed decl)
    {args : List Val} {t : Impure.Trace} {σ : Heap.State} {Q : Heap.Post}
    : Decl.wp S Δ decl args t σ Q
      → Decl.wp S Δ (PushProjSpec.Decl.pushProj false decl) args t σ Q := by
  unfold Decl.wp
  rw [Decl.params_pushProj, Decl.name_pushProj]
  change Val.HasTys decl.params.toList args ∧ _ → Val.HasTys decl.params.toList args ∧ _
  refine fun ⟨hl, h⟩ => ⟨hl, ?_⟩
  revert h
  rcases hv : decl.value with c | e
  · simp only [Decl.value_pushProj_code hv]
    exact Code.pushProj_heapRefines (hwf.hygienic hv) (htc.code hv) S Δ _ _ _ _ _ σ
  · simp only [Decl.value_pushProj_extern hv]
    exact id

theorem Rel.heapRefines
    {S : Sigs} {Δ : Env} {decls : Array (Decl .impure)}
    (hwf : Decls.WF decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (d : Decl .impure) (hd : d ∈ decls)
    (d' : Decl .impure) (hr : Rel false d d')
    : d'.name = d.name
      ∧ ∀ args t σ Q, Decl.wp S Δ d args t σ Q → Decl.wp S Δ d' args t σ Q := by
  have hdw := hwf.decls d hd
  obtain ⟨hc, hs, -, -⟩ := Decl.pushProj_invariants (sinkPaps := false) hdw (htc d hd)
  exact ⟨
    hr.name_eq,
    fun args t σ Q hw =>
      Heap.Decl.wp_of_renames hr hc hs (Decl.pushProj_heapRefines hdw (htc d hd) hw)
  ⟩

end Lean.Compiler.LCNF.PushProjSpec

namespace Lean.Compiler.LCNF

open Sem

/--
Heap-level correctness of `pushProj` when `occurrence ≠ 0` (so partial applications are not sunk):
on well-formed input with closed types, every successful run refines the input for every contract
environment.
-/
theorem pushProj_refines_heap
    {occurrence : Nat} (hocc : occurrence ≠ 0) {decls decls' : Array (Decl .impure)}
    {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : (pushProj occurrence).run decls ctx s = .ok (decls', s'))
    (hwf : Decls.WF decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    : Heap.Refines decls decls' := by
  have hrel := PushProjSpec.pushProj_run_rel hrun hwf htc
  have hsp : (occurrence == 0) = false := beq_false_of_ne hocc
  rw [hsp] at hrel
  exact ⟨
    fun _ _ =>
      Heap.ModuleOk.of_listRel hrel (PushProjSpec.Rel.heapRefines hwf htc) fun _ _ _ hr _ hs =>
        hr.heapSigAgrees hs
  ⟩

end Lean.Compiler.LCNF
