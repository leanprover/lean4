module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Step
import all Lean.Compiler.LCNF.Basic

/-!
The simulation of the `let` instructions that `RcTyped` already covers, by the simulation of
`RcTyped` code rebased to the frame extended by the ghosts.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

namespace TokCtx

@[simp]
theorem bindLet_toks (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).toks = X.toks :=
  rfl

theorem bindLet_flds_ne (X : TokCtx) {x y : FVarId} (v : LetValue .impure) (h : y ≠ x)
    : (X.bindLet x v).flds y = X.flds y := by
  simp [bindLet, setPtr, setBool, setFld, h]

theorem bindLet_bools_ne (X : TokCtx) {x y : FVarId} (v : LetValue .impure) (h : y ≠ x)
    : (X.bindLet x v).bools y = X.bools y := by
  simp [bindLet, setPtr, setBool, setFld, h]

@[simp]
theorem bindLet_bools_self (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).bools x = none := by
  simp [bindLet, setPtr, setBool]

theorem bindLet_ptrs_ne (X : TokCtx) {x y : FVarId} (v : LetValue .impure) (h : y ≠ x)
    : (X.bindLet x v).ptrs y = X.ptrs y := by
  simp [bindLet, setPtr, setBool, setFld, h]

@[simp]
theorem bindLet_ptrs_self (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).ptrs x = false := by
  simp [bindLet, setPtr]

theorem bindLet_flds_self (X : TokCtx) (x : FVarId) (v : LetValue .impure)
    : (X.bindLet x v).flds x
      = match v with
        | .oproj i y _ => some (y, i)
        | _ => none := by
  simp only [bindLet, setPtr, setBool, setFld]; rfl

theorem bindParams_toks_eq (X : TokCtx) (ps : List (Param .impure))
    : (X.bindParams ps).toks = X.toks := by
  funext t; exact bindParams_toks X ps t

theorem bindParams_flds (X : TokCtx) (ps : List (Param .impure)) (y : FVarId)
    : (X.bindParams ps).flds y = if y ∈ ps.map (·.fvarId) then none else X.flds y := by
  induction ps generalizing X with
  | nil => simp [bindParams]
  | cons p ps ih =>
    simp only [bindParams, ih, List.map_cons, List.mem_cons]
    by_cases hy : y ∈ ps.map (·.fvarId)
    · simp [hy]
    · by_cases hyp : y = p.fvarId <;> simp [hy, hyp, setPtr, setBool, setFld]

theorem bindParams_bools (X : TokCtx) (ps : List (Param .impure)) (y : FVarId)
    : (X.bindParams ps).bools y = if y ∈ ps.map (·.fvarId) then none else X.bools y := by
  induction ps generalizing X with
  | nil => simp [bindParams]
  | cons p ps ih =>
    simp only [bindParams, ih, List.map_cons, List.mem_cons]
    by_cases hy : y ∈ ps.map (·.fvarId)
    · simp [hy]
    · by_cases hyp : y = p.fvarId <;> simp [hy, hyp, setPtr, setBool, setFld]

theorem bindParams_ptrs (X : TokCtx) (ps : List (Param .impure)) (y : FVarId)
    : (X.bindParams ps).ptrs y = if y ∈ ps.map (·.fvarId) then false else X.ptrs y := by
  induction ps generalizing X with
  | nil => simp [bindParams]
  | cons p ps ih =>
    simp only [bindParams, ih, List.map_cons, List.mem_cons]
    by_cases hy : y ∈ ps.map (·.fvarId)
    · simp [hy]
    · by_cases hyp : y = p.fvarId <;> simp [hy, hyp, setPtr, setBool, setFld]

end TokCtx

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}

theorem JOkTok.set
    {J : RcJCtxTok} {Jp : Impure.JEnv} {Jh : Heap.JEnv} {E : List Addr} {σ₀ : Heap.State}
    {R : List Heap.Val} {V : List FVarId} {ρp : Impure.ValEnv} {ρh : Heap.ValEnv} {x : FVarId}
    {pv : Impure.Val} {hv : Heap.Val}
    (hj : JOkTok S consts G Init J Jp Jh E σ₀ R V ρp ρh) (hx : ρp x = none)
    : JOkTok S consts G Init J Jp Jh E σ₀ R V (ρp.set x pv) (ρh.set x hv) := by
  intro j ji hji
  obtain ⟨hwf, hnd, hpV, ρp', ρh', hag, h⟩ := hj j ji hji
  refine ⟨hwf, hnd, hpV, ρp', ρh', fun y hy => ?_, h⟩
  obtain ⟨h1, h2, h3⟩ := hag y hy
  have hyx : y ≠ x := by rintro rfl; rw [hx] at h1; cases h1
  rw [Impure.ValEnv.set_ne _ _ hyx, Heap.ValEnv.set_ne _ _ hyx]
  exact ⟨h1, h2, h3⟩

theorem JOkTok.bindAll
    {J : RcJCtxTok} {Jp : Impure.JEnv} {Jh : Heap.JEnv} {E : List Addr} {σ₀ : Heap.State}
    {R : List Heap.Val} {V : List FVarId}
    : ∀ {ps : List (Param .impure)} {pvs : List Impure.Val} {rvs : List Heap.Val}
        {ρp : Impure.ValEnv} {ρh : Heap.ValEnv},
      JOkTok S consts G Init J Jp Jh E σ₀ R V ρp ρh
        → (∀ p ∈ ps, ρp p.fvarId = none) → (ps.map (·.fvarId)).Nodup
        → pvs.length = ps.length → rvs.length = ps.length
        → JOkTok S consts G Init J Jp Jh E σ₀ R V (ρp.bindAll ps pvs) (ρh.bindAll ps rvs)
  | [], [], [], _, _, hj, _, _, _, _ => hj
  | p :: ps, pv :: pvs, rv :: rvs, ρp, ρh, hj, hfresh, hnd, hp, hr => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [Impure.ValEnv.bindAll, Heap.ValEnv.bindAll]
    refine JOkTok.bindAll (hj.set (hfresh p (by simp))) (fun q hq => ?_) hnd.2
      (by simpa using hp) (by simpa using hr)
    have hqp : q.fvarId ≠ p.fvarId := fun h => hnd.1 (h ▸ List.mem_map_of_mem hq)
    rw [Impure.ValEnv.set_ne _ _ hqp]
    exact hfresh q (by simp [hq])
  | [], _ :: _, _, _, _, _, _, _, hp, _
  | _ :: _, [], _, _, _, _, _, _, hp, _ => by simp at hp
  | [], [], _ :: _, _, _, _, _, _, _, hr
  | _ :: _, _ :: _, [], _, _, _, _, _, _, hr => by simp at hr

end

end Lean.Compiler.LCNF.Sem
