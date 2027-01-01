module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Passes.ResetReuse
public import Verif.VerifiedLcnfImpure.Passes.SimpCase
public import Verif.VerifiedLcnfImpure.Passes.InferBorrow
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Syn
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.DeadDecl
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Pass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.WF
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Pass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.BorrowsPass
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.SynOut
import all Lean.Compiler.LCNF.Basic

/-!
The bounds that `expandResetReuse` needs on its input: every `reset n` has `n ≤ UInt32.size`
(`Decl.ResetsInBounds`), since `insertResetReuse` only resets objects of constructors with at most
`maxCtorNumObjs` fields, and the passes up to `explicitRc` keep the bound; and the indices of
projections and sets are in bounds (`Decl.IndicesInBounds`), from the typing before
`explicitBoxing`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

mutual

theorem Sem.Code.ResetsRef.resetsInBounds
    : ∀ {c : Code .impure} {A : FVarId → CtorInfo → Prop},
      Code.ResetsRef A c → (∀ x i, A x i → i.size ≤ maxCtorNumObjs) → Code.CasesOk CasesObjTy c
        → Code.ResetsInBounds c
  | .let decl k, A, h, hA, hc => ⟨
    by
      simp only [Head.lift_let, Head.ResetsInBounds]
      split
      · rename_i hv
        obtain ⟨i, hi, -, rfl⟩ := h.1 _ _ _ hv
        exact Nat.le_trans (hA _ _ hi) (by decide)
      · trivial,
    Code.ResetsRef.resetsInBounds h.2 hA hc.2
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, A, h, hA, hc =>
    ⟨trivial, Code.ResetsRef.resetsInBounds h.1 hA hc.2.1, Code.ResetsRef.resetsInBounds h.2 hA hc.2.2⟩
  | .cases ⟨_, _, d, ⟨alts⟩⟩, A, h, hA, hc =>
    ⟨trivial, Alts.ResetsRef.resetsInBounds h hA hc.2
      fun info k h hm => (hc.1 info (List.mem_map_of_mem (f := Alt.info?) hm)).2⟩
  | .oset _ _ _ k _, _, h, hA, hc
  | .uset _ _ _ k _, _, h, hA, hc
  | .sset _ _ _ _ _ k _, _, h, hA, hc
  | .setTag _ _ k _, _, h, hA, hc
  | .inc _ _ _ _ k _, _, h, hA, hc
  | .dec _ _ _ _ _ k _, _, h, hA, hc
  | .del _ k _, _, h, hA, hc
  | .letValues _ _ _ k _, _, h, hA, hc =>
    ⟨trivial, Code.ResetsRef.resetsInBounds (c := k) h hA hc.2⟩
  | .jmp .., _, _, _, _
  | .return .., _, _, _, _
  | .returnValues .., _, _, _, _
  | .unreach .., _, _, _, _
  | .fun .., _, _, _, _ =>
    trivial

theorem Sem.Alts.ResetsRef.resetsInBounds {d : FVarId}
    : ∀ {alts : List (Alt .impure)} {A : FVarId → CtorInfo → Prop},
      Alts.ResetsRef A d alts → (∀ x i, A x i → i.size ≤ maxCtorNumObjs)
        → Alts.AllH (Head.CasesOk CasesObjTy) alts
        → (∀ info k h, .ctorAlt info k h ∈ alts → info.size ≤ maxCtorNumObjs)
        → Alts.ResetsInBounds alts
  | [], _, _, _, _, _ => trivial
  | .ctorAlt info k h :: alts, A, hr, hA, hc, hi => ⟨
    Code.ResetsRef.resetsInBounds hr.1
      (fun x i hx => by
        rcases hx with ⟨-, rfl⟩ | hx
        · exact hi _ _ _ (.head _)
        · exact hA x i hx)
      hc.1,
    Alts.ResetsRef.resetsInBounds hr.2 hA hc.2 fun _ _ _ hm => hi _ _ _ (.tail _ hm)
  ⟩
  | .default k :: alts, A, hr, hA, hc, hi
  | .alt _ _ k _ :: alts, A, hr, hA, hc, hi => ⟨
    Code.ResetsRef.resetsInBounds hr.1 hA hc.1,
    Alts.ResetsRef.resetsInBounds hr.2 hA hc.2 fun _ _ _ hm => hi _ _ _ (.tail _ hm)
  ⟩

end

theorem Sem.Decl.ResetsRef.resetsInBounds {decl : Decl .impure} (h : Decl.ResetsRef decl)
    (hc : Decl.CasesOk CasesObjTy decl) : Decl.ResetsInBounds decl := by
  refine Decl.all_iff.2 fun c hv => ?_
  unfold Decl.ResetsRef at h
  rw [hv] at h
  exact h.resetsInBounds (fun _ _ h => h.elim) (hc.code hv)

variable {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}

theorem insertResetReuse_resetsInBounds
    (h : insertResetReuse.run d ctx s = .ok (d', s')) (hok : ImpureOk ⟨false, false⟩ d s)
    (hpre : ∀ x ∈ d, Decl.PreRC x) (hok' : ImpureOk ⟨false, false⟩ d' s')
    : ∀ x ∈ d', Decl.ResetsInBounds x := by
  intro x hx
  exact (ResetReuseSpec.resetReuse_syn h hok.wf hpre (ResetReuseSpec.ImpureOk.resetReusePre hok)
    hok.ctorArity x hx).1.resetsInBounds (hok'.casesObj x hx)

theorem elimDeadVars_allH {H : Head → Prop}
    (h : (elimDeadVars (phase := .impure) (occurrence := 0)).run d ctx s = .ok (d', s'))
    (hin : ∀ x ∈ d, Decl.AllH H x) : ∀ x ∈ d', Decl.AllH H x := by
  rw [elimDeadVars_run_eq h]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Array.mem_map.1 hx
  exact ElimDeadSpec.Decl.elimDeadVars_allH (hin y hy)

theorem simpCase_allH {H : Head → Prop}
    (hcases : ∀ tn rt d cs cs', SimpCaseSpec.CtorsSimplified cs cs' → H (.cases tn rt d cs)
      → H (.cases tn rt d cs'))
    (hunreach : ∀ tn rt d cs, H (.cases tn rt d cs) → H (.unreach rt))
    (h : simpCase.run d ctx s = .ok (d', s')) (hin : ∀ x ∈ d, Decl.AllH H x)
    : ∀ x ∈ d', Decl.AllH H x := by
  rw [simpCase_run_eq h]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Array.mem_map.1 hx
  exact SimpCaseSpec.Decl.simpCase_allH hcases hunreach (hin y hy)

theorem inferBorrow_allH {H : Head → Prop}
    (hjp : ∀ j bn ps₁ ps₂ t, Params.BorrowEq ps₁ ps₂ → H (.jp j bn ps₁ t)
      → H (.jp j bn ps₂ t))
    (h : inferBorrow.run d ctx s = .ok (d', s')) (hok : ImpureOk ⟨true, false⟩ d s)
    (hin : ∀ x ∈ d, Decl.AllH H x) : ∀ x ∈ d', Decl.AllH H x := by
  obtain ⟨hrel, -⟩ := InferBorrowSpec.inferBorrow_run_rel h hok.wf fun x hx =>
    InferBorrowSpec.Decl.noRC_of_preBoxing (hok.preBoxing x hx)
  intro x' hx'
  obtain ⟨x, hx, hr⟩ := hrel.exists_of_mem_array hx'
  exact hr.allH hjp (hin x hx)

theorem explicitRc_indicesInBounds
    (h : ExplicitRcSpec.Runs d ctx s d' s') (hin : RcInputOk d s)
    (hd : ∀ x ∈ d, Decl.IndicesInBounds x) : ∀ x ∈ d', Decl.IndicesInBounds x :=
  ExplicitRcModel.explicitRc_allH (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hr hv => by rcases hr with rfl | ⟨_, _, _, _, _, -, -, rfl⟩ <;> first | exact hv | trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) h hin.rcPre hin.jps hd

theorem explicitRc_resetsInBounds
    (h : ExplicitRcSpec.Runs d ctx s d' s') (hin : RcInputOk d s)
    (hd : ∀ x ∈ d, Decl.ResetsInBounds x) : ∀ x ∈ d', Decl.ResetsInBounds x :=
  ExplicitRcModel.explicitRc_allH (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hr hv => by rcases hr with rfl | ⟨_, _, _, _, _, -, -, rfl⟩ <;> first | exact hv | trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) h hin.rcPre hin.jps hd

end Lean.Compiler.LCNF
