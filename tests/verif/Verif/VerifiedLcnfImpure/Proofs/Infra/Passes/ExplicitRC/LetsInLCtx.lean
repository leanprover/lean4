module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LCtxOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Lean.Compiler.LCNF.Basic

/-!
A local context that records a declaration (`Decl.InLCtx`) records the values of its `let`s
(`Decl.LetsInLCtx`), the precondition of `expandResetReuse`, so `explicitRc` establishes it.
-/

public section

namespace Lean.Compiler.LCNF.ERSpec

open Sem

theorem Code.letsIn_of_inLCtx {l : LCtx} {c : Code .impure}
    : Code.InLCtx l c → Code.LetsIn (lvOf l) c :=
  Code.All.mono fun c h => by
    cases c with
    | «let» decl k => simp [Head.LetsIn, lvOf, show (l.letDecls .impure)[decl.fvarId]? = _ from h]
    | letValues ps _ _ _ => exact fun p hp => by simp [lvOf, (h p hp).2]
    | jp decl k => exact fun p hp => by simp [lvOf, (h.2 p hp).2]
    | _ => exact trivial

theorem Decl.letsInLCtx_of_inLCtx {l : LCtx} {d : Decl .impure} (h : Decl.InLCtx l d)
    : Decl.LetsInLCtx l d := by
  unfold Decl.LetsInLCtx
  split
  · rename_i c hv
    exact ⟨fun p hp => by simp [lvOf, (h.1 p hp).2], Code.letsIn_of_inLCtx (h.2.code hv)⟩
  · trivial

/-- `explicitRc` establishes the precondition `Decl.LetsInLCtx` of `expandResetReuse`. -/
theorem explicitRc_letsInLCtx
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s') (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl) (hvd : ExplicitBoxingSpec.VarsDisjoint decls)
    (hin : ∀ decl ∈ decls, Decl.InLCtx s.lctx decl)
    : ∀ decl ∈ decls', Decl.LetsInLCtx s'.lctx decl := fun d hd =>
  Decl.letsInLCtx_of_inLCtx (ExplicitRcModel.explicitRc_inLCtx hrun hwf hpre hvd hin d hd)

end Lean.Compiler.LCNF.ERSpec
