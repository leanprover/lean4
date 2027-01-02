module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Borrows
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
import all Lean.Compiler.LCNF.Basic

/-!
A successful run of `inferBorrow` on declarations satisfying `ImpureOk` after `simpCase` returns
declarations typed at the stage `borrows` in the signatures that it saves
(`ImpureOk.inferBorrow_typed`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem ExplicitBoxingSpec ImpureType

variable {M M' : Std.HashMap ParamMap.Key (Array (Param .impure))}

mutual

theorem Code.applyF_congr (h : ∀ k : ParamMap.Key, M'[k]? = M[k]?) (dn : Name)
    : ∀ c : Code .impure, Code.applyF M' dn c = Code.applyF M dn c
  | .let decl k => by simp only [Code.applyF, Code.applyF_congr h dn k]
  | .letValues ps f as k _ => by simp only [Code.applyF, Code.applyF_congr h dn k]
  | .jp ⟨j, n, ps, t, b⟩ k => by
    simp only [Code.applyF, Std.HashMap.getElem!_eq_get!_getElem?, h, Code.applyF_congr h dn b,
      Code.applyF_congr h dn k]
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ => by
    simp only [Code.applyF, Alts.applyF_congr h dn alts]
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ => by
    simp only [Code.applyF, Code.applyF_congr h dn k]
  | .jmp ..
  | .return _
  | .returnValues ..
  | .unreach _
  | .oset ..
  | .setTag ..
  | .inc ..
  | .dec ..
  | .del ..
  | .fun .. => by
    simp only [Code.applyF]

theorem Alts.applyF_congr (h : ∀ k : ParamMap.Key, M'[k]? = M[k]?) (dn : Name)
    : ∀ alts : List (Alt .impure), Alts.applyF M' dn alts = Alts.applyF M dn alts
  | [] => rfl
  | .ctorAlt _ k _ :: alts | .default k :: alts => by
    simp only [Alts.applyF, Code.applyF_congr h dn k, Alts.applyF_congr h dn alts]
  | .alt _ _ _ _ :: alts => by simp only [Alts.applyF, Alts.applyF_congr h dn alts]

end

theorem Decl.applyF_congr (h : ∀ k : ParamMap.Key, M'[k]? = M[k]?) (d : Decl .impure)
    : Decl.applyF M' d = Decl.applyF M d := by
  unfold Decl.applyF
  split
  · simp only [Std.HashMap.getElem!_eq_get!_getElem?, h, Code.applyF_congr h]
  · rfl

/-- `Decl.applyF` keeps the name, the type, and the parameter types. -/
theorem Decl.applyF_sig
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls) (hpm : PMInv decls M)
    {d : Decl .impure} (hd : d ∈ decls)
    : (Decl.applyF M d).name = d.name ∧ (Decl.applyF M d).type = d.type
      ∧ (Decl.applyF M d).params.toList.map (·.type) = d.params.toList.map (·.type) := by
  rcases hv : d.value with c | e
  · obtain ⟨ms, -, hb, he⟩ := Decl.applyF_code hwf hpm hd hv
    rw [he]
    exact ⟨rfl, rfl, Params.BorrowEq.types' hb⟩
  · unfold Decl.applyF
    rw [hv]
    exact ⟨rfl, rfl, rfl⟩

/-- The signatures that `inferBorrow` saves have the types of those before it. -/
theorem sigs_typesEq
    {decls : Array (Decl .impure)} {s s' : CompilerM.State}
    (hwf : Decls.WF decls) (hpm : PMInv decls M)
    (hsv : ∀ d ∈ decls, ∃ sig, s.impureSigs[d.name]? = some sig ∧ Impure.Decl.SigAgrees sig d)
    (hsaved : Saved s.impureSigs s.impureDecls (decls.map (Decl.applyF M)) s')
    (hrl : s'.resultLayouts = s.resultLayouts)
    : s.sigs.SameTypes s'.sigs := by
  have key
      : ∀ f,
        (∃ d ∈ decls,
            d.name = f
              ∧ ∃ sig,
                s.impureSigs[f]? = some sig ∧ s'.impureSigs[f]? = some (Decl.applyF M d).toSignature
                  ∧ Impure.Decl.SigAgrees sig d)
          ∨ s'.impureSigs[f]? = s.impureSigs[f]? := by
    intro f
    by_cases hf : ∃ d ∈ decls, d.name = f
    · obtain ⟨d, hd, rfl⟩ := hf
      obtain ⟨sig, hsig, hag⟩ := hsv d hd
      refine .inl ⟨d, hd, rfl, sig, hsig, ?_, hag⟩
      have := hsaved.sig _ (Array.mem_map_of_mem hd)
      rwa [(Decl.applyF_sig hwf hpm hd).1] at this
    · refine .inr (hsaved.sigsFrame f fun d' hd' he => hf ?_)
      obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
      exact ⟨d, hd, (Decl.applyF_sig hwf hpm hd).1 ▸ he⟩
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · rcases key f with ⟨d, hd, -, sig, hsig, hsig', hag⟩ | he
    · simp only [Sigs.params, CompilerM.StateModel.sigs, hsig, hsig', Option.map_some, Option.some.injEq,
        paramTypes]
      exact hag.2.trans (Decl.applyF_sig hwf hpm hd).2.2.symm
    · simp only [Sigs.params, CompilerM.StateModel.sigs, he, hrl]
  · rcases key f with ⟨d, hd, -, sig, hsig, hsig', hag⟩ | he
    · simp only [Sigs.ret, CompilerM.StateModel.sigs, hsig, hsig', Option.map_some]
      rw [hag.1]
      exact congrArg some (Decl.applyF_sig hwf hpm hd).2.1.symm
    · simp only [Sigs.ret, CompilerM.StateModel.sigs, he, hrl]
  · rcases key f with ⟨d, hd, -, sig, hsig, hsig', -⟩ | he
    · simp only [Sigs.resultLayout, CompilerM.StateModel.sigs, hsig, hsig', Option.bind_some, hrl]
    · simp only [Sigs.resultLayout, CompilerM.StateModel.sigs, he, hrl]

theorem Code.InLCtx.jpParams
    {lctx : LCtx} {c : Code .impure} (h : Code.InLCtx lctx c)
    (p : Param .impure) (hp : p ∈ Code.jpParams c)
    : (lctx.letDecls .impure)[p.fvarId]? = none :=
  let ⟨_, _, hm, hh⟩ := Code.All.jpParams h p hp; (hh.2 p hm).2

theorem Decl.noRC_of_preBoxing {d : Decl .impure} (h : Decl.PreBoxing d) : Decl.NoRC d := by
  unfold Decl.PreBoxing at h
  refine Decl.all_iff.2 fun c hc => ?_
  simp_all

/--
A successful run of `inferBorrow` on the declarations of an SCC after `simpCase` returns
declarations typed at the stage `borrows` in the signatures that it saves.
-/
theorem ImpureOk.inferBorrow_typed
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hok : ImpureOk ⟨true, false⟩ decls s) (h : inferBorrow.run decls ctx s = .ok (decls', s'))
    (hphase : ctx.phase = .impure)
    : ∀ d' ∈ decls', Decl.ImpureTypedInv ⟨true, true⟩ s'.sigs d' := by
  have hrc : ∀ d ∈ decls, Decl.NoRC d := fun d hd => Decl.noRC_of_preBoxing (hok.preBoxing d hd)
  obtain ⟨st, ⟨hinv, O, A, M, hfr, hbinv, hdf⟩, he⟩ := inferBorrow_run_fix h hok.wf hrc
  rw [hphase] at hdf
  obtain ⟨-, -, -, hsaved⟩ := inferBorrow_run_rel h hok.wf hrc
  have happ : decls' = decls.map (Decl.applyF M) := by
    rw [he]; congr 1; funext d; exact Decl.applyF_congr hfr.map d
  have hpm : PMInv decls M := PMInv.congr (fun k => (hfr.map k).symm) hinv.1
  rw [happ] at hsaved
  have hS := sigs_typesEq hok.wf hpm hok.saved hsaved (inferBorrow_run_resultLayouts h hok.wf hrc)
  have hmap
      : ∀ (k : ParamMap.Key) (ms : Array (Param .impure)),
        M[k]? = some ms
          → ∀ m ∈ ms,
            (m.borrow = true → m.type.isPossibleRef = true)
              ∧ (m.type.isPossibleRef = true → m.borrow = false → O.contains m.fvarId = true) := by
    intro k ms hms m hm
    have := hbinv k ms (by rw [hfr.map]; exact hms) m hm
    rw [hfr.owned] at this
    exact this
  have hann : ∀ x, A.contains x = true → (s.lctx.letDecls .impure)[x]? = none := by
    intro x hx
    rw [← hfr.ann] at hx
    obtain ⟨d, hd, c, hv, p, hp, -, rfl⟩ := hinv.2 x hx
    have hl := hok.lctx d hd
    replace hl := (Decl.inLCtx_code hv).1 hl
    rcases List.mem_append.1 hp with hp | hp
    · exact (hl.1 p hp).2
    · exact Code.InLCtx.jpParams hl.2 p hp
  rw [happ]
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
  exact Decl.ImpureTypedInv.applyF hok.wf hd hpm hmap hann hok.builtinSigs.builtinsAgree hS (hrc d hd)
    (hok.typed d hd) (hdf d hd) (hok.lctx d hd)

end Lean.Compiler.LCNF.InferBorrowSpec
