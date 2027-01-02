module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Sem
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq
import all Lean.Compiler.LCNF.Basic

/-!
`inferBorrow` only changes borrow annotations, so it keeps the syntactic facts about the code, and
it only saves the signatures of the declarations of the SCC, so it keeps the signatures of the
builtins if no declaration is a builtin.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

mutual

theorem Code.BorrowEq.reuseSizes
    {c₁ c₂ : Code .impure} (h : Code.BorrowEq c₁ c₂) (T : FVarId → Nat → Prop)
    : Code.ReuseSizes T c₁ → Code.ReuseSizes T c₂ :=
  match h with
  | .let _ h => fun hc => ⟨hc.1, h.reuseSizes _ hc.2⟩
  | .jp _ _ _ _ _ _ hb hk => fun hc => ⟨hb.reuseSizes T hc.1, hk.reuseSizes T hc.2⟩
  | .cases _ _ _ h => h.reuseSizes T
  | .sset _ _ _ _ _ h | .uset _ _ _ h | .letValues _ _ _ h => h.reuseSizes T
  | .return _ | .returnValues _ | .jmp .. | .unreach _ => id

theorem Alts.BorrowEq.reuseSizes
    {alts₁ alts₂ : List (Alt .impure)} (h : Alts.BorrowEq alts₁ alts₂) (T : FVarId → Nat → Prop)
    : Alts.ReuseSizes T alts₁ → Alts.ReuseSizes T alts₂ :=
  match h with
  | .nil => id
  | .ctorAlt _ hk ha | .default hk ha => fun hc => ⟨hk.reuseSizes T hc.1, ha.reuseSizes T hc.2⟩

end

theorem Rel.reuseSizes {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂)
    : Decl.ReuseSizes d₁ → Decl.ReuseSizes d₂ := by
  have hv := hr.value
  unfold Decl.ReuseSizes
  rcases hv₁ : d₁.value with c | e <;> rcases hv₂ : d₂.value with c' | e' <;> rw [hv₁, hv₂] at hv
    <;> simp only [DeclValue.BorrowEq] at hv
  · exact hv.reuseSizes _
  all_goals first | exact hv.elim | exact id

theorem Rel.ctorArity {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂)
    : Decl.CtorArity d₁ → Decl.CtorArity d₂ :=
  hr.allH fun _ _ _ _ _ _ => id

theorem Rel.casesOk {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) {Q : Name → CtorInfo → Prop}
    : Decl.CasesOk Q d₁ → Decl.CasesOk Q d₂ :=
  hr.allH fun _ _ _ _ _ _ => id

theorem Rel.impureTypesKnown {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (ht : Decl.ImpureTypesKnown d₁)
    : Decl.ImpureTypesKnown d₂ := by
  have htype : d₂.type = d₁.type := by have := congrArg (·.type) hr.eq; simpa using this
  exact ⟨
    htype ▸ ht.1,
    Params.BorrowEq.knownImpureTy hr.params ht.2.1,
    hr.allH (fun _ _ _ _ _ hp h => ⟨h.1, Params.BorrowEq.knownImpureTy hp h.2⟩) ht.2.2
  ⟩

theorem Rel.casesTypes {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂)
    : Decl.CasesImpureTypesKnown d₁ → Decl.CasesImpureTypesKnown d₂ :=
  hr.allH fun _ _ _ _ _ _ => id

/-- `inferBorrow` keeps the signatures of the names that no declaration of the SCC has. -/
theorem inferBorrow_sigs_frame
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : inferBorrow.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl)
    {n : Name} (hn : ∀ decl ∈ decls, decl.name ≠ n)
    : s'.impureSigs[n]? = s.impureSigs[n]? := by
  obtain ⟨hrel, -, -, hsaved⟩ := inferBorrow_run_rel h hwf hrc
  refine hsaved.sigsFrame n fun d' hd' => ?_
  obtain ⟨d, hd, hr⟩ := hrel.exists_of_mem_array hd'
  rw [hr.name_eq]
  exact hn d hd

/-- `inferBorrow` leaves the signatures of the builtins unchanged. -/
theorem inferBorrow_builtinSigs
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : inferBorrow.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hrc : ∀ decl ∈ decls, Decl.NoRC decl) (hn : ∀ decl ∈ decls, decl.name ∉ builtinNames)
    : ∀ f ∈ builtinNames, s'.impureSigs[f]? = s.impureSigs[f]? := fun _ hf =>
  inferBorrow_sigs_frame h hwf hrc fun d hd he => hn d hd (he ▸ hf)

end Lean.Compiler.LCNF.InferBorrowSpec
