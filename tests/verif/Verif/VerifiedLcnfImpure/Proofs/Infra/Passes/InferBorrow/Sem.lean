module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
import all Lean.Compiler.LCNF.Basic

/-!
The outputs of `inferBorrow` (`Rel`) refine their inputs in the Impure-level semantics, which also
ignores borrow annotations.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem
open Sem.Impure

theorem Params.BorrowEq.types_eq
    : {ps₁ ps₂ : List (Param .impure)} → AlphaEqv.ListRel Param.BorrowEq ps₁ ps₂
      → ps₁.map (·.type) = ps₂.map (·.type)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.map_cons, h.1.type, types_eq h.2]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

/-- `c₂` refines `c₁` in the same environments and a weaker join point environment. -/
def RefinesBorrow (sig : Sigs) (Δ : Env) (Q : Impure.Post) (c₁ c₂ : Code .impure) : Prop :=
  ∀ (J J' : JEnv) (ρ : ValEnv) (t : Impure.Trace),
    J.Le J' → Code.Wp sig Δ J ρ t Q c₁ → Code.Wp sig Δ J' ρ t Q c₂

mutual

theorem Code.BorrowEq.refines {sig Δ Q} {c₁ c₂ : Code .impure}
    : Code.BorrowEq c₁ c₂ → RefinesBorrow sig Δ Q c₁ c₂
  | .let decl h => by
    intro J J' ρ t hJ (.let K hK hty hk)
    exact .let K hK hty fun t' r hr => h.refines J J' _ _ hJ (hk t' r hr)
  | .letValues ps f as h => by
    intro J J' ρ t hJ (.letValues K hvs hcall hk)
    exact .letValues K hvs hcall fun t' rvs hrvs => h.refines J J' _ _ hJ (hk t' rvs hrvs)
  | .jp j n ps₁ ps₂ t hps hb hk => by
    intro J J' ρ t hJ hwp
    simp only [impureWp_unfold] at hwp ⊢
    intro Jj hJj
    refine hk.refines _ _ ρ _ (hJ.set j fun _ _ => id) (hwp Jj fun t' vs hlen hty hbody => ?_)
    refine hJj t' vs (Params.BorrowEq.size_eq hps ▸ hlen)
      (Val.HasTys.of_types_eq (Params.BorrowEq.types_eq hps) hty) ?_
    rw [Params.BorrowEq.bindAll hps]
    exact hb.refines _ _ _ _ (hJ.set j fun _ _ => id) hbody
  | .cases tn rt discr halts => fun J J' ρ t hJ =>
    Code.Wp.cases_of_altsRel rfl rfl halts.altsRel fun _ _ _ _ hr => hr J J' ρ t hJ
  | .sset x i off y ty h | .uset x i y h => fun J J' _ _ hJ hwp => by
    cases hwp <;> constructor <;> first | assumption | exact h.refines J J' _ _ hJ ‹_›
  | .return x => fun _ _ _ _ _ h =>
    match h with
    | .ret hx hq => .ret hx hq
  | .returnValues as => fun _ _ _ _ _ h =>
    match h with
    | .returnValues has hmk hq => .returnValues has hmk hq
  | .jmp j as => fun _ _ _ _ hJ h =>
    match h with
    | .jmp has hj => .jmp has (hJ _ _ _ hj)
  | .unreach _ => fun _ _ _ _ _ h => nomatch h

theorem Alts.BorrowEq.altsRel {sig Δ Q} {alts₁ alts₂ : List (Alt .impure)}
    : Alts.BorrowEq alts₁ alts₂ → AltsRel (fun _ => RefinesBorrow sig Δ Q) alts₁ alts₂
  | .nil => trivial
  | .ctorAlt _ hk ha => ⟨⟨rfl, hk.refines⟩, ha.altsRel⟩
  | .default hk ha => ⟨hk.refines, ha.altsRel⟩

end

theorem Decl.inferBorrow_refines
    {sig : Sigs} {Δ : Env} {d₁ d₂ : Decl .impure} {args : List Val} {t : Impure.Trace}
    {Q : Impure.Post} (hr : Rel d₁ d₂)
    : Decl.wp sig Δ d₁ args t Q → Decl.wp sig Δ d₂ args t Q := by
  have hv := hr.value
  have ht : d₂.type = d₁.type := congrArg (·.type) hr.eq
  unfold Decl.wp
  rw [hr.name_eq, ht]
  refine fun ⟨hty, h⟩ => ⟨Params.BorrowEq.hasTys hr.params hty, ?_⟩
  revert h
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂
    <;> simp only [hv₁, hv₂, DeclValue.BorrowEq] at hv ⊢
  · rw [Params.BorrowEq.bindAll hr.params]
    exact hv.refines _ _ _ _ (.refl _)
  all_goals first | exact hv.elim | exact id

theorem impureModuleOk_inferBorrow
    {sig : Sigs} {Δ : Env} {decls decls' : Array (Decl .impure)}
    (hrel : AlphaEqv.ListRel Rel decls.toList decls'.toList) (h : ModuleOk sig Δ decls)
    : ModuleOk sig Δ decls' :=
  h.of_listRel hrel
    (fun _ _ _ hr => ⟨hr.name_eq, fun _ _ _ => Decl.inferBorrow_refines hr⟩)
    fun _ _ _ hr _ => hr.impureSigAgrees

end Lean.Compiler.LCNF.InferBorrowSpec
