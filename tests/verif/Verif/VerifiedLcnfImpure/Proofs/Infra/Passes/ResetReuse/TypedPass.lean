module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.DeadDecl
import all Lean.Compiler.LCNF.Basic

/-!
Facts about the outputs of `insertResetReuse` on typed input: the reset targets are not constants
(`Decl.ResetsNotConst`), the reused tokens are not read after their `reuse`s, and the typing is kept
(`ImpureOk.resetReuse_impureTypedInv`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem ResetReuseProof

variable {st : ImpureStage} {S : Sigs}

/-- A `let` of a call without arguments calls a function that is not an array accessor. -/
def Head.ConstsTyped : Head → Prop
  | .let decl => ∀ f h, decl.value = .fap f #[] h → ¬ DerivableName f
  | _ => True

/-- The constants of `c` are calls of functions that are not array accessors. -/
abbrev Code.ConstsTyped : Code .impure → Prop := Code.AllH Head.ConstsTyped

theorem Code.ImpureTypedInv.constsTyped
    {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout} {JK : JPreCtx} {K : KCtx}
    {E : FVarId → Prop} {c : Code .impure} (h : Code.ImpureTypedInv st S R retTy rl? JK K E c)
    : Code.ConstsTyped c :=
  Code.ImpureTypedInv.allH
    (fun _ _ hv _ _ he => by
      rw [he] at hv
      simp only [LetValue.ImpureTypedInv] at hv
      first | exact hv.2.2.1 rfl | exact hv.2.2.1 trivial | exact hv.2.2.1)
    (fun i _ hi => by cases i <;> first | trivial | exact (hi _ rfl).elim)
    h

theorem LetValue.isConstCall_of_rcKind
    {v : LetValue .impure}
    (hk : LetValue.rcKind v = .persistent) (ht : ∀ f h, v = .fap f #[] h → ¬ DerivableName f)
    : LetValue.IsConstCall v := by
  cases v with
  | fap f as h =>
    rcases as with ⟨l⟩
    cases l with
    | nil => exact ⟨f, h, rfl, ht f h rfl⟩
    | cons _ _ => simp [LetValue.rcKind] at hk
  | _ => simp [LetValue.rcKind] at hk

theorem Code.constsNotIn_of_borrowed
    {X : VarSet} {c : Code .impure}
    (ht : Code.ConstsTyped c) (hb : Code.ConstsBorrowed (Code.ConstBinder c) (fun y => ¬ X y) c)
    : Code.ConstsNotIn X c := by
  refine (Code.all_and.2
      ⟨Code.all_letDecls (L := (· ∈ Code.letDecls c)) fun _ h => h, Code.all_and.2 ⟨ht, hb⟩⟩).mono
    fun s => ?_
  cases s <;> rintro ⟨hl, ht, hb⟩ <;> try trivial
  case «let» d _ =>
    exact fun hk => hb ⟨d, hl d List.mem_cons_self, rfl, LetValue.isConstCall_of_rcKind hk ht⟩

/-- The reset targets of an output of `insertResetReuse` on typed input are not constants. -/
theorem DeclOut.resetsNotConst
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (ho : DeclOut d₁ d₂) (ht : Decl.ImpureTypedInv st S d₁)
    : Decl.ResetsNotConst d₂ := by
  obtain ⟨-, ⟨X, hX, hc⟩, -⟩ := ho
  have hv := hr.value
  unfold Decl.ResetsNotConst
  unfold Decl.ResetsIn at hX
  unfold Decl.ImpureTypedInv at ht
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : d₂.value with c₂ | e₂
    <;> simp only [hv₁, hv₂, DeclValue.RR] at hv hX ht ⊢
  · exact ⟨
      X,
      hX,
      hv.constsNotIn (Code.constsNotIn_of_borrowed (Code.ImpureTypedInv.constsTyped ht.2)
        (hc c₁ hv₁))
    ⟩
  all_goals first | exact hv.elim | trivial

theorem ListRel.and_forall
    {α : Type} {R Q : α → α → Prop} {P : α → Prop} (h : ∀ a b, R a b → Q a b → P b)
    : ∀ {xs ys : List α}, AlphaEqv.ListRel R xs ys → AlphaEqv.ListRel Q xs ys → ∀ y ∈ ys, P y
  | [], [], _, _, _, hy => by simp at hy
  | _ :: _, _ :: _, ⟨hr, hs⟩, ⟨hq, hs'⟩, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h _ _ hr hq
    · exact ListRel.and_forall h hs hs' y hy
  | [], _ :: _, h, _, _, _
  | _ :: _, [], h, _, _, _ =>
    h.elim

theorem ListRel.with_mem {α : Type} {R : α → α → Prop} {L : List α}
    : ∀ {xs ys : List α},
      AlphaEqv.ListRel R xs ys → (∀ a ∈ xs, a ∈ L)
        → AlphaEqv.ListRel (fun a b => R a b ∧ a ∈ L) xs ys
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨hr, hs⟩, hL => ⟨
    ⟨hr, hL _ List.mem_cons_self⟩,
    ListRel.with_mem hs fun a ha => hL a (List.mem_cons_of_mem _ ha)
  ⟩
  | [], _ :: _, h, _
  | _ :: _, [], h, _ =>
    h.elim

/--
Before `inferBorrow`, `insertResetReuse` preserves the typing invariant on pre-RC inputs that
satisfy `ImpureOk`.
-/
theorem ImpureOk.resetReuse_impureTypedInv
    (hb : st.borrows = false)
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hok : ImpureOk st decls s) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    (h : insertResetReuse.run decls ctx s = .ok (decls', s'))
    : ∀ decl ∈ decls', Decl.ImpureTypedInv st s.sigs decl := by
  have hrel := resetReuse_run_rel h hok.wf hpre (ImpureOk.resetReusePre hok)
  have hout := ImpureOk.resetReuse_out hok hpre h
  have hall := ListRel.with_mem (L := decls.toList) hrel fun _ h => h
  intro d hd
  refine ListRel.and_forall (fun d₁ d₂ h₁ h₂ => ?_) hall hout d (Array.mem_toList_iff.2 hd)
  have hm := Array.mem_toList_iff.1 h₁.2
  exact Rel.impureTypedInv hb h₁.1 (hpre d₁ hm) (hok.typed d₁ hm) (hok.casesObj d₁ hm) h₂.1 h₂.2.2
    (DeclOut.resetsNotConst h₁.1 h₂ (hok.typed d₁ hm))

end Lean.Compiler.LCNF.ResetReuseSpec
