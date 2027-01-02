module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Semantics.Heap.Contracts
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Basic

/-!
Facts about the instructions of code typed by `Code.ImpureTypedInv`: it has no reference counting
instructions, so it satisfies every condition on its instructions that holds of its typed `let`s
(`Code.ImpureTypedInv.allH`). For example, every reuse binds a variable of type `object`
(`Decl.ImpureTypedInv.reusesObject`), and every call without arguments calls a declaration without
parameters (`Decl.ImpureTypedInv.nullaryIn`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

variable {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {retTy : Expr}
  {rl? : Option ResultLayout}

mutual

/--
Typed code satisfies a condition on its instructions that holds of every typed `let` and of the
other instructions without reference counting.
-/
theorem Code.ImpureTypedInv.allH
    {H : Head → Prop}
    (hlet : ∀ K (decl : LetDecl .impure),
      LetValue.ImpureTypedInv st S K decl.type decl.value → H (.let decl))
    (hH : ∀ i, Head.NoRC i → (∀ d, i ≠ .let d) → H i)
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure},
      Code.ImpureTypedInv st S R retTy rl? JK K E c → Code.AllH H c
  | _, _, _, .let _ _, h => ⟨hlet _ _ h.2.2.1, Code.ImpureTypedInv.allH hlet hH h.2.2.2.2.2.2⟩
  | _, _, _, .letValues .., h => ⟨hH _ trivial nofun, Code.ImpureTypedInv.allH hlet hH h.2.2.2.2.2.2⟩
  | _, _, _, .jp ⟨_, _, _, _, _⟩ _, h => ⟨
    hH _ trivial nofun,
    Code.ImpureTypedInv.allH hlet hH h.2.2.2.1,
    Code.ImpureTypedInv.allH hlet hH h.2.2.2.2
  ⟩
  | _, _, _, .cases ⟨_, _, _, ⟨_⟩⟩, h => by
    obtain ⟨-, _, -, -, -, -, -, ha⟩ := h
    exact ⟨hH _ trivial nofun, Alts.ImpureTypedInv.allH hlet hH ha⟩
  | _, _, _, .sset .., h =>
    ⟨hH _ trivial nofun, Code.ImpureTypedInv.allH hlet hH h.2.2.2.2.2.2.2.2⟩
  | _, _, _, .uset .., h =>
    ⟨hH _ trivial nofun, Code.ImpureTypedInv.allH hlet hH h.2.2.2.2.2.2⟩
  | _, _, _, .return _, _
  | _, _, _, .returnValues .., _
  | _, _, _, .jmp .., _
  | _, _, _, .unreach _, _ =>
    hH _ trivial nofun
  | _, _, _, .oset .., h
  | _, _, _, .setTag .., h
  | _, _, _, .inc .., h
  | _, _, _, .dec .., h
  | _, _, _, .del .., h
  | _, _, _, .fun .., h =>
    h.elim

theorem Alts.ImpureTypedInv.allH
    {H : Head → Prop}
    (hlet : ∀ K (decl : LetDecl .impure),
      LetValue.ImpureTypedInv st S K decl.type decl.value → H (.let decl))
    (hH : ∀ i, Head.NoRC i → (∀ d, i ≠ .let d) → H i)
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId} {rf : Bool}
        {alts : List (Alt .impure)},
      Alts.ImpureTypedInv st S R retTy rl? JK K E d rf alts → Alts.AllH H alts
  | _, _, _, _, _, [], _ => trivial
  | _, _, _, _, _, .ctorAlt .. :: _, h =>
    ⟨Code.ImpureTypedInv.allH hlet hH h.1, Alts.ImpureTypedInv.allH hlet hH h.2⟩
  | _, _, _, _, _, .default _ :: _, h =>
    ⟨Code.ImpureTypedInv.allH hlet hH h.1, Alts.ImpureTypedInv.allH hlet hH h.2⟩
  | _, _, _, _, _, .alt .. :: _, h => h.elim

end

theorem Decl.ImpureTypedInv.allH
    {H : Head → Prop}
    (hlet : ∀ K (decl : LetDecl .impure),
      LetValue.ImpureTypedInv st S K decl.type decl.value → H (.let decl))
    (hH : ∀ i, Head.NoRC i → (∀ d, i ≠ .let d) → H i)
    {decl : Decl .impure} (h : Decl.ImpureTypedInv st S decl)
    : Decl.AllH H decl := by
  refine Decl.all_iff.2 fun c hv => ?_
  unfold Decl.ImpureTypedInv at h
  rw [hv] at h
  exact Code.ImpureTypedInv.allH hlet hH h.2

theorem Decl.ImpureTypedInv.reusesObject {decl : Decl .impure} (h : Decl.ImpureTypedInv st S decl)
    : Decl.ReusesObject decl :=
  h.allH
    (fun _ _ hv _ _ _ _ _ hr => by rw [hr] at hv; exact hv.1)
    (fun i _ hi => by cases i <;> first | trivial | exact (hi _ rfl).elim)

theorem Decl.ImpureTypedInv.nullaryIn {decl : Decl .impure} (h : Decl.ImpureTypedInv st S decl)
    : ∀ c, decl.value = .code c → Code.NullaryIn (fun f => S.params f = some #[]) c :=
  Decl.all_iff.1 <| h.allH
    (fun _ _ hv f as _ hf has => by
      rw [hf] at hv
      obtain ⟨ps, hps, hsz, -⟩ := hv.2.2.2.2
      exact hps.trans (by rw [Array.eq_empty_of_size_eq_zero (hsz.trans has)]))
    (fun i _ hi => by cases i <;> first | trivial | exact (hi _ rfl).elim)

end Lean.Compiler.LCNF.Sem
