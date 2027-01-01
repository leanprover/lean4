module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
Before `explicitBoxing`, at most one fresh object is exclusive, and a `let` other than a `reset` of
another variable ends its exclusivity (`LetValue.nextExclImpure`). So the sets on a `reuse` result in
the straight-line code after it (`Code.setsSpine`) are those that `Code.setsAfterW` sees.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

section
variable {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {rt : Expr} {r : FVarId}

theorem KCtx.bind_isSome
    {K : KCtx} {x : FVarId} {ty : Expr} {k : RcKind} {c : Option CtorInfo} {u : Prop} {y : FVarId}
    (h : (K y).isSome)
    : ((K.bind x ty k c u) y).isSome := by
  unfold KCtx.bind KCtx.set; split <;> simp_all

theorem KCtx.bindParams_isSome
    : ∀ {K : KCtx} {ps : List (Param .impure)} {y : FVarId},
      (K y).isSome → ((K.bindParams ps) y).isSome
  | _, [], _, h => h
  | K, p :: _, _, h =>
    KCtx.bindParams_isSome (K := K.bind p.fvarId p.type .obj none p.borrow) (KCtx.bind_isSome h)

theorem KCtx.refine_isSome {K : KCtx} {x y : FVarId} {info : CtorInfo} (h : (K y).isSome)
    : ((K.refine x info) y).isSome := by
  unfold KCtx.refine
  cases hx : K x with
  | none => exact h
  | some i =>
    simp only
    cases i.kind
    all_goals first | exact h | (simp only [KCtx.set]; split <;> simp_all)

theorem nextExclImpure_not
    {E : FVarId → Prop} {x : FVarId} {v : LetValue .impure} (hx : x ≠ r) (hE : ¬ E r)
    : ¬ LetValue.nextExclImpure E x v r := by
  grind [LetValue.nextExclImpure]

theorem nextExclImpure_one
    {E : FVarId → Prop} (hE : ∀ a b, E a → E b → a = b) (x : FVarId) (v : LetValue .impure)
    : ∀ a b, LetValue.nextExclImpure E x v a → LetValue.nextExclImpure E x v b → a = b := by
  grind [LetValue.nextExclImpure]

end

open Classical in
/--
The sets on `r` in the straight-line code from `c` on, through `let`s, other instructions and the
continuations of join points, up to the first `cases`, jump, `return` or `unreachable`.
-/
noncomputable def Code.setsSpine (r : FVarId) : Code .impure → List Nat × List (Nat × Nat)
  | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .setTag _ _ k _ | .del _ k _ | .jp _ k =>
    Code.setsSpine r k
  | .oset x i _ k _ | .uset x i _ k _ =>
    if x = r then ((Code.setsSpine r k).1.cons i, (Code.setsSpine r k).2) else Code.setsSpine r k
  | .sset x _ off _ ty k _ =>
    if x = r then (
      (Code.setsSpine r k).1,
      (Code.setsSpine r k).2.cons (off, (ScalarTy.ofExpr? ty).elim 0 (·.bytes))
    )
    else
      Code.setsSpine r k
  | _ => ([], [])

theorem Code.setsAfterW_prefix (r : FVarId)
    : ∀ c : Code .impure,
      (Code.setsAfterW r c).1 <+: (Code.setsSpine r c).1
        ∧ (Code.setsAfterW r c).2 <+: (Code.setsSpine r c).2
  | .let _ k => by
    simp only [Code.setsAfterW, Code.setsSpine]
    split
    · exact Code.setsAfterW_prefix r k
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | .oset x _ _ k _ | .uset x _ _ k _ => by
    have ih := Code.setsAfterW_prefix r k
    simp only [Code.setsAfterW, Code.setsSpine]
    split
    · exact ⟨List.cons_prefix_cons.2 ⟨rfl, ih.1⟩, ih.2⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | .sset x _ _ _ _ k _ => by
    have ih := Code.setsAfterW_prefix r k
    simp only [Code.setsAfterW, Code.setsSpine]
    split
    · exact ⟨ih.1, List.cons_prefix_cons.2 ⟨rfl, ih.2⟩⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | .inc x _ _ _ k _ | .dec x _ _ _ _ k _ => by
    simp only [Code.setsAfterW, Code.setsSpine]
    split
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
    · exact Code.setsAfterW_prefix r k
  | .jp .. | .setTag .. | .del .. | .cases .. | .jmp .. | .return .. | .unreach ..
  | .letValues .. | .returnValues .. | .fun .. => by
    simp only [Code.setsAfterW]; exact ⟨List.nil_prefix, List.nil_prefix⟩

section
variable {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {rt : Expr} {rl? : Option ResultLayout}
  {r : FVarId}

/-- After the exclusivity of `r` ended, no set on `r` follows. -/
theorem Code.setsSpine_nil
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure},
      Code.ImpureTypedInv st S R rt rl? JK K E c → (K r).isSome → ¬ E r
        → Code.setsSpine r c = ([], [])
  | _, _, _, .let decl k, h, hK, hE => by
    have hx : decl.fvarId ≠ r := fun he => by rw [← he, h.1] at hK; cases hK
    simp only [Code.setsSpine]
    exact Code.setsSpine_nil h.2.2.2.2.2.2 (KCtx.bind_isSome hK) (nextExclImpure_not hx hE)
  | _, _, _, .uset x _ _ _ _, h, hK, hE => by
    simp only [Code.setsSpine]
    split
    · rename_i hx; subst hx; exact absurd h.1 hE
    · exact Code.setsSpine_nil h.2.2.2.2.2.2 hK hE
  | _, _, _, .sset x _ _ _ _ _ _, h, hK, hE => by
    simp only [Code.setsSpine]
    split
    · rename_i hx; subst hx; exact absurd h.1 hE
    · exact Code.setsSpine_nil h.2.2.2.2.2.2.2.2 hK hE
  | _, _, _, .jp ⟨_, _, _, _, _⟩ k, h, hK, _ => by
    simp only [Code.setsSpine]; exact Code.setsSpine_nil h.2.2.2.2 hK id
  | _, _, _, .oset .., h, _, _
  | _, _, _, .inc .., h, _, _
  | _, _, _, .dec .., h, _, _
  | _, _, _, .setTag .., h, _, _
  | _, _, _, .del .., h, _, _ =>
    h.elim
  | _, _, _, .jmp .., _, _, _
  | _, _, _, .cases .., _, _, _
  | _, _, _, .return .., _, _, _
  | _, _, _, .letValues .., _, _, _
  | _, _, _, .returnValues .., _, _, _
  | _, _, _, .unreach .., _, _, _
  | _, _, _, .fun .., _, _, _ => by
    simp [Code.setsSpine]

/--
Before `explicitBoxing`, the sets on a variable in scope in the straight-line code are those that
`setsAfterW` sees.
-/
theorem Code.setsSpine_eq
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure},
      Code.ImpureTypedInv st S R rt rl? JK K E c → (K r).isSome → (∀ a b, E a → E b → a = b)
        → Code.setsSpine r c = Code.setsAfterW r c
  | _, _, E, .let decl k, h, hK, hE1 => by
    have hx : decl.fvarId ≠ r := fun he => by rw [← he, h.1] at hK; cases hK
    simp only [Code.setsSpine, Code.setsAfterW]
    split
    · exact Code.setsSpine_eq h.2.2.2.2.2.2 (KCtx.bind_isSome hK) (nextExclImpure_one hE1 _ _)
    · rename_i hs
      refine Code.setsSpine_nil h.2.2.2.2.2.2 (KCtx.bind_isSome hK) ?_
      rintro (⟨he, -⟩ | ⟨n, z, hh, hv, -, hne⟩)
      · exact hx he.symm
      · refine hs ⟨fun hf => ?_, fun _ _ _ _ _ he => by rw [hv] at he; cases he⟩
        rw [hv] at hf
        exact hne hf
  | _, _, E, .uset x _ _ k _, h, hK, hE1 => by
    simp only [Code.setsSpine, Code.setsAfterW]
    split
    · rw [Code.setsSpine_eq h.2.2.2.2.2.2 hK hE1]
    · rename_i hx
      exact Code.setsSpine_nil h.2.2.2.2.2.2 hK fun hr => hx (hE1 _ _ h.1 hr)
  | _, _, E, .sset x _ _ _ _ k _, h, hK, hE1 => by
    simp only [Code.setsSpine, Code.setsAfterW]
    split
    · rw [Code.setsSpine_eq h.2.2.2.2.2.2.2.2 hK hE1]
    · rename_i hx
      exact Code.setsSpine_nil h.2.2.2.2.2.2.2.2 hK fun hr => hx (hE1 _ _ h.1 hr)
  | _, _, _, .jp ⟨_, _, _, _, _⟩ k, h, hK, _ => by
    simp only [Code.setsSpine, Code.setsAfterW]; exact Code.setsSpine_nil h.2.2.2.2 hK id
  | _, _, _, .oset .., h, _, _
  | _, _, _, .inc .., h, _, _
  | _, _, _, .dec .., h, _, _
  | _, _, _, .setTag .., h, _, _
  | _, _, _, .del .., h, _, _ =>
    h.elim
  | _, _, _, .jmp .., _, _, _
  | _, _, _, .cases .., _, _, _
  | _, _, _, .return .., _, _, _
  | _, _, _, .letValues .., _, _, _
  | _, _, _, .returnValues .., _, _, _
  | _, _, _, .unreach .., _, _, _
  | _, _, _, .fun .., _, _, _ => by
    simp [Code.setsSpine, Code.setsAfterW]

end

mutual

theorem Code.SetsUnprojected.mono
    : ∀ {c : Code .impure} {ps ps' : List FVarId},
      Code.SetsUnprojected ps c → (∀ y ∈ ps', y ∈ ps) → Code.SetsUnprojected ps' c
  | .let decl k, _, _, h, hs => by
    simp only [Code.SetsUnprojected] at h ⊢
    exact Code.SetsUnprojected.mono h fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (hs y hy)
  | .jp ⟨_, _, _, _, b⟩ k, _, _, h, hs =>
    ⟨Code.SetsUnprojected.mono h.1 hs, Code.SetsUnprojected.mono h.2 hs⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, _, h, hs =>
    Alts.SetsUnprojected.mono h hs
  | .uset _ _ _ k _, _, _, h, hs
  | .sset _ _ _ _ _ k _, _, _, h, hs =>
    ⟨fun hx => h.1 (hs _ hx), Code.SetsUnprojected.mono h.2 hs⟩
  | .oset _ _ _ k _, _, _, h, hs
  | .setTag _ _ k _, _, _, h, hs
  | .inc _ _ _ _ k _, _, _, h, hs
  | .dec _ _ _ _ _ k _, _, _, h, hs
  | .del _ k _, _, _, h, hs
  | .letValues _ _ _ k _, _, _, h, hs =>
    Code.SetsUnprojected.mono (c := k) h hs
  | .jmp .., _, _, _, _
  | .return .., _, _, _, _
  | .returnValues .., _, _, _, _
  | .unreach .., _, _, _, _
  | .fun .., _, _, _, _ =>
    trivial

theorem Alts.SetsUnprojected.mono
    : ∀ {alts : List (Alt .impure)} {ps ps' : List FVarId},
      Alts.SetsUnprojected ps alts → (∀ y ∈ ps', y ∈ ps) → Alts.SetsUnprojected ps' alts
  | [], _, _, _, _ => trivial
  | .ctorAlt .. :: _, _, _, h, hs
  | .default _ :: _, _, _, h, hs
  | .alt .. :: _, _, _, h, hs =>
    ⟨Code.SetsUnprojected.mono h.1 hs, Alts.SetsUnprojected.mono h.2 hs⟩

end

end Lean.Compiler.LCNF.Sem
