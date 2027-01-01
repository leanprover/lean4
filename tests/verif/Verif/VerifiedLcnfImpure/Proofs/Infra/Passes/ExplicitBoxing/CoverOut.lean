module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.SynOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CoverWeak
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
`explicitBoxing` keeps `Code.ReuseCoveredW` (`Shape.reuseCoveredW`): the casts it inserts and its
`elimDeadVars` run keep the sets on a `reuse` result that `setsAfterW` sees.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType

theorem prefix_antisymm {α : Type} {l₁ l₂ : List α} (h₁ : l₁ <+: l₂) (h₂ : l₂ <+: l₁) : l₁ = l₂ :=
  h₁.eq_of_length (Nat.le_antisymm h₁.length_le h₂.length_le)

/-! ## The sets before the pass and in its output -/

mutual

/-- Every `reuse` is covered, and its sets are all sets on it in the straight-line code after it. -/
def Code.ReuseCoveredS : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
        | .reuse _ info _ _ _ =>
          ObjSetsCoverW decl.fvarId info k
            ∧ Code.setsAfterW decl.fvarId k = Code.setsSpine decl.fvarId k
        | _ => True)
      ∧ Code.ReuseCoveredS k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ReuseCoveredS b ∧ Code.ReuseCoveredS k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ReuseCoveredS alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ReuseCoveredS k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ReuseCoveredS : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReuseCoveredS k ∧ Alts.ReuseCoveredS alts

end

section
variable {st : ImpureStage} {T : Sigs} {R : FVarId → Prop} {rt : Expr} {rl? : Option ResultLayout}

/-- The first instruction of typed code reads its target variable only as the target of a set. -/
theorem Code.HeadExpects.setsAfterW_nil
    {S : Std.HashMap Name (Signature .impure)} {retTy : Expr} {Λ : JpParams} {JK : JPreCtx}
    {K : KCtx} {E : FVarId → Prop} {c : Code .impure} {x : FVarId} {U : Expr}
    (hh : Code.HeadExpects S retTy rl? Λ c x U) (ht : Code.ImpureTypedInv st T R rt rl? JK K E c)
    : Code.setsAfterW x c = ([], []) := by
  cases c with
  | «let» decl k =>
    simp only [Code.setsAfterW]
    simp only [ite_eq_right_iff]
    intro hP
    exfalso
    revert hP
    rintro ⟨hf, -⟩
    simp only [Code.HeadExpects] at hh
    split at hh
    · obtain ⟨sig, i, -, hi, -⟩ := hh
      rename_i hv
      exact hf (by rw [hv]; exact Array.mem_of_getElem? hi)
    · rename_i hv; exact hf (by rw [hv]; exact hh.1)
    · rename_i hv; exact hf (by rw [hv]; exact .inr hh.1)
    · rename_i hv; exact hf (by rw [hv]; exact hh.1)
    · rename_i hv; exact hf (by rw [hv]; exact .inr hh.1)
    · exact hh.elim
  | sset y _ _ z _ k _ | uset y _ z k _ =>
    simp only [Code.HeadExpects] at hh
    obtain ⟨rfl, -⟩ := hh
    simp only [Code.setsAfterW]
    simp only [ite_eq_right_iff]
    intro hP
    exfalso
    revert hP
    rintro rfl
    exact ht.2.1 rfl
  | _ => first | (simp [Code.HeadExpects] at hh; done) | simp [Code.setsAfterW]

end

section
variable {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
  {rl? : Option ResultLayout}

/-- The pass keeps the sets on `r` in the straight-line code. -/
theorem Code.Box.setsSpine (r : FVarId)
    : ∀ {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure},
      Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂ → Code.setsSpine r c₂ = Code.setsSpine r c₁
  | _, _, _, _, _, _, .cast _ _ _ _ _ _ _ hk => by
    simp only [Code.setsSpine]; exact Code.Box.setsSpine r hk
  | _, _, _, _, _, _, .let _ _ _ _ _ _ _ _ _ hk => by
    simp only [Code.setsSpine]; exact Code.Box.setsSpine r hk
  | _, _, _, _, _, _, .letCast _ _ _ _ _ _ _ _ _ _ _ _ hk => by
    simp only [Code.setsSpine]; exact Code.Box.setsSpine r hk
  | _, _, _, _, _, _, .jp _ _ _ _ _ hk => by
    simp only [Code.setsSpine]; exact Code.Box.setsSpine r hk
  | _, _, _, _, _, _, .sset _ _ _ _ _ _ _ hk
  | _, _, _, _, _, _, .uset _ _ _ _ _ hk => by
    simp only [Code.setsSpine, Code.Box.setsSpine r hk]
  | _, _, _, _, _, _, .letValues ..
  | _, _, _, _, _, _, .cases ..
  | _, _, _, _, _, _, .return ..
  | _, _, _, _, _, _, .returnValues ..
  | _, _, _, _, _, _, .jmp ..
  | _, _, _, _, _, _, .unreach .. =>
    rfl

/--
The sets on `r` that `setsAfterW` sees before the pass come before any other instruction after it.
-/
theorem Code.Box.setsAfterW_prefix
    {st : ImpureStage} {T : Sigs} {R : FVarId → Prop} {rt : Expr} (r : FVarId)
    : ∀ {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure},
      Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂ → σ r = none → r ∉ Code.binders c₂
        → (∃ JK K E, Code.ImpureTypedInv st T R rt rl? JK K E c₁)
        → (Code.setsAfterW r c₁).1 <+: (Code.setsAfterW r c₂).1
          ∧ (Code.setsAfterW r c₁).2 <+: (Code.setsAfterW r c₂).2
  | _, σ, _, _, c₁, _, .cast y _ _ x w hh hc hk, hσ, hb, ⟨JK, K, E, ht⟩ => by
    simp only [Code.binders, List.mem_cons, not_or] at hb
    have ih :=
      Code.Box.setsAfterW_prefix r hk (by simp [CastVars.set, hb.1, hσ]) hb.2 ⟨JK, K, E, ht⟩
    simp only [Code.setsAfterW]
    split
    · exact ih
    · rename_i hs
      have hx : x = r := by
        refine Classical.byContradiction fun hx => hs ⟨fun hf => ?_, fun _ _ _ _ _ he => ?_⟩
        · cases hc <;> simp only [LetValue.fv] at hf <;> first | exact hx hf.symm | simp at hf
        · exact hc.facts.2.2.2.2.2 _ _ _ _ _ he
      subst hx
      rw [hh.setsAfterW_nil ht]
      exact ⟨List.nil_prefix, List.nil_prefix⟩
  | _, σ, _, _, _, _, .let x _ _ _ v v' hv _ _ hk, hσ, hb, ⟨JK, K, E, ht⟩ => by
    simp only [Code.binders, List.mem_cons, not_or] at hb
    simp only [Code.setsAfterW]
    split
    · rename_i hs
      have hs' : LetValue.SkipsSets r v' := by
        refine ⟨fun hf => ?_, fun w info u as h he => ?_⟩
        · rcases hv.fv hf with hf | hf
          · exact hs.1 hf
          · exact hf hσ
        · obtain ⟨_, he', -⟩ := hv.reuse_size he
          exact hs.2 _ _ _ _ _ he'
      simp only [hs', ↓ reduceIte]
      exact Code.Box.setsAfterW_prefix r hk rfl hb.2 ⟨_, _, _, ht.2.2.2.2.2.2⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | _, σ, _, _, _, _, .letCast x _ _ _ f as c _ v' hv _ _ hk, hσ, hb, ⟨JK, K, E, ht⟩ => by
    simp only [Code.binders, List.mem_cons, not_or] at hb
    simp only [Code.setsAfterW]
    split
    · rename_i hs
      have hs₁ : LetValue.SkipsSets r v' := by
        refine ⟨fun hf => ?_, fun w info u as h he => ?_⟩
        · rcases hv.fv hf with hf | hf
          · exact hs.1 hf
          · exact hf hσ
        · cases hv; cases he
      have hs₂ : LetValue.SkipsSets r (.unbox c) := ⟨
        fun hf => hb.1 (by simp only [LetValue.fv] at hf; exact hf),
        fun _ _ _ _ _ he => nomatch he
      ⟩
      simp only [hs₁, hs₂, ↓ reduceIte]
      exact Code.Box.setsAfterW_prefix r hk rfl hb.2.2 ⟨_, _, _, ht.2.2.2.2.2.2⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | _, _, _, _, _, _, .sset x _ _ _ _ _ _ hk, _, hb, ⟨JK, K, E, ht⟩ => by
    simp only [Code.binders] at hb
    have ih := Code.Box.setsAfterW_prefix r hk rfl hb ⟨_, _, _, ht.2.2.2.2.2.2.2.2⟩
    simp only [Code.setsAfterW]
    split
    · exact ⟨ih.1, List.cons_prefix_cons.2 ⟨rfl, ih.2⟩⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | _, _, _, _, _, _, .uset x _ _ _ _ hk, _, hb, ⟨JK, K, E, ht⟩ => by
    simp only [Code.binders] at hb
    have ih := Code.Box.setsAfterW_prefix r hk rfl hb ⟨_, _, _, ht.2.2.2.2.2.2⟩
    simp only [Code.setsAfterW]
    split
    · exact ⟨List.cons_prefix_cons.2 ⟨rfl, ih.1⟩, ih.2⟩
    · exact ⟨List.nil_prefix, List.nil_prefix⟩
  | _, _, _, _, _, _, .letValues .., _, _, _
  | _, _, _, _, _, _, .jp .., _, _, _
  | _, _, _, _, _, _, .cases .., _, _, _
  | _, _, _, _, _, _, .return .., _, _, _
  | _, _, _, _, _, _, .returnValues .., _, _, _
  | _, _, _, _, _, _, .jmp .., _, _, _
  | _, _, _, _, _, _, .unreach .., _, _, _ => by
    simp only [Code.setsAfterW]; exact ⟨List.nil_prefix, List.nil_prefix⟩

mutual

theorem Code.Box.reuseCoveredS {st : ImpureStage} {T : Sigs} {R : FVarId → Prop} {rt : Expr}
    : ∀ {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure},
      Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂ → (Code.binders c₂).Nodup
        → ∀ {JK K E},
          Code.ImpureTypedInv st T R rt rl? JK K E c₁ → (∀ a b, E a → E b → a = b)
            → Code.ReuseCoveredW c₁
            → Code.ReuseCoveredS c₂
  | _, _, _, _, _, _, .cast _ _ _ _ _ _ hc hk, hnd, _, _, _, ht, hE, hw => by
    simp only [Code.binders, List.nodup_cons] at hnd
    refine ⟨?_, Code.Box.reuseCoveredS hk hnd.2 ht hE hw⟩
    split
    · rename_i hv; exact absurd hv (hc.facts.2.2.2.2.2 _ _ _ _ _)
    · trivial
  | _, _, _, _, _, _, @Code.Box.let _ _ _ _ _ _ _ _ _ x _ _ _ v v' k₁ k₂ hv _ _ hk, hnd, _, K, _, ht,
      hE, hw => by
    simp only [Code.binders, List.nodup_cons] at hnd
    simp only [Code.ReuseCoveredW] at hw
    refine ⟨?_, Code.Box.reuseCoveredS hk hnd.2 ht.2.2.2.2.2.2 (nextExclImpure_one hE _ _) hw.2⟩
    split
    · rename_i w info u as h hv'
      obtain ⟨as₁, he, -⟩ := hv.reuse_size hv'
      have h1 := hw.1
      simp only [he] at h1
      have hp :=
        Code.Box.setsAfterW_prefix (st := st) (T := T) (R := R) (rt := rt) x hk rfl hnd.1
          ⟨_, _, _, ht.2.2.2.2.2.2⟩
      have hs₂ := Code.Box.setsSpine x hk
      have hs₁ :=
        Code.setsSpine_eq (r := x) ht.2.2.2.2.2.2 (by simp [KCtx.bind, KCtx.set])
          (nextExclImpure_one hE _ _)
      have hq₂ := Code.setsAfterW_prefix x k₂
      rw [hs₂, hs₁] at hq₂
      have e₁ := prefix_antisymm hp.1 hq₂.1
      have e₂ := prefix_antisymm hp.2 hq₂.2
      have hW : Code.setsAfterW x _ = Code.setsAfterW x _ := Prod.ext e₁.symm e₂.symm
      refine ⟨?_, ?_⟩
      · unfold ObjSetsCoverW at h1 ⊢; rw [hW]; exact h1
      · rw [hW, hs₂, hs₁]
    · trivial
  | _, _, _, _, _, _, .letCast x _ _ _ f as c _ v' hv _ _ hk, hnd, _, _, _, ht, hE, hw => by
    simp only [Code.binders, List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [Code.ReuseCoveredW] at hw
    refine
      ⟨?_, trivial, Code.Box.reuseCoveredS hk hnd.2.2 ht.2.2.2.2.2.2 (nextExclImpure_one hE _ _) hw.2⟩
    split
    · rename_i hv'; cases hv; cases hv'
    · trivial
  | _, _, _, _, _, _, .letValues _ _ _ _ _ hk, hnd, _, _, _, ht, _, hw => by
    simp only [Code.binders, List.nodup_append] at hnd
    simp only [Code.ReuseCoveredS]
    exact Code.Box.reuseCoveredS hk hnd.2.1 ht.2.2.2.2.2.2 (fun _ _ h => h.elim) hw
  | _, _, _, _, _, _, .jp _ _ _ _ hb hk, hnd, _, _, _, ht, _, hw => by
    simp only [Code.binders] at hnd
    have hnd' := (List.nodup_cons.1 hnd).2
    have h₁ := List.nodup_append.1 hnd'
    exact ⟨
      Code.Box.reuseCoveredS hb (List.nodup_append.1 h₁.1).2.1 ht.2.2.2.1
        (fun _ _ h => h.elim)
        hw.1,
      Code.Box.reuseCoveredS hk h₁.2.1 ht.2.2.2.2 (fun _ _ h => h.elim) hw.2
    ⟩
  | _, _, _, _, _, _, .cases _ _ _ _ _ ha, hnd, _, _, _, ht, _, hw => by
    obtain ⟨-, i, -, -, -, -, -, hta⟩ := ht
    exact Alts.Box.reuseCoveredS ha hnd hta (fun _ _ h => h.elim) hw
  | _, _, _, _, _, _, .sset _ _ _ _ _ _ _ hk, hnd, _, _, _, ht, hE, hw => by
    have := Code.Box.reuseCoveredS hk hnd ht.2.2.2.2.2.2.2.2 hE hw; exact this
  | _, _, _, _, _, _, .uset _ _ _ _ _ hk, hnd, _, _, _, ht, hE, hw => by
    have := Code.Box.reuseCoveredS hk hnd ht.2.2.2.2.2.2 hE hw; exact this
  | _, _, _, _, _, _, .return .., _, _, _, _, _, _, _
  | _, _, _, _, _, _, .returnValues .., _, _, _, _, _, _, _
  | _, _, _, _, _, _, .jmp .., _, _, _, _, _, _, _
  | _, _, _, _, _, _, .unreach .., _, _, _, _, _, _, _ =>
    trivial

theorem Alts.Box.reuseCoveredS {st : ImpureStage} {T : Sigs} {R : FVarId → Prop} {rt : Expr}
    : ∀ {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {alts₁ alts₂ : List (Alt .impure)},
      Alts.Box B Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂ → (Alts.binders alts₂).Nodup
        → ∀ {JK K E d rf},
          Alts.ImpureTypedInv st T R rt rl? JK K E d rf alts₁ → (∀ a b, E a → E b → a = b)
            → Alts.ReuseCoveredW alts₁
            → Alts.ReuseCoveredS alts₂
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, .ctorAlt _ hk ha, hnd, _, _, _, _, _, ht, hE, hw => by
    simp only [Alts.binders] at hnd
    exact ⟨
      Code.Box.reuseCoveredS hk (List.nodup_append.1 hnd).1 ht.1 hE hw.1,
      Alts.Box.reuseCoveredS ha (List.nodup_append.1 hnd).2.1 ht.2 hE hw.2
    ⟩
  | _, _, _, _, _, _, .default hk ha, hnd, _, _, _, _, _, ht, hE, hw => by
    simp only [Alts.binders] at hnd
    exact ⟨
      Code.Box.reuseCoveredS hk (List.nodup_append.1 hnd).1 ht.1 hE hw.1,
      Alts.Box.reuseCoveredS ha (List.nodup_append.1 hnd).2.1 ht.2 hE hw.2
    ⟩

end

end

/-! ## `elimDeadVars` -/

section

theorem prefix_nil {α : Type} {l : List α} (h : l <+: []) : l = [] := List.prefix_nil.1 h

theorem sublist_nil {α : Type} {l : List α} (h : List.Sublist l []) : l = [] := List.sublist_nil.1 h

variable (r : FVarId)

/-- `elimDeadVars` only drops sets from the straight-line code. -/
theorem Code.ED.setsSpine
    {c : Code .impure} {s : ElimDeadSpec.Used} {c' : Code .impure} {s' : ElimDeadSpec.Used}
    (h : ElimDeadSpec.Code.ED c s c' s')
    : List.Sublist (Code.setsSpine r c').1 (Code.setsSpine r c).1
      ∧ List.Sublist (Code.setsSpine r c').2 (Code.setsSpine r c).2 := by
  induction h using ElimDeadSpec.Code.ED.rec (motive_2 := fun _ _ _ _ _ => True)
    <;> simp only [Code.setsSpine] <;> grind

theorem Code.ED.setsSpine_nil
    {c : Code .impure} {s : ElimDeadSpec.Used} {c' : Code .impure} {s' : ElimDeadSpec.Used}
    (hed : ElimDeadSpec.Code.ED c s c' s') (h : Code.setsSpine r c = ([], []))
    : Code.setsAfterW r c' = ([], []) := by
  have h₁ := Code.ED.setsSpine r hed
  have h₂ := Code.setsAfterW_prefix r c'
  rw [h] at h₁
  rw [sublist_nil h₁.1, sublist_nil h₁.2] at h₂
  exact Prod.ext (prefix_nil h₂.1) (prefix_nil h₂.2)

/--
`elimDeadVars` keeps the sets on a variable in use, if they are all sets on it in the straight-line
code.
-/
theorem Code.ED.setsAfterW
    {c : Code .impure} {s : ElimDeadSpec.Used} {c' : Code .impure} {s' : ElimDeadSpec.Used}
    (h : ElimDeadSpec.Code.ED c s c' s')
    : s' r = true → Code.setsAfterW r c = Code.setsSpine r c
      → Code.setsAfterW r c' = Code.setsAfterW r c := by
  induction h using ElimDeadSpec.Code.ED.rec (motive_2 := fun _ _ _ _ _ => True)
    <;> (try exact True.intro) <;> intro hu he <;> simp only [Code.setsAfterW, Code.setsSpine] at *
    <;> grind [Code.ED.setsSpine_nil, ElimDeadSpec.collectLetValue_cases, LetValue.SkipsSets,
      ElimDeadSpec.Used.insert_iff, ElimDeadSpec.collectArg_iff]

end

theorem Code.ED.reuseCoveredW
    {c : Code .impure} {s : ElimDeadSpec.Used} {c' : Code .impure} {s' : ElimDeadSpec.Used}
    (h : ElimDeadSpec.Code.ED c s c' s')
    : Code.ReuseCoveredS c → Code.ReuseCoveredW c' := by
  induction h using
    ElimDeadSpec.Code.ED.rec
      (motive_2 := fun alts _ alts' _ _ => Alts.ReuseCoveredS alts → Alts.ReuseCoveredW alts') with
  | @letKeep x _ _ v _ _ _ s' hk hu ih =>
    refine fun h => ⟨?_, ih h.2⟩
    have h1 := h.1
    cases v with
    | reuse =>
      have hu : s' x = true := by simpa [LetValue.safeToElim] using hu
      simp only [ObjSetsCoverW] at h1 ⊢
      rw [Code.ED.setsAfterW x hk hu h1.2]
      exact h1.1
    | _ => exact True.intro
  | _ => grind [Code.ReuseCoveredS, Alts.ReuseCoveredS, Code.ReuseCoveredW, Alts.ReuseCoveredW]

theorem Code.Simple.reuseCoveredW : ∀ {c : Code .impure}, Code.Simple c → Code.ReuseCoveredW c
  | .let decl k, h => by
    refine ⟨?_, Code.Simple.reuseCoveredW h.2.2.2.2⟩
    split
    · rename_i hv; exact absurd hv (h.2.2.1 _ _ _ _ _)
    · trivial
  | .return _, _ => trivial

/-- Every reuse in the output of `explicitBoxing` is covered by the sets that `setsAfterW` sees. -/
theorem Shape.reuseCoveredW
    {env : Environment} {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout}
    {cache : List (AuxDeclCacheKey × Name)} {decls : Array (Decl .impure)}
    {auxs : List (List (Decl .impure))} {outs boxeds : List (Decl .impure)}
    {decls' : Array (Decl .impure)} (hshape : Shape env B S R cache decls auxs outs boxeds decls')
    {st : ImpureStage} {T : Sigs}
    (hrl : ∀ d ∈ decls, T.resultLayout d.name = R[d.name]?)
    (hty : ∀ d ∈ decls, Decl.ImpureTypedInv st T d)
    (hcov : ∀ d ∈ decls, Decl.ReuseCoveredW d)
    : ∀ d ∈ decls', Decl.ReuseCoveredW d := by
  refine hshape.forall
    (Q := fun d => T.resultLayout d.name = R[d.name]? ∧ Decl.ImpureTypedInv st T d ∧ Decl.ReuseCoveredW d)
    ?_ ?_
    (fun Aux d d' hr hq => ?_)
    (fun d hd => ⟨hrl d hd, hty d hd, hcov d hd⟩)
  · intro d c hv hc; unfold Decl.ReuseCoveredW; rw [hv]; exact hc.reuseCoveredW
  · intro d c hv hc; unfold Decl.ReuseCoveredW; rw [hv]; exact hc.reuseCoveredW
  · obtain ⟨mid, hmid, hb, hu, rfl⟩ := hr
    obtain ⟨hrld, ht, hw⟩ := hq
    unfold Decl.ReuseCoveredW
    simp only [ElimDeadSpec.Decl.elimDeadVars]
    unfold Decl.ImpureTypedInv at ht
    unfold Decl.ReuseCoveredW at hw
    unfold Decl.UniqueBinders at hu
    cases hv : d.value with
    | extern e =>
      rw [hv] at hb
      cases hm : mid.value with
      | code => rw [hm] at hb; exact hb.elim
      | extern => simp [DeclValue.mapCode]
    | code c₁ =>
      rw [hv, hrld] at ht
      rw [hv] at hb hw
      cases hm : mid.value with
      | extern => rw [hm] at hb; exact hb.elim
      | code c₂ =>
        rw [hm] at hb hu
        simp only [DeclValue.mapCode]
        exact Code.ED.reuseCoveredW (ElimDeadSpec.Code.ed_elimDead c₂ _)
          (Code.Box.reuseCoveredS hb (List.nodup_append.1 hu).2.1 ht.2 (fun _ _ h => h.elim) hw)

end Lean.Compiler.LCNF.ExplicitBoxingSpec
