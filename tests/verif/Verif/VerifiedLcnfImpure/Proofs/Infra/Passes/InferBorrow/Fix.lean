module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Infer
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Lean.Compiler.LCNF.Basic
import all Lean.Util.Trace
import all Lean.Data.Options
import all Lean.Exception
import all Init.Meta.Defs
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.PhaseExt
import all Lean.Compiler.LCNF.MonadScope

/-!
The fixpoint of the analysis `infer` of `inferBorrow`: the owned variables `O` and the parameter map
`M` at the start of the last `step`, which leaves `modified` unset, are closed under the rules of
the analysis (`Code.Fix`). Throughout the analysis, a parameter in the map is only borrowed if it
may be a pointer, and is owned if it may be a pointer and is not borrowed (`BInv`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem ImpureType

/-! ## The state of the last step -/

variable {α : Type} {epost : Exception → Prop}

/-- The result of `(← getType x).isScalar` in the state `s` at purity `pu`. -/
def scalarFVarType (pu : Purity) (s : CompilerM.State) (x : FVarId) : Bool :=
  match (s.lctx.letDecls pu)[x]? with
  | some decl => decl.type.isScalar
  | none =>
    match (s.lctx.params pu)[x]? with
    | some p => p.type.isScalar
    | none =>
      match (s.lctx.funDecls pu)[x]? with
      | some f => f.type.isScalar
      | none => false

/-- The result of `infer.isScalarFVar x` in the state `s` at purity `pu`. -/
def scalarFVar (pu : Purity) (s : CompilerM.State) (x : FVarId) : Bool :=
  match (s.lctx.letDecls .impure)[x]? with
  | some decl =>
    match decl.value with
    | .fap f .. =>
      match s.impureSigs[f]? with
      | some sig => sig.type.isScalar
      | none => false
    | _ => scalarFVarType pu s x
  | none => scalarFVarType pu s x

/--
A parameter of the map is only borrowed if it may be a pointer, and it is owned if it may be a
pointer and is not borrowed.
-/
def BInv (st : State) : Prop :=
  ∀ (k : ParamMap.Key) (ps : Array (Param .impure)),
    st.paramMap.map[k]? = some ps
      → ∀ p ∈ ps,
        (p.borrow = true → p.type.isPossibleRef = true)
          ∧ (p.type.isPossibleRef = true → p.borrow = false → st.owned.contains p.fvarId = true)

/-- The analysis state agrees with `O`, `M`, and `A`. -/
structure Frozen
    (O A : FVarIdHashSet) (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (st : State)
    : Prop where
  owned : st.owned = O
  map : ∀ k : ParamMap.Key, st.paramMap.map[k]? = M[k]?
  ann : st.paramMap.annotatedBorrows = A

/--
An analysis state of the last step in the `CompilerM` state `s₀`, in a context satisfying `D`: the
state satisfies `Inv` and `BInv`, and as long as `modified` is unset, it is frozen at `O`, `M`, and
`A`, and `Φ` holds.
-/
def G
    (decls : Array (Decl .impure)) (pu : Purity) (s₀ : CompilerM.State) (O A : FVarIdHashSet)
    (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (D : Ctx → Prop) (Φ : Prop)
    : IAssn := fun ctx st c s =>
  D ctx ∧ (c.phase.toPurity = pu ∧ s = s₀) ∧ Inv decls st ∧ BInv st
    ∧ (st.modified = false → Φ ∧ Frozen O A M st)

variable
  {decls : Array (Decl .impure)} {pu : Purity} {s₀ : CompilerM.State} {O A : FVarIdHashSet}
  {M : Std.HashMap ParamMap.Key (Array (Param .impure))}

theorem G.mono
    {D : Ctx → Prop} {Φ Ψ : Prop} (h : Φ → Ψ)
    {ctx : Ctx} {st : State} {c : CompilerM.Context} {s : CompilerM.State}
    (hG : G decls pu s₀ O A M D Φ ctx st c s)
    : G decls pu s₀ O A M D Ψ ctx st c s :=
  ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, fun hm => (hG.2.2.2.2 hm).imp_left h⟩

theorem G.mono'
    {D : Ctx → Prop} {Φ Ψ : Prop} {ctx : Ctx} {st : State} {c : CompilerM.Context}
    {s : CompilerM.State}
    (hG : G decls pu s₀ O A M D Φ ctx st c s) (h : st.modified = false → Frozen O A M st → Φ → Ψ)
    : G decls pu s₀ O A M D Ψ ctx st c s := ⟨
  hG.1,
  hG.2.1,
  hG.2.2.1,
  hG.2.2.2.1,
  fun hm => ⟨h hm (hG.2.2.2.2 hm).2 (hG.2.2.2.2 hm).1, (hG.2.2.2.2 hm).2⟩
⟩

theorem triple_G_mono
    {x : InferM α} {D : Ctx → Prop} {Φ Ψ Ψ' : Prop} {E : Exception → Prop}
    (h : ⦃G decls pu s₀ O A M D Φ⦄ x ⦃fun _ => G decls pu s₀ O A M D Ψ; E⦄) (hΨ : Ψ → Ψ')
    : ⦃G decls pu s₀ O A M D Φ⦄ x ⦃fun _ => G decls pu s₀ O A M D Ψ'; E⦄ :=
  InferM.Triple.mono_post h fun _ _ _ _ _ hG => hG.mono hΨ

/-! ## Owning variables -/

theorem ownFVar_fix (D : Ctx → Prop) (Φ : Prop) (x : FVarId) (reason : OwnReason)
    : ⦃G decls pu s₀ O A M D Φ⦄
      infer.ownFVar x reason
      ⦃
        fun _ =>
          G decls pu s₀ O A M D
            (Φ ∧ (O.contains x = true ∨ (reason.isForced = false ∧ A.contains x = true)));
        epost
      ⦄ := by
  vcgen [infer.ownFVar]
  all_goals obtain ⟨hD, hs, hk, hb, hf⟩ := ‹G decls pu s₀ O A M D Φ _ _ _ _›
  all_goals
    first
    | (
        refine ⟨hD, hs, hk, hb, fun hm => ⟨⟨(hf hm).1, ?_⟩, (hf hm).2⟩⟩
        first | (left; rw [← (hf hm).2.owned]; assumption) | (right; rw [← (hf hm).2.ann]; simp_all)
      )
    | (
        refine ⟨hD, hs, hk, fun k ps hps p hp => ?_, fun hm => by simp at hm⟩
        obtain ⟨h1, h2⟩ := hb k ps hps p hp
        exact ⟨
          h1,
          fun hr hbo => Std.HashSet.mem_insert.2 (.inr (Std.HashSet.mem_iff_contains.2 (h2 hr hbo)))
        ⟩
      )

theorem ownFVar_fix' (D : Ctx → Prop) (Φ : Prop) (x : FVarId) (reason : OwnReason)
    : ⦃G decls pu s₀ O A M D Φ⦄ infer.ownFVar x reason ⦃fun _ => G decls pu s₀ O A M D Φ; epost⦄ :=
  triple_G_mono (ownFVar_fix D Φ x reason) And.left

theorem ownArg_fix (D : Ctx → Prop) (Φ : Prop) (a : Arg .impure) (reason : OwnReason)
    : ⦃G decls pu s₀ O A M D Φ⦄ infer.ownArg reason a ⦃fun _ => G decls pu s₀ O A M D Φ; epost⦄ := by
  unfold infer.ownArg Arg.forFVarM
  cases a with
  | erased => vcgen
  | fvar x =>
    have :=
      ownFVar_fix' (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ x reason
        (epost := epost)
    vcgen
  | type _ h => cases h

theorem ownArgs_fix (D : Ctx → Prop) (Φ : Prop) (as : Array (Arg .impure)) (reason : OwnReason)
    : ⦃G decls pu s₀ O A M D Φ⦄ infer.ownArgs reason as ⦃fun _ => G decls pu s₀ O A M D Φ; epost⦄ :=
  Array.forM_inv _ _ _ _ fun a _ => ownArg_fix D Φ a reason

theorem ownArgsIfParam_fix (D : Ctx → Prop) (Φ : Prop) (reason : OwnReason) (as : Array (Arg .impure))
    : ⦃G decls pu s₀ O A M D Φ⦄ infer.ownArgsIfParam reason as ⦃fun _ => G decls pu s₀ O A M D Φ; epost⦄ := by
  unfold infer.ownArgsIfParam
  refine InferM.Triple.seq_unit (Array.forIn_inv _ _ _ _ (fun a ha b => ?_) _)
  cases a with
  | fvar x =>
    have :=
      ownFVar_fix' (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ x reason
        (epost := epost)
    vcgen
  | erased => vcgen
  | type _ h => cases h

theorem ownArgsUsingParams_fix
    (D : Ctx → Prop) (Φ : Prop) (as : Array (Arg .impure)) (ps : Array (Param .impure))
    (reason : OwnReason)
    : ⦃G decls pu s₀ O A M D Φ⦄
      infer.ownArgsUsingParams as ps reason
      ⦃fun _ => G decls pu s₀ O A M D Φ; epost⦄ := by
  unfold infer.ownArgsUsingParams
  refine InferM.Triple.seq_unit (Rco.forIn'_inv _ _ _ _ (fun i hi b => ?_) _)
  have :=
    ownArg_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ as[i] reason
      (epost := epost)
  dsimp only
  vcgen

@[spec]
theorem isScalarFVar_fix (x : FVarId) {post : Bool → CompilerM.Assn}
    : ⦃fun c s => post (scalarFVar c.phase.toPurity s x) c s⦄
      infer.isScalarFVar x
      ⦃post; fun _ => True⦄ := by
  have hth : ∀ {α : Type} (msg : MessageData) {post : α → CompilerM.Assn},
      ⦃fun _ _ => True⦄ (Lean.throwError msg : CompilerM α) ⦃post; fun _ => True⦄ := by
    intro α msg post
    rw [CompilerM.triple_iff]
    intro c s _
    trivial
  have hgt : ∀ {post : Bool → CompilerM.Assn},
      ⦃fun c s => post (scalarFVarType c.phase.toPurity s x) c s⦄
      (return (← getType x).isScalar : CompilerM Bool)
      ⦃post; fun _ => True⦄ := by
    intro post
    unfold getType getPurity getPhase
    vcgen [hth]
    all_goals first | trivial | grind [scalarFVarType]
  unfold infer.isScalarFVar findLetDecl? getImpureSignature?
  vcgen [hth, hgt]
  all_goals
    first
    | trivial
    | (
        simp_all only [scalarFVar]
        all_goals split at * <;> subst_vars <;> simp_all
      )

theorem isOwned_fix (D : Ctx → Prop) (Φ : Prop) (x : FVarId)
    : ⦃G decls pu s₀ O A M D Φ⦄
      infer.isOwned x
      ⦃fun b => G decls pu s₀ O A M D (Φ ∧ b = O.contains x); epost⦄ := by
  vcgen [infer.isOwned]
  exact ‹G decls pu s₀ O A M D Φ _ _ _ _›.mono' fun _ hfr h => ⟨h, by rw [hfr.owned]⟩

theorem isScalarFVar_fix' (D : Ctx → Prop) (Φ : Prop) (x : FVarId)
    : ⦃G decls pu s₀ O A M D Φ⦄
      (infer.isScalarFVar x : InferM Bool)
      ⦃fun b => G decls pu s₀ O A M D (Φ ∧ b = scalarFVar pu s₀ x); fun _ => True⦄ := by
  vcgen [isScalarFVar_fix]
  obtain ⟨hD, ⟨hpu, hs⟩, hk, hb, hf⟩ := ‹G decls pu s₀ O A M D Φ _ _ _ _›
  subst hpu hs
  exact ⟨hD, ⟨rfl, rfl⟩, hk, hb, fun hm => ⟨⟨(hf hm).1, rfl⟩, (hf hm).2⟩⟩

/-- A loop whose iterations each establish a fact about their element establishes all of them. -/
theorem list_forIn'_acc
    (l : List α) (f : (a : α) → a ∈ l → PUnit → InferM (ForInStep PUnit))
    (D : Ctx → Prop)
    (Φ : Prop)
    (Ψ : α → Prop)
    (hf : ∀ a (h : a ∈ l) b Φ',
      ⦃G decls pu s₀ O A M D Φ'⦄
      f a h b
      ⦃fun r ctx st c s => r = .yield () ∧ G decls pu s₀ O A M D (Φ' ∧ Ψ a) ctx st c s; epost⦄)
    (b : PUnit)
    : ⦃G decls pu s₀ O A M D Φ⦄
      forIn' l b f
      ⦃fun _ => G decls pu s₀ O A M D (Φ ∧ ∀ a ∈ l, Ψ a); epost⦄ := by
  have :=
    Spec.forIn'_list (m := InferM) (xs := l) (init := b) (f := f) (eposts := epost)
      (fun pref _ _ => G decls pu s₀ O A M D (Φ ∧ ∀ a ∈ pref, Ψ a))
      fun pref cur suff h b => by
        refine InferM.Triple.mono_post (hf cur _ b _) fun r ctx st c s ⟨hr, hG⟩ => ?_
        subst hr
        exact hG.mono fun ⟨⟨h1, h2⟩, h3⟩ => ⟨
          h1,
          fun a ha => by
            rcases List.mem_append.1 ha with ha | ha
            · exact h2 a ha
            · rw [List.mem_singleton.1 ha]; exact h3
        ⟩
  refine InferM.Triple.of_pre (InferM.Triple.mono_post this fun _ ctx st c s hG => ?_)
    fun _ _ _ _ hG => ?_
  · exact hG
  · exact hG.mono fun h => ⟨h, fun a ha => by simp at ha⟩

theorem rco_forIn'_acc
    (n : Nat) (f : (i : Nat) → i ∈ (0...n) → PUnit → InferM (ForInStep PUnit))
    (D : Ctx → Prop)
    (Φ : Prop)
    (Ψ : Nat → Prop)
    (hf : ∀ i (h : i ∈ (0...n)) b Φ',
      ⦃G decls pu s₀ O A M D Φ'⦄
      f i h b
      ⦃fun r ctx st c s => r = .yield () ∧ G decls pu s₀ O A M D (Φ' ∧ Ψ i) ctx st c s; epost⦄)
    (b : PUnit)
    : ⦃G decls pu s₀ O A M D Φ⦄
      forIn' (0...n) b f
      ⦃fun _ => G decls pu s₀ O A M D (Φ ∧ ∀ i < n, Ψ i); epost⦄ := by
  rw [Std.Rco.forIn'_eq_forIn'_toList]
  refine triple_G_mono (list_forIn'_acc _ _ D Φ Ψ (fun i h b Φ' => hf i _ b Φ') b) fun h =>
    ⟨h.1, fun i hi => h.2 i (by simp [Std.Rco.mem_toList_iff_mem, Std.Rco.mem_iff]; omega)⟩

theorem InferM.Triple.seq_unit' {x : InferM PUnit} {P Q : IAssn} (h : ⦃P⦄ x ⦃fun _ => Q; epost⦄)
    : ⦃P⦄ (do x; pure ()) ⦃fun _ => Q; epost⦄ := by
  vcgen

/--
The fact of `ownParamsUsingArgs as ps` at the fixpoint: the parameter of every argument that is
owned or a scalar is owned, unless the parameter is a scalar.
-/
def ArgsOwn
    (O : FVarIdHashSet) (pu : Purity) (s : CompilerM.State) (as : Array (Arg .impure))
    (ps : Array (Param .impure))
    : Prop :=
  ∀ i < as.size, ∀ x,
    as[i]? = some (.fvar x) → (ps[i]!).type.isPossibleRef = true
      → (O.contains x = true ∨ scalarFVar pu s x = true)
      → O.contains (ps[i]!).fvarId = true

theorem ownParamsUsingArgs_fix
    (D : Ctx → Prop) (Φ : Prop) (as : Array (Arg .impure)) (ps : Array (Param .impure))
    (reason : OwnReason) (hr : reason.isForced = true)
    : ⦃G decls pu s₀ O A M D Φ⦄
      infer.ownParamsUsingArgs as ps reason
      ⦃fun _ => G decls pu s₀ O A M D (Φ ∧ ArgsOwn O pu s₀ as ps); fun _ => True⦄ := by
  unfold infer.ownParamsUsingArgs
  refine InferM.Triple.seq_unit' (rco_forIn'_acc _ _ D Φ _ (fun i hi b Φ' => ?_) _)
  have hi' : i < as.size := by simpa [Std.Rco.mem_iff] using hi
  have hown := fun Φ =>
    ownFVar_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ
      (ps[i]!).fvarId reason (epost := fun _ => True)
  have hio := fun Φ x =>
    isOwned_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ x
      (epost := fun _ => True)
  have hsc := fun Φ x =>
    isScalarFVar_fix' (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ x
  dsimp only
  vcgen [hown, hio, hsc]
  all_goals try exact ‹G decls pu s₀ O A M D _ _ _ _ _›
  all_goals
    refine G.mono' (by assumption) fun hm hfr h => ?_
    first | (simp_all; done) | grind

/-! ## The parameter map -/

theorem map_updBorrow_of_not_flips
    {O : FVarIdHashSet} {ps : Array (Param .impure)} (h : ¬ Flips O ps)
    : ps.map (updBorrow O) = ps := by
  refine Array.ext (by simp) fun i h₁ h₂ => ?_
  simp only [Array.getElem_map, updBorrow]
  have hp := ps[i]'h₂
  by_cases hb : ps[i].borrow = true
  · grind [Flips, updBorrow]
  · simp [hb]

/-- The fact of `updateParamMap k` at the fixpoint: no borrowed parameter of `M[k]` is owned. -/
def ParamsBorrowed
    (O : FVarIdHashSet) (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (k : ParamMap.Key)
    : Prop :=
  ∀ ps, M[k]? = some ps → ∀ p ∈ ps, p.borrow = true → O.contains p.fvarId = false

theorem bInv_updBorrow
    {O : FVarIdHashSet} {q : Param .impure} (hb1 : q.borrow = true → q.type.isPossibleRef = true)
    (hb2 : q.type.isPossibleRef = true → q.borrow = false → O.contains q.fvarId = true)
    : ((updBorrow O q).borrow = true → (updBorrow O q).type.isPossibleRef = true)
      ∧ ((updBorrow O q).type.isPossibleRef = true → (updBorrow O q).borrow = false
        → O.contains (updBorrow O q).fvarId = true) := by
  grind [updBorrow]

theorem updateParamMap_fix (D : Ctx → Prop) (Φ : Prop) (k : ParamMap.Key)
    : ⦃G decls pu s₀ O A M D Φ⦄
      infer.updateParamMap k
      ⦃fun _ => G decls pu s₀ O A M D (Φ ∧ ParamsBorrowed O M k); epost⦄ := by
  rw [updateParamMap_eq]
  vcgen [updFn_mapM_fix]
  case vc1 =>
    rename_i ctx st c s hG ps hk b h2
    obtain ⟨hD, hs, hkeys, hb, hf⟩ := hG
    have hg := getElem?_erase_insert st.paramMap.map k
    simp only [ParamMap.insert, ParamMap.erase]
    refine ⟨
      hD,
      hs,
      ⟨PMInv.congr (fun k' => hg k' _) (hkeys.1.insert hk (borrowEq_map_updBorrow _ _)), hkeys.2⟩,
      fun k' ps' hps' p hp => ?_,
      fun hm => ?_
    ⟩
    · simp only at hps'
      rw [hg, Std.HashMap.getElem?_insert] at hps'
      split at hps'
      · cases hps'
        obtain ⟨q, hq, rfl⟩ := Array.mem_map.1 hp
        exact bInv_updBorrow (hb k ps hk q hq).1 (hb k ps hk q hq).2
      · exact hb k' ps' hps' p hp
    · simp only at hm
      have hm' : st.modified = false := by cases hst : st.modified <;> simp_all
      have hnf : ¬ Flips st.owned ps := fun hfl => by have := h2.2 (.inr hfl); simp_all
      obtain ⟨hΦ, hfr⟩ := hf hm'
      rw [map_updBorrow_of_not_flips hnf]
      refine ⟨⟨hΦ, fun ps' hps' p hp hpb => ?_⟩, ⟨hfr.owned, fun k' => ?_, hfr.ann⟩⟩
      · rw [← hfr.map, hk] at hps'
        cases hps'
        cases ho : O.contains p.fvarId
        · rfl
        · exact absurd ⟨p, hp, hpb, hfr.owned ▸ ho⟩ hnf
      · grind [hfr.map]
  case vc2 =>
    rename_i hnone' heq
    obtain ⟨hD, hs, hk', hb, hf⟩ := ‹G decls pu s₀ O A M D Φ _ _ _ _›
    exact ⟨
      hD,
      hs,
      hk',
      hb,
      fun hm => ⟨
        ⟨(hf hm).1, fun ps hps => (hnone' ps (heq.symm.trans (((hf hm).2.map k).trans hps))).elim⟩,
        (hf hm).2
      ⟩
    ⟩

/-! ## `let` values -/

/-- The facts of `collectLetValue` for `let z := v` at the fixpoint. -/
def LetOwn (O A : FVarIdHashSet) (pu : Purity) (s : CompilerM.State) (z : FVarId)
    : LetValue .impure → Prop
  | .reset _ x _ => O.contains z = true ∧ O.contains x = true
  | .reuse x .. => O.contains z = true ∧ O.contains x = true
  | .oproj _ x _ => O.contains x = true → O.contains z = true ∨ A.contains z = true
  | .fap f as _ =>
    (∀ b ∈ builtins, ∀ bv, b.borrowed? = some bv →
        f = b.name
          → ∀ i ∈ bv.derived, ∀ y,
            as[i]! = .fvar y
              → (O.contains y = true
                  ∨ (f = ``Array.get!Internal ∧ i = 1 ∧ scalarFVar pu s y = true))
              → O.contains z = true ∨ A.contains z = true)
      ∧ (¬ DerivableName f → 0 < as.size → O.contains z = true)
  | .ctor i _ _ => i.isScalar = false → O.contains z = true
  | .fvar .. | .pap .. => O.contains z = true
  | .lit l => l.isPossibleRef = true → O.contains z = true
  | _ => True

theorem collectLetValue_fix (D : Ctx → Prop) (Φ : Prop) (decl : LetDecl .impure)
    : ⦃G decls pu s₀ O A M D Φ⦄
      infer.collectLetValue decl
      ⦃fun _ => G decls pu s₀ O A M D (Φ ∧ LetOwn O A pu s₀ decl.fvarId decl.value); fun _ => True⦄ := by
  have hown := fun Φ x r =>
    ownFVar_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ x r
      (epost := fun _ => True)
  have hargs := fun Φ as r =>
    ownArgs_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ as r
      (epost := fun _ => True)
  have hif := fun Φ reason as =>
    ownArgsIfParam_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ reason as
      (epost := fun _ => True)
  have hup := fun Φ as ps r =>
    ownArgsUsingParams_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ as
      ps r (epost := fun _ => True)
  have hio := fun Φ x =>
    isOwned_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ x
      (epost := fun _ => True)
  have hsc := fun Φ x =>
    isScalarFVar_fix' (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ x
  unfold infer.collectLetValue
  split
  all_goals vcgen [hio, hsc, orM]
  all_goals try (first | exact ⟨_, rfl⟩ | exact ‹G decls pu s₀ O A M D _ _ _ _ _›)
  all_goals
    refine G.mono' (by assumption) fun hm hfr h => ?_
    obtain ⟨ho, -, -⟩ := hfr
    subst ho
  all_goals
    first
    | (
        simp_all (config := { zetaDelta := true }) [LetOwn, DerivableName, builtins,
          OwnReason.isForced, toBool]
        done
      )
    | (
        cases hv : decl.value <;> simp_all (config := { zetaDelta := true }) [LetOwn, DerivableName,
          builtins, OwnReason.isForced, toBool]
        done
      )

/-! ## Code -/

theorem withReader_G
    (D D' : Ctx → Prop) (f : Ctx → Ctx) (hf : ∀ ctx, D ctx → D' (f ctx))
    (x : InferM α)
    {Φ Ψ : Prop} (hx : ⦃G decls pu s₀ O A M D' Φ⦄ x ⦃fun _ => G decls pu s₀ O A M D' Ψ; epost⦄)
    : ⦃G decls pu s₀ O A M D Φ⦄ withReader f x ⦃fun _ => G decls pu s₀ O A M D Ψ; epost⦄ := by
  rw [InferM.triple_iff]
  intro ctx st c s hG
  have := InferM.triple_iff.1 hx (f ctx) st c s ⟨hf ctx hG.1, hG.2⟩
  have he : withReader f x ctx st c s = x (f ctx) st c s := rfl
  rw [he]
  split at this <;> simp_all only
  exact ⟨hG.1, this.2⟩

theorem array_forM_acc
    (xs : Array α) (f : α → InferM PUnit) (D : Ctx → Prop) (Ψ : α → Prop)
    (hf
      : ∀ a ∈ xs, ∀ Φ', ⦃G decls pu s₀ O A M D Φ'⦄ f a ⦃fun _ => G decls pu s₀ O A M D (Φ' ∧ Ψ a); epost⦄)
    (Φ : Prop)
    : ⦃G decls pu s₀ O A M D Φ⦄
      xs.forM f
      ⦃fun _ => G decls pu s₀ O A M D (Φ ∧ ∀ a ∈ xs, Ψ a); epost⦄ := by
  rcases xs with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  induction l generalizing Φ with
  | nil =>
    simp only [List.forM]
    vcgen
    exact ‹G decls pu s₀ O A M D Φ _ _ _ _›.mono fun h => ⟨h, by simp⟩
  | cons a l ih =>
    have ha := hf a (by simp) Φ
    have hl := ih (Φ ∧ Ψ a) (fun b hb => hf b (by simp at hb ⊢; simp [hb]))
    clear ih hf
    simp only [List.forM]
    vcgen
    refine G.mono ?_ ‹G decls pu s₀ O A M D ((Φ ∧ Ψ a) ∧ _) _ _ _ _›
    rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun b hb => ?_⟩
    simp only [List.mem_toArray, List.mem_cons] at hb h3
    rcases hb with rfl | hb
    · exact h2
    · exact h3 b hb

theorem preserveTailCall_fix
    (D : Ctx → Prop) (Φ : Prop) (x : FVarId) (v : LetValue .impure) (k : Code .impure)
    : ⦃G decls pu s₀ O A M D Φ⦄
      infer.preserveTailCall x v k
      ⦃fun _ => G decls pu s₀ O A M D Φ; fun _ => True⦄ := by
  have hpu := fun as ps r (hr : OwnReason.isForced r = true) =>
    triple_G_mono
      (ownParamsUsingArgs_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) D Φ
        as ps r hr)
      And.left
  unfold infer.preserveTailCall
  split
  · vcgen [hpu _ _ (.tailCallPreservation _) rfl]
    all_goals simp_all
  · vcgen

mutual

/--
The facts of `collectCode` for code of the declaration `dn` at the fixpoint `O`, `A`, `M`: the
facts of the `let` values, of the parameters of the join points, and of the jumps.
-/
def Code.Fix
    (O A : FVarIdHashSet) (M : Std.HashMap ParamMap.Key (Array (Param .impure)))
    (pu : Purity) (s : CompilerM.State) (dn : Name)
    : Code .impure → Prop
  | .let decl k => LetOwn O A pu s decl.fvarId decl.value ∧ Code.Fix O A M pu s dn k
  | .letValues ps _ _ k _ =>
    (∀ p ∈ ps, O.contains p.fvarId = true) ∧ Code.Fix O A M pu s dn k
  | .jp ⟨j, _, _, _, b⟩ k =>
    ParamsBorrowed O M (.jp dn j) ∧ Code.Fix O A M pu s dn b ∧ Code.Fix O A M pu s dn k
  | .jmp j as => ∀ ps, M[ParamMap.Key.jp dn j]? = some ps → ArgsOwn O pu s as ps
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.Fix O A M pu s dn alts
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ => Code.Fix O A M pu s dn k
  | _ => True

def Alts.Fix
    (O A : FVarIdHashSet) (M : Std.HashMap ParamMap.Key (Array (Param .impure)))
    (pu : Purity) (s : CompilerM.State) (dn : Name)
    : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.Fix O A M pu s dn k ∧ Alts.Fix O A M pu s dn alts

end

theorem Alts.fix_iff {s : CompilerM.State} {dn : Name} (alts : List (Alt .impure))
    : Alts.Fix O A M pu s dn alts ↔ ∀ a ∈ alts, Code.Fix O A M pu s dn a.getCode := by
  induction alts with
  | nil => simp [Alts.Fix]
  | cons a alts ih => cases a <;> simp [Alts.Fix, ih, Alt.getCode]

theorem Code.fix_cases {s : CompilerM.State} {dn : Name} (cs : Cases .impure)
    : Code.Fix O A M pu s dn (.cases cs) ↔ ∀ a ∈ cs.alts, Code.Fix O A M pu s dn a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.Fix, Alts.fix_iff, Cases.alts, List.mem_toArray]

private theorem withParams_infer {α : Type} (ps : Array (Param .impure)) (x : InferM α)
    : withParams ps x
      = withReader
        (fun ctx => {
          ctx with
          paramSet := ps.foldl (init := ctx.paramSet) fun s p => s.insert p.fvarId
        })
        x :=
  rfl

theorem collectCode_fix
    (d : Decl .impure) (c : Code .impure) (hd : d ∈ decls) (hc : d.value = .code c)
    : ∀ code : Code .impure,
      CodeOk c code
        → ∀ Φ : Prop,
          ⦃G decls pu s₀ O A M (fun ctx => ctx.currDecl = d.name) Φ⦄
          infer.collectCode code
          ⦃
            fun _ =>
              G decls pu s₀ O A M
                (fun ctx => ctx.currDecl = d.name)
                (Φ ∧ Code.Fix O A M pu s₀ d.name code);
            fun _ => True
          ⦄ := by
  intro code
  induction code using infer.collectCode.induct with
  | case1 decl k ihv ihk =>
    intro hok Φ
    rcases decl with ⟨j, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    obtain ⟨hrc, hjmp⟩ := hok
    have hrc' := (Code.noRC_jp _ _).1 hrc
    have hob : CodeOk c b := ⟨hrc'.1, fun j' h => hjmp j' ((Code.jumpsTo_jp _ _ _).2 (Or.inl h))⟩
    have hok' : CodeOk c k := ⟨hrc'.2, fun j' h => hjmp j' ((Code.jumpsTo_jp _ _ _).2 (Or.inr h))⟩
    have hw :=
      withReader_G (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
        (fun ctx => ctx.currDecl = d.name)
        (fun ctx => ctx.currDecl = d.name)
        (fun ctx => {
          ctx with
          paramSet := ps.foldl (init := ctx.paramSet) fun s p => s.insert p.fvarId
        })
        (fun _ h => h)
        _ (ihv hob Φ)
    have hu := fun k =>
      updateParamMap_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
        (fun ctx => ctx.currDecl = d.name)
        (Φ ∧ Code.Fix O A M pu s₀ d.name b) k
        (epost := fun _ => True)
    have hk := ihk hok' ((Φ ∧ Code.Fix O A M pu s₀ d.name b) ∧ ParamsBorrowed O M (.jp d.name j))
    clear ihv ihk
    rw [infer.collectCode, withParams_infer]
    simp only [FunDecl.value, FunDecl.params, FunDecl.fvarId]
    vcgen
    · have h1 := ‹G decls pu s₀ O A M _ (Φ ∧ Code.Fix O A M pu s₀ d.name b) _ _ _ _›
      have h2 :=
        ‹G decls pu s₀ O A M _ ((Φ ∧ Code.Fix O A M pu s₀ d.name b) ∧ ParamsBorrowed O M _) _ _ _ _›
      rw [h1.1] at h2
      exact h2
    · exact G.mono
        (fun h => ⟨h.1.1.1, h.1.2, h.1.1.2, h.2⟩)
        ‹G decls pu s₀ O A M _ (((Φ ∧ Code.Fix O A M pu s₀ d.name b) ∧ _) ∧ Code.Fix O A M pu s₀ d.name k) _
          _ _ _›
  | case2 decl k ih =>
    intro hok Φ
    have hk := ih ⟨hok.1.2, hok.2⟩ Φ
    have hl :=
      collectLetValue_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
        (fun ctx => ctx.currDecl = d.name)
        (Φ ∧ Code.Fix O A M pu s₀ d.name k) decl
    have ht :=
      preserveTailCall_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
        (fun ctx => ctx.currDecl = d.name)
        ((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ LetOwn O A pu s₀ decl.fvarId decl.value) decl.fvarId
        decl.value k
    clear ih
    rw [infer.collectCode]
    vcgen
    exact G.mono
      (fun h => ⟨h.1.1, h.2, h.1.2⟩)
      ‹G decls pu s₀ O A M _ ((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ LetOwn O A pu s₀ decl.fvarId decl.value)
        _ _ _ _›
  | case3 results f args k ih =>
    intro hok Φ
    have hk := ih ⟨hok.1.2, hok.2⟩ Φ
    have hownRes :
        ⦃G decls pu s₀ O A M (fun ctx => ctx.currDecl = d.name) (Φ ∧ Code.Fix O A M pu s₀ d.name k)⦄
        (forIn results PUnit.unit fun p _ => do
          infer.ownFVar p.fvarId (.functionCallResult p.fvarId)
          pure (ForInStep.yield PUnit.unit) : InferM PUnit)
        ⦃fun _ => G decls pu s₀ O A M (fun ctx => ctx.currDecl = d.name)
          ((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ ∀ p ∈ results, O.contains p.fvarId = true); fun _ => True⦄ := by
      rw [← Array.forIn_toList]
      have :=
        Spec.forIn_list (m := InferM) (xs := results.toList) (init := PUnit.unit)
          (f := fun p _ => do
            infer.ownFVar p.fvarId (.functionCallResult p.fvarId)
            pure (ForInStep.yield PUnit.unit))
          (eposts := fun _ => True)
          (fun pref _ _ => G decls pu s₀ O A M (fun ctx => ctx.currDecl = d.name)
            ((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ ∀ p ∈ pref, O.contains p.fvarId = true))
          fun pref cur suff _ _ => by
            have ho := ownFVar_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
              (fun ctx => ctx.currDecl = d.name)
              ((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ ∀ p ∈ pref, O.contains p.fvarId = true)
              cur.fvarId (.functionCallResult cur.fvarId) (epost := fun _ => True)
            vcgen [ho]
            exact G.mono
              (fun h => ⟨h.1.1, fun p hp => by
                rcases List.mem_append.1 hp with hp | hp
                · exact h.1.2 p hp
                · rw [List.mem_singleton.1 hp]
                  exact h.2.resolve_right (by simp [OwnReason.isForced])⟩)
              ‹G decls pu s₀ O A M _ (((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ _) ∧ _) _ _ _ _›
      refine InferM.Triple.of_pre (InferM.Triple.mono_post this fun _ _ _ _ _ hG =>
        G.mono (fun ⟨h1, h2⟩ => ⟨h1, fun p hp => h2 p (Array.mem_toList_iff.2 hp)⟩) hG)
        fun _ _ _ _ hG => G.mono (fun h => ⟨h, fun _ hp => by simp at hp⟩) hG
    have hup := fun ps =>
      ownArgsUsingParams_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
        (fun ctx => ctx.currDecl = d.name)
        ((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ ∀ p ∈ results, O.contains p.fvarId = true)
        args ps (.functionCallArg results[0]!.fvarId)
        (epost := fun _ => True)
    have hpu := fun ps =>
      triple_G_mono
        (ownParamsUsingArgs_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
          (fun ctx => ctx.currDecl = d.name)
          ((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ ∀ p ∈ results, O.contains p.fvarId = true)
          args ps (.tailCallPreservation f) rfl)
        And.left
    clear ih
    rw [infer.collectCode]
    vcgen [hownRes, hup, hpu]
    all_goals first
      | exact ⟨f, rfl⟩
      | exact G.mono (fun h => ⟨h.1.1, h.2, h.1.2⟩)
          ‹G decls pu s₀ O A M _ ((Φ ∧ Code.Fix O A M pu s₀ d.name k) ∧ ∀ p ∈ results, O.contains p.fvarId = true) _ _ _ _›
  | case4 jpId args =>
    intro hok Φ
    obtain ⟨qs, hq⟩ := hok.2 jpId rfl
    have hsrc :=
      (mem_Src decls (k := .jp d.name jpId) (qs := qs)).2 ⟨d, hd, c, hc, Or.inr ⟨jpId, rfl, hq⟩⟩
    have hup := fun Φ as ps r =>
      ownArgsUsingParams_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
        (fun ctx => ctx.currDecl = d.name)
        Φ as ps r
        (epost := fun _ => True)
    have hpu := fun Φ as ps =>
      ownParamsUsingArgs_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
        (fun ctx => ctx.currDecl = d.name)
        Φ as ps (.jpTailCallPreservation jpId) rfl
    have hup' := fun ps =>
      hup (Φ ∧ M[ParamMap.Key.jp d.name jpId]? = some ps) args ps (.jpArgPropagation jpId)
    have hpu' := fun ps => hpu (Φ ∧ M[ParamMap.Key.jp d.name jpId]? = some ps) args ps
    clear hup hpu
    rw [infer.collectCode]
    vcgen [hup', hpu']
    all_goals
      first
      | (
          have hG := ‹G decls pu s₀ O A M _ Φ _ _ _ _›
          have hm := ‹_ = none›
          exfalso
          have := hG.2.2.1.1.2 _ _ hsrc
          rw [← hG.1, Std.HashMap.mem_iff_isSome_getElem?, hm] at this
          cases this
        )
      | (
          have hG := ‹G decls pu s₀ O A M _ Φ _ _ _ _›
          have hps := ‹ParamInfo _ _ _ _›
          refine hG.mono' fun hm hfr h => ⟨h, ?_⟩
          rw [← hfr.map, ← hG.1]
          rcases hps with hps | ⟨hps, -⟩
          · exact hps
          · exfalso
            have := hG.2.2.1.1.2 _ _ hsrc
            rw [← hG.1, Std.HashMap.mem_iff_isSome_getElem?, hps] at this
            cases this
        )
      | (
          refine
            G.mono (fun h => ⟨h.1.1, fun ps' hps' => ?_⟩) ‹G decls pu s₀ O A M _ ((Φ ∧ _) ∧ _) _ _ _ _›
          rw [h.1.2] at hps'
          cases hps'
          exact h.2
        )
  | case5 cs ih =>
    intro hok Φ
    rw [infer.collectCode]
    refine triple_G_mono
      (array_forM_acc cs.alts _ _
        (fun a => Code.Fix O A M pu s₀ d.name a.getCode)
        (fun a ha Φ' => ?_)
        Φ)
      fun h => ⟨h.1, (Code.fix_cases cs).2 h.2⟩
    rw [Alt.forCodeM_wf_preprocess]
    exact ih a ha
      ⟨(Code.noRC_cases cs).1 hok.1 a ha, fun j h => hok.2 j (Code.jumpsTo_of_mem_alts ha h)⟩ Φ'
  | case6 | case7 =>
    rename_i k _ ih
    intro hok Φ
    have hk := ih ⟨hok.1.2, hok.2⟩ Φ
    clear ih
    rw [infer.collectCode]
    vcgen
    all_goals exact G.mono id ‹_›
  | case8 args =>
    intro _ Φ
    have hif := ownArgsIfParam_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
      (fun ctx => ctx.currDecl = d.name) Φ .returnValue args (epost := fun _ => True)
    rw [infer.collectCode]
    vcgen [hif]
    exact G.mono (fun h => ⟨h, trivial⟩) ‹_›
  | case9 | case10 =>
    intros
    rw [infer.collectCode]
    vcgen
    all_goals exact G.mono (fun h => ⟨h, trivial⟩) ‹_›
  | case11 | case12 | case13 | case14 | case15 => intro h; exact nomatch h.1.root

/-! ## Declarations and steps -/

/-- The facts of `collectDecl d` at the fixpoint. -/
def DeclFix
    (O A : FVarIdHashSet) (M : Std.HashMap ParamMap.Key (Array (Param .impure)))
    (pu : Purity) (s : CompilerM.State) (d : Decl .impure)
    : Prop :=
  ∀ c, d.value = .code c → Code.Fix O A M pu s d.name c ∧ ParamsBorrowed O M (.decl d.name)

theorem collectDecl_fix
    (d : Decl .impure) (hd : d ∈ decls) (hok : ∀ c, d.value = .code c → CodeOk c c) (Φ : Prop)
    : ⦃G decls pu s₀ O A M (fun ctx => ctx.decls = decls) Φ⦄
      infer.collectDecl d
      ⦃
        fun _ => G decls pu s₀ O A M (fun ctx => ctx.decls = decls) (Φ ∧ DeclFix O A M pu s₀ d);
        fun _ => True
      ⦄ := by
  unfold infer.collectDecl
  split
  · rename_i c hc
    rw [withParams_infer]
    refine withReader_G
      (fun ctx => ctx.decls = decls)
      (fun ctx => ctx.decls = decls)
      _
      (fun _ h => by exact h)
      _ ?_
    refine withReader_G
      (fun ctx => ctx.decls = decls)
      (fun ctx => ctx.currDecl = d.name)
      _
      (fun _ _ => by rfl)
      _ ?_
    have hcc :=
      collectCode_fix (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M) d c hd hc c (hok c hc) Φ
    have hu :=
      updateParamMap_fix (decls := decls) (pu := pu) (s₀ := s₀) (O := O) (A := A) (M := M)
        (fun ctx => ctx.currDecl = d.name)
        (Φ ∧ Code.Fix O A M pu s₀ d.name c) (.decl d.name)
        (epost := fun _ => True)
    vcgen
    exact G.mono
      (fun h => ⟨h.1.1, fun c' hc' => by rw [hc] at hc'; cases hc'; exact ⟨h.1.2, h.2⟩⟩)
      ‹G decls pu s₀ O A M _ ((Φ ∧ Code.Fix O A M pu s₀ d.name c) ∧ _) _ _ _ _›
  · vcgen
    exact G.mono (fun h => ⟨h, fun c hc => absurd hc (by simp_all)⟩)
      ‹G decls pu s₀ O A M _ Φ _ _ _ _›

theorem step_fix (hok : ∀ d ∈ decls, ∀ c, d.value = .code c → CodeOk c c) (Φ : Prop)
    : ⦃G decls pu s₀ O A M (fun ctx => ctx.decls = decls) Φ⦄
      infer.step
      ⦃
        fun _ =>
          G decls pu s₀ O A M (fun ctx => ctx.decls = decls)
            (Φ ∧ ∀ d ∈ decls, DeclFix O A M pu s₀ d);
        fun _ => True
      ⦄ := by
  rw [InferM.triple_iff]
  intro ctx st c s hG
  have hfm :=
    InferM.triple_iff.1
      (array_forM_acc decls infer.collectDecl
        (fun ctx => ctx.decls = decls)
        (DeclFix O A M pu s₀)
        (fun d hd Φ' => collectDecl_fix (pu := pu) (s₀ := s₀) d hd (hok d hd) Φ')
        Φ)
      ctx st c s hG
  have : infer.step ctx st c s = (decls.forM infer.collectDecl : InferM PUnit) ctx st c s := by
    rw [← hG.1]; rfl
  rw [this]
  exact hfm

/-- The facts of a state of the last step: `Inv`, and the fixpoint `O`, `A`, `M`. -/
def StepFix
    (decls : Array (Decl .impure)) (pu : Purity) (s₀ : CompilerM.State) (st : State) : Prop :=
  Inv decls st ∧ ∃ O A M, Frozen O A M st ∧ BInv st ∧ ∀ d ∈ decls, DeclFix O A M pu s₀ d

/--
The precondition of `loop` for the fixpoint: `Inv` and `BInv` hold, and `post` holds for every
state of the last step.
-/
def LoopPreF (decls : Array (Decl .impure)) (s₀ : CompilerM.State) (post : Unit → IAssn)
    : IAssn := fun ctx st c s =>
  ctx.decls = decls ∧ s = s₀ ∧ Inv decls st ∧ BInv st
    ∧ ∀ st', StepFix decls c.phase.toPurity s₀ st' → post () ctx st' c s₀

theorem step_fix'
    {decls : Array (Decl .impure)} {s₀ : CompilerM.State}
    (hok : ∀ d ∈ decls, ∀ c, d.value = .code c → CodeOk c c)
    (post : Unit → IAssn)
    : ⦃fun ctx st c s =>
      ctx.decls = decls ∧ s = s₀ ∧ Inv decls st ∧ BInv st
        ∧ ∀ st',
          Inv decls st' → BInv st' → (st'.modified = false → StepFix decls c.phase.toPurity s₀ st')
            → post () ctx st' c s₀⦄
      infer.step
      ⦃post; fun _ => True⦄ := by
  rw [InferM.triple_iff]
  intro ctx st c s ⟨hd, hs, hk, hb, hpost⟩
  have h :=
    InferM.triple_iff.1
      (step_fix (pu := c.phase.toPurity) (s₀ := s₀) (O := st.owned)
        (A := st.paramMap.annotatedBorrows) (M := st.paramMap.map) hok True)
      ctx st c s ⟨hd, ⟨rfl, hs⟩, hk, hb, fun _ => ⟨trivial, rfl, fun _ => rfl, rfl⟩⟩
  revert h
  rcases infer.step ctx st c s with e | ⟨⟨u, st'⟩, s'⟩
  · exact fun _ => trivial
  · rintro ⟨-, ⟨-, rfl⟩, hk', hb', hf⟩
    exact hpost st' hk' hb' fun hm' => ⟨hk', _, _, _, (hf hm').2, hb', (hf hm').1.2⟩

theorem loop_fix
    {decls : Array (Decl .impure)} {s₀ : CompilerM.State}
    (hok : ∀ d ∈ decls, ∀ c, d.value = .code c → CodeOk c c)
    (fuel : Nat) (post : Unit → IAssn)
    : ⦃LoopPreF decls s₀ post⦄ infer.loop decls fuel ⦃post; fun _ => True⦄ := by
  have hstep :=
    step_fix' (s₀ := s₀) hok fun _ ctx st c s =>
      LoopPreF decls s₀ post ctx st c s
        ∧ (st.modified = false → StepFix decls c.phase.toPurity s₀ st)
  induction fuel
  all_goals
    try have := ‹⦃LoopPreF decls s₀ post⦄ infer.loop decls _ ⦃post; fun _ => True⦄›
    unfold infer.loop
    vcgen
  all_goals
    first
    | assumption
    | exact ‹LoopPreF decls s₀ post _ _ _ _›.1
    | exact ‹LoopPreF decls s₀ post _ _ _ _›.2.1
    | exact ‹LoopPreF decls s₀ post _ _ _ _›.2.2.1
    | exact ‹LoopPreF decls s₀ post _ _ _ _›.2.2.2.1
    | exact ‹_ → StepFix decls _ s₀ _› ‹_›
    | (rename_i h _ hk hb _; exact ⟨h.1, rfl, hk, hb, h.2.2.2.2⟩)
    | (rename_i h hf hm; obtain ⟨-, rfl, -, -, hp⟩ := h; exact hp _ (hf (by simpa using hm)))

/-! ## The analysis -/

theorem list_forIn_pref
    (l : List α) (f : α → PUnit → InferM (ForInStep PUnit)) (I : List α → IAssn)
    (hf : ∀ pref cur suff,
      l = pref ++ cur :: suff
        → ∀ b,
          ⦃I pref⦄
          f cur b
          ⦃fun r ctx st c s => r = .yield () ∧ I (pref ++ [cur]) ctx st c s; epost⦄)
    (b : PUnit)
    : ⦃I []⦄ forIn l b f ⦃fun _ => I l; epost⦄ := by
  have :=
    Spec.forIn_list (m := InferM) (xs := l) (init := b) (f := f) (eposts := epost)
      (fun pref _ _ => I pref)
      fun pref cur suff h b => by
        refine InferM.Triple.mono_post (hf pref cur suff h b) fun r ctx st c s ⟨hr, hI⟩ => ?_
        subst hr
        exact hI
  exact this

/-- Every parameter of the map is only borrowed if it may be a pointer. -/
def MapBorrowsRef (M : Std.HashMap ParamMap.Key (Array (Param .impure))) : Prop :=
  ∀ (k : ParamMap.Key) (ps : Array (Param .impure)),
    M[k]? = some ps → ∀ p ∈ ps, p.borrow = true → p.type.isPossibleRef = true

theorem ownFVar_own
    (x : FVarId)
    (r : OwnReason) (hr : r.isForced = true)
    (S : Ctx → ParamMap → FVarIdHashSet → CompilerM.Context → CompilerM.State → Prop)
    (hS : ∀ ctx pm O c s y, S ctx pm O c s → S ctx pm (O.insert y) c s)
    : ⦃fun ctx st c s => S ctx st.paramMap st.owned c s⦄
      infer.ownFVar x r
      ⦃fun _ ctx st c s => S ctx st.paramMap st.owned c s ∧ st.owned.contains x = true; epost⦄ := by
  vcgen [infer.ownFVar]
  all_goals first | assumption | exact hS _ _ _ _ _ _ ‹_› | simp [FVarIdHashSet.contains_insert] | simp_all

/-- The parameters of `ps` that may be pointers and are not borrowed are owned. -/
def OwnedIfNotBorrowed (O : FVarIdHashSet) (ps : List (Param .impure)) : Prop :=
  ∀ p ∈ ps, p.type.isPossibleRef = true → p.borrow = false → O.contains p.fvarId = true

theorem OwnedIfNotBorrowed.insert
    {O : FVarIdHashSet} {ps : List (Param .impure)} (h : OwnedIfNotBorrowed O ps) (y : FVarId)
    : OwnedIfNotBorrowed (O.insert y) ps := by
  intro p hp h1 h2
  rw [FVarIdHashSet.contains_insert, h p hp h1 h2, Bool.or_true]

section Go

variable {decls : Array (Decl .impure)} {s₀ : CompilerM.State}

/-- The invariant of the first loop of `go` over the parameter map `pm₀`. -/
def GoInv
    (decls : Array (Decl .impure)) (s₀ : CompilerM.State) (pm₀ : ParamMap) (post : Unit → IAssn)
    (done : List (Param .impure))
    : IAssn := fun ctx st c s =>
  ctx.decls = decls ∧ s = s₀
    ∧ (∀ st', StepFix decls c.phase.toPurity s₀ st' → post () ctx st' c s₀)
    ∧ st.paramMap = pm₀ ∧ OwnedIfNotBorrowed st.owned done

theorem goInner_spec
    (pm₀ : ParamMap) (post : Unit → IAssn) (done : List (Param .impure))
    (ps : Array (Param .impure))
    : ⦃GoInv decls s₀ pm₀ post done⦄
      forIn ps PUnit.unit (fun (param : Param .impure) (_ : PUnit) =>
        if (!param.borrow && Lean.Expr.isPossibleRef param.type) = true then do
          infer.ownFVar param.fvarId OwnReason.ownedAnnotation
          pure (ForInStep.yield PUnit.unit)
        else
          pure (ForInStep.yield PUnit.unit))
      ⦃fun _ => GoInv decls s₀ pm₀ post (done ++ ps.toList); fun _ => True⦄ := by
  rw [← Array.forIn_toList]
  have hdone : GoInv decls s₀ pm₀ post done = GoInv decls s₀ pm₀ post (done ++ []) := by
    rw [List.append_nil]
  rw [hdone]
  refine list_forIn_pref ps.toList _
    (fun pref => GoInv decls s₀ pm₀ post (done ++ pref))
    (epost := fun _ => True)
    (fun pref cur suff h b => ?_)
    PUnit.unit
  have hown :=
    ownFVar_own cur.fvarId .ownedAnnotation rfl
      (fun ctx pm O c s =>
        ctx.decls = decls ∧ s = s₀
          ∧ (∀ st', StepFix decls c.phase.toPurity s₀ st' → post () ctx st' c s₀)
          ∧ pm = pm₀ ∧ OwnedIfNotBorrowed O (done ++ pref))
      (fun _ _ _ _ _ y h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.insert y⟩)
      (epost := fun _ => True)
  split
  · vcgen
    all_goals
      first
      | (
          have h := ‹GoInv decls s₀ pm₀ post (done ++ pref) _ _ _ _›
          first | exact h.1 | exact h.2.1 | exact h.2.2.1 _ ‹_› | exact h.2.2.2.1 | exact h.2.2.2.2
        )
      | (
          rename_i hd _ hp hm ho hc
          refine ⟨hd, rfl, hp, hm, fun p hp' h1 h2 => ?_⟩
          rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hp'
          rcases hp' with hp' | rfl
          · exact ho p hp' h1 h2
          · exact hc
        )
  · vcgen
    obtain ⟨hd, hs, hp, hm, ho⟩ := ‹GoInv decls s₀ pm₀ post (done ++ pref) _ _ _ _›
    refine ⟨hd, hs, hp, hm, fun p hp' h1 h2 => ?_⟩
    rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hp'
    rcases hp' with hp' | rfl
    · exact ho p hp' h1 h2
    · simp_all

end Go

end Lean.Compiler.LCNF.InferBorrowSpec
