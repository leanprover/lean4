module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec
import all Lean.Compiler.LCNF.Basic

/-!
Monotonicity of `Code.Box` in the auxiliary names and the cast variables, its invariance under
changes of the type context outside of the free variables and the cast variables, and the conditions
on all code that it preserves.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

variable {x y : FVarId} {T : Expr} {σ σ' : CastVars} {Θ Θ' : TyCtx}

theorem Code.HeadReads.fv {c : Code .impure} (h : Code.HeadReads c x) : Code.fv c x := by
  cases c <;> simp only [Code.HeadReads] at h
  all_goals
    first
    | exact h.elim
    | exact (Code.fv_cases _ _).2 (.inl h)
    | (simp only [Code.fv]; first | exact .inl h | exact h | exact .inr (.inl h))

theorem Code.HeadExpects.headReads
    {S : Std.HashMap Name (Signature .impure)} {retTy : Expr} {rl? : Option ResultLayout}
    {Λ : JpParams} {c : Code .impure}
    (h : Code.HeadExpects S retTy rl? Λ c x T)
    : Code.HeadReads c x := by
  cases c <;> simp only [Code.HeadExpects] at h <;> simp only [Code.HeadReads]
  all_goals
    first
    | exact h.elim
    | exact h.1
    | (obtain ⟨_, i, _, hi, _⟩ := h; exact Array.mem_of_getElem? hi)
    | skip
  rename_i decl _
  rcases decl with ⟨_, _, _, v⟩
  cases v <;> simp only [LetValue.fv] at h ⊢
  all_goals
    first
    | exact h.1
    | exact .inr h.1
    | (obtain ⟨_, i, _, hi, _⟩ := h; exact Array.mem_of_getElem? hi)

theorem VarRel.mono (h : ∀ y x, σ y = some x → σ' y = some x) (hr : VarRel σ x y) : VarRel σ' x y :=
  hr.imp id (h _ _)

theorem ArgsRel.mono (h : ∀ y x, σ y = some x → σ' y = some x)
    : {as₁ as₂ : List (Arg .impure)} → AlphaEqv.ListRel (ArgRel σ) as₁ as₂
      → AlphaEqv.ListRel (ArgRel σ') as₁ as₂
  | [], [], _ => trivial
  | a₁ :: as₁, a₂ :: as₂, ⟨ha, hr⟩ => by
    refine ⟨?_, ArgsRel.mono h hr⟩
    cases a₁ <;> cases a₂ <;> simp only [ArgRel] at ha ⊢ <;> first | exact ha | exact ha.mono h
  | [], _ :: _, h'
  | _ :: _, [], h' =>
    h'.elim

theorem ExpectVar.mono
    (h : ∀ y x, σ y = some x → σ' y = some x) (hx : Θ' x = Θ x) (hy : σ y ≠ none → Θ' y = Θ y)
    (hr : ExpectVar Θ σ T x y)
    : ExpectVar Θ' σ' T x y := by
  grind [ExpectVar]

theorem ArgsExpect.mono
    (h : ∀ y x, σ y = some x → σ' y = some x)
    {tf : Nat → Expr} {as₁ as₂ : Array (Arg .impure)}
    (hΘ : ∀ z, Arg.fvar z ∈ as₁ ∨ σ z ≠ none → Θ' z = Θ z) (hr : ArgsExpect Θ σ tf as₁ as₂)
    : ArgsExpect Θ' σ' tf as₁ as₂ := by
  refine ⟨hr.1, fun i h₁ h₂ => ?_⟩
  have := hr.2 i h₁ h₂
  have hm : as₁[i] ∈ as₁ := Array.getElem_mem h₁
  revert this hm
  cases as₁[i] <;> cases as₂[i] <;> simp only [ExpectArg] <;> try exact fun h _ => h
  intro he hm
  exact he.mono h (hΘ _ (.inl hm)) fun hs => hΘ _ (.inr hs)

theorem LetValue.Box.mono
    {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)}
    (h : ∀ y x, σ y = some x → σ' y = some x)
    {v v' : LetValue .impure} (hΘ : ∀ z, LetValue.fv v z ∨ σ z ≠ none → Θ' z = Θ z)
    : LetValue.Box B S Θ σ v v' → LetValue.Box B S Θ' σ' v v'
  | .lit l => .lit l
  | .erased => .erased
  | .sproj n off x => .sproj n off x
  | .uproj i x => .uproj i x
  | .oproj i x => .oproj i x
  | .reset n x => .reset n x
  | .fap f sig hs ha => .fap f sig hs (ha.mono h hΘ)
  | .pap f hB ha => .pap f hB (ha.mono h hΘ)
  | .papBoxed f hB ha => .papBoxed f hB (ha.mono h hΘ)
  | .ctor i ha => .ctor i (ha.mono h hΘ)
  | .reuse x i u ha => .reuse x i u (ha.mono h fun z hz => hΘ z (hz.imp .inr id))
  | .fvar f ha => .fvar f (ha.mono h fun z hz => hΘ z (hz.imp .inr id))

theorem CastVars.set_mono (h : ∀ y x, σ y = some x → σ' y = some x) (y x : FVarId)
    : ∀ z w, σ.set y x z = some w → σ'.set y x z = some w := by
  grind [CastVars.set]

theorem Cast.mono
    {Aux Aux' : AuxName} (h : ∀ a v t₁ t₂, Aux a v t₁ t₂ → Aux' a v t₁ t₂)
    {Γ : Binds}
    (hΘ : Θ' x = Θ x)
    {w : LetValue .impure}
    : Cast Aux Γ Θ x T w → Cast Aux' Γ Θ' x T w
  | .box ty hx he hs => .box ty (hΘ.trans hx) he hs
  | .unbox tx hx he hs => .unbox tx (hΘ.trans hx) he hs
  | .aux a v t₁ hx hv ht ha he hs => .aux a v t₁ hx hv (hΘ.trans ht) (h a v t₁ T ha) he hs

theorem TyCtx.set_agree
    {P : FVarId → Prop} (x : FVarId) (t : Expr) (h : ∀ z, P z → z ≠ x → Θ' z = Θ z)
    : ∀ z, P z → Θ'.set x t z = Θ.set x t z := by
  grind [TyCtx.set]

theorem TyCtx.bindParams_agree {Θ Θ' : TyCtx}
    : ∀ (ps : List (Param .impure)) (z : FVarId),
      (z ∈ ps.map (·.fvarId) ∨ Θ' z = Θ z) → Θ'.bindParams ps z = Θ.bindParams ps z
  | [], _, h => h.resolve_left (by simp)
  | p :: ps, z, h => by
    refine TyCtx.bindParams_agree (Θ := Θ.set p.fvarId p.type) (Θ' := Θ'.set p.fvarId p.type) ps z
      ?_
    by_cases hz : z ∈ ps.map (·.fvarId)
    · exact .inl hz
    · grind [TyCtx.set]

mutual

/--
`Code.Box` is monotone in the auxiliary names and the cast variables, and only depends on the type
context at the free variables of the input and at the cast variables.
-/
theorem Code.Box.mono
    {B : Name → Prop} {Aux Aux' : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
    {rl? : Option ResultLayout}
    {Γ : Binds} {σ σ' : CastVars} {Λ : JpParams} {Θ Θ' : TyCtx}
    (hA : ∀ a v t₁ t₂, Aux a v t₁ t₂ → Aux' a v t₁ t₂) (h : ∀ y x, σ y = some x → σ' y = some x)
    {c₁ c₂ : Code .impure} (hΘ : ∀ z, Code.fv c₁ z ∨ σ z ≠ none → Θ' z = Θ z)
    : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂ → Code.Box B Aux' S retTy rl? Γ σ' Λ Θ' c₁ c₂
  | .cast y n t x w hr hc hk =>
    .cast y n t x w hr (Cast.mono hA (hΘ x (.inl hr.headReads.fv)) hc)
      (Code.Box.mono hA (CastVars.set_mono h y x)
        (TyCtx.set_agree y t fun z hz hne =>
          hΘ z (hz.imp id fun hs hn => hs (by unfold CastVars.set; simp [hne, hn])))
        hk)
  | .let x n t t' v v' hv hs hsc hk =>
    .let x n t t' v v' (hv.mono h fun z hz => hΘ z (hz.imp .inl id)) hs hsc
      (Code.Box.mono hA
        (fun _ _ h => h)
        (TyCtx.set_agree x t' fun z hz hne =>
          hΘ z (.inl (.inr ⟨hne, hz.resolve_right fun h => h rfl⟩)))
        hk)
  | .letCast x n t t' f as c n' v' hv ht hsc hk =>
    .letCast x n t t' f as c n' v' (hv.mono h fun z hz => hΘ z (hz.imp .inl id)) ht hsc
      (Code.Box.mono hA
        (fun _ _ h => h)
        (fun z hz => by
          unfold TyCtx.set
          split
          · rfl
          · rename_i hne
            split
            · rfl
            · exact hΘ z (.inl (.inr ⟨hne, hz.resolve_right fun h => h rfl⟩)))
        hk)
  | .letValues ps f sig hS ha hk =>
    .letValues ps f sig hS (ha.mono h fun z hz => hΘ z (hz.imp .inl id))
      (Code.Box.mono hA
        (fun _ _ h => h)
        (fun z hz =>
          TyCtx.bindParams_agree ps.toList z (by
            by_cases hp : z ∈ ps.toList.map (·.fvarId)
            · exact .inl hp
            · exact .inr (hΘ z (.inl (.inr ⟨hp, hz.resolve_right fun h => h rfl⟩)))))
        hk)
  | .jp j n ps t hb hk =>
    .jp j n ps t
      (Code.Box.mono hA
        (fun _ _ h => h)
        (fun z hz =>
          TyCtx.bindParams_agree ps.toList z (by
            by_cases hp : z ∈ ps.toList.map (·.fvarId)
            · exact .inl hp
            · exact .inr (hΘ z (.inl (.inl ⟨hp, hz.resolve_right fun h => h rfl⟩)))))
        hb)
      (Code.Box.mono hA
        (fun _ _ h => h)
        (fun z hz => hΘ z (.inl (.inr (hz.resolve_right fun h => h rfl))))
        hk)
  | .cases tn rt d d' hd ha =>
    .cases tn rt d d' (hd.mono h (hΘ _ (.inl (.inl rfl))) fun hs => hΘ _ (.inr hs))
      (Alts.Box.mono hA
        (fun _ _ h => h)
        (fun z hz => hΘ z (.inl (.inr (hz.resolve_right fun h => h rfl))))
        ha)
  | .sset x i off y y' ty hy hk =>
    .sset x i off y y' ty (hy.mono h (hΘ _ (.inl (.inr (.inl rfl)))) fun hs => hΘ _ (.inr hs))
      (Code.Box.mono hA
        (fun _ _ h => h)
        (fun z hz => hΘ z (.inl (.inr (.inr (hz.resolve_right fun h => h rfl)))))
        hk)
  | .uset x i y y' hy hk =>
    .uset x i y y' (hy.mono h (hΘ _ (.inl (.inr (.inl rfl)))) fun hs => hΘ _ (.inr hs))
      (Code.Box.mono hA
        (fun _ _ h => h)
        (fun z hz => hΘ z (.inl (.inr (.inr (hz.resolve_right fun h => h rfl)))))
        hk)
  | .return x y hr => .return x y (hr.mono h (hΘ _ (.inl rfl)) fun hs => hΘ _ (.inr hs))
  | .returnValues rl hrl ha => .returnValues rl hrl (ha.mono h hΘ)
  | .jmp j ps hj ha => .jmp j ps hj (ha.mono h hΘ)
  | .unreach t => .unreach t

theorem Alts.Box.mono
    {B : Name → Prop} {Aux Aux' : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
    {rl? : Option ResultLayout}
    {Γ : Binds} {σ σ' : CastVars} {Λ : JpParams} {Θ Θ' : TyCtx}
    (hA : ∀ a v t₁ t₂, Aux a v t₁ t₂ → Aux' a v t₁ t₂) (h : ∀ y x, σ y = some x → σ' y = some x)
    {alts₁ alts₂ : List (Alt .impure)} (hΘ : ∀ z, Alts.fv alts₁ z ∨ σ z ≠ none → Θ' z = Θ z)
    : Alts.Box B Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂
      → Alts.Box B Aux' S retTy rl? Γ σ' Λ Θ' alts₁ alts₂
  | .nil => .nil
  | .ctorAlt info hk ha =>
    .ctorAlt info (Code.Box.mono hA h (fun z hz => hΘ z (hz.imp .inl id)) hk)
      (Alts.Box.mono hA h (fun z hz => hΘ z (hz.imp .inr id)) ha)
  | .default hk ha =>
    .default (Code.Box.mono hA h (fun z hz => hΘ z (hz.imp .inl id)) hk)
      (Alts.Box.mono hA h (fun z hz => hΘ z (hz.imp .inr id)) ha)

end

/-! ## Conditions on all instructions -/

section

open ImpureType

variable {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
  {rl? : Option ResultLayout}

variable
  {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure} {H : Head → Prop}

/--
`Code.Box` preserves `Code.All P` if each of its rules preserves `P`, and `P` holds of the `unbox`
that the rule for a closure call with a scalar result inserts.
-/
theorem Code.Box.all
    {P : Code .impure → Prop}
    (hP : ∀ {Γ σ Λ Θ c₁ c₂}, Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂ → P c₁ → P c₂)
    (hunbox : ∀ {Θ σ x bn t f as c v' k₁ k₂},
      LetValue.Box B S Θ σ (.fvar f as) v' → P (.let ⟨x, bn, t, .fvar f as⟩ k₁)
        → P (.let ⟨x, bn, correctType S t (.fvar f as), .unbox c⟩ k₂))
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.All P c₁ → Code.All P c₂ := by
  induction h using
    Code.Box.rec (motive_2 := fun _ _ _ _ as as' _ => Alts.All P as → Alts.All P as') with
  | cast y bn ty x w he hc h ih => exact fun hp => ⟨hP (.cast y bn ty x w he hc h) hp.root, ih hp⟩
  | «let» x bn t t' v v' hv ht hf h ih =>
    exact fun hp => ⟨hP (.let x bn t t' v v' hv ht hf h) hp.1, ih hp.2⟩
  | letCast x bn t t' f as c bn' v' hv ht hs h ih =>
    exact fun hp => ⟨
      hP (.letCast x bn t t' f as c bn' v' hv ht hs h) hp.1,
      by rw [ht]; exact hunbox hv hp.1,
      ih hp.2
    ⟩
  | @letValues _ _ _ _ ps f sig _ _ _ _ hS ha h ih =>
    exact fun hp => ⟨hP (.letValues ps f sig hS ha h) hp.1, ih hp.2⟩
  | @jp _ σ _ _ j bn ps t _ _ _ _ hb hk ihb ihk =>
    exact fun hp => ⟨hP (σ := σ) (.jp j bn ps t hb hk) hp.1, ihb hp.2.1, ihk hp.2.2⟩
  | cases tn rt d d' hd ha ih => exact fun hp => ⟨hP (.cases tn rt d d' hd ha) hp.1, ih hp.2⟩
  | sset x i o y y' ty hy h ih => exact fun hp => ⟨hP (.sset x i o y y' ty hy h) hp.1, ih hp.2⟩
  | uset x i y y' hy h ih => exact fun hp => ⟨hP (.uset x i y y' hy h) hp.1, ih hp.2⟩
  | @«return» Γ _ Λ _ x y hy => exact fun hp => hP (Γ := Γ) (Λ := Λ) (.return x y hy) hp
  | @returnValues Γ _ Λ _ rl _ _ hrl ha =>
    exact fun hp => hP (Γ := Γ) (Λ := Λ) (.returnValues rl hrl ha) hp
  | @jmp Γ _ _ _ j ps _ _ hj ha => exact fun hp => hP (Γ := Γ) (.jmp j ps hj ha) hp
  | @unreach Γ σ Λ Θ t => exact fun hp => hP (Γ := Γ) (σ := σ) (Λ := Λ) (Θ := Θ) (.unreach t) hp
  | ctorAlt _ _ _ ihk iha hp | default _ _ ihk iha hp => exact ⟨ihk hp.1, iha hp.2⟩
  | nil => trivial

/--
`Code.Box` preserves a condition on the `let` instructions that holds of the inserted casts and
that the change of a `let` preserves.
-/
theorem Code.Box.allH_let
    (hH : ∀ i, (∀ d, i ≠ .let d) → H i)
    (hcast : ∀ {Γ Θ} y bn ty x w, Cast Aux Γ Θ x ty w → H (.let ⟨y, bn, ty, w⟩))
    (hlet : ∀ {Θ σ} x bn t v v',
      LetValue.Box B S Θ σ v v' → (∀ f as, v = .fvar f as → (correctType S t v).isScalar = false)
        → H (.let ⟨x, bn, t, v⟩)
        → H (.let ⟨x, bn, correctType S t v, v'⟩))
    (hletCast : ∀ {Θ σ} x bn t f as c bn' v',
      LetValue.Box B S Θ σ (.fvar f as) v' → H (.let ⟨x, bn, t, .fvar f as⟩)
        → H (.let ⟨c, bn', ImpureType.tobject, v'⟩)
          ∧ H (.let ⟨x, bn, correctType S t (.fvar f as), .unbox c⟩))
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.AllH H c₁ → Code.AllH H c₂ := by
  refine h.all (fun h => ?_) fun hv hp => (hletCast _ _ _ _ _ _ default _ hv hp).2
  cases h with
  | cast _ _ _ _ _ _ hc => exact fun _ => hcast _ _ _ _ _ hc
  | «let» _ _ _ _ _ _ hv ht hf => subst ht; exact hlet _ _ _ _ _ hv hf
  | letCast _ _ _ _ _ _ _ _ _ hv => exact fun hp => (hletCast _ _ _ _ _ _ _ _ hv hp).1
  | _ => exact fun _ => hH _ (by simp [Code.head])

mutual

/-- A condition on all code holds of the `let`s. -/
theorem Code.All.letDecls {P : Code .impure → Prop}
    : ∀ {c : Code .impure}, Code.All P c → ∀ ld ∈ Code.letDecls c, ∃ k, P (.let ld k)
  | .let _ k, h, ld, hld => by
    rcases List.mem_cons.1 hld with rfl | hld
    · exact ⟨k, h.1⟩
    · exact Code.All.letDecls h.2 ld hld
  | .jp ⟨_, _, _, _, _⟩ _, h, ld, hld =>
    (List.mem_append.1 hld).elim (Code.All.letDecls h.2.1 ld) (Code.All.letDecls h.2.2 ld)
  | .cases ⟨_, _, _, ⟨_⟩⟩, h, ld, hld =>
    Alts.All.letDecls h.2 ld hld
  | .oset _ _ _ k _, h, ld, hld
  | .uset _ _ _ k _, h, ld, hld
  | .sset _ _ _ _ _ k _, h, ld, hld
  | .setTag _ _ k _, h, ld, hld
  | .inc _ _ _ _ k _, h, ld, hld
  | .dec _ _ _ _ _ k _, h, ld, hld
  | .del _ k _, h, ld, hld
  | .letValues _ _ _ k _, h, ld, hld =>
    Code.All.letDecls (c := k) h.2 ld hld
  | .jmp .., _, _, hld
  | .return .., _, _, hld
  | .returnValues .., _, _, hld
  | .unreach .., _, _, hld
  | .fun .., _, _, hld => by
    simp [Code.letDecls] at hld

theorem Alts.All.letDecls {P : Code .impure → Prop}
    : ∀ {alts : List (Alt .impure)}, Alts.All P alts → ∀ ld ∈ Alts.letDecls alts, ∃ k, P (.let ld k)
  | [], _, _, hld => by simp [Alts.letDecls] at hld
  | .ctorAlt _ _ _ :: _, h, ld, hld
  | .default _ :: _, h, ld, hld
  | .alt _ _ _ _ :: _, h, ld, hld =>
    (List.mem_append.1 hld).elim (Code.All.letDecls h.1 ld) (Alts.All.letDecls h.2 ld)

end

theorem Code.AllH.letDecls {c : Code .impure} (h : Code.AllH H c)
    : ∀ ld ∈ Code.letDecls c, H (.let ld) := fun ld hld =>
  (Code.All.letDecls h ld hld).elim fun _ h => h

theorem Alts.Box.infos
    {alts₁ alts₂ : List (Alt .impure)} (h : Alts.Box B Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂)
    : alts₂.map Alt.info? = alts₁.map Alt.info? := by
  induction h using Alts.Box.rec (motive_1 := fun _ _ _ _ _ _ _ => True) <;> simp_all [Alt.info?]

/--
`Code.Box` preserves a condition on the `cases` instructions that depends neither on the
discriminant nor on the result type.
-/
theorem Code.Box.allH_cases
    (hH : ∀ i, (∀ tn rt d cs, i ≠ .cases tn rt d cs) → H i)
    (hd : ∀ tn rt rt' d d' cs, H (.cases tn rt d cs) → H (.cases tn rt' d' cs))
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.AllH H c₁ → Code.AllH H c₂ := by
  refine h.all (fun h => ?_) fun _ _ => hH _ (by simp [Code.head])
  cases h with
  | cases _ _ _ _ _ ha => simp only [Head.lift_cases, Cases.alts, ha.infos]; exact hd _ _ _ _ _ _
  | _ => exact fun _ => hH _ (by simp [Code.head])

theorem Code.Box.casesWF (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.CasesWF c₁ → Code.CasesWF c₂ :=
  h.allH_cases
    (fun i hi => by cases i <;> first | trivial | exact (hi _ _ _ _ rfl).elim)
    (fun _ _ _ _ _ _ => id)

end

theorem perm_pre
    : {auxs : List (List (Decl .impure))} → {outs : List (Decl .impure)} → auxs.length = outs.length
      → ((List.zipWith (fun as d => as ++ [d]) auxs outs).flatten).Perm (auxs.flatten ++ outs)
  | [], [], _ => by simp
  | as :: auxs, o :: outs, h => by
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.append_assoc, List.singleton_append]
    refine List.Perm.append_left as ?_
    exact ((perm_pre (by simpa using h)).cons o).trans List.perm_middle.symm
  | [], _ :: _, h
  | _ :: _, [], h => by
    simp at h

end Lean.Compiler.LCNF.ExplicitBoxingSpec
