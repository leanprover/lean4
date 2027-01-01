module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRLemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LiveSound
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.PropagateBorrow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.MapM
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.DependsOn
import all Verif.VerifiedLcnfImpure.Base.PhaseExt
import all Verif.VerifiedLcnfImpure.Base.PropagateBorrow
import all Init.Data.Stream
import all Lean.Expr
import all Init.Meta.Defs

/-!
Specification of the monadic `insertResetReuse` pass (`Passes/ResetReuse.lean`).

A successful run on well-formed pre-RC declarations relates each input declaration to its output
by `RelR` (`passSpecR`, `passSpec`): the syntactic reset/reuse relation `Rel`, and every inserted
`reset` targets an object of a constructor with fields (`Decl.ResetsRef`).

The specifications are partial because `Code.isFVarLiveIn`, `Decl.analyzePropagatedBorrows`, and
`checkSystem` can throw.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec ResetReuseProof

/-! ## Steps of the transformation -/

/--
`Code.ResetsRef` carries over from `c` to `c'` for every `A` containing the resettable variables
`R`: every `reset` added in `c'` targets a constructor with fields.
-/
def ResetsStep (R : Resettable) (c c' : Code .impure) : Prop :=
  ∀ A : Resettable, Le R A → Code.ResetsRef A c → Code.ResetsRef A c'

/--
`c'` is related to `c` by `Code.RRCore allowRec R W`, its binders are a sub-multiset of those of
`c` plus variables generated from `g` to `g'`, and it only adds `reset`s of constructors with fields.
-/
def Step
    (allowRec : Bool) (R : Resettable) (W : Tokens)
    (c c' : Code .impure) (g g' : NameGenerator) : Prop :=
  Code.RRCore allowRec R W c c'
    ∧ (∃ ts, Fresh g g' ts ∧ ∃ dropped, (Code.binders c' ++ dropped).Perm (Code.binders c ++ ts))
    ∧ ResetsStep R c c'

/-- `Step` for `cases` alternatives: the kind and constructor of each alternative are preserved. -/
def AltStep (allowRec : Bool) (R : Resettable) (W : Tokens) (d : FVarId)
    : Alt .impure → Alt .impure → NameGenerator → NameGenerator → Prop
  | .ctorAlt i k _, .ctorAlt i' k' _, g, g' => i' = i ∧ Step allowRec (R.add d i) W k k' g g'
  | .default k, .default k', g, g' => Step allowRec R W k k' g g'
  | _, _, _, _ => False

/-- `Chain` of a relation that ignores the name generators. -/
theorem chainQ {α β γ : Type} {R : α → γ → Prop} {f : β → γ}
    : ∀ {xs : List α} {ys : List β} {g g' : NameGenerator},
      Chain (fun a b (_ _ : NameGenerator) => R a (f b)) xs ys g g'
        → AlphaEqv.ListRel R xs (ys.map f)
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _, _, ⟨_, ha, h⟩ => ⟨ha, chainQ h⟩
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

private theorem perm_append_pair {α : Type} {a₁ a₂ b₁ b₂ d₁ d₂ t₁ t₂ : List α}
    (h₁ : (a₁ ++ d₁).Perm (b₁ ++ t₁)) (h₂ : (a₂ ++ d₂).Perm (b₂ ++ t₂))
    : ((a₁ ++ a₂) ++ (d₁ ++ d₂)).Perm ((b₁ ++ b₂) ++ (t₁ ++ t₂)) := by
  classical
  rw [List.perm_iff_count] at h₁ h₂ ⊢
  intro x
  have c₁ := h₁ x
  have c₂ := h₂ x
  simp only [List.count_append] at c₁ c₂ ⊢
  omega

theorem Chain.altStep {allowRec : Bool} {R : Resettable} {W : Tokens} {d : FVarId}
    : ∀ {alts alts' : List (Alt .impure)} {g g' : NameGenerator},
      Chain (AltStep allowRec R W d) alts alts' g g'
        → Alts.RRCore allowRec R W d alts alts'
          ∧ (∃ ts, Fresh g g' ts ∧ ∃ dropped, (Alts.binders alts' ++ dropped).Perm (Alts.binders alts ++ ts))
          ∧ (∀ A : Resettable, Le R A → Alts.ResetsRef A d alts → Alts.ResetsRef A d alts')
  | [], [], g, g', h => by
    cases h
    exact ⟨.nil, ⟨[], Fresh.refl _, [], by simp⟩, fun _ _ h => h⟩
  | a :: as, a' :: as', g, g', h => by
    obtain ⟨g₁, ha, has⟩ := h
    obtain ⟨hr, ⟨ts₂, hf₂, dr₂, hp₂⟩, hs₂⟩ := Chain.altStep has
    cases a <;> cases a' <;> simp only [AltStep] at ha
    case default.default =>
      obtain ⟨hrk, ⟨ts₁, hf₁, dr₁, hp₁⟩, hs₁⟩ := ha
      refine ⟨.default hrk hr, ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₁ ++ dr₂, ?_⟩,
        fun A hA h => ⟨hs₁ A hA h.1, hs₂ A hA h.2⟩⟩
      simp only [Alts.binders_cons, Alt.getCode]
      exact perm_append_pair hp₁ hp₂
    case ctorAlt.ctorAlt =>
      obtain ⟨rfl, hrk, ⟨ts₁, hf₁, dr₁, hp₁⟩, hs₁⟩ := ha
      refine ⟨.ctorAlt _ hrk hr, ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₁ ++ dr₂, ?_⟩,
        fun A hA h => ⟨hs₁ _ (hA.addR _ _) h.1, hs₂ A hA h.2⟩⟩
      simp only [Alts.binders_cons, Alt.getCode]
      exact perm_append_pair hp₁ hp₂
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

theorem Step.cases
    {allowRec : Bool} {R : Resettable} {W : Tokens}
    {tn : Name} {rt : Expr} {d : FVarId}
    {alts alts' : Array (Alt .impure)} {g g' : NameGenerator}
    (h : Chain (AltStep allowRec R W d) alts.toList alts'.toList g g')
    : Step allowRec R W (.cases ⟨tn, rt, d, alts⟩) (.cases ⟨tn, rt, d, alts'⟩) g g' := by
  obtain ⟨hr, hb, hs⟩ := Chain.altStep h
  rcases alts with ⟨alts⟩
  rcases alts' with ⟨alts'⟩
  exact ⟨.cases tn rt d hr, hb, hs⟩

theorem Step.refl
    {allowRec : Bool} {R : Resettable} {W : Tokens}
    {c : Code .impure} (h : Code.NoRC c) (g : NameGenerator)
    : Step allowRec R W c c g g :=
  ⟨Code.RRCore.refl c h, ⟨[], Fresh.refl g, [], by simp⟩, fun _ _ h => h⟩

theorem Step.trans
    {b₁ b₂ : Bool} (hb : b₁ = false ∨ b₂ = false)
    {R : Resettable} {W : Tokens} {a b c : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (h₁ : Step b₁ R W a b g₁ g₂) (h₂ : Step b₂ R W b c g₂ g₃)
    : Step (b₁ || b₂) R W a c g₁ g₃ := by
  obtain ⟨hr₁, ⟨ts₁, hf₁, dr₁, hp₁⟩, hs₁⟩ := h₁
  obtain ⟨hr₂, ⟨ts₂, hf₂, dr₂, hp₂⟩, hs₂⟩ := h₂
  refine ⟨hr₁.trans' hb hr₂, ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₂ ++ dr₁, ?_⟩,
    fun A hA h => hs₂ A hA (hs₁ A hA h)⟩
  grind

theorem Step.mono
    {allowRec : Bool} {R R' : Resettable} {W W' : Tokens}
    {c c' : Code .impure} {g g' : NameGenerator}
    (h : Step allowRec R W c c' g g') (hR : Le R R') (hW : Le W W')
    : Step allowRec R' W' c c' g g' :=
  ⟨h.1.mono hR hW, h.2.1, fun A hA => h.2.2 A fun y i hy => hA y i (hR y i hy)⟩

theorem Step.mono_rec
    {b₁ b₂ : Bool} (hb : b₁ = true → b₂ = true)
    {R : Resettable} {W : Tokens}
    {c c' : Code .impure} {g g' : NameGenerator}
    (h : Step b₁ R W c c' g g')
    : Step b₂ R W c c' g g' :=
  ⟨h.1.mono_rec hb, h.2⟩

theorem Step.let
    {allowRec : Bool} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (decl : LetDecl .impure) (h : Step allowRec R W k k' g g')
    : Step allowRec R W (.let decl k) (.let decl k') g g' := by
  obtain ⟨hr, ⟨ts, hf, dr, hp⟩, hs⟩ := h
  exact ⟨.let decl hr, ⟨ts, hf, dr, by simpa [Code.binders] using hp⟩,
    fun A hA h => ⟨h.1, hs A hA h.2⟩⟩

theorem Step.letValues
    {allowRec : Bool} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (ps : Array (Param .impure)) (f : Name) (args : Array (Arg .impure))
    (h : Step allowRec R W k k' g g')
    : Step allowRec R W (.letValues ps f args k) (.letValues ps f args k') g g' := by
  obtain ⟨hr, ⟨ts, hf, dr, hp⟩, hs⟩ := h
  refine ⟨.letValues ps f args hr, ⟨ts, hf, dr, ?_⟩, hs⟩
  simp only [Code.binders, List.append_assoc]
  exact hp.append_left _

theorem Step.sset
    {allowRec : Bool} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (x : FVarId) (i o : Nat) (y : FVarId) (t : Expr) (h : Step allowRec R W k k' g g')
    : Step allowRec R W (.sset x i o y t k) (.sset x i o y t k') g g' := by
  obtain ⟨hr, ⟨ts, hf, dr, hp⟩, hs⟩ := h
  exact ⟨.sset x i o y t hr, ⟨ts, hf, dr, by simpa [Code.binders] using hp⟩, hs⟩

theorem Step.uset
    {allowRec : Bool} {R : Resettable} {W : Tokens}
    {k k' : Code .impure} {g g' : NameGenerator}
    (x : FVarId) (i : Nat) (y : FVarId) (h : Step allowRec R W k k' g g')
    : Step allowRec R W (.uset x i y k) (.uset x i y k') g g' := by
  obtain ⟨hr, ⟨ts, hf, dr, hp⟩, hs⟩ := h
  exact ⟨.uset x i y hr, ⟨ts, hf, dr, by simpa [Code.binders] using hp⟩, hs⟩

theorem Step.jp
    {allowRec : Bool} {R : Resettable} {W : Tokens}
    {b b' k k' : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (j : FVarId) (bn : Name) {ps ps' : Array (Param .impure)} (t : Expr)
    (hps : Params.BorrowEq ps ps') (hb : Step allowRec R W b b' g₁ g₂)
    (hk : Step allowRec R W k k' g₂ g₃)
    : Step allowRec R W (.jp ⟨j, bn, ps, t, b⟩ k) (.jp ⟨j, bn, ps', t, b'⟩ k') g₁ g₃ := by
  obtain ⟨hrb, ⟨ts₁, hf₁, dr₁, hp₁⟩, hs₁⟩ := hb
  obtain ⟨hrk, ⟨ts₂, hf₂, dr₂, hp₂⟩, hs₂⟩ := hk
  refine ⟨
    .jp j bn ps ps' t hps hrb hrk,
    ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₁ ++ dr₂, ?_⟩,
    fun A hA h => ⟨hs₁ A hA h.1, hs₂ A hA h.2⟩
  ⟩
  simp only [Code.binders, hps.fvarIds, List.cons_append, List.append_assoc]
  classical
  rw [List.perm_iff_count] at hp₁ hp₂ ⊢
  intro x
  have c₁ := hp₁ x
  have c₂ := hp₂ x
  simp only [List.count_cons, List.count_append] at c₁ c₂ ⊢
  omega

theorem Step.jp'
    {allowRec : Bool} {R : Resettable} {W : Tokens}
    {b b' k k' : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (j : FVarId) (bn : Name) {ps ps' : Array (Param .impure)} (t : Expr)
    (hps : Params.BorrowEq ps ps') (hk : Step allowRec R W k k' g₁ g₂)
    (hb : Step allowRec R W b b' g₂ g₃)
    : Step allowRec R W (.jp ⟨j, bn, ps, t, b⟩ k) (.jp ⟨j, bn, ps', t, b'⟩ k') g₁ g₃ := by
  obtain ⟨hrb, ⟨ts₂, hf₂, dr₂, hp₂⟩, hs₂⟩ := hb
  obtain ⟨hrk, ⟨ts₁, hf₁, dr₁, hp₁⟩, hs₁⟩ := hk
  refine ⟨
    .jp j bn ps ps' t hps hrb hrk,
    ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₂ ++ dr₁, ?_⟩,
    fun A hA h => ⟨hs₂ A hA h.1, hs₁ A hA h.2⟩
  ⟩
  simp only [Code.binders, hps.fvarIds, List.cons_append, List.append_assoc]
  classical
  rw [List.perm_iff_count] at hp₁ hp₂ ⊢
  intro x
  have c₁ := hp₁ x
  have c₂ := hp₂ x
  simp only [List.count_cons, List.count_append] at c₁ c₂ ⊢
  omega

theorem Step.reset
    {allowRec : Bool} {R : Resettable} {W : Tokens} {c c' : Code .impure} {g : NameGenerator}
    (bn : Name) (x : FVarId) (info : CtorInfo) (hx : R x info) (hi : info.isRef)
    (h : Step allowRec R (W.add ⟨g.curr⟩ info) c c' g.next g.next)
    : Step allowRec R W c (.let ⟨⟨g.curr⟩, bn, ImpureType.tobject, .reset info.size x⟩ c') g
      g.next := by
  obtain ⟨hr, ⟨ts, hf, dr, hp⟩, hs⟩ := h
  have hts : ts = [] := by
    rcases ts with _ | ⟨t, ts⟩
    · rfl
    · obtain ⟨_, _, _, h⟩ := hf; obtain ⟨i, h₁, h₂, -⟩ := h t (by simp); omega
  subst hts
  refine ⟨.reset _ bn x info hx hi hr, ⟨[⟨g.curr⟩], Fresh.next g, dr, ?_⟩, fun A hA h => ?_⟩
  · simp only [Code.binders, List.append_nil, List.cons_append] at hp ⊢
    exact (hp.cons _).trans (List.perm_append_singleton _ _).symm
  · refine ⟨fun n y _ hv => ?_, hs A hA h⟩
    cases hv
    exact ⟨info, hA _ _ hx, hi, rfl⟩

theorem Step.reconstruct
    {R : Resettable} {W : Tokens}
    {x : FVarId} {info : CtorInfo} {c : Code .impure} {g g' : NameGenerator}
    (hx : R x info) (hr : IsReconstruct x info c) (hle : NGLe g g')
    : Step true R W c (.return x) g g' :=
  ⟨.reconstruct x info rfl hx hr, ⟨[], Fresh.nil hle, Code.binders c, by simp [Code.binders]⟩,
    fun _ _ _ => trivial⟩

/-! ## Monadic helpers -/

attribute [local grind =] Code.updateCont!
attribute [local grind ←] Step.refl Step.let Step.letValues Step.sset Step.uset

abbrev RAssn := Context → CompilerM.Context → CompilerM.State → Prop

@[spec]
theorem panic_reuse_spec
    {α : Type} [Inhabited α]
    (m d : String) (l c : Nat) (msg : String)
    {post : α → RAssn} {epost : Exception → Prop}
    : ⦃fun _ _ _ => False⦄ (panicWithPosWithDecl m d l c msg : ReuseM α) ⦃post; epost⦄ :=
  ⟨fun _ _ _ h => h.elim⟩

@[spec]
theorem mkFreshFVarId_reuse_spec {post : FVarId → RAssn} {epost : Exception → Prop}
    : ⦃fun r c s => post ⟨s.ngen.curr⟩ r c { s with ngen := s.ngen.next }⦄
      (mkFreshFVarId : ReuseM FVarId)
      ⦃post; epost⦄ := by
  vcgen [mkFreshFVarId, mkFreshId, getNGen, setNGen] with finish

private theorem getType_spec (x : FVarId) {post : Expr → CompilerM.Assn}
    : ⦃fun c s => ∀ ty, post ty c s⦄ getType x ⦃post; fun _ => True⦄ := by
  vcgen [getType, getPurity, getPhase]
  all_goals first | exact ‹∀ ty, post ty _ _› _ | trivial

private theorem findLetValue?_spec (x : FVarId) {post : Option (LetValue .impure) → CompilerM.Assn}
    {epost : Exception → Prop}
    : ⦃fun c s => ∀ v, post v c s⦄ findLetValue? (pu := .impure) x ⦃post; epost⦄ := by
  vcgen [findLetValue?, findLetDecl?]
  all_goals exact ‹∀ v, post v _ _› _

@[spec]
theorem isStaticReturn_spec (info : CtorInfo) (args : Array (Arg .impure))
    {post : Bool → CompilerM.Assn}
    : ⦃fun c s => ∀ b, post b c s⦄
      isStaticReturn info args
      ⦃post; fun _ => True⦄ := by
  unfold isStaticReturn
  cases hsz : (info.size == 1 && info.usize == 0 && info.ssize == 0)
  · exact Triple.pure _ fun c s h => h false
  · rcases args with ⟨l⟩
    rcases l with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · exact Triple.pure _ fun c s h => h false
    · cases a with
      | erased => exact Triple.pure _ fun c s h => h false
      | type _ hh => exact nomatch hh
      | fvar x =>
        refine Triple.bind _ _ (fun _ c s => ∀ b, post b c s)
          ⟨fun c s h => (getType_spec x).le_wp c s fun _ => h⟩ ?_
        intro ty
        cases (info.cidx == 0 && ty == ImpureType.uint8)
        · refine Triple.bind _ _ (fun _ c s => ∀ b, post b c s)
            ⟨fun c s h => (findLetValue?_spec x).le_wp c s fun _ => h⟩ ?_
          intro v
          rcases v with _ | v
          · exact Triple.pure _ fun c s h => h false
          · cases v with
            | ctor i ys _ =>
              rcases ys with ⟨_ | _⟩
              · exact Triple.pure _ fun c s h => h _
              · exact Triple.pure _ fun c s h => h false
            | lit l => cases l <;> exact Triple.pure _ fun c s h => h _
            | _ => exact Triple.pure _ fun c s h => h false
        · exact Triple.pure _ fun c s h => h true
    · exact Triple.pure _ fun c s h => h false

@[spec]
theorem eraseCode_reuse_spec (c : Code .impure) {post : Unit → RAssn} {epost : Exception → Prop}
    : ⦃fun r ctx s => post () r ctx { s with lctx := s.lctx.eraseCode c }⦄
      (eraseCode c : ReuseM Unit)
      ⦃post; epost⦄ := by
  vcgen [eraseCode, modifyLCtx] with finish

@[spec]
theorem mayReuse_spec (c₁ c₂ : CtorInfo) {post : Bool → RAssn} {epost : Exception → Prop}
    : ⦃fun r c s => ∀ b, (b = true → SameLayout c₁ c₂) → post b r c s⦄
      mayReuse c₁ c₂
      ⦃post; epost⦄ := by
  vcgen [mayReuse]
  rename_i h
  apply h
  intro hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨hb.1.1.1.symm, hb.1.1.2.symm, hb.1.2.symm⟩

theorem Triple.of_pre
    {α : Type} {x : ReuseM α} {P P' : RAssn} {Q : α → RAssn} {E : Exception → Prop}
    (h : ⦃P'⦄ x ⦃Q; E⦄) (hp : ∀ r c s, P r c s → P' r c s)
    : ⦃P⦄ x ⦃Q; E⦄ :=
  ⟨fun r c s h' => h.le_wp r c s (hp r c s h')⟩

theorem chain_pairs {allowRec : Bool} {R : Resettable} {W : Tokens} {d : FVarId}
    : ∀ {alts : List (Alt .impure)} {ps : List (Alt .impure × Bool)} {g g' : NameGenerator},
      Chain
          (fun a p g g' => AltStep allowRec R W d a p.1 g g' ∧ g' = g ∧ (p.2 = false → p.1 = a))
          alts ps g g'
        → Chain (AltStep allowRec R W d) alts (ps.map Prod.fst) g g' ∧ g' = g
          ∧ ((ps.map Prod.snd).any id = false → ps.map Prod.fst = alts)
  | [], [], g, g', h => by cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
  | a :: as, p :: ps, g, g', h => by
    obtain ⟨g₁, ⟨ha, rfl, hb⟩, hs⟩ := h
    obtain ⟨hc, rfl, hb'⟩ := chain_pairs hs
    refine ⟨⟨_, ha, hc⟩, rfl, fun hany => ?_⟩
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff, id] at hany
    simp only [List.map_cons, hb hany.1, hb' hany.2]
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

/-! ## `S` -/

/-- The precondition of `S.go`: a `Step false` without new binders, unchanged code if nothing changed. -/
def GoPre (R : Resettable) (W : Tokens) (c : Code .impure) (post : Code .impure × Bool → RAssn)
    : RAssn := fun r ctx s =>
  ∀ c' b s',
    Step false R W c c' s.ngen s.ngen → (b = false → c' = c) → s'.ngen = s.ngen
      → post (c', b) r ctx s'

theorem S_go_spec (W : Tokens) (info : CtorInfo) (w : FVarId) (hw : W w info)
    : ∀ c : Code .impure,
      Code.NoRC c → ∀ (R : Resettable) post,
        ⦃GoPre R W c post⦄ S.go info w c ⦃post; fun _ => True⦄ := by
  intro c
  induction c using S.go.induct with
  | case11 _ _ hne ih | case8 _ _ _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ ih =>
    intro hrc R post
    have := ih hrc.2 R
    clear ih
    unfold GoPre at this ⊢
    rw [S.go]
    vcgen
    all_goals first | exact hne | assumption | skip
    rename_i h s' hst hb hng
    simp only [Code.updateCont!]
    first
    | exact h _ _ _ (Step.let _ hst) (fun h0 => by rw [hb h0]) hng
    | exact h _ _ _ (Step.letValues _ _ _ hst) (fun h0 => by rw [hb h0]) hng
    | exact h _ _ _ (Step.sset _ _ _ _ _ hst) (fun h0 => by rw [hb h0]) hng
    | exact h _ _ _ (Step.uset _ _ _ hst) (fun h0 => by rw [hb h0]) hng
  | case4 | case5 | case6 | case7 =>
    intro hrc R post
    unfold GoPre
    rw [S.go]
    vcgen with finish
  | case12 | case13 | case14 | case15 | case16 =>
    intro hrc; exact nomatch hrc.root
  | case1 fv bn ty info' ys hc k ih =>
    intro hrc R post
    have := ih hrc.2 R
    clear ih
    unfold GoPre at this ⊢
    rw [S.go]
    vcgen
    all_goals first | assumption | skip
    all_goals
      first
      | (
          rename_i h _ _ _ _ s' hst hb hng
          simp only [Code.updateCont!]
          exact h _ _ _ (Step.let _ hst) (fun h0 => by rw [hb h0]) hng
        )
      | (
          rename_i h _ _ _ _ _ s' hst hb hng
          simp only [Code.updateCont!]
          exact h _ _ _ (Step.let _ hst) (fun h0 => by rw [hb h0]) hng
        )
      | (
          rename_i h _ _ _ s' hst hb hng
          simp only [Code.updateCont!]
          exact h _ _ _ (Step.let _ hst) (fun h0 => by rw [hb h0]) hng
        )
      | (
          have hcond := ‹(_ && !_) = true›
          simp only [Bool.and_eq_true] at hcond
          have hmay := ‹_ = true → SameLayout info info'› hcond.1
          exact ‹∀ c' b s', Step false R W _ c' _ _ → (b = false → _)
              → s'.ngen = _ → post (c', b) _ _ s'›
            _ _ _
            ⟨
              .reuse _ w info info' ys hw rfl hmay (Code.RRCore.refl k hrc.2),
              ⟨[], Fresh.refl _, [], by simp only [List.append_nil]; exact List.Perm.refl _⟩,
              fun A _ h => (⟨fun _ _ _ hv => (by cases hv), h.2⟩ : Code.ResetsRef A (.let _ k))
            ⟩
            (by simp) rfl
        )
  | case2 decl k ihv ihk =>
    intro hrc R post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := hrc.2
    have hv := ihv hrc'.1 R
    have hk := ihk hrc'.2 R
    clear ihv ihk
    unfold GoPre at hv hk ⊢
    rw [S.go]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    all_goals first | assumption | skip
    case vc1 =>
      rename_i h v' ch s₁ hst _ hng hch
      simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
      exact h _ _ _ (Step.jp f bn t (Params.BorrowEq.refl ps) hst (Step.refl hrc'.2 _))
        (by simp [hch]) hng
    case vc2 =>
      rename_i h v' ch s₁ hst hb hng hch k' ch' s₂ hst' hb' hng'
      simp only [Code.updateCont!]
      rw [hng] at hst'
      exact h _ _ _ (Step.jp f bn t (Params.BorrowEq.refl ps) (Step.refl hrc'.1 _) hst')
        (fun h0 => by rw [hb' h0])
        (hng'.trans hng)
  | case3 cs ih =>
    intro hrc R post
    rcases cs with ⟨tn, rt, d, alts⟩
    let P := fun (a : Alt .impure) (p : Alt .impure × Bool) (g g' : NameGenerator) =>
      AltStep false R W d a p.1 g g' ∧ g' = g ∧ (p.2 = false → p.1 = a)
    unfold GoPre
    rw [S.go]
    refine Triple.bind _ _
      (fun ys r c s' =>
        Chain P alts.toList ys.toList s'.ngen s'.ngen
          ∧ ∀ c' b s'',
            Step false R W (.cases ⟨tn, rt, d, alts⟩) c' s'.ngen s'.ngen
              → (b = false → c' = .cases ⟨tn, rt, d, alts⟩) → s''.ngen = s'.ngen
              → post (c', b) r c s'')
      (Triple.of_pre (Array.mapM_chainR _ _ (·.ngen) P _ _) fun _ _ _ h => ⟨?elem, ?pre⟩) ?rest
    case pre =>
      intro ys s' hch
      have hng := (chain_pairs hch).2.1
      rw [hng] at hch ⊢
      exact ⟨hch, h⟩
    case rest =>
      intro ys
      vcgen
      rename_i hch h
      obtain ⟨hc, -, hb⟩ := chain_pairs hch
      simp only [Code.updateAlts!, Cases.updateAlts, Array.fst_unzip,
        Array.snd_unzip]
      refine h _ _ _ (Step.cases (by simpa using hc)) (fun h0 => ?_) rfl
      have := hb (by simpa using h0)
      congr 2
      rcases alts with ⟨alts⟩
      rcases ys with ⟨ys⟩
      simpa using this
    case elem =>
      intro a ha post'
      have hrca := (Code.noRC_cases _).1 hrc a ha
      have iha := ih a ha hrca
      clear ih
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt i k _ | default k =>
        first | have := iha (R.add d i) | have := iha R
        unfold GoPre at this
        simp only [Alt.getCode] at this ⊢
        vcgen
        all_goals first | assumption | skip
        rename_i h k' b s' hst hb hng
        refine h _ _ ?_
        dsimp only [P]
        refine ⟨?_, hng, fun h0 => by simp [Alt.updateCode, hb h0]⟩
        simpa [Alt.updateCode, AltStep, hng] using hst

/-- The precondition of a code transformation step: the result is a `Step allowRec` from the input. -/
def SPre
    (allowRec : Bool) (R : Resettable) (W : Tokens) (c : Code .impure)
    (post : Code .impure → RAssn) : RAssn :=
  fun r ctx s => ∀ c' s', Step allowRec R W c c' s.ngen s'.ngen → post c' r ctx s'

theorem S_spec
    (R : Resettable) (W : Tokens) (x : FVarId) (info : CtorInfo) (hx : R x info) (hi : info.isRef)
    (c : Code .impure) (hrc : Code.NoRC c) (post : Code .impure → RAssn)
    : ⦃SPre false R W c post⦄ S x info c ⦃post; fun _ => True⦄ := by
  have hgo := fun w => S_go_spec (W.add w info) info w (Or.inl ⟨rfl, rfl⟩) c hrc R
  unfold GoPre at hgo
  unfold SPre
  rw [S]
  vcgen
  all_goals first | assumption | skip
  · grind [Step.reset]
  · rename_i h s₁ hst hb hng hch
    have hc := hb (by simpa using hch)
    subst hc
    exact h _ _ ⟨
      Code.RRCore.refl _ hrc,
      ⟨[], by rw [hng]; exact Fresh.nil (NGLe.next _), [], by simp⟩,
      fun _ _ h => h
    ⟩

/-! ## `D` -/

@[spec]
theorem classifyUse_spec
    (instr : CodeDecl .impure) (x : FVarId)
    {post : UseClassification → RAssn} {epost : Exception → Prop}
    : ⦃fun r c s => ∀ u, post u r c s⦄ classifyUse instr x ⦃post; epost⦄ := by
  unfold classifyUse
  split
  iterate 2
    · vcgen [getImpureSignature?] invariants
        · fun _ _ _ r c s => ∀ u, post u r c s
      all_goals simp_all
  all_goals
    vcgen
    all_goals rename_i hp _; exact hp _

theorem sset_dependsOn
    {x y z : FVarId} {i o : Nat} {ty : Expr} (h : (CodeDecl.sset y i o z ty).dependsOn {x} = true)
    : x = y ∨ x = z := by
  simp only [CodeDecl.dependsOn, contains_singleton, Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp Eq.symm Eq.symm

theorem uset_dependsOn {x y z : FVarId} {i : Nat} (h : (CodeDecl.uset y i z).dependsOn {x} = true)
    : x = y ∨ x = z := by
  simp only [CodeDecl.dependsOn, contains_singleton, Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp Eq.symm Eq.symm

theorem S_spec'
    (R : Resettable) (W : Tokens) (x : FVarId) (info : CtorInfo) (hx : R x info) (hi : info.isRef)
    (c : Code .impure) (post : Code .impure → RAssn)
    : ⦃fun r ctx s => Code.NoRC c ∧ SPre false R W c post r ctx s⦄
      S x info c
      ⦃post; fun _ => True⦄ :=
  ⟨fun r ctx s h => (S_spec R W x info hx hi c h.1 post).le_wp r ctx s h.2⟩

def DGoPre (R : Resettable) (W : Tokens) (c : Code .impure) (post : Code .impure × Bool → RAssn)
    : RAssn := fun r ctx s =>
  ∀ c' b s', Step false R W c c' s.ngen s'.ngen → post (c', b) r ctx s'

theorem D_spec (W : Tokens) (x : FVarId) (info : CtorInfo) (hi : info.isRef)
    : ∀ c : Code .impure,
      Code.NoRC c
        → ∀ R : Resettable,
          R x info → ∀ post, ⦃SPre false R W c post⦄ D x info c ⦃post; fun _ => True⦄ := by
  apply D.induct x
    (motive1 := fun c =>
      Code.NoRC c
        → ∀ R : Resettable,
          R x info → ∀ post, ⦃DGoPre R W c post⦄ D.go x info c ⦃post; fun _ => True⦄)
  case case20 =>
    intro c ih hrc R hx post
    have := ih hrc R hx
    clear ih
    have hs := S_spec' R W x info hx hi
    unfold DGoPre at this
    unfold SPre at hs ⊢
    rw [D]
    vcgen
    all_goals first | assumption | skip
    · rename_i h s₁ hst _; exact h _ _ hst
    · rename_i hst _; exact hst.1.noRC_right
    · rename_i h s₁ hst _ c'' s₂ hst'; exact h _ _ (hst.trans (.inl rfl) hst')
  case case11 | case12 | case13 | case14 =>
    intros
    rename_i hrc R hx post
    unfold DGoPre
    rw [D.go]
    vcgen
    rename_i h _
    exact h _ _ _ (Step.refl hrc _)
  case case3 | case5 | case7 | case9 =>
    intros
    rename_i hcu hrc R hx post
    unfold DGoPre
    rw [D.go]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcu)]
    vcgen with finish
  case case4 | case6 | case8 | case10 =>
    intros
    rename_i hcu ih hrc R hx post
    have := ih hrc.2 R hx
    clear ih
    have hs := S_spec' R W x info hx hi
    unfold DGoPre at this ⊢
    unfold SPre at hs
    rw [D.go]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcu)]
    vcgen
    all_goals first | assumption | skip
    all_goals
      first
      | exact ‹Step false R W _ _ _ _›.1.noRC_right
      | (
          refine ‹∀ (c' : Code .impure) (b : Bool) (s' : CompilerM.State),
              Step false R W _ c' _ s'.ngen → post (c', b) _ _ s'› _ _ _ ?_
          simp only [Code.updateCont!]
          first | apply Step.let | apply Step.letValues | apply Step.sset | apply Step.uset
          first | assumption | exact Step.trans (.inl rfl) ‹_› ‹_›
        )
  case case2 =>
    intro decl k ihk ihv hrc R hx post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := hrc.2
    have hv := ihv hrc'.1 R hx
    have hk := ihk hrc'.2 R hx
    clear ihv ihk
    unfold DGoPre at hv hk ⊢
    rw [D.go]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    all_goals first | assumption | skip
    rename_i h k' found s₁ hstk b' _ s₂ hstb
    simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
    exact h _ _ _ (Step.jp' f bn t (Params.BorrowEq.refl ps) hstk hstb)
  case case1 =>
    intro cs ih hrc R hx post
    rcases cs with ⟨tn, rt, d, alts⟩
    have hm
        : ∀ post' : Array (Alt .impure) → RAssn,
          ⦃fun r c s =>
            ∀ ys s', Chain (AltStep false R W d) alts.toList ys.toList s.ngen s'.ngen
              → post' ys r c s'⦄
          (Cases.mk tn rt d alts).alts.mapMonoM (·.mapCodeM (D x info))
          ⦃post'; fun _ => True⦄ := by
      intro post'
      rw [Array.mapMonoM_eq_mapM]
      refine ⟨fun r c s h =>
        (Array.mapM_chainR _ _ (·.ngen) (AltStep false R W d) _ post').le_wp r c s ⟨?_, h⟩⟩
      intro a ha post''
      have hrca := (Code.noRC_cases _).1 hrc a ha
      have iha := ih a ha hrca
      rw [Alt.mapCodeM_eq]
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt i k _ | default k =>
        first | have := iha (R.add d i) (Or.inr hx) | have := iha R hx
        unfold SPre at this
        simp only [Alt.getCode] at this ⊢
        vcgen
        all_goals first | assumption | skip
        rename_i h k' s' hst
        exact h _ _ (by
          simpa [Alt.updateCode, AltStep] using hst)
    clear ih
    unfold DGoPre
    rw [D.go]
    vcgen
    all_goals first | assumption | skip
    · rename_i h _ _ s' hch
      simp only [Code.updateAlts!, Cases.updateAlts]
      exact h _ _ _ (Step.cases hch)
    · rename_i h _ _; exact h _ _ _ (Step.refl hrc _)
  case case15 | case16 | case17 | case18 | case19 =>
    intros; rename_i hrc _ _ _; exact nomatch hrc.root

theorem D_spec''
    (W : Tokens) (R : Resettable) (x : FVarId) (info : CtorInfo) (c : Code .impure)
    (post : Code .impure → RAssn)
    : ⦃fun r ctx s =>
      (R x info ∧ info.isRef ∧ Code.NoRC c) ∧ SPre false R W c post r ctx s⦄
      D x info c
      ⦃post; fun _ => True⦄ :=
  ⟨fun r ctx s h => (D_spec W x info h.1.2.1 c h.1.2.2 R h.1.1 post).le_wp r ctx s h.2⟩

/-! ## `Code.insertResetReuse` -/

/--
`SameIfReconstruct c c'`: `c.insertResetReuse` only turns a `cases` alternative into `.return`,
so whenever its output is `.return` or has the `IsReconstructGo` shape, the input was identical.
-/
def SameIfReconstruct (c c' : Code .impure) : Prop :=
  (∀ r, c' = .return r → c = .return r) ∧
  (∀ d info n acc, IsReconstructGo d info n acc c' → c = c')

theorem SameIfReconstruct.refl (c : Code .impure) : SameIfReconstruct c c :=
  ⟨fun _ h => h, fun _ _ _ _ _ => rfl⟩

theorem SameIfReconstruct.let (decl : LetDecl .impure) {k k' : Code .impure}
    (h : SameIfReconstruct k k') : SameIfReconstruct (.let decl k) (.let decl k') := by
  refine ⟨(fun _ he => by cases he), fun d info n acc hgo => ?_⟩
  cases n with
  | zero =>
    cases k' with
    | «return» r => rw [h.1 r rfl]
    | _ => exact hgo.elim
  | succ n =>
    rw [h.2 d info n (acc ++ [decl.fvarId]) hgo.2]

private theorem array_mapM_chainR_rd
    {ρ σ α β : Type} (f : α → ReaderT ρ CompilerM β)
    (E : Exception → Prop) (π : CompilerM.State → σ) (P : ρ → α → β → σ → σ → Prop)
    (xs : Array α) (post : Array β → ρ → CompilerM.Assn)
    : ⦃fun r c s =>
      (∀ x ∈ xs, ∀ post : β → ρ → CompilerM.Assn,
          ⦃fun r c s => ∀ y s', P r x y (π s) (π s') → post y r c s'⦄ f x ⦃post; E⦄)
        ∧ ∀ ys s', Chain (P r) xs.toList ys.toList (π s) (π s') → post ys r c s'⦄
      xs.mapM f
      ⦃post; E⦄ := by
  refine ⟨fun r c s ⟨hf, hp⟩ => ?_⟩
  have h :=
    Array.mapM_pp (m := ReaderT ρ CompilerM) (Rd := ρ × CompilerM.Context × Unit)
      (St := CompilerM.State) f E
      (fun _ _ _ => True)
      (fun _ _ _ => True)
      (fun x rd s y s' => P rd.1 x y (π s) (π s'))
      (fun l rd s ys s' => Chain (P rd.1) l ys (π s) (π s'))
      (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ h h' => ⟨_, h, h'⟩)
      xs
      (fun x hx post' => by
        refine ⟨fun r' c' s' h'' => (hf x hx post').le_wp r' c' s' ?_⟩
        unfold_pp at h''
        exact h'')
      post
  have h'' := h.le_wp r c s
  unfold_pp at h''
  exact h'' hp

theorem SameIfReconstruct.of_non_let_ret {c c' : Code .impure}
    (h1 : ∀ r, c' ≠ .return r) (h2 : ∀ d k, c' ≠ .let d k)
    : SameIfReconstruct c c' := by
  refine ⟨fun r he => absurd he (h1 r), fun d info n acc hgo => ?_⟩
  cases n <;> cases c'
  all_goals first | exact absurd rfl (h2 _ _) | exact hgo.elim

theorem insertResetReuse_spec (W : Tokens)
    : ∀ c : Code .impure,
      Code.NoRC c
        → ∀ (R : Resettable) post,
          ⦃fun r ctx s =>
            ∀ c' s', Step (!r.relaxedReuse) R W c c' s.ngen s'.ngen
              → SameIfReconstruct c c' → post c' r ctx s'⦄
          c.insertResetReuse
          ⦃post; fun _ => True⦄ := by
  intro c
  induction c using Code.insertResetReuse.induct with
  | case4 decl k ih =>
    intro hrc R post
    have := ih hrc.2 R
    clear ih
    rw [Code.insertResetReuse]
    vcgen
    rename_i h k' s' hst hsame
    simp only [Code.updateCont!]
    exact h _ _ (Step.let decl hst) (hsame.let decl)
  | case3 _ _ _ k ih | case5 _ _ _ k _ ih | case6 _ _ _ _ _ k _ ih =>
    intro hrc R post
    have := ih hrc.2 R
    clear ih
    rw [Code.insertResetReuse]
    vcgen
    rename_i h k' s' hst _
    simp only [Code.updateCont!]
    first
    | exact h _ _ (Step.letValues _ _ _ hst)
        (SameIfReconstruct.of_non_let_ret (fun _ h => by cases h) (fun _ _ h => by cases h))
    | exact h _ _ (Step.uset _ _ _ hst)
        (SameIfReconstruct.of_non_let_ret (fun _ h => by cases h) (fun _ _ h => by cases h))
    | exact h _ _ (Step.sset _ _ _ _ _ hst)
        (SameIfReconstruct.of_non_let_ret (fun _ h => by cases h) (fun _ _ h => by cases h))
  | case7 | case8 | case9 | case10 =>
    intros
    rename_i hrc R post
    rw [Code.insertResetReuse]
    vcgen
    rename_i h
    exact h _ _ (Step.refl hrc _) (SameIfReconstruct.refl _)
  | case11 | case12 | case13 | case14 | case15 =>
    intros; rename_i hrc _ _; exact nomatch hrc.root
  | case2 decl k ihv ihk =>
    intro hrc R post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := hrc.2
    have hv := ihv hrc'.1 R
    have hk := ihk hrc'.2 R
    clear ihv ihk
    rw [Code.insertResetReuse]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    all_goals first | assumption | skip
    rename_i h s₁ hstb _ s₂ hstk _
    simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
    exact h _ _ (Step.jp f bn t (Params.BorrowEq.refl ps) hstb hstk)
      (SameIfReconstruct.of_non_let_ret (fun _ h => by cases h) (fun _ _ h => by cases h))
  | case1 cs ih =>
    intro hrc R post
    rcases cs with ⟨tn, rt, d, alts⟩
    rw [Code.insertResetReuse]
    have hstep : ∀ (alreadyFound borrowed : Bool),
        ∀ a ∈ alts, ∀ post' : Alt .impure → RAssn,
          ⦃fun r c s =>
            ∀ y s', AltStep (!r.relaxedReuse) R W d a y s.ngen s'.ngen → post' y r c s'⦄
          (do
            let alt ← a.mapCodeM (·.insertResetReuse)
            match alt with
            | .ctorAlt info k =>
              if !(← read).relaxedReuse && reconstructsDiscr d info k then
                eraseCode k
                return alt.updateCode (.return d)
              if info.isScalar || alreadyFound || borrowed then
                return alt
              else
                return alt.updateCode (← D d info k)
            | .default .. => return alt : ReuseM (Alt .impure))
          ⦃post'; fun _ => True⦄ := fun alreadyFound borrowed a ha post' => by
      have hrca := (Code.noRC_cases _).1 hrc a ha
      have iha := ih a ha hrca
      clear ih
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt i k _ | default k =>
        first
        | (have := iha (Resettable.add R d i); have hD := D_spec'' W (Resettable.add R d i))
        | (have := iha R; have hD := D_spec'' W R)
        clear iha
        unfold SPre at hD
        rw [Alt.mapCodeM_eq]
        simp only [Alt.getCode] at this ⊢
        vcgen
        all_goals first | assumption | skip
        all_goals
          first
          | (
              exfalso
              have heq := ‹Alt.updateCode _ _ = _›
              simp [Alt.updateCode] at heq
              done
            )
          | skip
        all_goals
          try
            (
              have heq := ‹Alt.updateCode _ _ = _›
              simp only [Alt.updateCode, Alt.ctorAlt.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
            )
        all_goals
          first
          | exact Or.inl ⟨rfl, rfl⟩
          | (simp_all [CtorInfo.isScalar]; done)
          | exact ‹Step _ _ W _ _ _ _›.1.noRC_right
          | (
              have hcond := ‹(!_ && reconstructsDiscr d _ _) = true›
              simp only [Bool.and_eq_true] at hcond
              have hrec := reconstructsDiscr_sound hcond.2
              have heq := (‹SameIfReconstruct _ _›).2 d _ i.size [] hrec.2.2.2
              subst heq
              obtain ⟨_, ⟨_, hf, _⟩, _⟩ := ‹Step _ _ W _ _ _ _›
              refine ‹∀ (y : Alt .impure) (s' : CompilerM.State),
                  AltStep _ R W d _ y _ s'.ngen → post' y _ _ s'› _ _ ?_
              simp only [Alt.updateCode, AltStep]
              rw [hcond.1]
              exact ⟨trivial, Step.reconstruct (Or.inl ⟨rfl, rfl⟩) hrec (Fresh.ngle hf)⟩
            )
          | (
              refine ‹∀ (y : Alt .impure) (s' : CompilerM.State),
                  AltStep _ R W d _ y _ s'.ngen → post' y _ _ s'› _ _ ?_
              simp only [Alt.updateCode, AltStep]
              first
              | (
                  have htr := Step.trans (.inr rfl) ‹Step (!_) _ W _ _ _ _› ‹Step false _ W _ _ _ _›
                  simp only [Bool.or_false] at htr
                  exact ⟨trivial, htr⟩
                )
              | exact ⟨trivial, ‹_›⟩
              | assumption
            )
    clear ih
    refine ⟨fun r c s h => ?_⟩
    simp only [Cases.alts, Cases.discr, ReaderT.wp_apply_eq, MonadReader.read, readThe,
      MonadReaderOf.read, ReaderT.read, MonadWithReader.withReader, MonadWithReaderOf.withReader,
      ReaderT.run, withTheReader, Bind.bind, Pure.pure, ReaderT.bind, ReaderT.pure,
      StateT.wp_apply_eq, Except.wp_apply_eq, StateT.run, StateT.bind, StateT.pure,
      Except.bind, Except.pure]
    split
    · trivial
    · rename_i v heq
      have hm := (array_mapM_chainR_rd (α := Alt .impure) (β := Alt .impure) _ (fun _ => True)
        (·.ngen) (fun r' => AltStep (!r'.relaxedReuse) R W d) alts
        (fun alts' _ c' s' => post ((Code.cases ⟨tn, rt, d, alts⟩).updateAlts! alts') r c' s')).le_wp
        { r with alreadyFound := r.alreadyFound.insert d } c s
        ⟨hstep (r.alreadyFound.contains d) (r.ownedness.getD d .bot == .borrow),
          fun alts' s' hch => by
            simp only [Code.updateAlts!, Cases.updateAlts]
            exact h _ _ (Step.cases hch)
              (SameIfReconstruct.of_non_let_ret (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
      simp only [ReaderT.wp_apply_eq, StateT.wp_apply_eq, Except.wp_apply_eq,
        ReaderT.run, StateT.run, Bind.bind, Pure.pure] at hm
      have hmap_eq : ∀ (f₁ f₂ : Alt .impure → ReuseM (Alt .impure)),
          (∀ a, f₁ a = f₂ a) →
          Array.mapM f₁ alts
            { alreadyFound := r.alreadyFound.insert d, relaxedReuse := r.relaxedReuse,
              ownedness := r.ownedness } c s =
          Array.mapM f₂ alts
            { alreadyFound := r.alreadyFound.insert d, relaxedReuse := r.relaxedReuse,
              ownedness := r.ownedness } c s := fun f₁ f₂ hf => by rw [funext hf]
      exact Eq.ndrec
        (motive := fun x =>
          pushExcept (fun y => post ((Code.cases ⟨tn, rt, d, alts⟩).updateAlts! y.fst) r c y.snd)
            (fun _ => True) x)
        hm
        ((hmap_eq _ _ fun a =>
          congrArg (ReaderT.bind (a.mapCodeM fun x => x.insertResetReuse)) (funext fun alt => by
            cases alt with
            | ctorAlt _ _ _ | default _ => rfl
            | alt _ _ _ hh => nomatch hh)).trans heq)

/-! ## `collectResets` and `Decl.insertResetReuseCore` -/

abbrev CAssn := Lean.PersistentHashSet FVarId → CompilerM.Context → CompilerM.State → Prop

@[spec]
theorem panic_collect_spec
    {α : Type} [Inhabited α]
    (m d : String) (l c : Nat) (msg : String)
    {post : α → CAssn} {epost : Exception → Prop}
    : ⦃fun _ _ _ => False⦄
      (panicWithPosWithDecl m d l c msg : StateT (Lean.PersistentHashSet FVarId) CompilerM α)
      ⦃post; epost⦄ :=
  ⟨fun _ _ _ h => h.elim⟩

mutual

theorem Code.ResetsIn.mono {P Q : FVarId → Prop} (h : ∀ y, P y → Q y)
    : ∀ c : Code .impure, Code.ResetsIn P c → Code.ResetsIn Q c
  | .let _ k, hr => ⟨fun n y hh hv => h y (hr.1 n y hh hv), Code.ResetsIn.mono h k hr.2⟩
  | .jp ⟨_, _, _, _, b⟩ k, hr => ⟨Code.ResetsIn.mono h b hr.1, Code.ResetsIn.mono h k hr.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hr => Alts.ResetsIn.mono h alts hr
  | .oset _ _ _ k _, hr
  | .uset _ _ _ k _, hr
  | .sset _ _ _ _ _ k _, hr
  | .setTag _ _ k _, hr
  | .inc _ _ _ _ k _, hr
  | .dec _ _ _ _ _ k _, hr
  | .del _ k _, hr
  | .letValues _ _ _ k _, hr =>
    Code.ResetsIn.mono h k hr
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.ResetsIn.mono {P Q : FVarId → Prop} (h : ∀ y, P y → Q y)
    : ∀ alts : List (Alt .impure), Alts.ResetsIn P alts → Alts.ResetsIn Q alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, hr
  | .default k :: alts, hr
  | .alt _ _ k _ :: alts, hr =>
    ⟨Code.ResetsIn.mono h k hr.1, Alts.ResetsIn.mono h alts hr.2⟩

end

theorem Alts.resetsIn_iff (P : FVarId → Prop) (alts : List (Alt .impure))
    : Alts.ResetsIn P alts ↔ ∀ a ∈ alts, Code.ResetsIn P a.getCode := by
  induction alts with
  | nil => simp [Alts.ResetsIn]
  | cons a as ih => cases a <;> simp [Alts.ResetsIn, ih, Alt.getCode]

/--
`st'` is `st` extended by exactly the reset targets of `c`: it contains `st`, every reset target
of `c`, and no other variable.
-/
def CollectRel (c : Code .impure) (st st' : PersistentHashSet FVarId) : Prop :=
  (∀ y, st.contains y = true → st'.contains y = true)
    ∧ Code.ResetsIn (fun y => st'.contains y = true) c
    ∧ ∀ P, Code.ResetsIn P c → ∀ y, st'.contains y = true → st.contains y = true ∨ P y

theorem collect_forM_dead
    (xs : List (Alt .impure))
    (f : Alt .impure → StateT (Lean.PersistentHashSet FVarId) CompilerM PUnit)
    (hf : ∀ b ∈ xs, ∀ post : PUnit → CAssn,
      ⦃fun st ctx s => ∀ st', CollectRel b.getCode st st' → post () st' ctx s⦄ f b ⦃post⦄)
    : ∀ post : PUnit → CAssn,
      ⦃fun st ctx s =>
        ∀ st',
          (∀ y, st.contains y = true → st'.contains y = true)
            → (∀ a ∈ xs, Code.ResetsIn (fun y => st'.contains y = true) a.getCode)
            → (∀ P,
              (∀ a ∈ xs, Code.ResetsIn P a.getCode)
                → ∀ y, st'.contains y = true → st.contains y = true ∨ P y)
            → post () st' ctx s⦄
      xs.forM f
      ⦃post⦄ := by
  induction xs with
  | nil =>
    intro post
    simp only [List.forM]
    vcgen
    rename_i st _ _ h
    exact h st (fun _ h => h) (by simp) fun _ _ _ h => .inl h
  | cons a l ih =>
    intro post
    have ha := hf a (by simp)
    have hl := ih (fun b hb => hf b (by simp [hb]))
    clear ih hf
    simp only [List.forM]
    vcgen
    rename_i st _ _ h st₁ hr st₂ hm hrs hc
    refine h st₂ (fun y hy => hm y (hr.1 y hy)) ?_ ?_
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Code.ResetsIn.mono (fun y hy => hm y hy) _ hr.2.1
      · exact hrs b hb
    · intro P hP y hy
      rcases hc P (fun b hb => hP b (by simp [hb])) y hy with hy | hy
      · exact hr.2.2 P (hP a (by simp)) y hy
      · exact .inr hy

/-- `collectResets c` adds exactly the reset targets of `c` to its state set. -/
theorem collectResets_dead
    : ∀ c : Code .impure,
      Code.NoRC c
        → ∀ post : Unit → CAssn,
          ⦃fun st ctx s => ∀ st', CollectRel c st st' → post () st' ctx s⦄
          Decl.insertResetReuseCore.collectResets c
          ⦃post⦄ := by
  intro c
  induction c using Decl.insertResetReuseCore.collectResets.induct with
  | case1 decl k n var hv ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [Decl.insertResetReuseCore.collectResets]
    simp only [hv]
    vcgen
    rename_i st _ _ h st' hrel
    obtain ⟨hm, hr, hc⟩ := hrel
    have hins : ∀ y, (st.insert var).contains y = (y == var || st.contains y) :=
      PersistentHashSet.contains_insert_fvarId st var
    refine h st' ⟨fun y hy => hm y (by simp [hins, hy]), ⟨fun n' y _ hv' => ?_, hr⟩, ?_⟩
    · rw [hv] at hv'; cases hv'; exact hm var (by simp [hins])
    · intro P hP y hy
      rcases hc P hP.2 y hy with hy | hy
      · rw [hins] at hy
        simp only [Bool.or_eq_true, beq_iff_eq] at hy
        rcases hy with rfl | hy
        · exact .inr (hP.1 n y (by simp) hv)
        · exact .inl hy
      · exact .inr hy
  | case2 decl k hne ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [Decl.insertResetReuseCore.collectResets]
    vcgen
    · rename_i hv _ _; exact absurd hv (hne _ _)
    · rename_i st _ _ h _ _ _ st' hrel
      obtain ⟨hm, hr, hc⟩ := hrel
      exact h st' ⟨hm, ⟨fun n y _ hv => absurd hv (hne n y), hr⟩, fun P hP => hc P hP.2⟩
  | case3 _ _ _ k ih | case4 _ _ _ k _ ih | case5 _ _ _ _ _ k _ ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [Decl.insertResetReuseCore.collectResets]
    vcgen
    rename_i st _ _ h st' hrel
    obtain ⟨hm, hr, hc⟩ := hrel
    exact h st' ⟨hm, hr, hc⟩
  | case6 decl k ihv ihk =>
    intro hrc post
    have hv := ihv ((Code.noRC_jp _ _).1 hrc).1
    have hk := ihk ((Code.noRC_jp _ _).1 hrc).2
    clear ihv ihk
    rcases decl with ⟨j, bn, ps, t, b⟩
    rw [Decl.insertResetReuseCore.collectResets]
    vcgen
    rename_i st _ _ h st₁ h₁ st₂ h₂
    obtain ⟨hm₁, hr₁, hc₁⟩ := h₁
    obtain ⟨hm₂, hr₂, hc₂⟩ := h₂
    refine h st₂ ⟨
      fun y hy => hm₂ y (hm₁ y hy),
      ⟨Code.ResetsIn.mono (fun y hy => hm₂ y hy) _ hr₁, hr₂⟩,
      fun P hP y hy => ?_
    ⟩
    rcases hc₂ P hP.2 y hy with hy | hy
    · exact hc₁ P hP.1 y hy
    · exact .inr hy
  | case7 cs ih =>
    intro hrc post
    rw [Decl.insertResetReuseCore.collectResets]
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    simp only [Cases.alts]
    rw [List.forM_toArray' alts _ rfl]
    refine ⟨fun st ctx s h =>
      (collect_forM_dead alts _ (fun a ha => ?_) post).le_wp st ctx s fun st' hm hr hc =>
        h st' ⟨hm, (Alts.resetsIn_iff _ _).2 hr, fun P hP => hc P ((Alts.resetsIn_iff _ _).1 hP)⟩⟩
    have ha' : a ∈ (Cases.mk tn rt d ⟨alts⟩).alts := by simpa [Cases.alts] using ha
    exact ih a ha' ((Code.noRC_cases _).1 hrc a ha')
  | case8 | case9 | case10 | case11 =>
    intros
    rw [Decl.insertResetReuseCore.collectResets]
    vcgen
    rename_i st _ _ h
    exact h st ⟨fun _ h => h, trivial, fun _ _ _ h => .inl h⟩
  | case12 | case13 | case14 | case15 | case16 => intros; rename_i hrc _; exact nomatch hrc.root

/-- Corollary of `collectResets_dead`: `collectResets` terminates without modifying `CompilerM` state. -/
theorem collectResets_spec (c : Code .impure) (hrc : Code.NoRC c) (post : Unit → CAssn)
    : ⦃fun _ ctx s => ∀ st', post () st' ctx s⦄ Decl.insertResetReuseCore.collectResets c ⦃post⦄ :=
  ⟨fun st ctx s h => (collectResets_dead c hrc post).le_wp st ctx s fun st' _ => h st'⟩

/-- The relation of declaration bodies established by the steps of the pass. -/
def DVal (allowRec : Bool) (g g' : NameGenerator) : DeclValue .impure → DeclValue .impure → Prop
  | .code c, .code c' => Step allowRec (fun _ _ => False) (fun _ _ => False) c c' g g'
  | .extern e, .extern e' => e' = e
  | _, _ => False

/-- The relation of declarations established by the steps of the pass. -/
def DStep (allowRec : Bool) (d d' : Decl .impure) (g g' : NameGenerator) : Prop :=
  d' = { d with params := d'.params, value := d'.value } ∧ Params.BorrowEq d.params d'.params
    ∧ NGLe g g' ∧ DVal allowRec g g' d.value d'.value

/-- The body of `decl` satisfies the static requirements of the transformation. -/
def BodyOk (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.NoRC c
  | .extern .. => True

theorem DStep.of_code
    {allowRec : Bool} {d : Decl .impure} {c c' : Code .impure} {g g' : NameGenerator}
    (hv : d.value = .code c) (hst : Step allowRec (fun _ _ => False) (fun _ _ => False) c c' g g')
    : DStep allowRec d { d with value := .code c' } g g' := by
  refine ⟨rfl, Params.BorrowEq.refl _, ?_, ?_⟩
  · obtain ⟨_, ⟨ts, hf, _⟩, _⟩ := hst; exact Fresh.ngle hf
  · simp only [hv, DVal]; exact hst

theorem DStep.of_extern
    {allowRec : Bool} {d : Decl .impure} {e : ExternAttrData} {g : NameGenerator}
    (hv : d.value = .extern e)
    : DStep allowRec d { d with value := .extern e } g g := by
  refine ⟨rfl, Params.BorrowEq.refl _, NGLe.refl g, ?_⟩
  simp only [hv, DVal]

theorem core_spec (decl : Decl .impure) (hb : BodyOk decl) (post : Decl .impure → RAssn)
    : ⦃fun r ctx s => ∀ d' s', DStep (!r.relaxedReuse) decl d' s.ngen s'.ngen → post d' r ctx s'⦄
      decl.insertResetReuseCore
      ⦃post; fun _ => True⦄ := by
  unfold Decl.insertResetReuseCore BodyOk at *
  rcases hv : decl.value with c | e
  · rw [hv] at hb
    have hc := insertResetReuse_spec (fun _ _ => False) c hb (fun _ _ => False)
    have hcol
        : ∀ post : Unit × Lean.PersistentHashSet FVarId → CompilerM.Assn,
          ⦃fun ctx s => ∀ p, post p ctx s⦄
          (Decl.insertResetReuseCore.collectResets c ∅ : CompilerM _)
          ⦃post⦄ := fun post =>
      ⟨fun ctx s h =>
        (StateTCompilerM.run_triple _ ∅ (collectResets_spec c hb (fun u st => post (u, st)))).le_wp
          ctx s (fun st' => h _)⟩
    rw [DeclValue.mapCodeM_code]
    vcgen [Spec.withReader_ReaderT]
    all_goals first | assumption | skip
    all_goals
      exact ‹∀ (d' : Decl .impure) (s' : CompilerM.State),
        DStep _ _ d' _ s'.ngen → post d' _ _ s'› _ _ (DStep.of_code hv ‹_›)
  · rw [DeclValue.mapCodeM_extern]
    vcgen
    rename_i h
    exact h _ _ (DStep.of_extern hv)

/-! ## `Decl.applyOwnedness` -/

def ParamStep (p p' : Param .impure) (g g' : NameGenerator) : Prop := Param.BorrowEq p p' ∧ g' = g

theorem Chain.paramStep
    : ∀ {ps ps' : List (Param .impure)} {g g' : NameGenerator},
      Chain ParamStep ps ps' g g' → AlphaEqv.ListRel Param.BorrowEq ps ps' ∧ g' = g
  | [], [], _, _, h => ⟨trivial, h⟩
  | _ :: _, _ :: _, _, _, ⟨_, ⟨hp, rfl⟩, h⟩ => by
    obtain ⟨hr, rfl⟩ := Chain.paramStep h
    exact ⟨⟨hp, hr⟩, rfl⟩
  | [], _ :: _, _, _, h
  | _ :: _, [], _, _, h =>
    h.elim

private theorem updateParams_spec
    (values : Std.HashMap FVarId Ownedness) (ps : Array (Param .impure))
    (post : Array (Param .impure) → CompilerM.Assn)
    : ⦃fun c s => ∀ ps' s', Params.BorrowEq ps ps' → s'.ngen = s.ngen → post ps' c s'⦄
      Decl.applyOwnedness.updateParams values ps
      ⦃post⦄ := by
  unfold Decl.applyOwnedness.updateParams
  have hstep : ∀ p ∈ ps, ∀ post' : Param .impure → CompilerM.Assn,
      ⦃fun c s => ∀ y s', ParamStep p y s.ngen s'.ngen → post' y c s'⦄
      (match values[p.fvarId]!.toBorrow with
      | none => pure p
      | some borrow => p.updateBorrow borrow : CompilerM (Param .impure))
      ⦃post'⦄ := fun p _ post' => by
    split
    · vcgen
      rename_i h
      exact h _ _ ⟨rfl, rfl⟩
    · vcgen
      · rename_i h _; exact h _ _ ⟨by cases p; rfl, rfl⟩
      · rename_i h _; exact h _ _ ⟨rfl, rfl⟩
  exact ⟨fun c s h =>
    (Array.mapM_chainC (α := Param .impure) (β := Param .impure)
      (fun p =>
        match values[p.fvarId]!.toBorrow with
        | none => pure p
        | some borrow => p.updateBorrow borrow)
      ⊥ (·.ngen) ParamStep ps post).le_wp c s
      ⟨hstep, fun ps' s' hch => let ⟨hr, hng⟩ := Chain.paramStep hch; h ps' s' hr hng⟩⟩

private theorem Chain.eq_ngen {α β : Type} {P : α → β → NameGenerator → NameGenerator → Prop}
    : ∀ {l₁ : List α} {l₂ : List β} {g g' : NameGenerator},
      Chain (fun a b g₁ g₂ => P a b g₁ g₂ ∧ g₂ = g₁) l₁ l₂ g g' → Chain P l₁ l₂ g g' ∧ g' = g
  | [], [], _, _, h => ⟨h, h⟩
  | _ :: _, _ :: _, _, _, ⟨_, ⟨ha, rfl⟩, hr⟩ =>
    let ⟨hc, hg⟩ := Chain.eq_ngen hr; ⟨⟨_, ha, hc⟩, hg⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => h.elim

private theorem goCode_spec (values : Std.HashMap FVarId Ownedness)
    : ∀ c : Code .impure,
      Code.NoRC c
        → ∀ post : Code .impure → CompilerM.Assn,
          ⦃fun ctx s =>
            ∀ c' s',
              Step false (fun _ _ => False) (fun _ _ => False) c c' s.ngen s.ngen
                → s'.ngen = s.ngen → post c' ctx s'⦄
          Decl.applyOwnedness.goCode values c
          ⦃post⦄ := by
  intro c
  induction c using Decl.applyOwnedness.goCode.induct with
  | case3 _ _ _ k ih | case4 decl k ih | case5 _ _ _ k _ ih | case6 _ _ _ _ _ k _ ih =>
    intro hrc post
    have := ih hrc.2
    clear ih
    rw [Decl.applyOwnedness.goCode]
    vcgen with finish
  | case7 | case8 | case9 | case10 =>
    intros
    rw [Decl.applyOwnedness.goCode]
    vcgen with finish
  | case11 | case12 | case13 | case14 | case15 =>
    intros; rename_i hrc _; exact nomatch hrc.root
  | case1 decl k ihv ihk =>
    intro hrc post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := hrc.2
    have hv := ihv hrc'.1
    have hk := ihk hrc'.2
    have hps := updateParams_spec values ps
    clear ihv ihk
    rw [Decl.applyOwnedness.goCode]
    simp only [FunDecl.value, FunDecl.params, FunDecl.type]
    vcgen
    all_goals first | assumption | skip
    rename_i h s₁ hps' hng₁ _ s₂ hstb hng₂ _ s₃ hstk hng₃
    rw [hng₁] at hstb hng₂
    rw [hng₂] at hstk hng₃
    simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
    exact h _ _ (Step.jp f bn t hps' hstb hstk) hng₃
  | case2 cs ih =>
    intro hrc post
    rcases cs with ⟨tn, rt, d, alts⟩
    rw [Decl.applyOwnedness.goCode, Array.mapMonoM_eq_mapM]
    have hstep : ∀ a ∈ alts, ∀ post' : Alt .impure → CompilerM.Assn,
        ⦃fun c s => ∀ y s',
          (AltStep false (fun _ _ => False) (fun _ _ => False) d a y s.ngen s'.ngen
            ∧ s'.ngen = s.ngen)
            → post' y c s'⦄
        (a.mapCodeM (Decl.applyOwnedness.goCode values))
        ⦃post'⦄ := fun a ha post' => by
      have hrca := (Code.noRC_cases _).1 hrc a ha
      have iha := ih a ha hrca
      clear ih
      rw [Alt.mapCodeM_eq]
      cases a with
      | ctorAlt | default =>
        simp only [Alt.getCode] at iha ⊢
        vcgen
        all_goals first | assumption | skip
        rename_i h k' s' hst hng
        refine h _ _ ⟨?_, hng⟩
        simp only [Alt.updateCode, AltStep, hng]
        first
        | exact ⟨trivial, hst.mono (fun _ _ h => h.elim) (Le.refl _)⟩
        | exact hst
      | alt _ _ _ h => nomatch h
    clear ih
    have hm : ∀ post' : Array (Alt .impure) → CompilerM.Assn,
        ⦃fun c s => ∀ ys s',
          Chain (fun a b g g' =>
              AltStep false (fun _ _ => False) (fun _ _ => False) d a b g g' ∧ g' = g)
            alts.toList ys.toList s.ngen s'.ngen → post' ys c s'⦄
        alts.mapM (·.mapCodeM (Decl.applyOwnedness.goCode values))
        ⦃post'⦄ := fun post' =>
      ⟨fun c s h => (Array.mapM_chainC (·.mapCodeM (Decl.applyOwnedness.goCode values))
        ⊥ (·.ngen)
        (fun a b g g' =>
          AltStep false (fun _ _ => False) (fun _ _ => False) d a b g g' ∧ g' = g)
        alts post').le_wp c s ⟨hstep, h⟩⟩
    simp only [Cases.alts]
    vcgen [hm]
    rename_i h alts' s' hch
    obtain ⟨hch', hng⟩ := Chain.eq_ngen hch
    simp only [Code.updateAlts!, Cases.updateAlts]
    exact h _ _ (Step.cases (hng ▸ hch')) hng

theorem applyOwnedness_spec
    (decl : Decl .impure)
    (values : Std.HashMap FVarId Ownedness) (hb : BodyOk decl)
    (post : Decl .impure → CompilerM.Assn)
    : ⦃fun c s => ∀ d' s', DStep false decl d' s.ngen s'.ngen → post d' c s'⦄
      decl.applyOwnedness values
      ⦃post⦄ := by
  unfold Decl.applyOwnedness BodyOk at *
  rcases hv : decl.value with c | e
  · rw [hv] at hb
    have hps := updateParams_spec values decl.params
    have hc := goCode_spec values c hb
    vcgen
    rename_i h s₁ hps' hng₁ s₂ hst hng₂
    have hng : s₂.ngen = _ := hng₂.trans hng₁
    refine h _ _ ⟨rfl, hps', hng ▸ NGLe.refl _, ?_⟩
    simp only [hv, DVal]; rw [hng, ← hng₁]; exact hst
  · vcgen
    rename_i h
    exact h _ _ ⟨rfl, Params.BorrowEq.refl _, NGLe.refl _, by simp only [hv, DVal]⟩

/-! ## Declarations -/

theorem DVal.trans {b₁ b₂ : Bool} (hb : b₁ = false ∨ b₂ = false) {g₁ g₂ g₃ : NameGenerator}
    : ∀ {v₁ v₂ v₃ : DeclValue .impure},
      DVal b₁ g₁ g₂ v₁ v₂ → DVal b₂ g₂ g₃ v₂ v₃ → DVal (b₁ || b₂) g₁ g₃ v₁ v₃
  | .code _, .code _, .code _, h₁, h₂ => Step.trans hb h₁ h₂
  | .extern _, .extern _, .extern _, h₁, h₂ => Eq.trans h₂ h₁
  | .code _, .extern _, _, h, _
  | .extern _, .code _, _, h, _ =>
    h.elim
  | .code _, .code _, .extern _, _, h
  | .extern _, .extern _, .code _, _, h =>
    h.elim

theorem DStep.trans
    {b₁ b₂ : Bool} (hb : b₁ = false ∨ b₂ = false)
    {d₁ d₂ d₃ : Decl .impure} {g₁ g₂ g₃ : NameGenerator}
    (h₁ : DStep b₁ d₁ d₂ g₁ g₂) (h₂ : DStep b₂ d₂ d₃ g₂ g₃)
    : DStep (b₁ || b₂) d₁ d₃ g₁ g₃ := by
  obtain ⟨he₁, hp₁, hg₁, hv₁⟩ := h₁
  obtain ⟨he₂, hp₂, hg₂, hv₂⟩ := h₂
  refine ⟨?_, hp₁.trans hp₂, hg₁.trans hg₂, hv₁.trans hb hv₂⟩
  rw [he₂, he₁]

theorem BodyOk.of_dval
    {allowRec : Bool}
    : ∀ {v v' : DeclValue .impure} {g g' : NameGenerator},
      (match v with
          | .code c => Code.NoRC c
          | .extern .. => True)
        → DVal allowRec g g' v v'
        → (match v' with
          | .code c => Code.NoRC c
          | .extern .. => True)
  | .code _, .code _, _, _, _, hst => hst.1.noRC_right
  | .extern _, .extern _, _, _, _, _ => trivial
  | .code _, .extern _, _, _, _, h
  | .extern _, .code _, _, _, _, h =>
    h.elim

theorem BodyOk.of_dstep
    {allowRec : Bool} {d d' : Decl .impure} {g g' : NameGenerator}
    (hb : BodyOk d) (h : DStep allowRec d d' g g')
    : BodyOk d' :=
  BodyOk.of_dval hb h.2.2.2

theorem paramIds_eq_of_borrowEq {d d' : Decl .impure} (h : Params.BorrowEq d.params d'.params)
    : Decl.paramIds d' = Decl.paramIds d :=
  h.fvarIds

theorem dval_rr {g g' : NameGenerator}
    : ∀ {v v' : DeclValue .impure}, DVal true g g' v v' → DeclValue.RR v v'
  | .code _, .code _, h => h.1
  | .extern _, .extern _, h => h
  | .code _, .extern _, h
  | .extern _, .code _, h =>
    h.elim

theorem dval_unique {allowRec : Bool} {g g' : NameGenerator} {ps : List FVarId}
    : ∀ {v v' : DeclValue .impure},
      DVal allowRec g g' v v'
        → (match v with
          | .code c => (ps ++ Code.binders c).Nodup
          | .extern .. => ps.Nodup)
        → (∀ x
            ∈ ps ++ (match v with
              | .code c => Code.binders c
              | .extern .. => []),
          ∀ i,
            g.idx ≤ i → x ≠ ⟨.num g.namePrefix i⟩)
        → (match v' with
          | .code c => (ps ++ Code.binders c).Nodup
          | .extern .. => ps.Nodup)
  | .code c, .code c', hst, hu, hng => by
    obtain ⟨-, ⟨ts, hf, dr, hperm⟩, -⟩ := hst
    have hnd : (ps ++ Code.binders c ++ ts).Nodup := by
      rw [List.nodup_append]
      refine ⟨hu, hf.2.2.1, ?_⟩
      intro x hx y hy hxy
      subst hxy
      obtain ⟨i, hi, -, rfl⟩ := hf.2.2.2 x hy
      exact hng _ hx i hi rfl
    have hnd' : ((ps ++ Code.binders c') ++ dr).Nodup := by
      have hp : ((ps ++ Code.binders c') ++ dr).Perm (ps ++ Code.binders c ++ ts) := by
        rw [List.append_assoc, List.append_assoc]
        exact hperm.append_left ps
      exact hp.nodup_iff.2 hnd
    exact (List.nodup_append.1 hnd').1
  | .extern _, .extern _, _, hu, _ =>
    hu
  | .code _, .extern _, h, _, _
  | .extern _, .code _, h, _, _ =>
    h.elim

/-- The relation established by the steps implies `Rel`, given unique binders and fresh names. -/
theorem rel_of_dstep
    {d d' : Decl .impure} {g g' : NameGenerator}
    (hwf : Decl.WF d) (hng : NGenFresh g d) (h : DStep true d d' g g')
    : Rel d d' := by
  obtain ⟨he, hp, -, hv⟩ := h
  refine ⟨he, hp, dval_rr hv, ?_⟩
  have hu := hwf.uniqueBinders
  unfold Decl.UniqueBinders at hu ⊢
  unfold NGenFresh Decl.vars at hng
  rw [paramIds_eq_of_borrowEq hp]
  exact dval_unique hv hu hng

theorem DStep.refl {allowRec : Bool} {d : Decl .impure} (hb : BodyOk d) (g : NameGenerator)
    : DStep allowRec d d g g := by
  refine ⟨rfl, Params.BorrowEq.refl _, NGLe.refl g, ?_⟩
  unfold BodyOk at hb
  unfold DVal
  split at hb
  · rename_i hv; simp only [hv]; exact Step.refl hb g
  · rename_i hv; simp only [hv]

theorem decl_spec
    (decl : Decl .impure) (hb : BodyOk decl) (hpre : Decl.PreRC decl)
    (post : Decl .impure → CompilerM.Assn)
    : ⦃fun c s => ∀ d' s', DStep true decl d' s.ngen s'.ngen → post d' c s'⦄
      LCNF.Decl.insertResetReuse decl
      ⦃post; fun _ => True⦄ := by
  have happ := fun values post => applyOwnedness_spec decl values hb post
  have hcore
      : ∀ (d : Decl .impure) (ctx : Context) (post : Decl .impure → CompilerM.Assn),
        ⦃fun c s =>
          BodyOk d ∧ ∀ d' s', DStep (!ctx.relaxedReuse) d d' s.ngen s'.ngen → post d' c s'⦄
        (Decl.insertResetReuseCore d ctx : CompilerM _)
        ⦃post; fun _ => True⦄ := fun d ctx post =>
    ⟨fun c s h => (readerT_run_triple _ ctx (core_spec d h.1 fun d' _ => post d')).le_wp c s h.2⟩
  unfold LCNF.Decl.insertResetReuse
  vcgen
  all_goals first | assumption | skip
  · rename_i h₁; exact hb.of_dstep h₁
  · rename_i h₁ _ h₂; exact (hb.of_dstep h₁).of_dstep h₂
  · rename_i h _ _ _ h₁ _ h₂ _ _ h₃
    have h₁₂ := h₁.trans (.inl rfl) h₂
    have h₁₂₃ := h₁₂.trans (.inr rfl) h₃
    exact h _ _ h₁₂₃
  · rename_i h _; exact h _ _ (DStep.refl hb _)

theorem BodyOk.of_pre {d : Decl .impure} (hpre : Decl.PreRC d) : BodyOk d := by
  have := Decl.preRC_iff.1 hpre
  grind [BodyOk]

/-! ## The specifications -/

theorem Code.resetsRef_of_letValuesNoMemory {A : Resettable}
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ResetsRef A c
  | .let decl k, h => ⟨
    fun _ _ _ hv => by have : LetValue.NoMemory decl.value := h.1; rw [hv] at this; exact this.elim,
    Code.resetsRef_of_letValuesNoMemory h.2
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.resetsRef_of_letValuesNoMemory (c := b) h.2.1, Code.resetsRef_of_letValuesNoMemory h.2.2⟩
  | .cases cs, h => by
    refine (Code.resetsRef_cases cs).2 fun a ha => ?_
    have hp := (Code.letValuesNoMemory_cases cs).1 h a ha
    have ih := fun A => Code.resetsRef_of_letValuesNoMemory (A := A) hp
    cases a with
    | ctorAlt => exact ih _
    | default => exact ih _
    | alt _ _ _ h => nomatch h
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.resetsRef_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial
termination_by c => sizeOf c

theorem resetsRef_of_dstep
    {allowRec : Bool} {d d' : Decl .impure} {g g' : NameGenerator}
    (hpre : Decl.PreRC d) (h : DStep allowRec d d' g g')
    : Decl.ResetsRef d' := by
  obtain ⟨-, -, -, hv⟩ := h
  rw [Decl.preRC_iff] at hpre
  unfold Decl.ResetsRef
  rcases hv₁ : d.value with c | e <;> rcases hv₂ : d'.value with c' | e' <;> rw [hv₁, hv₂] at hv
    <;> simp only [DVal] at hv
  · rw [hv₁] at hpre
    exact hv.2.2 _ (Le.refl _) (Code.resetsRef_of_letValuesNoMemory hpre.2)
  all_goals first | exact hv.elim | trivial

/-- `Rel`, together with `Decl.ResetsRef`. -/
def RelR (d d' : Decl .impure) : Prop :=
  Rel d d' ∧ Decl.ResetsRef d'

theorem pass_list_spec (g₀ : NameGenerator)
    : ∀ ds : List (Decl .impure),
      (∀ d ∈ ds, Decl.WF d ∧ Decl.PreRC d ∧ NGenFresh g₀ d)
        → ∀ post : List (Decl .impure) → CompilerM.Assn,
          ⦃fun c s =>
            NGLe g₀ s.ngen
              ∧ ∀ ds' s', AlphaEqv.ListRel RelR ds ds' → NGLe g₀ s'.ngen → post ds' c s'⦄
          ds.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.insertResetReuse decl)
          ⦃post; fun _ => True⦄
  | [], _, post => by
    rw [List.mapM_nil]
    vcgen with finish
  | d :: ds, hds, post => by
    obtain ⟨hwf, hpre, hng⟩ := hds d (by simp)
    have hd := fun post => decl_spec d (BodyOk.of_pre hpre) hpre post
    have hrest := pass_list_spec g₀ ds (fun d' hd' => hds d' (by simp [hd']))
    rw [List.mapM_cons]
    vcgen
    all_goals first | assumption | skip
    · rename_i hg _ _ _ h₁; exact hg.trans h₁.2.2.1
    · rename_i hg h _ _ h₁ _ _ hr hg'
      exact h _ _
        ⟨⟨rel_of_dstep hwf (NGenFresh.mono hng hg) h₁, resetsRef_of_dstep hpre h₁⟩, hr⟩
        hg'

theorem pass_array_spec
    (g₀ : NameGenerator) (decls : Array (Decl .impure))
    (hds : ∀ d ∈ decls, Decl.WF d ∧ Decl.PreRC d ∧ NGenFresh g₀ d)
    (post : Array (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      NGLe g₀ s.ngen ∧ ∀ ds' s', AlphaEqv.ListRel RelR decls.toList ds'.toList → post ds' c s'⦄
      decls.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.insertResetReuse decl)
      ⦃post; fun _ => True⦄ := by
  have :=
    pass_list_spec g₀ decls.toList
      (fun d hd => hds d (Array.mem_toList_iff.1 hd))
      (fun ds => post ds.toArray)
  rw [Array.mapM_eq_mapM_toList]
  vcgen with finish

/--
A successful run of `insertResetReuse` relates each well-formed pre-RC input declaration to its
output by `RelR`.
-/
theorem passSpecR
    (decls : Array (Decl .impure)) (hwf : Decls.WF decls) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    : ⦃fun _ s => ∀ decl ∈ decls, Pre decl s⦄
      insertResetReuse.run decls
      ⦃fun r _ _ => AlphaEqv.ListRel RelR decls.toList r.toList; fun _ => True⦄ := by
  unfold LCNF.insertResetReuse
  rw [Pass.mkPerDeclaration_run]
  refine ⟨fun c s h => ?_⟩
  refine (pass_array_spec s.ngen decls
      (fun d hd => ?_)
      (fun r _ _ => AlphaEqv.ListRel RelR decls.toList r.toList)).le_wp c s
    ⟨NGLe.refl _, fun _ _ hr => hr⟩
  exact ⟨hwf.decls d hd, hpre d hd, h d hd⟩

/-- A successful run of `insertResetReuse` relates each well-formed pre-RC input declaration to its output. -/
theorem passSpec : PassSpec := fun decls hwf hpre =>
  CompilerM.Triple.mono_post (passSpecR decls hwf hpre) fun _ _ _ h =>
    AlphaEqv.ListRel.imp (fun _ _ h => h.1) h

/-- A successful run of `insertResetReuse` on well-formed pre-RC input relates its input to its output by `Rel`. -/
theorem resetReuse_run_rel
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : insertResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.PreRC decl) (hs : ∀ decl ∈ decls, Pre decl s)
    : AlphaEqv.ListRel Rel decls.toList decls'.toList := by
  have := CompilerM.triple_iff.1 (passSpec decls hwf hpre) ctx s hs
  rw [h] at this
  exact this

end Lean.Compiler.LCNF.ResetReuseSpec
