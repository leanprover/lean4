module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ForM
public import Lean.Compiler.LCNF.Types
import Std.Data.HashMap.Lemmas
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.HashMap
import all Verif.VerifiedLcnfImpure.Passes.UnboxResults
import all Verif.VerifiedLcnfImpure.Base.FVarUtil
import all Lean.Compiler.LCNF.Basic

/-!
Specification of `UnboxResults.candidates`: on pre-unbox hygienic code, `candidates` leaves the
compiler state unchanged and returns a `Candidates` map satisfying `CandidatesOk`.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem UnboxResults ImpureType

private theorem resultLayout_eq_of_beq {a b : ResultLayout} (h : (a == b) = true) : a = b := by
  rcases a with ⟨c₁, n₁⟩; rcases b with ⟨c₂, n₂⟩
  have : (c₁ == c₂ && n₁ == n₂) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  rw [this.1, this.2]

private theorem option_resultLayout_eq_of_bne_false {a b : Option ResultLayout}
    (h : ¬ (a != b) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · simp [bne] at h
  · simp [bne] at h
  · rename_i x y
    simp only [bne, Bool.not_eq_true'] at h
    have hxy : (x == y) = true := by
      cases h' : (x == y)
      · exact absurd (by show (instBEqOption.beq (some x) (some y)) = false; exact h') h
      · rfl
    exact congrArg some (resultLayout_eq_of_beq hxy)

private theorem alts_preUnbox_mem {as : List (Alt .impure)} (h : Alts.PreUnbox as)
    {a : Alt .impure} (ha : a ∈ as) : Code.PreUnbox a.getCode := by
  induction as with
  | nil => cases ha
  | cons b bs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a with | ctorAlt _ _ _ | default _ => exact h.1 | alt _ _ _ hh => nomatch hh
    · cases b with | ctorAlt _ _ _ | default _ => exact ih h.2 ha' | alt _ _ _ hh => nomatch hh

private theorem stateT_bind_apply
    {σ α β : Type} (x : StateT σ CompilerM α) (f : α → StateT σ CompilerM β)
    (m : σ) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (x >>= f) m ctx st =
        match x m ctx st with
        | .ok ((a, m₁), st₁) => f a m₁ ctx st₁
        | .error e => .error e := by
  simp only [Bind.bind, StateT.bind, ReaderT.bind, Except.bind]
  cases x m ctx st <;> rfl

private theorem stateT_pure_apply
    {σ α : Type} (a : α) (m : σ) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (pure a : StateT σ CompilerM α) m ctx st = .ok ((a, m), st) := rfl

private theorem stateT_modify_apply
    {σ : Type} (f : σ → σ) (m : σ) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (modify f : StateT σ CompilerM PUnit) m ctx st = .ok ((⟨⟩, f m), st) := rfl

private theorem stateT_get_apply
    {σ : Type} (m : σ) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (get : StateT σ CompilerM σ) m ctx st = .ok ((m, m), st) := rfl

private theorem stateT_lift_apply
    {σ α : Type} (x : CompilerM α) (m : σ) (ctx : CompilerM.Context) (st : CompilerM.State)
    : (MonadLiftT.monadLift x : StateT σ CompilerM α) m ctx st =
        match x ctx st with
        | .ok (a, st₁) => .ok ((a, m), st₁)
        | .error e => .error e := by
  simp only [MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, Bind.bind,
    ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases x ctx st <;> rfl

theorem forM_arg_escape_spec
    (args : Array (Arg .impure)) (st₀ : CompilerM.State) (m₀ : Candidates)
    : ⦃fun m _ st => m = m₀ ∧ st = st₀⦄
      args.forM (Arg.forFVarM candidates.escape)
      ⦃fun _ m _ st =>
        st = st₀
          ∧ (∀ x, .fvar x ∈ args → m[x]? = none)
          ∧ (∀ (x : FVarId) (rl : ResultLayout), m[x]? = some rl → m₀[x]? = some rl)⦄ := by
  rcases args with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  induction l generalizing m₀ with
  | nil =>
    rw [StateTCompilerM.triple_iff]
    rintro m ctx st ⟨rfl, rfl⟩
    exact ⟨rfl, by simp, fun _ _ h => h⟩
  | cons a l ih =>
    rw [StateTCompilerM.triple_iff]
    rintro m ctx st ⟨rfl, rfl⟩
    rw [List.forM, stateT_bind_apply]
    cases a with
    | fvar y =>
      rw [Arg.forFVarM, candidates.escape, stateT_modify_apply]
      dsimp only
      have hrest := StateTCompilerM.triple_iff.1 (ih (m.erase y)) (m.erase y) ctx st ⟨rfl, rfl⟩
      cases hrun : List.forM l (Arg.forFVarM candidates.escape) (m.erase y) ctx st with
      | error e => rw [hrun] at hrest; exact hrest
      | ok res =>
        rcases res with ⟨⟨_, m'⟩, st'⟩
        rw [hrun] at hrest
        obtain ⟨rfl, hnone, hsub⟩ := hrest
        refine ⟨rfl, fun x hx => ?_, fun x rl hm => ?_⟩
        · simp only [List.mem_toArray, List.mem_cons] at hx
          rcases hx with he | hx
          · cases he
            cases hm' : m'[y]? with
            | none => rfl
            | some rl => have := hsub y rl hm'; simp at this
          · exact hnone x (by simpa using hx)
        · have := hsub x rl hm
          rw [Std.HashMap.getElem?_erase] at this
          split at this
          · cases this
          · exact this
    | erased =>
      rw [Arg.forFVarM, stateT_pure_apply]
      dsimp only
      have hrest := StateTCompilerM.triple_iff.1 (ih m) m ctx st ⟨rfl, rfl⟩
      cases hrun : List.forM l (Arg.forFVarM candidates.escape) m ctx st with
      | error e => rw [hrun] at hrest; exact hrest
      | ok res =>
        rcases res with ⟨⟨_, m'⟩, st'⟩
        rw [hrun] at hrest
        obtain ⟨rfl, hnone, hsub⟩ := hrest
        refine ⟨rfl, fun x hx => ?_, hsub⟩
        simp only [List.mem_toArray, List.mem_cons, reduceCtorEq, false_or] at hx
        exact hnone x (by simpa using hx)
    | type _ h => nomatch h

theorem letValue_forFVarM_escape_spec
    (v : LetValue .impure) (hv : LetValue.PreUnbox v) (st₀ : CompilerM.State) (m₀ : Candidates)
    : ⦃fun m _ st => m = m₀ ∧ st = st₀⦄
      LetValue.forFVarM candidates.escape v
      ⦃fun _ m _ st =>
        st = st₀
          ∧ (∀ x, LetValue.fv v x → m[x]? = none)
          ∧ (∀ (x : FVarId) (rl : ResultLayout), m[x]? = some rl → m₀[x]? = some rl)⦄ := by
  cases v with
  | lit _ | erased =>
    rw [StateTCompilerM.triple_iff]
    rintro m ctx st ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ h => h.elim, fun _ _ h => h⟩
  | oproj _ x _ | uproj _ x _ | sproj _ _ x _ =>
    rw [StateTCompilerM.triple_iff]
    rintro m ctx st ⟨rfl, rfl⟩
    rw [LetValue.forFVarM, candidates.escape, stateT_modify_apply]
    refine ⟨rfl, fun y hy => ?_, fun y rl hm => ?_⟩
    · simp only [LetValue.fv] at hy; subst hy; simp
    · rw [Std.HashMap.getElem?_erase] at hm
      split at hm
      · cases hm
      · exact hm
  | ctor _ args _ | fap _ args _ | pap _ args _ =>
    have := forM_arg_escape_spec args st₀ m₀
    unfold LetValue.forFVarM
    simpa [TraverseFVar.forFVarM, LetValue.fv] using this
  | fvar f args =>
    rw [StateTCompilerM.triple_iff]
    rintro m ctx st ⟨rfl, rfl⟩
    rw [LetValue.forFVarM, stateT_bind_apply, candidates.escape, stateT_modify_apply]
    dsimp only [TraverseFVar.forFVarM]
    have hrest := StateTCompilerM.triple_iff.1
      (forM_arg_escape_spec args st (m.erase f)) (m.erase f) ctx st ⟨rfl, rfl⟩
    cases hrun : (args.forM (Arg.forFVarM candidates.escape)) (m.erase f) ctx st with
    | error e => rw [hrun] at hrest; exact hrest
    | ok res =>
      rcases res with ⟨⟨_, m'⟩, st'⟩
      rw [hrun] at hrest
      obtain ⟨rfl, hnone, hsub⟩ := hrest
      refine ⟨rfl, fun x hx => ?_, fun x rl hm => ?_⟩
      · rcases hx with rfl | hx
        · cases hm' : m'[x]? with
          | none => rfl
          | some rl => have := hsub x rl hm'; simp at this
        · exact hnone x hx
      · have := hsub x rl hm
        rw [Std.HashMap.getElem?_erase] at this
        split at this
        · cases this
        · exact this
  | _ => cases hv

theorem forIn_alts_escape_spec
    (alts : Array (Alt .impure)) (d : FVarId) (layout : ResultLayout)
    (st₀ : CompilerM.State) (m₀ : Candidates) (hd : m₀[d]? = some layout)
    : ⦃fun m _ st => m = m₀ ∧ st = st₀⦄
      (for alt in alts do
        if let .ctorAlt i _ := alt then
          if layout.ctors[i.cidx]? != some i.name then candidates.escape d
        : StateT Candidates CompilerM PUnit)
      ⦃fun _ m _ st =>
        st = st₀
          ∧ (∀ (x : FVarId) (rl : ResultLayout), m[x]? = some rl → m₀[x]? = some rl)
          ∧ (∀ rl, m[d]? = some rl →
              ∀ info k h, Alt.ctorAlt info k h ∈ alts.toList →
                rl.ctors[info.cidx]? = some info.name)⦄ := by
  let step : Alt .impure → PUnit → StateT Candidates CompilerM (ForInStep PUnit) :=
    fun alt _ => do
      if let .ctorAlt i _ := alt then
        if layout.ctors[i.cidx]? != some i.name then candidates.escape d
      pure (.yield PUnit.unit)
  have hlist
      : ∀ (l : List (Alt .impure)) (m₁ : Candidates),
        (∀ rl, m₁[d]? = some rl → rl = layout) →
        ⦃fun m _ st => m = m₁ ∧ st = st₀⦄
          forIn l PUnit.unit step
          ⦃fun _ m _ st =>
            st = st₀
              ∧ (∀ (x : FVarId) (rl : ResultLayout), m[x]? = some rl → m₁[x]? = some rl)
              ∧ (∀ rl, m[d]? = some rl →
                  ∀ info k h, Alt.ctorAlt info k h ∈ l →
                    rl.ctors[info.cidx]? = some info.name)⦄ := by
    intro l
    induction l with
    | nil =>
      intro m₁ _
      rw [StateTCompilerM.triple_iff]
      rintro m ctx st ⟨rfl, rfl⟩
      exact ⟨rfl, fun _ _ h => h, fun _ _ _ _ _ h => by simp at h⟩
    | cons a l ih =>
      intro m₁ hmd₁
      rw [StateTCompilerM.triple_iff]
      rintro m ctx st ⟨rfl, rfl⟩
      rw [List.forIn_cons, stateT_bind_apply]
      have hstep_eq : step a PUnit.unit = (do
        if let .ctorAlt i _ := a then
          if layout.ctors[i.cidx]? != some i.name then candidates.escape d
        pure (.yield PUnit.unit)) := rfl
      rw [hstep_eq]
      cases a with
      | ctorAlt info k hh =>
        dsimp only
        by_cases hne : (layout.ctors[info.cidx]? != some info.name) = true
        · simp only [hne, ↓reduceIte]
          rw [stateT_bind_apply, candidates.escape, stateT_modify_apply]
          dsimp only
          rw [stateT_pure_apply]
          dsimp only
          have h2 := StateTCompilerM.triple_iff.1
            (ih (m.erase d) (fun rl h => by simp at h)) (m.erase d) ctx st ⟨rfl, rfl⟩
          cases hrun : forIn l PUnit.unit step (m.erase d) ctx st with
          | error e => rw [hrun] at h2; exact h2
          | ok res =>
            rcases res with ⟨⟨_, m₂⟩, st₂⟩
            rw [hrun] at h2
            obtain ⟨rfl, hsub, _⟩ := h2
            refine ⟨rfl, fun x rl hx => ?_, fun rl hmd₂ => ?_⟩
            · have := hsub x rl hx
              rw [Std.HashMap.getElem?_erase] at this
              split at this
              · cases this
              · exact this
            · have := hsub d rl hmd₂; simp at this
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [stateT_pure_apply]
          dsimp only
          have h2 := StateTCompilerM.triple_iff.1 (ih m hmd₁) m ctx st ⟨rfl, rfl⟩
          cases hrun : forIn l PUnit.unit step m ctx st with
          | error e => rw [hrun] at h2; exact h2
          | ok res =>
            rcases res with ⟨⟨_, m₂⟩, st₂⟩
            rw [hrun] at h2
            obtain ⟨rfl, hsub, hct⟩ := h2
            refine ⟨rfl, hsub, fun rl hmd₂ info' k' h' hmem => ?_⟩
            rcases List.mem_cons.1 hmem with heq | hmem
            · cases heq
              have hrl : rl = layout := hmd₁ rl (hsub d rl hmd₂)
              subst hrl
              simpa [bne_iff_ne] using hne
            · exact hct rl hmd₂ info' k' rfl hmem
      | default k =>
        dsimp only
        rw [stateT_pure_apply]
        dsimp only
        have h2 := StateTCompilerM.triple_iff.1 (ih m hmd₁) m ctx st ⟨rfl, rfl⟩
        cases hrun : forIn l PUnit.unit step m ctx st with
        | error e => rw [hrun] at h2; exact h2
        | ok res =>
          rcases res with ⟨⟨_, m₂⟩, st₂⟩
          rw [hrun] at h2
          obtain ⟨rfl, hsub, hct⟩ := h2
          refine ⟨rfl, hsub, fun rl hmd₂ info' k' h' hmem => ?_⟩
          rcases List.mem_cons.1 hmem with heq | hmem
          · cases heq
          · exact hct rl hmd₂ info' k' rfl hmem
      | alt _ _ _ hh => nomatch hh
  have h1 := hlist alts.toList m₀ (fun rl h => by rw [hd] at h; exact (Option.some.inj h).symm)
  rw [Array.forIn_toList] at h1
  show ⦃fun m _ st => m = m₀ ∧ st = st₀⦄
    (forIn alts PUnit.unit step >>= fun _ => pure ())
    ⦃fun _ m _ st =>
      st = st₀
        ∧ (∀ (x : FVarId) (rl : ResultLayout), m[x]? = some rl → m₀[x]? = some rl)
        ∧ (∀ rl, m[d]? = some rl →
            ∀ info k h, Alt.ctorAlt info k h ∈ alts.toList →
              rl.ctors[info.cidx]? = some info.name)⦄
  rw [StateTCompilerM.triple_iff]
  rintro m ctx st ⟨rfl, rfl⟩
  rw [stateT_bind_apply]
  have h2 := StateTCompilerM.triple_iff.1 h1 m ctx st ⟨rfl, rfl⟩
  cases hrun : forIn alts PUnit.unit step m ctx st with
  | error e => rw [hrun] at h2; exact h2
  | ok res =>
    rcases res with ⟨⟨_, m'⟩, st'⟩
    rw [hrun] at h2
    exact h2

/-- Postcondition of visiting `c` (and all its sub-codes) during `UnboxResults.candidates`. -/
def VisitPost
    (result? : Option ResultLayout) (st₀ : CompilerM.State) (m₀ : Candidates) (c : Code .impure)
    (m : Candidates) (st : CompilerM.State) : Prop :=
  st = st₀
    ∧ (∀ (x : FVarId) (rl : ResultLayout), m[x]? = some rl →
        (m₀[x]? = some rl ∧ x ∉ Code.binders c) ∨ Code.HasFapBind st₀.resultLayouts x rl c)
    ∧ ∀ m' : Candidates,
        (∀ (x : FVarId) (rl : ResultLayout),
          (Code.fv c x ∨ x ∈ Code.binders c) → m'[x]? = some rl → m[x]? = some rl)
          → Code.CallsUseOk result? m' c

def LetHeadUseOk (value : LetValue .impure) (m₁ : Candidates) : Prop :=
  match value with
  | .oproj i x _ => ∀ rl, m₁[x]? = some rl → i < rl.numObjs
  | v => ∀ x, LetValue.fv v x → m₁[x]? = none

theorem visit_let_head_spec
    (result? : Option ResultLayout) (st₀ : CompilerM.State) (m₀ : Candidates)
    (fvarId : FVarId) (binderName : Name) (type : Expr) (value : LetValue .impure) (k : Code .impure)
    (hpre : LetValue.PreUnbox value)
    (hnd : fvarId ∉ Code.binders k)
    (hfresh_f : m₀[fvarId]? = none)
    (hfresh_k : ∀ x ∈ Code.binders k, m₀[x]? = none)
    (hdisj_fv : ∀ x, LetValue.fv value x → x ≠ fvarId ∧ x ∉ Code.binders k)
    : ⦃fun m (_ : CompilerM.Context) st => m = m₀ ∧ st = st₀⦄
      candidates.visit result? (.let ⟨fvarId, binderName, type, value⟩ k)
      ⦃fun _ m₁ (_ : CompilerM.Context) st =>
        st = st₀
          ∧ (∀ x ∈ Code.binders k, m₁[x]? = none)
          ∧ (∀ (x : FVarId) (rl : ResultLayout), m₁[x]? = some rl →
              (m₀[x]? = some rl ∧ x ≠ fvarId)
                ∨ (x = fvarId ∧ ∃ f args h, value = .fap f args h ∧ args ≠ #[]
                    ∧ type.isObj = true ∧ st₀.resultLayouts[f]? = some rl))
          ∧ LetHeadUseOk value m₁⦄ := by
  rw [StateTCompilerM.triple_iff]
  rintro m ctx st ⟨rfl, rfl⟩
  cases value with
  | oproj i x hh =>
    unfold candidates.visit
    dsimp only
    rw [stateT_bind_apply, stateT_get_apply]
    dsimp only
    cases hmx : m[x]? with
    | none =>
      dsimp only
      rw [stateT_pure_apply]
      refine ⟨rfl, hfresh_k, fun y rl hy => .inl ⟨hy, fun h => by subst h; rw [hfresh_f] at hy; cases hy⟩, ?_⟩
      intro rl hrl; rw [hmx] at hrl; cases hrl
    | some layout =>
      dsimp only
      by_cases hi : i ≥ layout.numObjs
      · simp only [hi, ↓reduceIte, candidates.escape]
        rw [stateT_modify_apply]
        refine ⟨rfl, fun y hy => ?_, fun y rl hy => ?_, ?_⟩
        · rw [Std.HashMap.getElem?_erase]
          split
          · rfl
          · exact hfresh_k y hy
        · rw [Std.HashMap.getElem?_erase] at hy
          split at hy
          · cases hy
          · exact .inl ⟨hy, fun h => by subst h; rw [hfresh_f] at hy; cases hy⟩
        · intro rl hrl; simp at hrl
      · simp only [hi, ↓reduceIte]
        rw [stateT_pure_apply]
        refine ⟨rfl, hfresh_k, fun y rl hy => .inl ⟨hy, fun h => by subst h; rw [hfresh_f] at hy; cases hy⟩, ?_⟩
        intro rl hrl; rw [hmx] at hrl; cases hrl; omega
  | fap f args hh =>
    have hfv_spec := StateTCompilerM.triple_iff.1
      (letValue_forFVarM_escape_spec (.fap f args hh) hpre st m) m ctx st ⟨rfl, rfl⟩
    unfold candidates.visit
    dsimp only [TraverseFVar.forFVarM]
    rw [stateT_bind_apply]
    cases hrun : LetValue.forFVarM candidates.escape (.fap f args hh) m ctx st with
    | error e => rw [hrun] at hfv_spec; exact hfv_spec
    | ok res =>
      rcases res with ⟨⟨_, m₁⟩, st₁⟩
      rw [hrun] at hfv_spec
      obtain ⟨rfl, hfv, hsub⟩ := hfv_spec
      dsimp only
      by_cases hcond : (!args.isEmpty && type.isObj) = true
      · simp only [hcond, ↓reduceIte]
        rw [stateT_bind_apply]
        have hget : (liftM (getResultLayout? f) : StateT Candidates CompilerM (Option ResultLayout)) m₁ ctx st₁ =
            .ok ((st₁.resultLayouts[f]?, m₁), st₁) := rfl
        rw [hget]
        dsimp only
        cases hrl : st₁.resultLayouts[f]? with
        | none =>
          dsimp only
          rw [stateT_pure_apply]
          refine ⟨rfl, fun x hx => ?_, fun x rl hx => ?_, hfv⟩
          · cases hm' : m₁[x]? with
            | none => rfl
            | some rl => have := hsub x rl hm'; rw [hfresh_k x hx] at this; cases this
          · exact .inl ⟨hsub x rl hx, fun h => by subst h; have := hsub _ _ hx; rw [hfresh_f] at this; cases this⟩
        | some layout =>
          dsimp only
          rw [stateT_modify_apply]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          refine ⟨rfl, fun x hx => ?_, fun x rl hx => ?_, fun x hx => ?_⟩
          · rw [Std.HashMap.getElem?_insert_of_ne m₁ layout (fun (h : fvarId = x) => hnd (h ▸ hx))]
            cases hm' : m₁[x]? with
            | none => rfl
            | some rl => have := hsub x rl hm'; rw [hfresh_k x hx] at this; cases this
          · rw [Std.HashMap.getElem?_insert] at hx
            split at hx
            · next heq =>
                simp only [beq_iff_eq] at heq
                cases hx
                refine .inr ⟨heq.symm, f, args, by trivial, rfl, ?_, hcond.2, hrl⟩
                intro he; simp [he] at hcond
            · next hne =>
                simp only [beq_iff_eq] at hne
                exact .inl ⟨hsub x rl hx, Ne.symm hne⟩
          · rw [Std.HashMap.getElem?_insert_of_ne _ _ (Ne.symm (hdisj_fv x hx).1)]
            exact hfv x hx
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rw [stateT_pure_apply]
        refine ⟨rfl, fun x hx => ?_, fun x rl hx => ?_, hfv⟩
        · cases hm' : m₁[x]? with
          | none => rfl
          | some rl => have := hsub x rl hm'; rw [hfresh_k x hx] at this; cases this
        · exact .inl ⟨hsub x rl hx, fun h => by subst h; have := hsub _ _ hx; rw [hfresh_f] at this; cases this⟩
  | lit _ | erased | uproj _ _ _ | sproj _ _ _ _ | ctor _ _ _ | pap _ _ _ | fvar _ _ =>
    have hfv_spec := StateTCompilerM.triple_iff.1
      (letValue_forFVarM_escape_spec _ hpre st m) m ctx st ⟨rfl, rfl⟩
    unfold candidates.visit
    dsimp only [TraverseFVar.forFVarM]
    rw [stateT_bind_apply]
    cases hrun : LetValue.forFVarM candidates.escape _ m ctx st with
    | error e => rw [hrun] at hfv_spec; exact hfv_spec
    | ok res =>
      rcases res with ⟨⟨_, m₁⟩, st₁⟩
      rw [hrun] at hfv_spec
      obtain ⟨rfl, hfv, hsub⟩ := hfv_spec
      dsimp only
      rw [stateT_pure_apply]
      refine ⟨rfl, fun x hx => ?_, fun x rl hx => ?_, hfv⟩
      · cases hm' : m₁[x]? with
        | none => rfl
        | some rl => have := hsub x rl hm'; rw [hfresh_k x hx] at this; cases this
      · exact .inl ⟨hsub x rl hx, fun h => by subst h; have := hsub _ _ hx; rw [hfresh_f] at this; cases this⟩
  | _ => cases hpre

private theorem visit_spec_aux
    (result? : Option ResultLayout) (st₀ : CompilerM.State)
    : ∀ (c : Code .impure),
      Code.PreUnbox c → Code.Hygienic c →
      ∀ m₀ : Candidates, (∀ x ∈ Code.binders c, m₀[x]? = none) →
      ⦃fun m _ st => m = m₀ ∧ st = st₀⦄
        Code.forM.go (candidates.visit result?) c
        ⦃fun _ m _ st => VisitPost result? st₀ m₀ c m st⦄ := by
  intro c
  induction c using Code.forM.go.induct with
  | _ c ih =>
    intro hpre hhyg m₀ hfresh
    rw [Code.forM.go.eq_def]
    cases c with
    | «let» decl k =>
      dsimp only at ih ⊢
      rcases decl with ⟨fvarId, binderName, type, value⟩
      have hk_pre : Code.PreUnbox k := hpre.2
      have hk_hyg : Code.Hygienic k := hhyg.let_cont
      have hnd : fvarId ∉ Code.binders k ∧ (Code.binders k).Nodup :=
        List.nodup_cons.1 hhyg.1
      have hfresh_f : m₀[fvarId]? = none := hfresh fvarId List.mem_cons_self
      have hfresh_k : ∀ x ∈ Code.binders k, m₀[x]? = none :=
        fun x hx => hfresh x (List.mem_cons_of_mem _ hx)
      have hdisj_fv : ∀ x, LetValue.fv value x → x ≠ fvarId ∧ x ∉ Code.binders k := fun x hx => by
        have := hhyg.2 x (.inl (.inl hx))
        simp only [Code.binders, List.mem_cons, not_or] at this
        exact this
      have hvis := visit_let_head_spec result? st₀ m₀ fvarId binderName type value k
        hpre.1 hnd.1 hfresh_f hfresh_k hdisj_fv
      refine StateTCompilerM.triple_iff.2 fun m ctx st ⟨hm, hst⟩ => ?_
      have h1 := StateTCompilerM.triple_iff.1 hvis m ctx st ⟨hm, hst⟩
      rw [stateT_bind_apply]
      cases hrun1 : candidates.visit result? (.let ⟨fvarId, binderName, type, value⟩ k) m ctx st with
      | error e => rw [hrun1] at h1; exact h1
      | ok res1 =>
        rcases res1 with ⟨⟨_, m₁⟩, st₁⟩
        rw [hrun1] at h1
        obtain ⟨rfl, hfk₁, hsub₁, huse₁⟩ := h1
        dsimp only
        have h2 := StateTCompilerM.triple_iff.1 (ih hk_pre hk_hyg m₁ hfk₁) m₁ ctx st₁ ⟨rfl, rfl⟩
        cases hrun2 : Code.forM.go (candidates.visit result?) k m₁ ctx st₁ with
        | error e => rw [hrun2] at h2; exact h2
        | ok res2 =>
          rcases res2 with ⟨⟨_, m₂⟩, st₂⟩
          rw [hrun2] at h2
          obtain ⟨rfl, hsub₂, huse₂⟩ := h2
          refine ⟨rfl, fun x rl hx => ?_, fun m' hm' => ?_⟩
          · rcases hsub₂ x rl hx with ⟨hx₁, hnk⟩ | hfb
            · rcases hsub₁ x rl hx₁ with ⟨hx₀, hnf⟩ | ⟨rfl, f, args, hh, hv, hne, hobj, hrl⟩
              · exact .inl ⟨hx₀, by simp [Code.binders, hnf, hnk]⟩
              · exact .inr (.inl ⟨rfl, f, args, hh, hv, hne, hobj, hrl⟩)
            · exact .inr (.inr hfb)
          · refine ⟨?_, huse₂ m' fun x rl hx hmx => hm' x rl ?_ hmx⟩
            · cases value with
              | oproj i x hh =>
                intro rl hrl
                have hmx₂ : m₂[x]? = some rl := hm' x rl (.inl (.inl rfl)) hrl
                rcases hsub₂ x rl hmx₂ with ⟨hmx₁, -⟩ | hfb
                · exact huse₁ rl hmx₁
                · exact absurd hfb.mem_binders (hdisj_fv x rfl).2
              | _ =>
                intro x hx
                cases hmx' : m'[x]? with
                | none => rfl
                | some rl =>
                  have hmx₂ : m₂[x]? = some rl := hm' x rl (.inl (.inl hx)) hmx'
                  rcases hsub₂ x rl hmx₂ with ⟨hmx₁, -⟩ | hfb
                  · rw [huse₁ x hx] at hmx₁; cases hmx₁
                  · exact absurd hfb.mem_binders (hdisj_fv x hx).2
            · rcases hx with hfk | hbk
              · by_cases hxf : x = fvarId
                · exact .inr (hxf ▸ List.mem_cons_self)
                · exact .inl (.inr ⟨hxf, hfk⟩)
              · exact .inr (List.mem_cons_of_mem _ hbk)
    | jp decl k =>
      dsimp only at ih ⊢
      rcases decl with ⟨j, bn, ps, ty, b⟩
      dsimp only [FunDecl.value] at ih ⊢
      have hb_pre : Code.PreUnbox b := hpre.1
      have hk_pre : Code.PreUnbox k := hpre.2
      have hb_hyg : Code.Hygienic b := hhyg.jp_value
      have hk_hyg : Code.Hygienic k := hhyg.jp_cont
      have hnd := hhyg.1
      simp only [Code.binders] at hnd
      rw [List.nodup_append, List.nodup_append, List.nodup_cons] at hnd
      obtain ⟨⟨⟨-, -⟩, -, -⟩, -, hPBK⟩ := hnd
      have hfb : ∀ x ∈ Code.binders b, m₀[x]? = none := fun x hx =>
        hfresh x (List.mem_append_left _ (List.mem_append_right _ hx))
      have hfk : ∀ x ∈ Code.binders k, m₀[x]? = none := fun x hx =>
        hfresh x (List.mem_append_right _ hx)
      have hdisj_bk : ∀ x ∈ Code.binders b, x ∉ Code.binders k := fun x hxb hxk =>
        hPBK x (List.mem_append_right _ hxb) x hxk rfl
      have hdisj_fvb_k : ∀ x, Code.fv b x → x ∉ Code.binders k := fun x hfv hxk => by
        by_cases hp : x ∈ ps.toList.map (·.fvarId)
        · exact hPBK x (List.mem_append_left _ (List.mem_cons_of_mem _ hp)) x hxk rfl
        · exact hhyg.2 x (.inl (.inl ⟨hp, hfv⟩)) (List.mem_append_right _ hxk)
      refine StateTCompilerM.triple_iff.2 fun m ctx st ⟨hm, hst⟩ => ?_
      subst hm; subst hst
      rw [stateT_bind_apply]
      have hvisit_jp : candidates.visit result? (.jp ⟨j, bn, ps, ty, b⟩ k) m ctx st = .ok ((⟨⟩, m), st) := rfl
      rw [hvisit_jp]
      dsimp only
      rw [stateT_bind_apply]
      have h1 := StateTCompilerM.triple_iff.1 (ih.1 hb_pre hb_hyg m hfb) m ctx st ⟨rfl, rfl⟩
      cases hrun1 : Code.forM.go (candidates.visit result?) b m ctx st with
      | error e => rw [hrun1] at h1; exact h1
      | ok res1 =>
        rcases res1 with ⟨⟨_, m₁⟩, st₁⟩
        rw [hrun1] at h1
        obtain ⟨rfl, hsub₁, huse₁⟩ := h1
        dsimp only
        have hfk₁ : ∀ x ∈ Code.binders k, m₁[x]? = none := fun x hxk => by
          cases hmx : m₁[x]? with
          | none => rfl
          | some rl =>
            rcases hsub₁ x rl hmx with ⟨hmx₀, -⟩ | hfb'
            · rw [hfk x hxk] at hmx₀; cases hmx₀
            · exact absurd hxk (hdisj_bk x hfb'.mem_binders)
        have h2 := StateTCompilerM.triple_iff.1 (ih.2 hk_pre hk_hyg m₁ hfk₁) m₁ ctx st₁ ⟨rfl, rfl⟩
        cases hrun2 : Code.forM.go (candidates.visit result?) k m₁ ctx st₁ with
        | error e => rw [hrun2] at h2; exact h2
        | ok res2 =>
          rcases res2 with ⟨⟨_, m₂⟩, st₂⟩
          rw [hrun2] at h2
          obtain ⟨rfl, hsub₂, huse₂⟩ := h2
          refine ⟨rfl, fun x rl hx => ?_, fun m' hm' => ⟨?_, ?_⟩⟩
          · rcases hsub₂ x rl hx with ⟨hx₁, hnk⟩ | hfb'
            · rcases hsub₁ x rl hx₁ with ⟨hx₀, hnb⟩ | hfb''
              · refine .inl ⟨hx₀, fun hmem => ?_⟩
                simp only [Code.binders, List.mem_append, List.mem_cons] at hmem
                rcases hmem with ((rfl | hp) | hb) | hk
                · rw [hfresh _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))] at hx₀
                  cases hx₀
                · rw [hfresh _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hp)))] at hx₀
                  cases hx₀
                · exact hnb hb
                · exact hnk hk
              · exact .inr (.inl hfb'')
            · exact .inr (.inr hfb')
          · refine huse₁ m' fun x rl hx hmx => ?_
            have hnk : x ∉ Code.binders k := hx.elim (hdisj_fvb_k x) (hdisj_bk x)
            have hmx₂ : m₂[x]? = some rl := hm' x rl ?_ hmx
            · rcases hsub₂ x rl hmx₂ with ⟨hmx₁, -⟩ | hfb'
              · exact hmx₁
              · exact absurd hfb'.mem_binders hnk
            · rcases hx with hfv | hbb
              · by_cases hp : x ∈ ps.toList.map (·.fvarId)
                · exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hp)))
                · exact .inl (.inl ⟨hp, hfv⟩)
              · exact .inr (List.mem_append_left _ (List.mem_append_right _ hbb))
          · exact huse₂ m' fun x rl hx hmx =>
              hm' x rl (hx.imp .inr (List.mem_append_right _)) hmx
    | cases cs =>
      dsimp only at ih ⊢
      rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
      have hvis : ⦃fun m _ st => m = m₀ ∧ st = st₀⦄
          candidates.visit result? (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
          ⦃fun _ m₁ _ st =>
            st = st₀
              ∧ (∀ (x : FVarId) (rl : ResultLayout), m₁[x]? = some rl → m₀[x]? = some rl)
              ∧ (∀ rl, m₁[d]? = some rl →
                  ∀ info k h, Alt.ctorAlt info k h ∈ alts →
                    rl.ctors[info.cidx]? = some info.name)⦄ := by
        rw [StateTCompilerM.triple_iff]
        rintro m ctx st ⟨rfl, rfl⟩
        unfold candidates.visit
        dsimp only
        rw [stateT_bind_apply, stateT_get_apply]
        dsimp only
        dsimp only [Cases.discr, Cases.alts]
        cases hmd : m[d]? with
        | none =>
          dsimp only
          rw [stateT_pure_apply]
          refine ⟨rfl, fun _ _ h => h, fun rl hrl => by rw [hmd] at hrl; cases hrl⟩
        | some layout =>
          dsimp only
          exact StateTCompilerM.triple_iff.1 (forIn_alts_escape_spec ⟨alts⟩ d layout st m hmd) m ctx st ⟨rfl, rfl⟩
      have halts_spec
          : ∀ (as : List (Alt .impure)),
            Alts.PreUnbox as → (Alts.binders as).Nodup →
            (∀ a ∈ as, Code.Hygienic a.getCode) →
            (∀ a ∈ as, ∀ y, Code.fv a.getCode y → y ∉ Alts.binders as) →
            (∀ a ∈ as, ∀ m₁, (∀ x ∈ Code.binders a.getCode, m₁[x]? = none) →
              ⦃fun m _ st => m = m₁ ∧ st = st₀⦄
                Code.forM.go (candidates.visit result?) a.getCode
                ⦃fun _ m _ st => VisitPost result? st₀ m₁ a.getCode m st⦄) →
            ∀ m₁, (∀ x ∈ Alts.binders as, m₁[x]? = none) →
            ⦃fun m _ st => m = m₁ ∧ st = st₀⦄
              as.forM (fun alt => Code.forM.go (candidates.visit result?) alt.getCode)
              ⦃fun _ m _ st =>
                st = st₀
                  ∧ (∀ (x : FVarId) (rl : ResultLayout), m[x]? = some rl →
                      (m₁[x]? = some rl ∧ x ∉ Alts.binders as) ∨ Alts.HasFapBind st₀.resultLayouts x rl as)
                  ∧ ∀ m' : Candidates,
                      (∀ (x : FVarId) (rl : ResultLayout),
                        (Alts.fv as x ∨ x ∈ Alts.binders as) → m'[x]? = some rl → m[x]? = some rl)
                        → Alts.CallsUseOk result? m' as⦄ := by
        intro as
        induction as with
        | nil =>
          intro _ _ _ _ _ m₁ _
          rw [StateTCompilerM.triple_iff]
          rintro m ctx st ⟨rfl, rfl⟩
          exact ⟨rfl, fun _ _ h => .inl ⟨h, by simp [Alts.binders]⟩, fun _ _ => trivial⟩
        | cons a as ihA =>
          intro hap hand hahyg hafv haih m₁ hm₁
          rw [Alts.binders_cons, List.nodup_append] at hand
          obtain ⟨hnd_a, hnd_as, hdisj_a_as⟩ := hand
          have hap' : Code.PreUnbox a.getCode ∧ Alts.PreUnbox as := by
            cases a with
            | ctorAlt _ _ _ | default _ => exact hap
            | alt _ _ _ h => nomatch h
          have hm₁_a : ∀ x ∈ Code.binders a.getCode, m₁[x]? = none := fun x hx =>
            hm₁ x (by rw [Alts.binders_cons]; exact List.mem_append_left _ hx)
          have hm₁_as : ∀ x ∈ Alts.binders as, m₁[x]? = none := fun x hx =>
            hm₁ x (by rw [Alts.binders_cons]; exact List.mem_append_right _ hx)
          refine StateTCompilerM.triple_iff.2 fun m ctx st ⟨hm, hst⟩ => ?_
          subst hm; subst hst
          rw [List.forM, stateT_bind_apply]
          have h1 := StateTCompilerM.triple_iff.1 (haih a List.mem_cons_self m hm₁_a) m ctx st ⟨rfl, rfl⟩
          cases hrun1 : Code.forM.go (candidates.visit result?) a.getCode m ctx st with
          | error e => rw [hrun1] at h1; exact h1
          | ok res1 =>
            rcases res1 with ⟨⟨_, m₂⟩, st₂⟩
            rw [hrun1] at h1
            obtain ⟨rfl, hsub₁, huse₁⟩ := h1
            dsimp only
            have hm₂_as : ∀ x ∈ Alts.binders as, m₂[x]? = none := fun x hx => by
              cases hmx : m₂[x]? with
              | none => rfl
              | some rl =>
                rcases hsub₁ x rl hmx with ⟨hmx₁, -⟩ | hfb
                · rw [hm₁_as x hx] at hmx₁; cases hmx₁
                · exact absurd hx (fun h => hdisj_a_as x hfb.mem_binders x h rfl)
            have h2 := StateTCompilerM.triple_iff.1
              (ihA hap'.2 hnd_as (fun b hb => hahyg b (List.mem_cons_of_mem _ hb))
                (fun b hb y hy hmem => hafv b (List.mem_cons_of_mem _ hb) y hy
                  (by rw [Alts.binders_cons]; exact List.mem_append_right _ hmem))
                (fun b hb => haih b (List.mem_cons_of_mem _ hb))
                m₂ hm₂_as)
              m₂ ctx st₂ ⟨rfl, rfl⟩
            cases hrun2 : as.forM (fun alt => Code.forM.go (candidates.visit result?) alt.getCode) m₂ ctx st₂ with
            | error e => rw [hrun2] at h2; exact h2
            | ok res2 =>
              rcases res2 with ⟨⟨_, m₃⟩, st₃⟩
              rw [hrun2] at h2
              obtain ⟨rfl, hsub₂, huse₂⟩ := h2
              refine ⟨rfl, fun x rl hx => ?_, fun m' hm' => ?_⟩
              · rcases hsub₂ x rl hx with ⟨hx₂, hnas⟩ | hfb
                · rcases hsub₁ x rl hx₂ with ⟨hx₁, hna⟩ | hfb'
                  · exact .inl ⟨hx₁, by rw [Alts.binders_cons, List.mem_append]; exact not_or.2 ⟨hna, hnas⟩⟩
                  · cases a with
                    | ctorAlt _ _ _ | default _ => exact .inr (.inl hfb')
                    | alt _ _ _ h => nomatch h
                · cases a with
                  | ctorAlt _ _ _ | default _ => exact .inr (.inr hfb)
                  | alt _ _ _ h => nomatch h
              · have h_a : Code.CallsUseOk result? m' a.getCode := by
                  refine huse₁ m' fun x rl hx hmx => ?_
                  have hnas : x ∉ Alts.binders as := by
                    rcases hx with hfv | hba
                    · exact fun h => hafv a List.mem_cons_self x hfv
                        (by rw [Alts.binders_cons]; exact List.mem_append_right _ h)
                    · exact fun h => hdisj_a_as x hba x h rfl
                  have hmx₃ : m₃[x]? = some rl := hm' x rl ?_ hmx
                  · rcases hsub₂ x rl hmx₃ with ⟨hmx₂, -⟩ | hfb
                    · exact hmx₂
                    · exact absurd hfb.mem_binders hnas
                  · rcases hx with hfv | hba
                    · exact .inl (by cases a with | ctorAlt _ _ _ | default _ => exact .inl hfv | alt _ _ _ h => nomatch h)
                    · exact .inr (by rw [Alts.binders_cons]; exact List.mem_append_left _ hba)
                have h_as : Alts.CallsUseOk result? m' as :=
                  huse₂ m' fun x rl hx hmx =>
                    hm' x rl (hx.imp (fun h => by cases a with | ctorAlt _ _ _ | default _ => exact .inr h | alt _ _ _ h => nomatch h)
                      (fun h => by rw [Alts.binders_cons]; exact List.mem_append_right _ h)) hmx
                cases a with
                | ctorAlt _ _ _ | default _ => exact ⟨h_a, h_as⟩
                | alt _ _ _ h => nomatch h
      refine StateTCompilerM.triple_iff.2 fun m ctx st ⟨hm, hst⟩ => ?_
      have h1 := StateTCompilerM.triple_iff.1 hvis m ctx st ⟨hm, hst⟩
      rw [stateT_bind_apply]
      cases hrun1 : candidates.visit result? (.cases ⟨tn, rt, d, ⟨alts⟩⟩) m ctx st with
      | error e => rw [hrun1] at h1; exact h1
      | ok res1 =>
        rcases res1 with ⟨⟨_, m₁⟩, st₁⟩
        rw [hrun1] at h1
        obtain ⟨rfl, hsub₁, hctors₁⟩ := h1
        dsimp only
        have hfm₁ : ∀ x ∈ Alts.binders alts, m₁[x]? = none := fun x hx => by
          cases hmx : m₁[x]? with
          | none => rfl
          | some rl => have := hsub₁ x rl hmx; rw [hfresh x hx] at this; cases this
        have h2 := StateTCompilerM.triple_iff.1
          (halts_spec alts hpre hhyg.1
            (fun a ha => hhyg.alt (Array.mem_def.2 ha))
            (fun a ha y hy hmem => hhyg.2 y (.inl ((Code.fv_cases _ _).2 (.inr ⟨a, Array.mem_def.2 ha, hy⟩))) hmem)
            (fun a ha => ih a (Array.mem_def.2 ha) (alts_preUnbox_mem hpre ha) (hhyg.alt (Array.mem_def.2 ha)))
            m₁ hfm₁)
          m₁ ctx st₁ ⟨rfl, rfl⟩
        dsimp only [Cases.alts]
        rw [List.forM_toArray' alts _ rfl]
        cases hrun2 : alts.forM (fun alt => Code.forM.go (candidates.visit result?) alt.getCode) m₁ ctx st₁ with
        | error e => rw [hrun2] at h2; exact h2
        | ok res2 =>
          rcases res2 with ⟨⟨_, m₂⟩, st₂⟩
          rw [hrun2] at h2
          obtain ⟨rfl, hsub₂, huse₂⟩ := h2
          have hd_nb : d ∉ Alts.binders alts := hhyg.2 d (.inl (.inl rfl))
          refine ⟨rfl, fun x rl hx => ?_, fun m' hm' => ⟨fun rl hmd => ?_, ?_⟩⟩
          · rcases hsub₂ x rl hx with ⟨hx₁, hna⟩ | hfb
            · exact .inl ⟨hsub₁ x rl hx₁, hna⟩
            · exact .inr hfb
          · have hmd₂ : m₂[d]? = some rl := hm' d rl (.inl (.inl rfl)) hmd
            rcases hsub₂ d rl hmd₂ with ⟨hmd₁, -⟩ | hfb
            · exact hctors₁ rl hmd₁
            · exact absurd hfb.mem_binders hd_nb
          · exact huse₂ m' fun x rl hx hmx => hm' x rl (hx.imp .inr id) hmx
    | uset x i y k hh =>
      dsimp only at ih ⊢
      have hk_pre : Code.PreUnbox k := hpre
      have hk_hyg : Code.Hygienic k :=
        hhyg.cont rfl (fun _ hx => .inr (.inr hx)) fun _ hx => hx
      have hdx : x ∉ Code.binders k := hhyg.2 x (.inl (.inl rfl))
      have hdy : y ∉ Code.binders k := hhyg.2 y (.inl (.inr (.inl rfl)))
      refine StateTCompilerM.triple_iff.2 fun m ctx st ⟨hm, hst⟩ => ?_
      subst hm; subst hst
      rw [stateT_bind_apply, candidates.visit, stateT_bind_apply, candidates.escape,
        stateT_modify_apply]
      dsimp only
      rw [candidates.escape, stateT_modify_apply]
      dsimp only
      have hfk₁ : ∀ z ∈ Code.binders k, ((m.erase x).erase y)[z]? = none := fun z hz => by
        rw [Std.HashMap.getElem?_erase]; split
        · rfl
        · rw [Std.HashMap.getElem?_erase]; split
          · rfl
          · exact hfresh z hz
      have h2 := StateTCompilerM.triple_iff.1 (ih hk_pre hk_hyg ((m.erase x).erase y) hfk₁) ((m.erase x).erase y) ctx st ⟨rfl, rfl⟩
      cases hrun2 : Code.forM.go (candidates.visit result?) k ((m.erase x).erase y) ctx st with
      | error e => rw [hrun2] at h2; exact h2
      | ok res2 =>
        rcases res2 with ⟨⟨_, m₂⟩, st₂⟩
        rw [hrun2] at h2
        obtain ⟨rfl, hsub₂, huse₂⟩ := h2
        refine ⟨rfl, fun z rl hz => ?_, fun m' hm' => ⟨?_, ?_, ?_⟩⟩
        · rcases hsub₂ z rl hz with ⟨hz₁, hnk⟩ | hfb
          · rw [Std.HashMap.getElem?_erase] at hz₁; split at hz₁
            · cases hz₁
            · rw [Std.HashMap.getElem?_erase] at hz₁; split at hz₁
              · cases hz₁
              · exact .inl ⟨hz₁, hnk⟩
          · exact .inr hfb
        · cases hmx' : m'[x]? with
          | none => rfl
          | some rl =>
            have hmx₂ := hm' x rl (.inl (.inl rfl)) hmx'
            rcases hsub₂ x rl hmx₂ with ⟨hmx₁, -⟩ | hfb
            · rw [Std.HashMap.getElem?_erase] at hmx₁; split at hmx₁
              · cases hmx₁
              · simp at hmx₁
            · exact absurd hfb.mem_binders hdx
        · cases hmy' : m'[y]? with
          | none => rfl
          | some rl =>
            have hmy₂ := hm' y rl (.inl (.inr (.inl rfl))) hmy'
            rcases hsub₂ y rl hmy₂ with ⟨hmy₁, -⟩ | hfb
            · simp at hmy₁
            · exact absurd hfb.mem_binders hdy
        · exact huse₂ m' fun z rl hz hmz => hm' z rl (hz.imp (fun h => .inr (.inr h)) id) hmz
    | sset x i o y ty k hh =>
      dsimp only at ih ⊢
      have hk_pre : Code.PreUnbox k := hpre
      have hk_hyg : Code.Hygienic k :=
        hhyg.cont rfl (fun _ hx => .inr (.inr hx)) fun _ hx => hx
      have hdx : x ∉ Code.binders k := hhyg.2 x (.inl (.inl rfl))
      have hdy : y ∉ Code.binders k := hhyg.2 y (.inl (.inr (.inl rfl)))
      refine StateTCompilerM.triple_iff.2 fun m ctx st ⟨hm, hst⟩ => ?_
      subst hm; subst hst
      rw [stateT_bind_apply, candidates.visit, stateT_bind_apply, candidates.escape,
        stateT_modify_apply]
      dsimp only
      rw [candidates.escape, stateT_modify_apply]
      dsimp only
      have hfk₁ : ∀ z ∈ Code.binders k, ((m.erase x).erase y)[z]? = none := fun z hz => by
        rw [Std.HashMap.getElem?_erase]; split
        · rfl
        · rw [Std.HashMap.getElem?_erase]; split
          · rfl
          · exact hfresh z hz
      have h2 := StateTCompilerM.triple_iff.1 (ih hk_pre hk_hyg ((m.erase x).erase y) hfk₁) ((m.erase x).erase y) ctx st ⟨rfl, rfl⟩
      cases hrun2 : Code.forM.go (candidates.visit result?) k ((m.erase x).erase y) ctx st with
      | error e => rw [hrun2] at h2; exact h2
      | ok res2 =>
        rcases res2 with ⟨⟨_, m₂⟩, st₂⟩
        rw [hrun2] at h2
        obtain ⟨rfl, hsub₂, huse₂⟩ := h2
        refine ⟨rfl, fun z rl hz => ?_, fun m' hm' => ⟨?_, ?_, ?_⟩⟩
        · rcases hsub₂ z rl hz with ⟨hz₁, hnk⟩ | hfb
          · rw [Std.HashMap.getElem?_erase] at hz₁; split at hz₁
            · cases hz₁
            · rw [Std.HashMap.getElem?_erase] at hz₁; split at hz₁
              · cases hz₁
              · exact .inl ⟨hz₁, hnk⟩
          · exact .inr hfb
        · cases hmx' : m'[x]? with
          | none => rfl
          | some rl =>
            have hmx₂ := hm' x rl (.inl (.inl rfl)) hmx'
            rcases hsub₂ x rl hmx₂ with ⟨hmx₁, -⟩ | hfb
            · rw [Std.HashMap.getElem?_erase] at hmx₁; split at hmx₁
              · cases hmx₁
              · simp at hmx₁
            · exact absurd hfb.mem_binders hdx
        · cases hmy' : m'[y]? with
          | none => rfl
          | some rl =>
            have hmy₂ := hm' y rl (.inl (.inr (.inl rfl))) hmy'
            rcases hsub₂ y rl hmy₂ with ⟨hmy₁, -⟩ | hfb
            · simp at hmy₁
            · exact absurd hfb.mem_binders hdy
        · exact huse₂ m' fun z rl hz hmz => hm' z rl (hz.imp (fun h => .inr (.inr h)) id) hmz
    | «return» x =>
      dsimp only
      rw [StateTCompilerM.triple_iff]
      rintro m ctx st ⟨rfl, rfl⟩
      rw [stateT_bind_apply, candidates.visit, stateT_bind_apply, stateT_get_apply]
      dsimp only
      by_cases hne : (m[x]? != result?) = true
      · simp only [hne, ↓reduceIte, candidates.escape]
        rw [stateT_modify_apply]
        dsimp only
        rw [stateT_pure_apply]
        refine ⟨rfl, fun z rl hz => ?_, fun m' hm' rl hrl => ?_⟩
        · rw [Std.HashMap.getElem?_erase] at hz
          split at hz
          · cases hz
          · exact .inl ⟨hz, by simp [Code.binders]⟩
        · have := hm' x rl (.inl rfl) hrl
          simp at this
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [stateT_pure_apply]
        dsimp only
        rw [stateT_pure_apply]
        refine ⟨rfl, fun z rl hz => .inl ⟨hz, by simp [Code.binders]⟩, fun m' hm' rl hrl => ?_⟩
        have hmx := hm' x rl (.inl rfl) hrl
        have heq : m[x]? = result? := option_resultLayout_eq_of_bne_false hne
        exact (hmx.symm.trans heq).symm
    | jmp j args =>
      dsimp only
      rw [StateTCompilerM.triple_iff]
      rintro m ctx st ⟨rfl, rfl⟩
      rw [stateT_bind_apply, candidates.visit]
      have h1 := StateTCompilerM.triple_iff.1 (forM_arg_escape_spec args st m) m ctx st ⟨rfl, rfl⟩
      cases hrun : (args.forM (Arg.forFVarM candidates.escape)) m ctx st with
      | error e => rw [hrun] at h1; exact h1
      | ok res =>
        rcases res with ⟨⟨_, m'⟩, st'⟩
        rw [hrun] at h1
        obtain ⟨rfl, hnone, hsub⟩ := h1
        dsimp only
        rw [stateT_pure_apply]
        refine ⟨rfl, fun z rl hz => .inl ⟨hsub z rl hz, by simp [Code.binders]⟩, fun m'' hm'' z hz => ?_⟩
        cases hmz : m''[z]? with
        | none => rfl
        | some rl =>
          have h2 := hm'' z rl (.inl hz) hmz
          rw [hnone z hz] at h2
          cases h2
    | unreach ty =>
      dsimp only
      rw [StateTCompilerM.triple_iff]
      rintro m ctx st ⟨rfl, rfl⟩
      rw [stateT_bind_apply, candidates.visit, stateT_pure_apply]
      dsimp only
      rw [stateT_pure_apply]
      exact ⟨rfl, fun _ _ h => .inl ⟨h, by simp [Code.binders]⟩, fun _ _ => trivial⟩
    | _ => cases hpre

/-- `UnboxResults.candidates` leaves the compiler state unchanged and establishes `CandidatesOk`. -/
theorem candidates_spec
    (c : Code .impure) (result? : Option ResultLayout) (hpre : Code.PreUnbox c) (hhyg : Code.Hygienic c)
    (st₀ : CompilerM.State)
    : ⦃fun _ st => st = st₀⦄
      UnboxResults.candidates c result?
      ⦃fun calls _ st => st = st₀ ∧ CandidatesOk st₀.resultLayouts result? calls c⦄ := by
  have hgo := visit_spec_aux result? st₀ c hpre hhyg {} (fun x _ => by simp)
  unfold UnboxResults.candidates
  rw [Code.forM]
  refine CompilerM.triple_iff.2 fun ctx st hst => ?_
  have h1 := StateTCompilerM.triple_iff.1 hgo {} ctx st ⟨rfl, hst⟩
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, StateT.run, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases hrun : Code.forM.go (candidates.visit result?) c {} ctx st with
  | error e => rw [hrun] at h1; exact h1
  | ok res =>
    rcases res with ⟨⟨_, calls⟩, st'⟩
    rw [hrun] at h1
    obtain ⟨rfl, hsub, huse⟩ := h1
    refine ⟨rfl, huse calls (fun _ _ _ h => h), fun x rl hx => ?_⟩
    rcases hsub x rl hx with ⟨h0, -⟩ | hfb
    · simp at h0
    · exact hfb

end Lean.Compiler.LCNF.UnboxResultsSpec
