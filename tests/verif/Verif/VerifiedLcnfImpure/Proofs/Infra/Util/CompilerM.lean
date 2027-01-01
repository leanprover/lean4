module

public import Verif.VerifiedLcnfImpure.Base.PassManager
public import Verif.VerifiedLcnfImpure.Base.PhaseExt
public import Std.WP
import all Lean.Compiler.LCNF.Basic
import all Init.Data.Array.BasicAux
import all Lean.Expr
import all Init.Meta.Defs
import all Lean.Exception

/-!
Reasoning infrastructure for the replacement `CompilerM` of `Base/CompilerM.lean`, based on the
`Std.WP` program logic.

`CompilerM = ReaderT Context (StateT State (Except Exception))` is interpreted with assertions
`Context → State → Prop` and exception postconditions `Exception → Prop`. A triple
`⦃P⦄ x ⦃Q⦄` (exception postcondition `⊥`) states that `x` does not throw.

The helpers get exact `@[spec]` lemmas in backward (weakest-precondition) style, so that `vcgen`
can verify code that calls them. `CompilerM.run_of_triple` turns a triple into a statement about
the result of running a program.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

/-! ## Loops over arrays -/

namespace Std.WP

@[spec]
theorem Spec.forIn_array
    {m : Type u → Type v} {Pred EPosts} [PartialOrder Pred] [PartialOrder EPosts]
    [MonadicWP m Pred EPosts] [Monad m] [LawfulMonad m] [MonadicWP.IsLaxDistrib m]
    {xs : Array α} {init : β} {f : α → β → m (ForInStep β)}
    (inv : Invariant α β Pred)
    {eposts : EPosts}
    (step : ∀ pref cur suff (_h : xs.toList = pref ++ cur :: suff) b,
      Triple (f cur b) (inv pref (cur :: suff) b)
        (fun r =>
          match r with
          | .yield b' => inv (pref ++ [cur]) suff b'
          | .done b' => inv xs.toList [] b')
        eposts)
    : Triple (forIn xs init f) (inv [] xs.toList init) (fun b => inv xs.toList [] b) eposts := by
  rw [← Array.forIn_toList]; exact Spec.forIn_list inv step

end Std.WP

namespace Lean.Compiler.LCNF

/-! ## Loops over ranges -/

theorem range_eq_append
    {n : Nat} {pref suff : List Nat} {cur : Nat} (h : (0...n).toList = pref ++ cur :: suff)
    : cur = pref.length ∧ pref.length < n := by
  have hlen : pref.length < (0...n).toList.length := by rw [h]; simp
  have hget := Nat.getElem_toList_rco hlen
  have hc : (0...n).toList[pref.length] = cur := by simp only [h]; simp
  refine ⟨by rw [← hc, hget]; simp, by simpa [Nat.length_toList_rco] using hlen⟩

theorem range_foldl_succ {β : Type} (f : β → Nat → β) (b : β) (n : Nat)
    : (List.range (n + 1)).foldl f b = f ((List.range n).foldl f b) n := by
  rw [List.range_succ, List.foldl_append]; rfl

/-! ## Name generators -/

/-- The name generator only moved forward. -/
def NGLe (g g' : NameGenerator) : Prop := g'.namePrefix = g.namePrefix ∧ g.idx ≤ g'.idx

theorem NGLe.refl (g : NameGenerator) : NGLe g g := ⟨rfl, Nat.le_refl _⟩

theorem NGLe.trans {g₁ g₂ g₃ : NameGenerator} (h₁ : NGLe g₁ g₂) (h₂ : NGLe g₂ g₃) : NGLe g₁ g₃ :=
  ⟨h₂.1.trans h₁.1, Nat.le_trans h₁.2 h₂.2⟩

theorem NGLe.next (g : NameGenerator) : NGLe g g.next := ⟨rfl, by simp [NameGenerator.next]⟩

theorem NGLe.next_next (g : NameGenerator) : NGLe g g.next.next := (NGLe.next g).trans (NGLe.next _)

/-! ## Running programs -/

namespace CompilerM

abbrev Assn := CompilerM.Context → CompilerM.State → Prop

theorem wp_apply
    {α} (x : CompilerM α) (post : α → Assn)
    (epost : Exception → Prop) (ctx : CompilerM.Context) (s : CompilerM.State)
    : wp x post epost ctx s
      ↔ match x ctx s with
        | .ok (a, s') => post a ctx s'
        | .error e => epost e := by
  rw [ReaderT.wp_apply_eq, StateT.wp_apply_eq, Except.wp_apply_eq]
  simp only [ReaderT.run, StateT.run]
  split <;> simp_all [pushExcept]

theorem triple_iff {α} {x : CompilerM α} {P : Assn} {Q : α → Assn} {E : Exception → Prop}
    : ⦃P⦄ x ⦃Q; E⦄
      ↔ ∀ ctx s,
        P ctx s
          → match x ctx s with
            | .ok (a, s') => Q a ctx s'
            | .error e => E e := by
  rw [Triple.iff]
  exact forall_congr' fun ctx => forall_congr' fun s => imp_congr_right fun _ => wp_apply ..

/-- A program with a triple whose exception postcondition is `⊥` succeeds. -/
theorem run_of_triple
    {α} {x : CompilerM α} {P : Assn} {Q : α → Assn} (h : ⦃P⦄ x ⦃Q⦄)
    {ctx : CompilerM.Context} {s : CompilerM.State} (hP : P ctx s)
    : ∃ a s', x ctx s = .ok (a, s') ∧ Q a ctx s' := by
  have := triple_iff.1 h ctx s hP
  split at this
  · exact ⟨_, _, by assumption, this⟩
  · exact (bot_le (x := fun _ : Exception => False) _ this).elim

/-- A program that returns `a` in every context and state, without throwing. -/
theorem run_of_returns
    {α} {x : CompilerM α} {a : α} (h : ⦃fun _ _ => True⦄ x ⦃fun r _ _ => r = a⦄)
    (ctx : CompilerM.Context) (s : CompilerM.State)
    : ∃ s', x ctx s = .ok (a, s') := by
  obtain ⟨_, s', hx, rfl⟩ := run_of_triple h (ctx := ctx) (s := s) trivial
  exact ⟨s', hx⟩

theorem bind_eq_ok
    {α β} {x : CompilerM α} {f : α → CompilerM β} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    {b : β} (h : (x >>= f) ctx s = .ok (b, s'))
    : ∃ a s₁, x ctx s = .ok (a, s₁) ∧ f a ctx s₁ = .ok (b, s') := by
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · exact ⟨_, _, by assumption, h⟩

theorem Triple.mono_post
    {α} {x : CompilerM α} {P : Assn} {Q Q' : α → Assn} {E : Exception → Prop}
    (h : ⦃P⦄ x ⦃Q; E⦄) (hQ : ∀ a ctx s, Q a ctx s → Q' a ctx s)
    : ⦃P⦄ x ⦃Q'; E⦄ := by
  grind [triple_iff]

/-- Combine two post-passing triples for the same `CompilerM` action into their conjunction. -/
theorem triple_conj
    {α : Type} {x : CompilerM α} {E : Exception → Prop} {P₁ P₂ : Assn}
    {O₁ O₂ : CompilerM.Context → CompilerM.State → α → CompilerM.State → Prop}
    (h₁ : ∀ post : α → Assn,
      ⦃fun c s => P₁ c s ∧ ∀ a s', O₁ c s a s' → post a c s'⦄ x ⦃post; E⦄)
    (h₂ : ∀ post : α → Assn,
      ⦃fun c s => P₂ c s ∧ ∀ a s', O₂ c s a s' → post a c s'⦄ x ⦃post; E⦄)
    (post : α → Assn)
    : ⦃fun c s => P₁ c s ∧ P₂ c s ∧ ∀ a s', O₁ c s a s' → O₂ c s a s' → post a c s'⦄
      x
      ⦃post; E⦄ := by
  refine ⟨fun c s ⟨hp₁, hp₂, h⟩ => ?_⟩
  have t₁ := (h₁ fun a c' s' => c' = c ∧ O₁ c s a s').le_wp c s ⟨hp₁, fun a s' ho => ⟨rfl, ho⟩⟩
  have t₂ := (h₂ fun a c' s' => c' = c ∧ O₂ c s a s').le_wp c s ⟨hp₂, fun a s' ho => ⟨rfl, ho⟩⟩
  simp only [wp_apply] at t₁ t₂ ⊢
  split at t₁ <;> simp_all

/-- Combine two post-passing triples for the same `ReaderT ρ CompilerM` action. -/
theorem triple_conj_reader
    {ρ α : Type} {x : ReaderT ρ CompilerM α} {E : Exception → Prop}
    {P₁ P₂ : ρ → Assn}
    {O₁ O₂ : ρ → CompilerM.Context → CompilerM.State → α → CompilerM.State → Prop}
    (h₁ : ∀ post : α → ρ → Assn,
      ⦃fun r c s => P₁ r c s ∧ ∀ a s', O₁ r c s a s' → post a r c s'⦄ x ⦃post; E⦄)
    (h₂ : ∀ post : α → ρ → Assn,
      ⦃fun r c s => P₂ r c s ∧ ∀ a s', O₂ r c s a s' → post a r c s'⦄ x ⦃post; E⦄)
    (post : α → ρ → Assn)
    : ⦃fun r c s => P₁ r c s ∧ P₂ r c s ∧ ∀ a s', O₁ r c s a s' → O₂ r c s a s' → post a r c s'⦄
      x
      ⦃post; E⦄ := by
  refine ⟨fun r c s ⟨hp₁, hp₂, h⟩ => ?_⟩
  have t₁ := (h₁ fun a r' c' s' => r' = r ∧ c' = c ∧ O₁ r c s a s').le_wp r c s
    ⟨hp₁, fun a s' ho => ⟨rfl, rfl, ho⟩⟩
  have t₂ := (h₂ fun a r' c' s' => r' = r ∧ c' = c ∧ O₂ r c s a s').le_wp r c s
    ⟨hp₂, fun a s' ho => ⟨rfl, rfl, ho⟩⟩
  simp only [ReaderT.wp_apply_eq, wp_apply] at t₁ t₂ ⊢
  split at t₁ <;> simp_all

/-- Turn a forward triple with a determined result and state invariant into backward form. -/
theorem triple_backward
    {α : Type} {x : CompilerM α} {a : α} {I : CompilerM.State → Prop}
    (h : ⦃fun _ s => I s⦄ x ⦃fun r _ s => r = a ∧ I s⦄)
    {Q : α → Assn} {E : Exception → Prop}
    : ⦃fun c s => I s ∧ ∀ s', I s' → Q a c s'⦄ x ⦃Q; E⦄ := by
  rw [triple_iff] at *
  intro c s hP
  have := h c s hP.1
  split at this
  · obtain ⟨rfl, hI⟩ := this; exact hP.2 _ hI
  · exact (bot_le (x := fun _ : Exception => False) _ this).elim

/-- Name the initial state `s₀` in the precondition of a `CompilerM` triple. -/
theorem triple_of_eq
    {α : Type} {x : CompilerM α} {R : CompilerM.State → CompilerM.Context → Prop}
    {Q : α → Assn} (h : ∀ s₀, ⦃fun c s => s = s₀ ∧ R s₀ c⦄ x ⦃Q⦄)
    : ⦃fun c s => R s c⦄ x ⦃Q⦄ := by
  rw [triple_iff]
  intro c s hR
  exact triple_iff.1 (h s) c s ⟨rfl, hR⟩

end CompilerM

/-! ## The store -/

/--
The fields of the state that the code transformations keep: all but the local context, the name
generator, and the binder name index.
-/
def StoreEq (s s' : CompilerM.State) : Prop :=
  s'.env = s.env ∧ s'.impureSigs = s.impureSigs ∧ s'.impureDecls = s.impureDecls
    ∧ s'.auxDeclCache = s.auxDeclCache ∧ s'.resultLayouts = s.resultLayouts

theorem StoreEq.refl (s : CompilerM.State) : StoreEq s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem StoreEq.trans {s₁ s₂ s₃ : CompilerM.State} (h₁ : StoreEq s₁ s₂) (h₂ : StoreEq s₂ s₃)
    : StoreEq s₁ s₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩

/-! ## Specifications of the `CompilerM` helpers -/

section Specs

variable {post : α → CompilerM.Assn} {epost : Exception → Prop}

@[spec]
theorem panic_spec [Inhabited α] (m d : String) (l c : Nat) (msg : String)
    : ⦃fun _ _ => False⦄ (panicWithPosWithDecl m d l c msg : CompilerM α) ⦃post; epost⦄ :=
  ⟨fun _ _ h => h.elim⟩

@[spec]
theorem getRef_spec {post : Syntax → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃post .missing⦄ (getRef : CompilerM Syntax) ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]; intro ctx s h; exact h

@[spec]
theorem addMessageContext_spec
    (msg : MessageData) {post : MessageData → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃post msg⦄ (addMessageContext msg : CompilerM MessageData) ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]; intro ctx s h; exact h

@[spec]
theorem throw_spec {α} (e : Exception) {post : α → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun _ _ => epost e⦄ (throw e : CompilerM α) ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]; intro ctx s h; exact h

@[spec]
theorem addErrorMessageContext_spec
    (ref : Syntax) (msg : MessageData)
    {post : Syntax × MessageData → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃post (ref, msg)⦄
      (AddErrorMessageContext.add ref msg : CompilerM (Syntax × MessageData))
      ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]; intro ctx s h; exact h

@[spec]
theorem throwError_spec
    {α} (msg : MessageData) {post : α → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun _ _ => ∀ e, epost e⦄ (throwError msg : CompilerM α) ⦃post; epost⦄ := by
  vcgen [Lean.throwError] with finish

@[spec]
theorem checkSystem_spec (name : String) {post : Unit → CompilerM.Assn}
    : ⦃post ()⦄ checkSystem name ⦃post; epost⦄ := by
  vcgen [checkSystem] with finish

@[spec]
theorem getPhase_spec {post : Phase → CompilerM.Assn}
    : ⦃fun ctx s => post ctx.phase ctx s⦄ getPhase ⦃post; epost⦄ := by
  vcgen [getPhase] with finish

@[spec]
theorem getPurity_spec {post : Purity → CompilerM.Assn}
    : ⦃fun ctx s => post ctx.phase.toPurity ctx s⦄ getPurity ⦃post; epost⦄ := by
  vcgen [getPurity] with finish

@[spec]
theorem getConfig_spec {post : ConfigOptions → CompilerM.Assn}
    : ⦃fun ctx s => post ctx.config ctx s⦄ getConfig ⦃post; epost⦄ := by
  vcgen [getConfig] with finish

@[spec]
theorem modifyLCtx_spec (f : LCtx → LCtx) {post : Unit → CompilerM.Assn}
    : ⦃fun ctx s => post () ctx { s with lctx := f s.lctx }⦄ modifyLCtx f ⦃post; epost⦄ := by
  vcgen [modifyLCtx] with finish

@[spec]
theorem eraseCode_spec {pu} (c : Code pu) {post : Unit → CompilerM.Assn}
    : ⦃fun ctx s => post () ctx { s with lctx := s.lctx.eraseCode c }⦄
      eraseCode c
      ⦃post; epost⦄ := by
  vcgen [eraseCode] with finish

@[spec]
theorem eraseLetDecl_spec {pu} (decl : LetDecl pu) {post : Unit → CompilerM.Assn}
    : ⦃fun ctx s => post () ctx { s with lctx := s.lctx.eraseLetDecl decl }⦄
      eraseLetDecl decl
      ⦃post; epost⦄ := by
  vcgen [eraseLetDecl] with finish

@[spec]
theorem eraseFunDecl_spec {pu} (decl : FunDecl pu) (recursive : Bool) {post : Unit → CompilerM.Assn}
    : ⦃fun ctx s => post () ctx { s with lctx := s.lctx.eraseFunDecl decl recursive }⦄
      eraseFunDecl decl recursive
      ⦃post; epost⦄ := by
  vcgen [eraseFunDecl] with finish

@[spec]
theorem eraseParam_spec {pu} (p : Param pu) {post : Unit → CompilerM.Assn}
    : ⦃fun ctx s => post () ctx { s with lctx := s.lctx.eraseParam p }⦄
      eraseParam p
      ⦃post; epost⦄ := by
  vcgen [eraseParam] with finish

@[spec]
theorem eraseParams_spec {pu} (ps : Array (Param pu)) {post : Unit → CompilerM.Assn}
    : ⦃fun ctx s => post () ctx { s with lctx := s.lctx.eraseParams ps }⦄
      eraseParams ps
      ⦃post; epost⦄ := by
  vcgen [eraseParams] with finish

@[spec]
theorem findParam?_spec {pu} (x : FVarId) {post : Option (Param pu) → CompilerM.Assn}
    : ⦃fun ctx s => post (s.lctx.params pu)[x]? ctx s⦄ findParam? x ⦃post; epost⦄ := by
  vcgen [findParam?] with finish

@[spec]
theorem findLetDecl?_spec {pu} (x : FVarId) {post : Option (LetDecl pu) → CompilerM.Assn}
    : ⦃fun ctx s => post (s.lctx.letDecls pu)[x]? ctx s⦄ findLetDecl? x ⦃post; epost⦄ := by
  vcgen [findLetDecl?] with finish

@[spec]
theorem findFunDecl?_spec {pu} (x : FVarId) {post : Option (FunDecl pu) → CompilerM.Assn}
    : ⦃fun ctx s => post (s.lctx.funDecls pu)[x]? ctx s⦄ findFunDecl? x ⦃post; epost⦄ := by
  vcgen [findFunDecl?] with finish

@[spec]
theorem getImpureSignature?_spec (f : Name) {post : Option (Signature .impure) → CompilerM.Assn}
    : ⦃fun c s => post s.impureSigs[f]? c s⦄ getImpureSignature? f ⦃post; epost⦄ := by
  vcgen [getImpureSignature?] with finish

@[spec]
theorem getParam_spec {pu} (x : FVarId) {post : Param pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      match (s.lctx.params pu)[x]? with
      | some p => post p ctx s
      | none => ∀ e, epost e⦄
      getParam x
      ⦃post; epost⦄ := by
  vcgen [getParam] with finish

@[spec]
theorem getLetDecl_spec {pu} (x : FVarId) {post : LetDecl pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      match (s.lctx.letDecls pu)[x]? with
      | some d => post d ctx s
      | none => ∀ e, epost e⦄
      getLetDecl x
      ⦃post; epost⦄ := by
  vcgen [getLetDecl] with finish

@[spec]
theorem getFunDecl_spec {pu} (x : FVarId) {post : FunDecl pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      match (s.lctx.funDecls pu)[x]? with
      | some d => post d ctx s
      | none => ∀ e, epost e⦄
      getFunDecl x
      ⦃post; epost⦄ := by
  vcgen [getFunDecl] with finish

@[spec]
theorem LetDecl.update_spec
    {pu} (decl : LetDecl pu)
    (type : Expr) (value : LetValue pu)
    {post : LetDecl pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      post { decl with type, value } ctx {
        s with
        lctx := s.lctx.addLetDecl { decl with type, value }
      }⦄
      decl.update type value
      ⦃post; epost⦄ := by
  vcgen [LetDecl.update] with finish

@[spec]
theorem LetDecl.updateValue_spec
    {pu} (decl : LetDecl pu) (value : LetValue pu) {post : LetDecl pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      post { decl with value } ctx { s with lctx := s.lctx.addLetDecl { decl with value } }⦄
      decl.updateValue value
      ⦃post; epost⦄ := by
  vcgen [LetDecl.updateValue] with finish

@[spec]
theorem FunDecl.update_spec
    {pu} (decl : FunDecl pu)
    (type : Expr) (params : Array (Param pu)) (value : Code pu)
    {post : FunDecl pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      post ⟨decl.fvarId, decl.binderName, params, type, value⟩ ctx {
        s with
        lctx := s.lctx.addFunDecl ⟨decl.fvarId, decl.binderName, params, type, value⟩
      }⦄
      decl.update type params value
      ⦃post; epost⦄ := by
  vcgen [FunDecl.update] with finish

@[spec]
theorem Param.update_spec {pu} (p : Param pu) (type : Expr) {post : Param pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      post { p with type } ctx { s with lctx := s.lctx.addParam (pu := pu) { p with type } }⦄
      p.update type
      ⦃post; epost⦄ := by
  vcgen [Param.update] with finish

@[spec]
theorem Param.updateBorrow_spec
    {pu} (p : Param pu) (borrow : Bool) {post : Param pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      if borrow = p.borrow then
        post p ctx s
      else
        post { p with borrow } ctx { s with lctx := s.lctx.addParam (pu := pu) { p with borrow } }⦄
      p.updateBorrow borrow
      ⦃post; epost⦄ := by
  unfold Param.updateBorrow
  split
  · vcgen
  · vcgen
    rename_i hp
    exact hp

@[spec]
theorem mkFreshBinderName_spec (binderName : Name) {post : Name → CompilerM.Assn}
    : ⦃fun ctx s => post (.num binderName s.nextIdx) ctx { s with nextIdx := s.nextIdx + 1 }⦄
      mkFreshBinderName binderName
      ⦃post; epost⦄ := by
  vcgen [mkFreshBinderName] with finish

@[spec]
theorem mkFreshFVarId_spec {post : FVarId → CompilerM.Assn}
    : ⦃fun ctx s => post ⟨s.ngen.curr⟩ ctx { s with ngen := s.ngen.next }⦄
      (mkFreshFVarId : CompilerM FVarId)
      ⦃post; epost⦄ := by
  vcgen [mkFreshFVarId, mkFreshId, getNGen, setNGen] with finish

@[spec]
theorem ensureNotAnonymous_spec (binderName baseName : Name) {post : Name → CompilerM.Assn}
    : ⦃fun ctx s =>
      if binderName.isAnonymous then
        post (.num baseName s.nextIdx) ctx { s with nextIdx := s.nextIdx + 1 }
      else
        post binderName ctx s⦄
      ensureNotAnonymous binderName baseName
      ⦃post; epost⦄ := by
  unfold ensureNotAnonymous
  split <;> vcgen <;> simp_all

/-- The binder name chosen by `ensureNotAnonymous` and the resulting `nextIdx`. -/
def freshBinderName (binderName baseName : Name) (s : CompilerM.State) : Name × Nat :=
  if binderName.isAnonymous then
    (.num baseName s.nextIdx, s.nextIdx + 1)
  else
    (binderName, s.nextIdx)

@[spec]
theorem mkLetDecl_spec
    {pu}
    (binderName : Name) (type : Expr) (value : LetValue pu)
    {post : LetDecl pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      let (bn, idx) := freshBinderName binderName `_x s
      let decl : LetDecl pu := { fvarId := ⟨s.ngen.curr⟩, binderName := bn, type, value }
      post decl ctx { s with ngen := s.ngen.next, nextIdx := idx, lctx := s.lctx.addLetDecl decl }⦄
      mkLetDecl binderName type value
      ⦃post; epost⦄ := by
  vcgen [mkLetDecl]
  all_goals simp_all (config := { zetaDelta := true }) [freshBinderName]

@[spec]
theorem mkParam_spec
    {pu} (binderName : Name) (type : Expr) (borrow : Bool) {post : Param pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      let (bn, idx) := freshBinderName binderName `_y s
      let p : Param pu := { fvarId := ⟨s.ngen.curr⟩, binderName := bn, type, borrow }
      post p ctx { s with ngen := s.ngen.next, nextIdx := idx, lctx := s.lctx.addParam p }⦄
      mkParam binderName type borrow
      ⦃post; epost⦄ := by
  vcgen [mkParam]
  all_goals simp_all (config := { zetaDelta := true }) [freshBinderName]

@[spec]
theorem mkFunDecl_spec
    {pu}
    (binderName : Name) (type : Expr) (params : Array (Param pu)) (value : Code pu)
    {post : FunDecl pu → CompilerM.Assn}
    : ⦃fun ctx s =>
      let (bn, idx) := freshBinderName binderName `_f s
      let decl : FunDecl pu := ⟨⟨s.ngen.curr⟩, bn, params, type, value⟩
      post decl ctx { s with ngen := s.ngen.next, nextIdx := idx, lctx := s.lctx.addFunDecl decl }⦄
      mkFunDecl binderName type params value
      ⦃post; epost⦄ := by
  vcgen [mkFunDecl]
  all_goals simp_all (config := { zetaDelta := true }) [freshBinderName]

/-! ## Combinators -/

@[spec]
theorem Alt.mapCodeM_eq {m} [Monad m] {pu} (alt : Alt pu) (f : Code pu → m (Code pu))
    : alt.mapCodeM f = do return alt.updateCode (← f alt.getCode) := by
  unfold Alt.mapCodeM; rfl

theorem Array.mapMonoM_eq_mapM {m} [Monad m] {α} (xs : Array α) (f : α → m α)
    : xs.mapMonoM f = xs.mapM f := by
  unfold Array.mapMonoM; rfl

theorem DeclValue.mapCodeM_code {m} [Monad m] {pu} (f : Code pu → m (Code pu)) (c : Code pu)
    : DeclValue.mapCodeM f (.code c) = do return .code (← f c) := by
  unfold DeclValue.mapCodeM; rfl

theorem DeclValue.mapCodeM_extern {m} [Monad m] {pu} (f : Code pu → m (Code pu)) (e)
    : DeclValue.mapCodeM f (.extern e) = pure (.extern e) := by
  unfold DeclValue.mapCodeM; rfl

theorem DeclValue.mapCodeM_spec_inv
    {pu} (f : Code pu → CompilerM (Code pu)) (g : Code pu → Code pu)
    (I : CompilerM.Assn) (v : DeclValue pu)
    (hf : ∀ c, v = .code c → ⦃I⦄ f c ⦃fun r ctx s => r = g c ∧ I ctx s⦄)
    : ⦃I⦄ DeclValue.mapCodeM f v ⦃fun r ctx s => r = v.mapCode g ∧ I ctx s⦄ := by
  cases v with
  | code c =>
    have := hf c rfl
    rw [DeclValue.mapCodeM_code]
    vcgen
    all_goals simp_all [DeclValue.mapCode]
  | extern e =>
    rw [DeclValue.mapCodeM_extern]
    vcgen
    simp_all [DeclValue.mapCode]

theorem DeclValue.mapCodeM_spec
    {pu} (f : Code pu → CompilerM (Code pu)) (g : Code pu → Code pu) (v : DeclValue pu)
    (hf : ∀ c, v = .code c → ⦃fun _ _ => True⦄ f c ⦃fun r _ _ => r = g c⦄)
    : ⦃fun _ _ => True⦄ DeclValue.mapCodeM f v ⦃fun r _ _ => r = v.mapCode g⦄ :=
  CompilerM.Triple.mono_post
    (DeclValue.mapCodeM_spec_inv f g _ v fun c hc =>
      CompilerM.Triple.mono_post (hf c hc) fun _ _ _ h => ⟨h, trivial⟩)
    fun _ _ _ h => h.1

/--
`mapM` with an invariant `I` on the context and state and a pure function `g` describing the
results.
-/
theorem Array.mapM_spec_inv
    {α β} (xs : Array α) (f : α → CompilerM β) (g : α → β)
    (I : CompilerM.Assn) (hf : ∀ x ∈ xs, ⦃I⦄ f x ⦃fun r ctx s => r = g x ∧ I ctx s⦄)
    : ⦃I⦄ xs.mapM f ⦃fun r ctx s => r = xs.map g ∧ I ctx s⦄ := by
  rw [Array.mapM_eq_foldlM]
  vcgen invariants
    · fun pref _ (acc : Array β) ctx s => acc = (pref.map g).toArray ∧ I ctx s
  case vc1 => rfl
  case vc2 => rcases xs with ⟨xs⟩; simp
  case vc3 => simp
  case vc4 => rw [Array.mem_def, ‹xs.toList = _›]; simp

theorem Array.mapM_spec
    {α β} (xs : Array α) (f : α → CompilerM β) (g : α → β)
    (hf : ∀ x ∈ xs, ⦃fun _ _ => True⦄ f x ⦃fun r _ _ => r = g x⦄)
    : ⦃fun _ _ => True⦄ xs.mapM f ⦃fun r _ _ => r = xs.map g⦄ :=
  CompilerM.Triple.mono_post
    (Array.mapM_spec_inv xs f g
      (fun _ _ => True)
      fun x hx => CompilerM.Triple.mono_post (hf x hx) fun _ _ _ h => ⟨h, trivial⟩)
    fun _ _ _ h => h.1

theorem Array.mapMonoM_spec
    {α} (xs : Array α) (f : α → CompilerM α) (g : α → α)
    (hf : ∀ x ∈ xs, ⦃fun _ _ => True⦄ f x ⦃fun r _ _ => r = g x⦄)
    : ⦃fun _ _ => True⦄ xs.mapMonoM f ⦃fun r _ _ => r = xs.map g⦄ := by
  rw [Array.mapMonoM_eq_mapM]; exact Array.mapM_spec xs f g hf

theorem Pass.mkPerDeclaration_run
    (name : Name)
    (phase : Phase) (run : Decl phase.toPurity → CompilerM (Decl phase.toPurity))
    (occurrence : Nat)
    : (Pass.mkPerDeclaration name phase run occurrence).run
      = fun xs => xs.mapM fun decl => (do checkSystem "LCNF compiler"; run decl) :=
  rfl

theorem Pass.mkPerDeclaration_run_spec_inv
    (name : Name)
    (phase : Phase) (run : Decl phase.toPurity → CompilerM (Decl phase.toPurity))
    (occurrence : Nat)
    (g : Decl phase.toPurity → Decl phase.toPurity) (I : CompilerM.Assn)
    (hrun : ∀ decl, ⦃I⦄ run decl ⦃fun r ctx s => r = g decl ∧ I ctx s⦄)
    (decls : Array (Decl phase.toPurity))
    : ⦃I⦄
      (Pass.mkPerDeclaration name phase run occurrence).run decls
      ⦃fun r ctx s => r = decls.map g ∧ I ctx s⦄ := by
  rw [Pass.mkPerDeclaration_run]
  refine Array.mapM_spec_inv _ _ g I fun decl _ => ?_
  have := hrun decl
  vcgen

theorem Pass.mkPerDeclaration_run_spec
    (name : Name)
    (phase : Phase) (run : Decl phase.toPurity → CompilerM (Decl phase.toPurity))
    (occurrence : Nat)
    (g : Decl phase.toPurity → Decl phase.toPurity)
    (hrun : ∀ decl, ⦃fun _ _ => True⦄ run decl ⦃fun r _ _ => r = g decl⦄)
    (decls : Array (Decl phase.toPurity))
    : ⦃fun _ _ => True⦄
      (Pass.mkPerDeclaration name phase run occurrence).run decls
      ⦃fun r _ _ => r = decls.map g⦄ :=
  CompilerM.Triple.mono_post
    (Pass.mkPerDeclaration_run_spec_inv name phase run occurrence g _
      (fun decl => CompilerM.Triple.mono_post (hrun decl) fun _ _ _ h => ⟨h, trivial⟩)
      decls)
    fun _ _ _ h => h.1

end Specs

end Lean.Compiler.LCNF
