module

public import Verif.VerifiedLcnfImpure.Base.Internalize
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.Internalize
import all Lean.Compiler.LCNF.Basic
import all Init.Meta.Defs
import all Lean.Expr

/-!
Programs that keep the store (`CompilerM.KeepsStore`): a successful run changes at most the local
context, the name generator and the binder name index. `Decl.internalize` is one of them.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

/-- A successful run of `x` keeps the store. -/
def CompilerM.KeepsStore {α} (x : CompilerM α) : Prop :=
  ∀ c s a s', x c s = .ok (a, s') → StoreEq s s'

namespace CompilerM.KeepsStore

theorem of_eq
    {α} {x : CompilerM α}
    (h : ∀ c s a s',
      x c s = .ok (a, s') → s' = { s with lctx := s'.lctx, ngen := s'.ngen, nextIdx := s'.nextIdx })
    : KeepsStore x := by
  intro c s a s' hx
  rw [h c s a s' hx]
  exact StoreEq.refl _

theorem pure {α} (a : α) : KeepsStore (Pure.pure a : CompilerM α) :=
  of_eq fun _ _ _ _ h => by cases h; rfl

theorem bind
    {α β} {x : CompilerM α} {f : α → CompilerM β} (hx : KeepsStore x) (hf : ∀ a, KeepsStore (f a))
    : KeepsStore (x >>= f) := by
  intro c s b s' h
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · next r h₁ =>
      obtain ⟨a, s₁⟩ := r
      exact (hx c s a s₁ h₁).trans (hf a c s₁ b s' h)

theorem throwError_ {α} (msg : MessageData) : KeepsStore (Lean.throwError msg : CompilerM α) := by
  intro c s a s' h
  have :=
    CompilerM.triple_iff.1
      (throwError_spec (α := α) msg (post := fun _ _ _ => False) (epost := fun _ => True)) c s
      fun _ => trivial
  rw [h] at this
  exact this.elim

theorem modifyLCtx (f : LCtx → LCtx) : KeepsStore (LCNF.modifyLCtx f) :=
  of_eq fun _ _ _ _ h => by cases h; rfl

theorem mkFreshFVarId : KeepsStore (Lean.mkFreshFVarId : CompilerM FVarId) :=
  of_eq fun _ _ _ _ h => by cases h; rfl

theorem mkFreshBinderName (n : Name) : KeepsStore (LCNF.mkFreshBinderName n) :=
  of_eq fun _ _ _ _ h => by cases h; rfl

theorem list_mapM {α β} (l : List α) {f : α → CompilerM β} (hf : ∀ a ∈ l, KeepsStore (f a))
    : KeepsStore (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact bind (hf a (by simp)) fun _ => bind (ih fun b hb => hf b (by simp [hb])) fun _ => pure _

theorem mapM {α β} (xs : Array α) {f : α → CompilerM β} (hf : ∀ a ∈ xs, KeepsStore (f a))
    : KeepsStore (xs.mapM f) := by
  rcases xs with ⟨l⟩
  rw [Array.mapM_eq_mapM_toList]
  exact bind (list_mapM l fun a ha => hf a (by simpa using ha)) fun _ => pure _

theorem mkLetDecl {pu} (n : Name) (t : Expr) (v : LetValue pu)
    : KeepsStore (LCNF.mkLetDecl n t v) := by
  unfold LCNF.mkLetDecl ensureNotAnonymous
  refine bind mkFreshFVarId fun _ => bind ?_ fun _ => bind (modifyLCtx _) fun _ => pure _
  split
  · exact mkFreshBinderName _
  · exact pure _

theorem mkReturnErased {pu} : KeepsStore (LCNF.mkReturnErased (pu := pu)) := by
  unfold LCNF.mkReturnErased mkLetDeclErased
  exact bind (bind (mkFreshBinderName _) fun _ => mkLetDecl _ _ _) fun _ => pure _

end CompilerM.KeepsStore

end Lean.Compiler.LCNF

namespace Lean.Compiler.LCNF.Internalize

/-- `CompilerM.KeepsStore` for every context and substitution. -/
def InternalizeM.KeepsStore {α} (x : InternalizeM .impure α) : Prop :=
  ∀ r S, CompilerM.KeepsStore (x r S)

namespace InternalizeM.KeepsStore

open CompilerM

theorem pure {α} (a : α) : KeepsStore (Pure.pure a : InternalizeM .impure α) := fun _ _ =>
  CompilerM.KeepsStore.pure _

theorem bind
    {α β} {x : InternalizeM .impure α} {f : α → InternalizeM .impure β}
    (hx : KeepsStore x) (hf : ∀ a, KeepsStore (f a))
    : KeepsStore (x >>= f) := fun r S =>
  CompilerM.KeepsStore.bind (hx r S) fun p => hf p.1 r p.2

theorem lift {α} {x : CompilerM α} (h : CompilerM.KeepsStore x)
    : KeepsStore (MonadLiftT.monadLift x : InternalizeM .impure α) := fun _ _ => by
  simp only [MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift]
  exact CompilerM.KeepsStore.bind h fun _ => CompilerM.KeepsStore.pure _

theorem get : KeepsStore (MonadState.get : InternalizeM .impure (FVarSubst .impure)) := fun _ _ =>
  CompilerM.KeepsStore.pure _

theorem read : KeepsStore (MonadReader.read : InternalizeM .impure Context) := fun _ _ =>
  CompilerM.KeepsStore.pure _

theorem list_mapM
    {α β} (l : List α) {f : α → InternalizeM .impure β} (hf : ∀ a ∈ l, KeepsStore (f a))
    : KeepsStore (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact bind (hf a (by simp)) fun _ => bind (ih fun b hb => hf b (by simp [hb])) fun _ => pure _

theorem mapM {α β} (xs : Array α) {f : α → InternalizeM .impure β} (hf : ∀ a ∈ xs, KeepsStore (f a))
    : KeepsStore (xs.mapM f) := by
  rcases xs with ⟨l⟩
  rw [Array.mapM_eq_mapM_toList]
  exact bind (list_mapM l fun a ha => hf a (by simpa using ha)) fun _ => pure _

theorem modifyGetState {α} (f : CompilerM.State → α × CompilerM.State) (hf : ∀ s, StoreEq s (f s).2)
    : KeepsStore (modifyGetThe CompilerM.State f : InternalizeM .impure α) := fun r S => by
  intro c s a s' h
  have e
      : (modifyGetThe CompilerM.State f : InternalizeM .impure α) r S c s
        = .ok (((f s).1, S), (f s).2) :=
    rfl
  rw [e] at h
  cases h
  exact hf s

theorem refreshBinderName (n : Name)
    : KeepsStore (Internalize.refreshBinderName (pu := .impure) n) := by
  unfold Internalize.refreshBinderName
  split
  · exact bind (modifyGetState _ fun _ => StoreEq.refl _) fun _ => pure _
  · exact bind read fun _ => by
      split
      · exact bind (modifyGetState _ fun _ => StoreEq.refl _) fun _ => pure _
      · exact pure _

theorem internalizeExpr (e : Expr)
    : KeepsStore (Internalize.internalizeExpr (pu := .impure) e) := by
  unfold Internalize.internalizeExpr
  rw [ite_eq_left (by decide)]
  exact pure _

theorem mkNewFVarId (x : FVarId) : KeepsStore (Internalize.mkNewFVarId (pu := .impure) x) := by
  intro r S c s a s' h
  have e
      : Internalize.mkNewFVarId (pu := .impure) x r S c s
        = .ok ((⟨s.ngen.curr⟩, S.insert x (.fvar ⟨s.ngen.curr⟩)), { s with ngen := s.ngen.next }) :=
    rfl
  rw [e] at h
  cases h
  exact StoreEq.refl _

theorem modifyLCtx (f : LCtx → LCtx) : KeepsStore (LCNF.modifyLCtx f : InternalizeM .impure Unit) :=
  lift (CompilerM.KeepsStore.modifyLCtx f)

theorem normFVar (x : FVarId) : KeepsStore (LCNF.normFVar x : InternalizeM .impure _) :=
  bind get fun _ => pure _

theorem normArg (a : Arg .impure) : KeepsStore (LCNF.normArg a : InternalizeM .impure _) :=
  bind get fun _ => pure _

theorem internalizeParam (p : Param .impure) : KeepsStore (Internalize.internalizeParam p) := by
  unfold Internalize.internalizeParam
  exact bind (refreshBinderName _) fun _ =>
    bind (internalizeExpr _) fun _ =>
      bind (mkNewFVarId _) fun _ => bind (modifyLCtx _) fun _ => pure _

theorem internalizeArg (a : Arg .impure) : KeepsStore (Internalize.internalizeArg a) := by
  unfold Internalize.internalizeArg
  split
  · exact bind get fun _ => by split <;> exact pure _
  · exact bind (internalizeExpr _) fun _ => pure _
  · exact pure _

theorem internalizeArgs (as : Array (Arg .impure)) : KeepsStore (Internalize.internalizeArgs as) :=
  mapM _ fun a _ => internalizeArg a

theorem internalizeLetValue (v : LetValue .impure)
    : KeepsStore (Internalize.internalizeLetValue v) := by
  unfold Internalize.internalizeLetValue
  split <;> first
    | exact pure _
    | exact bind (internalizeArgs _) fun _ => pure _
    | exact bind (normFVar _) fun r => by
        split
        all_goals first | exact pure _ | exact bind (internalizeArgs _) fun _ => pure _

theorem internalizeLetDecl (d : LetDecl .impure)
    : KeepsStore (Internalize.internalizeLetDecl d) := by
  unfold Internalize.internalizeLetDecl
  exact bind (refreshBinderName _) fun _ =>
    bind (internalizeExpr _) fun _ =>
      bind (internalizeLetValue _) fun _ =>
        bind (mkNewFVarId _) fun _ => bind (modifyLCtx _) fun _ => pure _

theorem mkReturnErased
    : KeepsStore (LCNF.mkReturnErased (pu := .impure) : InternalizeM .impure _) :=
  lift CompilerM.KeepsStore.mkReturnErased

theorem withNormFVarResult
    (r : NormFVarResult)
    {x : FVarId → InternalizeM .impure (Code .impure)} (hx : ∀ y, KeepsStore (x y))
    : KeepsStore (LCNF.withNormFVarResult r x) := by
  unfold LCNF.withNormFVarResult
  split
  · exact hx _
  · exact mkReturnErased

theorem internalizeCode_all : ∀ c : Code .impure, KeepsStore (Internalize.internalizeCode c) := by
  apply Internalize.internalizeCode.induct
    (motive1 := fun d => KeepsStore (Internalize.internalizeFunDecl d))
    (motive2 := fun c => KeepsStore (Internalize.internalizeCode c))
  case case10 =>
    intro c ih₃ ih₂ ih₁
    rw [Internalize.internalizeCode]
    refine bind (normFVar _) fun _ =>
      withNormFVarResult _ fun _ =>
        bind (internalizeExpr _) fun _ => bind (mapM _ fun alt hm => ?_) fun _ => pure _
    split
    · exact bind (mapM _ fun _ _ => internalizeParam _) fun _ =>
        bind (ih₃ _ hm _ _ _ _ rfl) fun _ => pure _
    · exact bind (ih₂ _ hm _ rfl) fun _ => pure _
    · exact bind (ih₁ _ hm _ _ _ rfl) fun _ => pure _
  all_goals intros
  all_goals
    first
    | (
        rw [Internalize.internalizeFunDecl]
        exact bind (internalizeExpr _) fun _ =>
          bind (refreshBinderName _) fun _ =>
            bind (mapM _ fun _ _ => internalizeParam _) fun _ =>
              bind ‹_› fun _ => bind (mkNewFVarId _) fun _ => bind (modifyLCtx _) fun _ => pure _
      )
    | (
        rw [Internalize.internalizeCode]
        first
        | exact bind (internalizeArgs _) fun _ =>
            bind (mapM _ fun _ _ => internalizeParam _) fun _ =>
              bind ‹_› fun _ => pure _
        | exact bind (internalizeArgs _) fun _ => pure _
        | exact bind (internalizeLetDecl _) fun _ => bind ‹_› fun _ => pure _
        | exact bind ‹KeepsStore (Internalize.internalizeFunDecl _)› fun _ =>
            bind ‹_› fun _ => pure _
        | exact bind (normFVar _) fun _ => withNormFVarResult _ fun _ => pure _
        | exact bind (normFVar _) fun _ =>
            withNormFVarResult _ fun _ => bind (internalizeArgs _) fun _ => pure _
        | exact bind (internalizeExpr _) fun _ => pure _
        | exact bind (normFVar _) fun _ =>
            withNormFVarResult _ fun _ =>
              bind (normFVar _) fun _ =>
                withNormFVarResult _ fun _ =>
                  bind (internalizeExpr _) fun _ => bind ‹_› fun _ => pure _
        | exact bind (normFVar _) fun _ =>
            withNormFVarResult _ fun _ =>
              bind (normFVar _) fun _ => withNormFVarResult _ fun _ => bind ‹_› fun _ => pure _
        | exact bind (normFVar _) fun _ =>
            withNormFVarResult _ fun _ => bind (normArg _) fun _ => bind ‹_› fun _ => pure _
        | exact bind (normFVar _) fun _ => withNormFVarResult _ fun _ => bind ‹_› fun _ => pure _
      )

theorem internalize_go (d : Decl .impure) : KeepsStore (Decl.internalize.go d) := by
  unfold Decl.internalize.go DeclValue.mapCodeM
  refine bind (internalizeExpr _) fun _ =>
    bind (mapM _ fun _ _ => internalizeParam _) fun _ => bind ?_ fun _ => pure _
  split
  · exact bind (internalizeCode_all _) fun _ => pure _
  · exact pure _

end InternalizeM.KeepsStore

end Lean.Compiler.LCNF.Internalize

namespace Lean.Compiler.LCNF.CompilerM.KeepsStore

theorem internalize (d : Decl .impure) (S : FVarSubst .impure) (u : Bool)
    : KeepsStore (d.internalize S u) := by
  unfold Decl.internalize Internalize.InternalizeM.run' StateT.run'
  exact bind (Internalize.InternalizeM.KeepsStore.internalize_go d _ S) fun _ => pure _

end Lean.Compiler.LCNF.CompilerM.KeepsStore
