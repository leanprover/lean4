module

public import Verif.VerifiedLcnfImpure.Base.CompilerM
import all Lean.Util.Trace
import all Lean.Data.Options
import all Init.Meta.Defs
import all Verif.VerifiedLcnfImpure.Base.CompilerM

/-! Programs that change at most the environment of the `CompilerM` state (`CompilerM.EnvOnly`). -/

@[expose] public section

namespace Lean.Compiler.LCNF

/-- A successful run of `x` changes at most the environment. -/
def CompilerM.EnvOnly {α} (x : CompilerM α) : Prop :=
  ∀ c s a s', x c s = .ok (a, s') → s' = { s with env := s'.env }

/-- Tracing is disabled in the replacement `CompilerM`, which has no options. -/
theorem CompilerM.isTracingEnabledFor_eq (cls : Name)
    : (isTracingEnabledFor cls : CompilerM Bool) = pure false := by
  funext c s; rfl

namespace CompilerM.EnvOnly

theorem pure {α} (a : α) : EnvOnly (Pure.pure a : CompilerM α) := by
  intro c s b s' h
  cases h
  rfl

theorem bind
    {α β} {x : CompilerM α} {f : α → CompilerM β} (hx : EnvOnly x) (hf : ∀ a, EnvOnly (f a))
    : EnvOnly (x >>= f) := by
  intro c s b s' h
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · next r h₁ =>
      obtain ⟨a, s₁⟩ := r
      rw [hf a c s₁ b s' h, hx c s a s₁ h₁]

theorem getEnv : EnvOnly (Lean.getEnv : CompilerM Environment) := by
  intro c s a s' h
  cases h
  rfl

theorem modifyEnv (f : Environment → Environment)
    : EnvOnly (Lean.modifyEnv f : CompilerM Unit) := by
  intro c s a s' h
  cases h
  rfl

/-- A program that restores the state it started in after running `x` changes nothing. -/
theorem restore {α β} (x : CompilerM α) {f : α → CompilerM β} (hf : ∀ a, EnvOnly (f a))
    : EnvOnly (do let s ← MonadState.get; let a ← x; MonadStateOf.set s; f a) := by
  intro c s b s' h
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, MonadState.get, getThe,
      MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, MonadStateOf.set,
      StateT.set]
    at h
  split at h
  · cases h
  · next r hr =>
      cases hr
      split at h
      · cases h
      · exact hf _ c s b s' h

theorem forM {α} (xs : Array α) {f : α → CompilerM PUnit} (hf : ∀ a, EnvOnly (f a))
    : EnvOnly (xs.forM f) := by
  rcases xs with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  induction l with
  | nil => exact pure _
  | cons a l ih => exact bind (hf a) fun _ => ih

/-- A program that restores the state it started in, except for the environment, after `x`. -/
theorem keepEnv {α β} (x : CompilerM α) {f : α → CompilerM β} (hf : ∀ a, EnvOnly (f a))
    : EnvOnly (do
      let s ← MonadState.get
      let a ← x
      modify fun s' => { s with env := s'.env }
      f a) := by
  intro c s b s' h
  simp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, MonadState.get, getThe,
      MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet]
    at h
  split at h
  · cases h
  · next r hr =>
      cases hr
      split at h
      · cases h
      · next r' _ => rw [hf _ c _ b s' h]

theorem forIn
    {α β} (xs : Array α) (b : β) {f : α → β → CompilerM (ForInStep β)} (hf : ∀ a b, EnvOnly (f a b))
    : EnvOnly (ForIn.forIn xs b f) := by
  rcases xs with ⟨l⟩
  rw [← Array.forIn_toList]
  induction l generalizing b with
  | nil => exact pure _
  | cons a l ih =>
    simp only [List.forIn_cons]
    refine bind (hf a b) fun r => ?_
    rcases r with b' | b'
    · exact pure _
    · exact ih b'

end CompilerM.EnvOnly

end Lean.Compiler.LCNF
