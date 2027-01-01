module

public import Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Basic

/-! `attachCodeDecls` as a right fold of `attachCodeDecl`, and `mapIdxM` with a pure function. -/

@[expose] public section

private theorem List.mapIdxM_go_pure
    {m : Type v → Type w} [Monad m] [LawfulMonad m] {α : Type u} {β : Type v} (g : Nat → α → β)
    : ∀ (bs : List α) (acc : Array β),
      List.mapIdxM.go (m := m) (fun i a => pure (g i a)) bs acc
        = pure (List.mapIdxM.go (m := Id) (fun i a => pure (g i a)) bs acc).run
  | [], acc => rfl
  | a :: as, acc => by
    simp only [List.mapIdxM.go, pure_bind]
    exact List.mapIdxM_go_pure g as _

theorem Array.mapIdxM_pure
    {m : Type v → Type w} [Monad m] [LawfulMonad m]
    {α : Type u} {β : Type v} (xs : Array α) (g : Nat → α → β)
    : xs.mapIdxM (m := m) (fun i a => pure (g i a)) = pure (xs.mapIdx g) := by
  rcases xs with ⟨xs⟩
  rw [List.mapIdxM_toArray, Array.mapIdx, List.mapIdxM_toArray]
  simp only [List.mapIdxM]
  rw [List.mapIdxM_go_pure (m := m), map_pure]
  rfl

namespace Lean.Compiler.LCNF

/-- `attachCodeDecl d k` prefixes `k` with the declaration `d`. -/
def attachCodeDecl : CodeDecl pu → Code pu → Code pu
  | .let decl, k => .let decl k
  | .letValues ps f as h, k => .letValues ps f as k h
  | .fun decl h, k => .fun decl k h
  | .jp decl, k => .jp decl k
  | .oset fvarId idx y h, k => .oset fvarId idx y k h
  | .uset fvarId idx y h, k => .uset fvarId idx y k h
  | .sset fvarId idx offset y ty h, k => .sset fvarId idx offset y ty k h
  | .setTag fvarId cidx h, k => .setTag fvarId cidx k h
  | .inc fvarId n check persistent h, k => .inc fvarId n check persistent k h
  | .dec fvarId n check persistent objs? h, k => .dec fvarId n check persistent objs? k h
  | .del fvarId h, k => .del fvarId k h

private theorem attachCodeDecls_go_eq (ds : Array (CodeDecl pu))
    : ∀ (i : Nat) (k : Code pu),
      i ≤ ds.size → attachCodeDecls.go ds i k = (ds.toList.take i).foldr attachCodeDecl k
  | 0, k, _ => by simp [attachCodeDecls.go]
  | i + 1, k, h => by
    have hi : i < ds.size := by omega
    have : attachCodeDecls.go ds (i + 1) k = attachCodeDecls.go ds i (attachCodeDecl ds[i] k) := by
      rw [attachCodeDecls.go]
      simp only [Nat.add_sub_cancel, show i + 1 > 0 by omega, ↓ reduceIte, getElem!_pos ds i hi]
      cases ds[i] <;> rfl
    rw [this, attachCodeDecls_go_eq ds i _ (by omega), List.take_add_one]
    simp [List.foldr_append, hi]

theorem attachCodeDecls_eq_foldr (ds : Array (CodeDecl pu)) (k : Code pu)
    : attachCodeDecls ds k = ds.toList.foldr attachCodeDecl k := by
  rw [attachCodeDecls, attachCodeDecls_go_eq ds ds.size k (Nat.le_refl _)]
  rw [← Array.length_toList, List.take_length]

theorem attachCodeDecls_append (ds₁ ds₂ : Array (CodeDecl pu)) (k : Code pu)
    : attachCodeDecls (ds₁ ++ ds₂) k = attachCodeDecls ds₁ (attachCodeDecls ds₂ k) := by
  simp [attachCodeDecls_eq_foldr, List.foldr_append]

@[simp]
theorem attachCodeDecls_empty (k : Code pu) : attachCodeDecls #[] k = k := by
  simp [attachCodeDecls_eq_foldr]

theorem attachCodeDecls_push (ds : Array (CodeDecl pu)) (d : CodeDecl pu) (k : Code pu)
    : attachCodeDecls (ds.push d) k = attachCodeDecls ds (attachCodeDecl d k) := by
  simp [attachCodeDecls_eq_foldr, List.foldr_append]

end Lean.Compiler.LCNF
