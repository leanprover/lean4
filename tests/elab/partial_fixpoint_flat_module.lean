module

/-!
A downstream `module` can define its own flat CCPO for `partial_fixpoint` (here on `Except String`,
with a fixed error as bottom) and discharge the hypothesis of `admissible_flatOrder` without
`import all Init.Internal.Order.Basic`.
-/

open Lean.Order

@[expose] public section

def M (α : Type) := Except String α

instance : Monad M := inferInstanceAs (Monad (Except String))

def M.bot {α : Type} : M α := .error "nontermination"

instance {α : Type} : PartialOrder (M α) := inferInstanceAs (PartialOrder (FlatOrder (M.bot (α := α))))
instance {α : Type} : CCPO (M α) := inferInstanceAs (CCPO (FlatOrder (M.bot (α := α))))

instance : MonoBind M where
  bind_mono_left h := by
    cases h
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right {_ _ a _ _} h := by
    cases a
    · exact FlatOrder.rel.refl
    · exact h _

theorem M.admissible_eq_ok {α : Type} (P : Prop) (y : α) :
    admissible (fun (x : M α) => x = .ok y → P) :=
  admissible_flatOrder (b := (M.bot (α := α))) (fun x => x = .ok y → P)
    (fun h => nomatch (show (M.bot : M α) = .ok y from h))

end

def collatz (n : Nat) : M Nat :=
  if n ≤ 1 then pure 0
  else do
    let k ← collatz (if n % 2 = 0 then n / 2 else 3 * n + 1)
    pure (k + 1)
partial_fixpoint

theorem collatz_ok_zero (n k : Nat) (h : collatz n = .ok k) : k = 0 → n ≤ 1 := by
  revert n k
  refine collatz.fixpoint_induct (fun f => ∀ n k, f n = .ok k → k = 0 → n ≤ 1) ?adm ?step
  case adm =>
    exact admissible_pi_apply (P := fun n (x : M Nat) => ∀ k, x = .ok k → k = 0 → n ≤ 1)
      (fun n => admissible_pi _ (fun k => M.admissible_eq_ok _ k))
  case step =>
    intro f _ _ n k h hk
    simp only at h
    split at h
    · assumption
    · change Except.bind (f _) (fun k => Except.ok (k + 1)) = _ at h
      revert h
      cases f (if n % 2 = 0 then n / 2 else 3 * n + 1) <;> intro h <;> cases h
      omega
