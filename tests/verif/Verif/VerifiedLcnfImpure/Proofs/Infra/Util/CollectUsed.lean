module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Std.Data.HashSet.Lemmas
import all Lean.Compiler.LCNF.Basic

/-!
`collectUsed` collects the free variables of code whose type annotations are closed
(`Code.TypesClosed`), and it keeps the variables collected before.
-/

@[expose] public section

namespace Lean.FVarIdHashSet

theorem contains_insert (s : FVarIdHashSet) (x y : FVarId)
    : (s.insert x).contains y = (y == x || s.contains y) := by
  grind

theorem contains_empty (y : FVarId) : (({} : FVarIdHashSet)).contains y = false := by
  have key : (({} : Std.HashSet FVarId)).contains y = false := Std.HashSet.contains_empty
  exact key

theorem contains_insert_of_eq {s : FVarIdHashSet} {x y : FVarId} (h : y = x)
    : (s.insert x).contains y = true := by
  simp [contains_insert, h]

theorem contains_insert_of_contains {s : FVarIdHashSet} {x y : FVarId} (h : s.contains y = true)
    : (s.insert x).contains y = true := by
  simp [contains_insert, h]

end Lean.FVarIdHashSet

namespace Lean.Compiler.LCNF

open Sem FVarIdHashSet

private theorem collectType_of_closed {e : Expr} (h : e.hasFVar = false) (s : FVarIdHashSet)
    : collectType e s = s := by
  unfold collectType; simp [h]

private theorem collectArg_contains
    (a : Arg .impure) {s : FVarIdHashSet} {y : FVarId} (h : s.contains y = true ∨ a = .fvar y)
    : (collectArg a s).contains y = true := by
  cases a with
  | erased => simpa [collectArg] using h
  | fvar x =>
    rcases h with h | h
    · exact contains_insert_of_contains h
    · cases h; exact contains_insert_of_eq rfl
  | type _ h => nomatch h

private theorem collectArgs_contains
    (as : Array (Arg .impure))
    {s : FVarIdHashSet} {y : FVarId} (h : s.contains y = true ∨ Arg.fvar y ∈ as)
    : (collectArgs as s).contains y = true := by
  rcases as with ⟨l⟩
  simp only [collectArgs, List.foldl_toArray', List.mem_toArray] at h ⊢
  induction l generalizing s with
  | nil => simpa using h
  | cons a l ih =>
    simp only [List.foldl_cons]
    refine ih ?_
    rcases h with h | h
    · exact .inl (collectArg_contains a (.inl h))
    · rcases List.mem_cons.1 h with h | h
      · exact .inl (collectArg_contains a (.inr h.symm))
      · exact .inr h

private theorem collectLetValue_contains
    (v : LetValue .impure)
    {s : FVarIdHashSet} {y : FVarId} (h : s.contains y = true ∨ LetValue.fv v y)
    : (collectLetValue v s).contains y = true := by
  rcases h with h | h
  · cases v <;> simp only [collectLetValue]
      <;> first
        | exact h
        | exact collectArgs_contains _ (.inl h)
        | exact collectArgs_contains _ (.inl (contains_insert_of_contains h))
        | exact contains_insert_of_contains h
  · cases v <;> simp only [LetValue.fv] at h <;> simp only [collectLetValue]
    all_goals
      first
      | exact collectArgs_contains _ (.inr h)
      | exact contains_insert_of_eq h
      | (
          rcases h with h | h
          · exact collectArgs_contains _ (.inl (contains_insert_of_eq h))
          · exact collectArgs_contains _ (.inr h)
        )
      | exact h.elim

private theorem collectParams_of_closed
    {ps : Array (Param .impure)} (h : ∀ p ∈ ps.toList, p.type.hasFVar = false) (s : FVarIdHashSet)
    : collectParams ps s = s := by
  rcases ps with ⟨l⟩
  simp only [collectParams, List.foldl_toArray'] at h ⊢
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons, collectType_of_closed (h p (by simp))]
    exact ih s (fun q hq => h q (by simp [hq]))

theorem CodeDecl.collectUsed_let_contains
    (d : LetDecl .impure) (hd : d.type.hasFVar = false)
    {s : FVarIdHashSet} {y : FVarId} (h : s.contains y = true ∨ LetValue.fv d.value y)
    : (CodeDecl.collectUsed (.let d) s).contains y = true := by
  simp only [CodeDecl.collectUsed, collectType_of_closed hd]
  exact collectLetValue_contains _ h

theorem foldl_contains
    {f : FVarIdHashSet → Alt .impure → FVarIdHashSet} {P : Alt .impure → FVarId → Prop} {y : FVarId}
    : ∀ (l : List (Alt .impure)) (init : FVarIdHashSet),
      (∀ a ∈ l, ∀ s, s.contains y = true ∨ P a y → (f s a).contains y = true)
        → init.contains y = true ∨ (∃ a ∈ l, P a y)
        → (l.foldl f init).contains y = true
  | [], _, _, h => by simpa using h
  | a :: l, init, hf, h => by
    simp only [List.foldl_cons]
    refine foldl_contains l _ (fun b hb => hf b (List.mem_cons_of_mem _ hb)) ?_
    rcases h with h | ⟨b, hb, hP⟩
    · exact .inl (hf a List.mem_cons_self _ (.inl h))
    · grind

theorem Code.collectUsed_contains
    (c : Code .impure) (hc : Code.TypesClosed c)
    {s : FVarIdHashSet} {y : FVarId} (h : s.contains y = true ∨ Code.fv c y)
    : (Code.collectUsed c s).contains y = true := by
  cases c with
  | «let» d k =>
    obtain ⟨hd, hk⟩ := hc
    simp only [Code.collectUsed]
    refine Code.collectUsed_contains k hk ?_
    rcases h with h | h | ⟨-, h⟩
    · exact .inl (collectLetValue_contains _ (.inl (by rw [collectType_of_closed hd]; exact h)))
    · exact .inl (collectLetValue_contains _ (.inr h))
    · exact .inr h
  | jp decl k =>
    obtain ⟨ht, hps, hb, hk⟩ := (Sem.Code.typesClosed_jp decl k).1 hc
    simp only [Code.collectUsed, FunDecl.collectUsed, collectType_of_closed ht,
      collectParams_of_closed hps]
    refine Code.collectUsed_contains k hk ?_
    rcases h with h | h
    · exact .inl (Code.collectUsed_contains _ hb (.inl h))
    · rcases (Sem.Code.fv_jp decl k y).1 h with ⟨-, h'⟩ | h'
      · exact .inl (Code.collectUsed_contains _ hb (.inr h'))
      · exact .inr h'
  | cases cs =>
    obtain ⟨hrt, hall⟩ := (Sem.Code.typesClosed_cases cs).1 hc
    simp only [Code.collectUsed]
    rw [← Array.foldl_toList]
    refine foldl_contains (P := fun a y => Code.fv a.getCode y) _ _ (fun a ha s' h' => ?_) ?_
    · have ha' : a ∈ cs.alts := by simpa using ha
      cases a with
      | ctorAlt _ k => exact Code.collectUsed_contains k (hall _ ha') h'
      | default k => exact Code.collectUsed_contains k (hall _ ha') h'
      | alt _ _ _ h => nomatch h
    · erw [collectType_of_closed hrt]
      rcases h with h | h
      · exact .inl (contains_insert_of_contains h)
      · rcases (Sem.Code.fv_cases cs y).1 h with h | ⟨a, ha, h⟩
        · exact .inl (contains_insert_of_eq h)
        · exact .inr ⟨a, by simpa using ha, h⟩
  | «return» x =>
    simp only [Code.collectUsed]
    rcases h with h | h
    · exact contains_insert_of_contains h
    · exact contains_insert_of_eq h
  | letValues ps _ as k _ =>
    obtain ⟨hps, hk⟩ := hc
    simp only [Code.collectUsed, collectParams_of_closed hps]
    refine Code.collectUsed_contains k hk ?_
    rcases h with h | h | ⟨-, h⟩
    · exact .inl (collectArgs_contains _ (.inl h))
    · exact .inl (collectArgs_contains _ (.inr h))
    · exact .inr h
  | returnValues as _ =>
    simp only [Code.collectUsed]
    exact collectArgs_contains _ h
  | unreach t =>
    simp only [Code.collectUsed, collectType_of_closed (show t.hasFVar = false from hc)]
    exact h.resolve_right id
  | jmp j as =>
    simp only [Code.collectUsed]
    rcases h with h | h
    · exact collectArgs_contains _ (.inl (contains_insert_of_contains h))
    · exact collectArgs_contains _ (.inr h)
  | oset x i a k =>
    unfold Code.collectUsed
    refine Code.collectUsed_contains k hc.2 ?_
    rcases h with h | rfl | h | h
    · cases a <;> simp [contains_insert, h]
    · cases a <;> simp [contains_insert]
    · subst h; simp [contains_insert]
    · exact .inr h
  | uset x i z k | sset x i o z t k =>
    simp only [Code.collectUsed]
    refine Code.collectUsed_contains k hc.2 ?_
    rcases h with h | rfl | rfl | h
    all_goals first | exact .inr h | simp [contains_insert, *]
  | setTag x _ k | inc x _ _ _ k | dec x _ _ _ _ k | del x k =>
    simp only [Code.collectUsed]
    refine Code.collectUsed_contains k hc.2 ?_
    rcases h with h | rfl | h
    all_goals first | exact .inr h | simp [contains_insert, *]
  | «fun» _ _ h => nomatch h
termination_by sizeOf c

end Lean.Compiler.LCNF
