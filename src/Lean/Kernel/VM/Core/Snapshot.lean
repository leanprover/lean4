/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Kernel.VM.Core
import all Lean.Expr
import all Lean.Declaration
import all Lean.Environment
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.SpecProofs

/-! A successful decision remains valid after adding proof declarations.
Proof-field detection uses the declared result sort, so these declarations
must leave the proposition predicate unchanged at every arity. -/

namespace Lean.Kernel.VM.Core
open Lean

public inductive Change : Option ConstantInfo → Option ConstantInfo → Prop where
  | same {x} : Change x x
  | proof {t : TheoremVal} (h : ∀ i, (t.type.getForallBodyMaxDepth i matches .sort .zero) = false) :
      Change none (some (.thmInfo t))

public theorem Change.of_theorem {t : TheoremVal} (h : t.type.getForallBody.isProp = false) :
    Change none (some (.thmInfo t)) := by
  apply Change.proof
  intro i
  generalize t.type = e at h ⊢
  induction i generalizing e with
  | zero => cases e <;> first | rfl | exact h
  | succ i ih => cases e <;> first | rfl | exact h | exact ih _ h

public def Snapshot (a b : Kernel.Environment) := ∀ n : Name, Change (a.find? n) (b.find? n)

namespace Snapshot
open Lean.Kernel.VM.Spec

variable {a b : Kernel.Environment}

public theorem of_lookup (h : ∀ n, a.find? n = b.find? n) : Snapshot a b := by
  intro n
  rw [h n]
  exact .same

public theorem trans {c : Kernel.Environment} (ab : Snapshot a b) (bc : Snapshot b c) :
    Snapshot a c := by
  have compose {x y z} (xy : Change x y) (yz : Change y z) : Change x z := by
    cases xy with
    | same => exact yz
    | proof ht => cases yz; exact .proof ht
  exact fun n => compose (ab n) (bc n)

theorem lookup (h : Snapshot a b) (n : Name) :
    Decls.find? (.kernel a) n = Decls.find? (.kernel b) n ∨
    ∃ t : TheoremVal, (∀ i, returnsProp t.type i = false) ∧
      Decls.find? (.kernel a) n = none ∧ Decls.find? (.kernel b) n = some (.thmInfo t) := by
  have hn : Change (Decls.find? (.kernel a) n) (Decls.find? (.kernel b) n) := h n
  generalize Decls.find? (.kernel a) n = x at hn ⊢
  generalize Decls.find? (.kernel b) n = y at hn ⊢
  cases hn with
  | same => exact .inl rfl
  | proof ht => exact .inr ⟨_,ht,rfl,rfl⟩

theorem keep (h : Snapshot a b) {n : Name} {c : ConstantInfo}
    (hit : Decls.find? (.kernel a) n = some c) : Decls.find? (.kernel b) n = some c := by
  rcases h.lookup n with eq | ⟨_,_,noneAt,_⟩
  · exact eq.symm.trans hit
  · rw [noneAt] at hit
    contradiction

theorem propConst_eq (h : Snapshot a b) (n : Name) (k : Nat) :
    propConst (.kernel a) n k = propConst (.kernel b) n k := by
  unfold propConst
  rcases h.lookup n with eq | ⟨t,ht,ha,hb⟩
  · rw [eq]
  rw [ha,hb]
  exact (ht k).symm

theorem proofField_eq (h : Snapshot a b) (type : Expr) (i : Nat) :
    proofField (.kernel a) type i = proofField (.kernel b) type i := by
  simp only [proofField,h.propConst_eq]

theorem countData_eq (h : Snapshot a b) (c : ConstructorVal) (i : Nat) :
    dataFields.countData (.kernel a) c i = dataFields.countData (.kernel b) c i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [dataFields.countData,h.proofField_eq,ih]

theorem dataFields_eq (h : Snapshot a b) (n : Name) (i : Nat) :
    dataFields (.kernel a) n i = dataFields (.kernel b) n i := by
  simp only [dataFields,h.countData_eq]
  rcases h.lookup n with eq | ⟨_,_,ha,hb⟩
  · rw [eq]
  rw [ha,hb]

theorem literalLayout_eq (h : Snapshot a b) (n c : Name) (k : Nat) :
    literalLayout (.kernel a) n c k = literalLayout (.kernel b) n c k := by
  simp only [literalLayout,h.dataFields_eq]
  rcases h.lookup n with eq | ⟨_,_,ha,hb⟩
  · rw [eq]
    rcases h.lookup c with eq | ⟨_,_,ha,hb⟩
    · rw [eq]
    rw [ha,hb]
  rw [ha,hb]

theorem compareHead_eq (h : Snapshot a b) (x y : Spec.Value) :
    compareHead (.kernel a) x y = compareHead (.kernel b) x y := by
  cases x <;> cases y <;> simp only [compareHead,h.literalLayout_eq,h.dataFields_eq]

theorem sameData_eq (h : Snapshot a b) (f : Eval) (k : Nat) (xs ys : List Spec.Term) :
    sameData (.kernel a) f k xs ys = sameData (.kernel b) f k xs ys := by
  induction k generalizing xs ys with
  | zero => cases xs <;> cases ys <;> rfl
  | succ k ih => cases xs <;> cases ys <;> simp only [sameData,h.compareHead_eq,ih]

theorem isProp_eq (h : Snapshot a b) (t : Spec.Term) (k : Nat) :
    t.isProp (.kernel a) k = t.isProp (.kernel b) k := by
  induction t generalizing k <;> simp only [Spec.Term.isProp,h.propConst_eq, *]

theorem hasEqRec_eq (h : Snapshot a b) : hasEqRec (.kernel a) = hasEqRec (.kernel b) := by
  unfold hasEqRec
  rcases h.lookup ``Quot with eq | ⟨_,_,ha,hb⟩
  · rw [eq]
    rcases h.lookup ``Eq.rec with eq | ⟨_,_,ha,hb⟩
    · rw [eq]
    rw [ha,hb]
  rw [ha,hb]

-- An added liftIndepPr1 theorem can enable transport. Previous successes
-- still use the same definitions and constructor.
theorem hasTransport (h : Snapshot a b) (ok : hasQuotTransport (.kernel a)) :
    hasQuotTransport (.kernel b) := by
  unfold hasQuotTransport at ok ⊢
  cases ht : Decls.find? (.kernel a) ``Quot.liftIndepPr1 with
  | none => rw [ht] at ok; contradiction
  | some _ =>
    rw [ht] at ok
    rw [h.keep ht]
    rcases h.lookup ``PSigma.fst with eq | ⟨_,_,ha,hb⟩
    · rw [eq] at ok
      rcases h.lookup ``Quot.indep with eq | ⟨_,_,ha,hb⟩
      · rw [eq] at ok
        rcases h.lookup ``PSigma.mk with eq | ⟨_,_,ha,hb⟩
        · rw [eq] at ok; exact ok
        rw [ha] at ok
        rw [hb]
        exact ok
      rw [ha] at ok
      rw [hb]
      exact ok
    rw [ha] at ok
    rw [hb]
    exact ok

theorem eqRec_refines (h : Snapshot a b) (f : Eval) (ts : List Spec.Term) :
    Refines (eqRec (.kernel a) f ts) (eqRec (.kernel b) f ts) := by
  simp only [eqRec,h.isProp_eq,h.sameData_eq]
  split <;> try exact .refl
  intro v hv
  simp only [guard, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
  split at hv <;> try contradiction
  rename_i hd
  rw [ite_eq_left (hd.imp_left (fun hp => hp.imp_right (fun hq =>
    hq.imp_left (fun ht => ht.imp_right h.hasTransport))))]
  exact hv

theorem unfoldBytes_eq (h : Snapshot a b) :
    unfoldBytes (.kernel a) = unfoldBytes (.kernel b) := by
  funext f n ts
  unfold unfoldBytes
  rcases h.lookup n with eq | ⟨_,_,ha,hb⟩
  · rw [eq]
  rw [ha,hb]

theorem dispatch (h : Snapshot a b) (limit : Nat) (f : Eval) (n : Name) (k : Nat)
    (ts : List Spec.Term) {x y : Option Spec.Value} (same : Refines x y) :
    Refines (if let some op := primitive? (.kernel a) limit n k then op f ts else x)
      (if let some op := primitive? (.kernel b) limit n k then op f ts else y) := by
  by_cases special : n = ``Eq.rec ∧ k = 2
  · rcases special with ⟨rfl,rfl⟩
    simp only [primitive?,h.hasEqRec_eq]
    by_cases ok : hasEqRec (.kernel b)
    · rw [ite_eq_left ok,ite_eq_left ok]
      exact h.eqRec_refines _ _
    rw [ite_eq_right ok,ite_eq_right ok]
    exact same
  have eq : primitive? (.kernel a) limit n k = primitive? (.kernel b) limit n k := by
    simp only [primitive?,h.unfoldBytes_eq]
    split <;> try rfl
    exact False.elim (special ⟨rfl,rfl⟩)
  rw [eq]
  split <;> first | exact .refl | exact same

theorem recursor_eq (h : Snapshot a b) (f : Eval) (r : RecursorVal) (ts : List Spec.Term) :
    recursor (.kernel a) f r ts = recursor (.kernel b) f r ts := by
  unfold recursor
  rcases h.lookup r.getMajorInduct with eq | ⟨_,_,ha,hb⟩
  · rw [eq]
  rw [ha,hb]

theorem proofConstructor_eq (h : Snapshot a b) (type : Expr) (k : Nat) :
    proofConstructor? (.kernel a) type k = proofConstructor? (.kernel b) type k := by
  unfold proofConstructor?
  refine congrArg (fun c => bind _ c) ?_
  funext
  dsimp only
  split <;> try rfl
  rename_i n _ _
  rcases h.lookup n with eq | ⟨_,_,ha,hb⟩
  · rw [eq]
    split <;> try rfl
    refine congrArg (fun c => bind _ c) ?_
    funext
    split <;> try rfl
    rename_i c _
    rcases h.lookup c with eq | ⟨_,_,ha,hb⟩
    · rw [eq]
    rw [ha,hb]
  rw [ha,hb]

theorem constant_refines (h : Snapshot a b) (limit : Nat) (f : Eval)
    (n : Name) (k : Nat) (ts : List Spec.Term) :
    Refines (constant (.kernel a) limit f n k ts) (constant (.kernel b) limit f n k ts) := by
  unfold constant
  apply h.dispatch
  have look : Refines (Decls.find? (.kernel a) n) (Decls.find? (.kernel b) n) :=
    fun _ e => h.keep e
  refine look.bind fun info => Refines.refl.bind fun _ => ?_
  split <;> first | exact .refl | rw [h.proofConstructor_eq]; exact .refl |
    rw [h.recursor_eq]; exact .refl

theorem project_eq (h : Snapshot a b) (f : Eval) (s : Name) (i : Nat)
    (ts : List Spec.Term) (v : Spec.Value) :
    project (.kernel a) f s i ts v = project (.kernel b) f s i ts v := by
  cases v <;> try rfl
  rename_i n _
  rw [project,project]
  rcases h.lookup n with eq | ⟨_,_,ha,hb⟩
  · rw [eq]
  rw [ha,hb]

theorem refines_trans {α : Type} {x y z : Option α} (xy : Refines x y) (yz : Refines y z) :
    Refines x z := fun _ h => yz (xy h)

theorem mono (h : Snapshot a b) (limit k : Nat) :
    Spec.Extends (Spec.eval (.kernel a) limit k) (Spec.eval (.kernel b) limit k) := by
  induction k with
  | zero => intro t ts; exact .refl
  | succ k ih =>
    intro t ts
    rw [Spec.eval,Spec.eval]
    cases t <;> first | exact .refl | exact ih _ _ |
      exact refines_trans (constant_mono ih _ _ _) (h.constant_refines _ _ _ _ _) |
      exact (ih _ _).bind (fun v => refines_trans (project_mono ih _ _ _ v) (by rw [h.project_eq]; exact .refl)) |
      (rename_i l; cases l <;> exact .refl) | cases ts <;> first | exact .refl | exact ih _ _

theorem evalBool_eq (h : Snapshot a b) {e : Expr} {k : Nat}
    (ok : Spec.evalBool (.kernel a) e k ≠ .undef) :
    Spec.evalBool (.kernel b) e k = Spec.evalBool (.kernel a) e k := by
  unfold Spec.evalBool at ok ⊢
  split <;> try rfl
  split at ok <;> try contradiction
  cases hit : Spec.eval (.kernel a) _ k (Spec.term e) [] with
  | none => rw [hit] at ok; contradiction
  | some _ => rw [h.mono _ _ _ _ hit]

end Snapshot

public theorem Session.eval_snapshot {a b : Kernel.Environment} (s : Session a) {e : Expr} {fuel : Nat}
    (h : Snapshot a b) (ok : (s.eval e fuel).1 ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel b) e n = (s.eval e fuel).1 := by
  obtain ⟨k,success⟩ := s.eval_sound ok
  exact ⟨k,(h.evalBool_eq (success ▸ ok)).trans success⟩

end Lean.Kernel.VM.Core
