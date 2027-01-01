/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Kernel.VM.Core
import all Init.System.ST
import all Init.System.IO
import all Init.Meta.Defs
import all Lean.Expr
import all Lean.Level
import all Lean.Data.KVMap
import all Lean.Declaration
import all Lean.Environment
import all Lean.ConstMap
import all Lean.Data.PersistentHashMap
import all Lean.Kernel.VM.ValueEq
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

local instance : DecidableEq Substring.Raw := fun x y => by
  cases x; cases y; simp only [Substring.Raw.mk.injEq]; exact inferInstance

def sourceInfoEq (x y : SourceInfo) : Decidable (x = y) :=
  match x, y with
  | .original l₁ p₁ t₁ e₁, .original l₂ p₂ t₂ e₂ =>
    decidable_of_iff (l₁ = l₂ ∧ p₁ = p₂ ∧ t₁ = t₂ ∧ e₁ = e₂)
      ⟨fun ⟨h1, h2, h3, h4⟩ => by subst h1 h2 h3 h4; rfl, fun h => by cases h; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  | .synthetic s₁ e₁ c₁, .synthetic s₂ e₂ c₂ =>
    decidable_of_iff (s₁ = s₂ ∧ e₁ = e₂ ∧ c₁ = c₂)
      ⟨fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; rfl, fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
  | .none, .none => isTrue rfl
  | .original .., .synthetic .. | .original .., .none
  | .synthetic .., .original .. | .synthetic .., .none
  | .none, .original .. | .none, .synthetic .. => isFalse (fun h => by cases h)
local instance : DecidableEq SourceInfo := sourceInfoEq

def preresolvedEq (x y : Syntax.Preresolved) : Decidable (x = y) :=
  match x, y with
  | .namespace n₁, .namespace n₂ =>
    decidable_of_iff (n₁ = n₂) ⟨fun h => by subst h; rfl, fun h => by cases h; rfl⟩
  | .decl n₁ f₁, .decl n₂ f₂ =>
    decidable_of_iff (n₁ = n₂ ∧ f₁ = f₂)
      ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  | .namespace .., .decl .. | .decl .., .namespace .. => isFalse (fun h => by cases h)
local instance : DecidableEq Syntax.Preresolved := preresolvedEq

noncomputable def syntaxWeight : Syntax → Nat
  | .node _ _ as => as.foldl (fun acc s => acc + syntaxWeight s + 1) 1
  | _ => 1

theorem syntaxWeight_mem {s : Syntax} {as : Array Syntax} (h : s ∈ as) :
    syntaxWeight s < as.foldl (fun acc u => acc + syntaxWeight u + 1) 1 := by
  rcases as with ⟨xs⟩
  have hmem : s ∈ xs := h.val
  rw [← Array.foldl_toList]
  suffices ∀ init, s ∈ xs → init + syntaxWeight s < xs.foldl (fun acc u => acc + syntaxWeight u + 1) init by
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ 1) (this 1 hmem)
  clear h hmem
  induction xs with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro init hm
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · suffices ∀ l k, k ≤ List.foldl (fun acc u => acc + syntaxWeight u + 1) k l by
        exact Nat.lt_of_lt_of_le (by omega) (this tl (init + syntaxWeight s + 1))
      intro l
      induction l with
      | nil => intro k; exact Nat.le_refl k
      | cons u us ihu => intro k; exact Nat.le_trans (by dsimp only; omega) (ihu _)
    · exact Nat.lt_of_le_of_lt (by omega) (ih (init + syntaxWeight hd + 1) htl)

def syntaxEq (x y : Syntax) : Decidable (x = y) :=
  match x, y with
  | .missing, .missing => isTrue rfl
  | .node i₁ k₁ as₁, .node i₂ k₂ as₂ =>
    letI := Lean.Kernel.VM.Memo.arrays as₁ as₂ (fun u _ v => syntaxEq u v)
    decidable_of_iff (i₁ = i₂ ∧ k₁ = k₂ ∧ as₁ = as₂) (by simp [Syntax.node.injEq])
  | .atom i₁ v₁, .atom i₂ v₂ =>
    decidable_of_iff (i₁ = i₂ ∧ v₁ = v₂) (by simp [Syntax.atom.injEq])
  | .ident i₁ r₁ v₁ p₁, .ident i₂ r₂ v₂ p₂ =>
    decidable_of_iff (i₁ = i₂ ∧ r₁ = r₂ ∧ v₁ = v₂ ∧ p₁ = p₂) (by simp [Syntax.ident.injEq])
  | .missing, .node .. | .missing, .atom .. | .missing, .ident ..
  | .node .., .missing | .node .., .atom .. | .node .., .ident ..
  | .atom .., .missing | .atom .., .node .. | .atom .., .ident ..
  | .ident .., .missing | .ident .., .node .. | .ident .., .atom .. => isFalse (fun h => by cases h)
termination_by syntaxWeight x
decreasing_by
  simp_wf
  simp only [syntaxWeight]
  exact syntaxWeight_mem ‹_ ∈ as₁›
local instance : DecidableEq Syntax := syntaxEq

def dataValueEq (x y : DataValue) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> infer_instance
local instance : DecidableEq DataValue := dataValueEq

local instance : DecidableEq KVMap := fun x y => by
  cases x; cases y; simp only [KVMap.mk.injEq]; exact inferInstance
local instance : DecidableEq LevelMVarId := fun x y => by
  cases x; cases y; simp only [LevelMVarId.mk.injEq]; exact inferInstance

def levelEq (x y : Level) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> try exact inferInstance
  case succ u v => exact levelEq u v
  case max u₁ u₂ v₁ v₂ | imax u₁ u₂ v₁ v₂ =>
    letI := levelEq u₁ v₁; letI := levelEq u₂ v₂; exact inferInstance
local instance : DecidableEq Level := levelEq

local instance : DecidableEq FVarId := fun x y => by
  cases x; cases y; simp only [FVarId.mk.injEq]; exact inferInstance
local instance : DecidableEq MVarId := fun x y => by
  cases x; cases y; simp only [MVarId.mk.injEq]; exact inferInstance

def binderInfoEq (x y : BinderInfo) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> infer_instance
local instance : DecidableEq BinderInfo := binderInfoEq
local instance : DecidableEq Literal := Lean.Kernel.VM.Memo.litDec

def exprEq (x y : Expr) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> try exact inferInstance
  all_goals repeat' first
    | exact inferInstance
    | refine @instDecidableAnd _ _ ?_ ?_
    | exact exprEq _ _
local instance : DecidableEq Expr := exprEq

def hintsEq (x y : ReducibilityHints) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> infer_instance
local instance : DecidableEq ReducibilityHints := hintsEq

def safetyEq (x y : DefinitionSafety) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> infer_instance
local instance : DecidableEq DefinitionSafety := safetyEq

def quotKindEq (x y : QuotKind) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> infer_instance
local instance : DecidableEq QuotKind := quotKindEq

local instance : DecidableEq ConstantVal := fun x y => by
  cases x; cases y; simp only [ConstantVal.mk.injEq]; exact inferInstance
local instance : DecidableEq AxiomVal := fun x y => by
  cases x; cases y; simp only [AxiomVal.mk.injEq]; exact inferInstance
local instance : DecidableEq DefinitionVal := fun x y => by
  cases x; cases y; simp only [DefinitionVal.mk.injEq]; exact inferInstance
local instance : DecidableEq TheoremVal := fun x y => by
  cases x; cases y; simp only [TheoremVal.mk.injEq]; exact inferInstance
local instance : DecidableEq OpaqueVal := fun x y => by
  cases x; cases y; simp only [OpaqueVal.mk.injEq]; exact inferInstance
local instance : DecidableEq InductiveVal := fun x y => by
  cases x; cases y; simp only [InductiveVal.mk.injEq]; exact inferInstance
local instance : DecidableEq ConstructorVal := fun x y => by
  cases x; cases y; simp only [ConstructorVal.mk.injEq]; exact inferInstance
local instance : DecidableEq RecursorRule := fun x y => by
  cases x; cases y; simp only [RecursorRule.mk.injEq]; exact inferInstance
local instance : DecidableEq RecursorVal := fun x y => by
  cases x; cases y; simp only [RecursorVal.mk.injEq]; exact inferInstance
local instance : DecidableEq QuotVal := fun x y => by
  cases x; cases y; simp only [QuotVal.mk.injEq]; exact inferInstance

def constInfoEq (x y : ConstantInfo) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> infer_instance
local instance : DecidableEq ConstantInfo := constInfoEq

def sameConst (x y : @& ConstantInfo) : Bool :=
  letI := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ => inferInstance
  decide (x = y)

theorem sameConst_iff {x y : ConstantInfo} : sameConst x y = true ↔ x = y := by
  unfold sameConst
  letI := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ => inferInstance
  exact decide_eq_true_iff

def nodeEq (x y : @& PersistentHashMap.Node Name ConstantInfo) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ =>
    match x, y with
    | .entries es₁, .entries es₂ =>
      letI := Lean.Kernel.VM.Memo.arrays es₁ es₂ fun u _ v =>
        match u, v with
        | .null, .null => isTrue rfl
        | .entry k₁ v₁, .entry k₂ v₂ =>
          letI := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) v₁ v₂ fun _ => inferInstance
          decidable_of_iff (k₁ = k₂ ∧ v₁ = v₂) (by simp)
        | .ref n₁, .ref n₂ =>
          letI := nodeEq n₁ n₂
          decidable_of_iff (n₁ = n₂) (by simp)
        | .null, .entry .. | .null, .ref .. | .entry .., .null | .entry .., .ref ..
        | .ref .., .null | .ref .., .entry .. => isFalse nofun
      decidable_of_iff (es₁ = es₂) (by simp)
    | .collision ks₁ vs₁ _, .collision ks₂ vs₂ _ =>
      letI := Lean.Kernel.VM.Memo.arrays ks₁ ks₂ fun _ _ _ => inferInstance
      letI := Lean.Kernel.VM.Memo.arrays vs₁ vs₂ fun v₁ _ v₂ =>
        withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) v₁ v₂ fun _ => inferInstance
      decidable_of_iff (ks₁ = ks₂ ∧ vs₁ = vs₂) (by simp)
    | .entries .., .collision .. | .collision .., .entries .. => isFalse nofun
termination_by sizeOf x
decreasing_by
  rename_i h
  have hlt := Array.sizeOf_lt_of_mem h
  simp_wf
  exact Nat.lt_trans (by simp +arith : sizeOf n₁ < sizeOf (PersistentHashMap.Entry.ref n₁))
    (Nat.lt_trans hlt (by simp +arith))

def sameNode (x y : @& PersistentHashMap.Node Name ConstantInfo) : Bool :=
  letI := nodeEq x y
  decide (x = y)

theorem sameNode_iff {x y : PersistentHashMap.Node Name ConstantInfo} :
    sameNode x y = true ↔ x = y := by
  unfold sameNode
  letI := nodeEq x y
  exact decide_eq_true_iff

public def sameLocalMap (a b : @& Kernel.Environment) : Bool :=
  sameNode a.constants.map₂.root b.constants.map₂.root

inductive NodeChange (map₁ : ImportedConsts ConstantInfo) (k : Name) :
    Option ConstantInfo → Option ConstantInfo → Prop where
  | same {x} : NodeChange map₁ k x x
  | thm {t : TheoremVal} (hp : t.type.getForallBody.isProp = false)
      (hm : map₁.findConstCached? k = none) :
      NodeChange map₁ k none (some (.thmInfo t))

theorem NodeChange.toChange {map₁₁ map₁₂ : ImportedConsts ConstantInfo} {k : Name}
    {x y : Option ConstantInfo} (hbase : map₁₁ = map₁₂)
    (h : NodeChange map₁₁ k x y) :
    Change (x <|> map₁₁.findConstCached? k) (y <|> map₁₂.findConstCached? k) := by
  subst hbase
  cases h with
  | same => exact .same
  | thm hp hm =>
    change Change (none <|> map₁₁.findConstCached? k) (some (.thmInfo _) <|> map₁₁.findConstCached? k)
    rw [hm]
    exact Change.of_theorem hp

def validNew (map₁ : @& ImportedConsts ConstantInfo) (k : @& Name) (v : @& ConstantInfo) : Bool :=
  match v with
  | .thmInfo t => !t.type.getForallBody.isProp && (map₁.findConstCached? k).isNone
  | _ => false

theorem validNew_some {map₁ : ImportedConsts ConstantInfo} {k : Name} {v : ConstantInfo}
    (hv : validNew map₁ k v = true) : NodeChange map₁ k none (some v) := by
  cases v <;> simp [validNew, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
  exact .thm hv.1 hv.2

theorem validNew_change {map₁ : ImportedConsts ConstantInfo} {k k' : Name} {v : ConstantInfo}
    (hv : validNew map₁ k' v = true) :
    NodeChange map₁ k none (if k == k' then some v else none) := by
  by_cases hk : k == k'
  · have heq : k = k' := eq_of_beq hk
    subst heq
    rw [ite_eq_left hk]
    exact validNew_some hv
  · rw [ite_eq_right hk]
    exact .same

def allRange (n : Nat) (p : (i : Nat) → i < n → Bool) : Bool :=
  go 0
where
  go (i : Nat) : Bool :=
    if h : i < n then p i h && go (i + 1) else true
  termination_by n - i
  decreasing_by omega

theorem allRange_go_iff {n : Nat} {p : (i : Nat) → i < n → Bool} (start : Nat) :
    allRange.go n p start = true ↔ ∀ i (h : i < n), start ≤ i → p i h = true := by
  rw [allRange.go.eq_def]
  by_cases hi : start < n
  · rw [dite_eq_left hi, Bool.and_eq_true, allRange_go_iff (start + 1)]
    constructor
    · rintro ⟨h0, hrest⟩ j hj hle
      by_cases heq : j = start
      · subst heq; exact h0
      · exact hrest j hj (by omega)
    · intro hall
      exact ⟨hall start hi (Nat.le_refl _), fun j hj hle => hall j hj (by omega)⟩
  · rw [dite_eq_right hi]
    exact ⟨fun _ j hj hle => False.elim (hi (Nat.lt_of_le_of_lt hle hj)), fun _ => rfl⟩
termination_by n - start
decreasing_by omega

theorem allRange_iff {n : Nat} {p : (i : Nat) → i < n → Bool} :
    allRange n p = true ↔ ∀ i (h : i < n), p i h = true := by
  unfold allRange
  simpa using allRange_go_iff (n := n) (p := p) 0

def skipOrValid (map₁ : @& ImportedConsts ConstantInfo) (skip? : Option Name)
    (k : @& Name) (v : @& ConstantInfo) : Bool :=
  (match skip? with | some s => k == s | none => false) || validNew map₁ k v

theorem skipOrValid_valid {map₁ : ImportedConsts ConstantInfo} {skip? : Option Name}
    {k k' : Name} {v : ConstantInfo}
    (hok : skipOrValid map₁ skip? k' v = true)
    (hneq : ∀ s, skip? = some s → k ≠ s)
    (hmatch : (k == k') = true) :
    validNew map₁ k v = true := by
  have heq : k = k' := eq_of_beq hmatch
  subst heq
  unfold skipOrValid at hok
  cases skip? with
  | none => simpa using hok
  | some s =>
    have hns : (k == s) = false := beq_eq_false_iff_ne.mpr (hneq s rfl)
    simpa [hns] using hok

def allNewNode (map₁ : @& ImportedConsts ConstantInfo) (skip? : Option Name) :
    (@& PersistentHashMap.Node Name ConstantInfo) → Bool
  | .entries es =>
    allRange es.size fun i hi =>
      match he : es[i] with
      | .null => true
      | .entry k v => skipOrValid map₁ skip? k v
      | .ref sub => allNewNode map₁ skip? sub
  | .collision ks vs heq =>
    allRange ks.size fun i hi =>
      skipOrValid map₁ skip? ks[i] (vs[i]'(heq ▸ hi))
termination_by node => sizeOf node
decreasing_by
  have hmem : PersistentHashMap.Entry.ref sub ∈ es := he ▸ Array.getElem_mem hi
  have hlt := Array.sizeOf_lt_of_mem hmem
  exact Nat.lt_trans (by simp +arith : sizeOf sub < sizeOf (PersistentHashMap.Entry.ref sub))
    (Nat.lt_trans hlt (by simp +arith))

theorem findAtAux_allNew {map₁ : ImportedConsts ConstantInfo} {skip? : Option Name}
    {ks : Array Name} {vs : Array ConstantInfo} (heq : ks.size = vs.size)
    (idx : Nat) (k : Name)
    (hall : ∀ i (hi : i < ks.size), idx ≤ i → skipOrValid map₁ skip? ks[i] (vs[i]'(heq ▸ hi)) = true)
    (hneq : ∀ s, skip? = some s → k ≠ s) :
    NodeChange map₁ k none (PersistentHashMap.findAtAux ks vs heq idx k) := by
  have step : PersistentHashMap.findAtAux ks vs heq idx k =
      if h : idx < ks.size then
        let key := ks[idx]
        if k == key then some (vs[idx]'(heq ▸ h))
        else PersistentHashMap.findAtAux ks vs heq (idx + 1) k
      else none := by
    unfold PersistentHashMap.findAtAux PersistentHashMap.lookupCollision
    rw [PersistentHashMap.lookupCollision.go.eq_def]
  rw [step]
  by_cases hi : idx < ks.size
  · rw [dite_eq_left hi]
    dsimp only
    by_cases hmatch : (k == ks[idx]) = true
    · rw [ite_eq_left hmatch]
      exact validNew_some (skipOrValid_valid (hall idx hi (Nat.le_refl _)) hneq hmatch)
    · rw [ite_eq_right hmatch]
      exact findAtAux_allNew heq (idx + 1) k (fun j hj hle => hall j hj (by omega)) hneq
  · rw [dite_eq_right hi]
    exact .same
termination_by ks.size - idx
decreasing_by omega

theorem allNewNode_sound {map₁ : ImportedConsts ConstantInfo} {skip? : Option Name}
    (node : PersistentHashMap.Node Name ConstantInfo) (h : USize) (k : Name)
    (hok : allNewNode map₁ skip? node = true)
    (hneq : ∀ s, skip? = some s → k ≠ s) :
    NodeChange map₁ k none (PersistentHashMap.findAux node h k) := by
  match node with
  | .entries es =>
    rw [allNewNode.eq_def, allRange_iff] at hok
    rw [PersistentHashMap.findAux.eq_def]
    dsimp only
    let j := (PersistentHashMap.mod2Shift h PersistentHashMap.shift).toNat
    by_cases hj : j < es.size
    · rw [dite_eq_left hj]
      have hi := hok j hj
      revert hi
      cases he : es[j] with
      | null =>
        intro _
        dsimp only
        exact .same
      | entry k' v =>
        intro hv
        dsimp only at hv ⊢
        by_cases hm : (k == k') = true
        · rw [ite_eq_left hm]
          exact validNew_some (skipOrValid_valid hv hneq hm)
        · rw [ite_eq_right hm]
          exact .same
      | ref sub =>
        intro hsub
        dsimp only at hsub ⊢
        have hlt_sub : sizeOf sub < sizeOf (PersistentHashMap.Node.entries es) := by
          have hmem : PersistentHashMap.Entry.ref sub ∈ es := he ▸ Array.getElem_mem hj
          have hlt := Array.sizeOf_lt_of_mem hmem
          exact Nat.lt_trans (by simp +arith : sizeOf sub < sizeOf (PersistentHashMap.Entry.ref sub))
            (Nat.lt_trans hlt (by simp +arith))
        exact allNewNode_sound sub _ k hsub hneq
    · rw [dite_eq_right hj]
      exact .same
  | .collision ks vs heq =>
    rw [allNewNode.eq_def, allRange_iff] at hok
    rw [PersistentHashMap.findAux.eq_def]
    exact findAtAux_allNew heq 0 k (fun i hi _ => hok i hi) hneq
termination_by sizeOf node
decreasing_by assumption

def iterDiv : Nat → USize → USize
  | 0, u => u
  | d + 1, u => PersistentHashMap.div2Shift (iterDiv d u) PersistentHashMap.shift

def notInArray (ks : @& Array Name) (k : @& Name) : Bool :=
  allRange ks.size fun i hi => !(k == ks[i])

theorem notInArray_iff {ks : Array Name} {k : Name} :
    notInArray ks k = true ↔ ∀ i (hi : i < ks.size), k ≠ ks[i] := by
  simp [notInArray, allRange_iff, beq_eq_false_iff_ne]

def keepOrValid (map₁ : @& ImportedConsts ConstantInfo) (keep : @& Array Name)
    (k : @& Name) (v : @& ConstantInfo) : Bool :=
  !notInArray keep k || validNew map₁ k v

theorem keepOrValid_valid {map₁ : ImportedConsts ConstantInfo} {keep : Array Name}
    {k k' : Name} {v : ConstantInfo}
    (hok : keepOrValid map₁ keep k' v = true)
    (hfresh : ∀ i (hi : i < keep.size), k ≠ keep[i])
    (hmatch : (k == k') = true) :
    validNew map₁ k v = true := by
  have heq : k = k' := eq_of_beq hmatch
  subst heq
  have hni : notInArray keep k = true := notInArray_iff.mpr hfresh
  simpa [keepOrValid, hni] using hok

def allNewExcept (map₁ : @& ImportedConsts ConstantInfo) (keep : @& Array Name) :
    (@& PersistentHashMap.Node Name ConstantInfo) → Bool
  | .entries es =>
    allRange es.size fun i hi =>
      match he : es[i] with
      | .null => true
      | .entry k v => keepOrValid map₁ keep k v
      | .ref sub => allNewExcept map₁ keep sub
  | .collision ks vs heq =>
    allRange ks.size fun i hi =>
      keepOrValid map₁ keep ks[i] (vs[i]'(heq ▸ hi))
termination_by node => sizeOf node
decreasing_by
  have hmem : PersistentHashMap.Entry.ref sub ∈ es := he ▸ Array.getElem_mem hi
  have hlt := Array.sizeOf_lt_of_mem hmem
  exact Nat.lt_trans (by simp +arith : sizeOf sub < sizeOf (PersistentHashMap.Entry.ref sub))
    (Nat.lt_trans hlt (by simp +arith))

theorem findAtAux_step {α β : Type} [BEq α] (ks : Array α) (vs : Array β)
    (heq : ks.size = vs.size) (idx : Nat) (k : α) :
    PersistentHashMap.findAtAux ks vs heq idx k =
      if h : idx < ks.size then
        if k == ks[idx] then some (vs[idx]'(heq ▸ h))
        else PersistentHashMap.findAtAux ks vs heq (idx + 1) k
      else none := by
  unfold PersistentHashMap.findAtAux PersistentHashMap.lookupCollision
  rw [PersistentHashMap.lookupCollision.go.eq_def]

theorem findAtAux_allNewExcept {map₁ : ImportedConsts ConstantInfo} {keep : Array Name}
    {ks : Array Name} {vs : Array ConstantInfo} (heq : ks.size = vs.size)
    (idx : Nat) (k : Name)
    (hall : ∀ i (hi : i < ks.size), idx ≤ i → keepOrValid map₁ keep ks[i] (vs[i]'(heq ▸ hi)) = true)
    (hfresh : ∀ i (hi : i < keep.size), k ≠ keep[i]) :
    NodeChange map₁ k none (PersistentHashMap.findAtAux ks vs heq idx k) := by
  rw [findAtAux_step ks vs heq idx k]
  by_cases hi : idx < ks.size
  · rw [dite_eq_left hi]
    by_cases hmatch : (k == ks[idx]) = true
    · rw [ite_eq_left hmatch]
      exact validNew_some (keepOrValid_valid (hall idx hi (Nat.le_refl _)) hfresh hmatch)
    · rw [ite_eq_right hmatch]
      exact findAtAux_allNewExcept heq (idx + 1) k (fun j hj hle => hall j hj (by omega)) hfresh
  · rw [dite_eq_right hi]
    exact .same
termination_by ks.size - idx
decreasing_by omega

theorem allNewExcept_sound {map₁ : ImportedConsts ConstantInfo} {keep : Array Name}
    (node : PersistentHashMap.Node Name ConstantInfo) (h : USize) (k : Name)
    (hok : allNewExcept map₁ keep node = true)
    (hfresh : ∀ i (hi : i < keep.size), k ≠ keep[i]) :
    NodeChange map₁ k none (PersistentHashMap.findAux node h k) := by
  match node with
  | .entries es =>
    rw [allNewExcept.eq_def, allRange_iff] at hok
    rw [PersistentHashMap.findAux.eq_def]
    dsimp only
    let j := (PersistentHashMap.mod2Shift h PersistentHashMap.shift).toNat
    by_cases hj : j < es.size
    · rw [dite_eq_left hj]
      have hi := hok j hj
      revert hi
      cases he : es[j] with
      | null =>
        intro _
        dsimp only
        exact .same
      | entry k' v =>
        intro hv
        dsimp only at hv ⊢
        by_cases hm : (k == k') = true
        · rw [ite_eq_left hm]
          exact validNew_some (keepOrValid_valid hv hfresh hm)
        · rw [ite_eq_right hm]
          exact .same
      | ref sub =>
        intro hsub
        dsimp only at hsub ⊢
        have hlt_sub : sizeOf sub < sizeOf (PersistentHashMap.Node.entries es) := by
          have hmem : PersistentHashMap.Entry.ref sub ∈ es := he ▸ Array.getElem_mem hj
          have hlt := Array.sizeOf_lt_of_mem hmem
          exact Nat.lt_trans (by simp +arith : sizeOf sub < sizeOf (PersistentHashMap.Entry.ref sub))
            (Nat.lt_trans hlt (by simp +arith))
        exact allNewExcept_sound sub _ k hsub hfresh
    · rw [dite_eq_right hj]
      exact .same
  | .collision ks vs heq =>
    rw [allNewExcept.eq_def, allRange_iff] at hok
    rw [PersistentHashMap.findAux.eq_def]
    exact findAtAux_allNewExcept heq 0 k (fun i hi _ => hok i hi) hfresh
termination_by sizeOf node
decreasing_by assumption

theorem findAtAux_spec {ks : Array Name} {vs : Array ConstantInfo}
    (heq : ks.size = vs.size) (idx : Nat) (k : Name) :
    (∃ (i : Nat) (hi : i < ks.size), idx ≤ i ∧ k = ks[i] ∧
      PersistentHashMap.findAtAux ks vs heq idx k = some (vs[i]'(heq ▸ hi))) ∨
    (PersistentHashMap.findAtAux ks vs heq idx k = none ∧
      ∀ i (hi : i < ks.size), idx ≤ i → k ≠ ks[i]) := by
  rw [findAtAux_step ks vs heq idx k]
  by_cases hlt : idx < ks.size
  · rw [dite_eq_left hlt]
    by_cases hm : (k == ks[idx]) = true
    · rw [ite_eq_left hm]
      exact .inl ⟨idx, hlt, Nat.le_refl _, eq_of_beq hm, rfl⟩
    · rw [ite_eq_right hm]
      rcases findAtAux_spec heq (idx + 1) k with ⟨i, hi, hle, hkeq, hfind⟩ | ⟨hnone, hall⟩
      · exact .inl ⟨i, hi, by omega, hkeq, hfind⟩
      · refine .inr ⟨hnone, fun i hi hle => ?_⟩
        by_cases h0 : i = idx
        · subst h0; exact fun h => hm (beq_iff_eq.mpr h)
        · exact hall i hi (by omega)
  · rw [dite_eq_right hlt]
    exact .inr ⟨rfl, fun i hi hle => False.elim (hlt (Nat.lt_of_le_of_lt hle hi))⟩
termination_by ks.size - idx
decreasing_by omega

@[inline] def withPtrEqSub {α : Type u}
    (withPtrEq : (a b : α) → (k : Unit → Bool) → (h : a = b → k () = true) → Bool)
    (hw : ∀ a b k h, withPtrEq a b k h = k ())
    (a b : α) (k : Unit → { r : Bool // a = b → r = true }) :
    { r : Bool // a = b → r = true } :=
  ⟨withPtrEq a b (fun _ => (k ()).1) (fun h => (k ()).2 h),
   fun h => by rw [hw]; exact (k ()).2 h⟩

@[inline] def checkEntry (map₁ : @& ImportedConsts ConstantInfo) (d : Nat)
    (es₁ : @& Array (PersistentHashMap.Entry Name ConstantInfo (PersistentHashMap.Node Name ConstantInfo)))
    (e₁ e₂ : @& PersistentHashMap.Entry Name ConstantInfo (PersistentHashMap.Node Name ConstantInfo))
    (hmem : e₁ ∈ es₁)
    (rec : (sub₁ sub₂ : PersistentHashMap.Node Name ConstantInfo) →
      sizeOf sub₁ < sizeOf (PersistentHashMap.Node.entries es₁) → Bool) : Bool :=
  match e₁, e₂ with
  | .null, .null => true
  | .null, .entry k₂ v₂ => validNew map₁ k₂ v₂
  | .null, .ref sub₂ => allNewNode map₁ none sub₂
  | .entry k₁ v₁, .entry k₂ v₂ => k₁ == k₂ && sameConst v₁ v₂
  | .entry k₁ v₁, .ref sub₂ =>
    (match PersistentHashMap.findAux sub₂ (iterDiv (d + 1) (hash k₁).toUSize) k₁ with
     | some v₂ => sameConst v₁ v₂
     | none => false) &&
    allNewNode map₁ (some k₁) sub₂
  | .ref sub₁, .ref sub₂ =>
    rec sub₁ sub₂ (by
      have hlt := Array.sizeOf_lt_of_mem hmem
      exact Nat.lt_trans (by simp +arith : sizeOf sub₁ < sizeOf (PersistentHashMap.Entry.ref sub₁))
        (Nat.lt_trans hlt (by simp +arith)))
  | _, _ => false

def checkNodeAux (map₁ : @& ImportedConsts ConstantInfo) (d : Nat)
    (n₁ n₂ : @& PersistentHashMap.Node Name ConstantInfo) :
    { b : Bool // n₁ = n₂ → b = true } :=
  withPtrEqSub withPtrEq (fun _ _ _ _ => rfl) n₁ n₂ fun _ =>
    match n₁, n₂ with
    | .entries es₁, .entries es₂ =>
      ⟨if hsz : es₁.size = es₂.size then
        allRange es₁.size fun i hi =>
          checkEntry map₁ d es₁ es₁[i] (es₂[i]'(hsz ▸ hi)) (Array.getElem_mem hi)
            fun sub₁ sub₂ _ => (checkNodeAux map₁ (d + 1) sub₁ sub₂).1
      else false, by
        intro h; cases h
        rw [dite_eq_left rfl, allRange_iff]
        intro i hi
        suffices ∀ e (hm : e ∈ es₁),
            checkEntry map₁ d es₁ e e hm
              (fun sub₁ sub₂ _ => (checkNodeAux map₁ (d + 1) sub₁ sub₂).1) = true from
          this es₁[i] (Array.getElem_mem hi)
        intro e hm
        cases e with
        | null => rfl
        | entry k₁ v₁ => simp [checkEntry, sameConst_iff]
        | ref sub₁ =>
          dsimp only [checkEntry]
          have : sizeOf sub₁ < sizeOf (PersistentHashMap.Node.entries es₁) := by
            have hlt := Array.sizeOf_lt_of_mem hm
            exact Nat.lt_trans (by simp +arith : sizeOf sub₁ < sizeOf (PersistentHashMap.Entry.ref sub₁))
              (Nat.lt_trans hlt (by simp +arith))
          exact (checkNodeAux map₁ (d + 1) sub₁ sub₁).2 rfl⟩
    | .collision ks₁ vs₁ heq₁, .collision ks₂ vs₂ heq₂ =>
      ⟨if hle : ks₁.size ≤ ks₂.size then
        allRange ks₁.size (fun i hi =>
          have hi₂ : i < ks₂.size := Nat.lt_of_lt_of_le hi hle
          ks₁[i] == ks₂[i] && sameConst (vs₁[i]'(heq₁ ▸ hi)) (vs₂[i]'(heq₂ ▸ hi₂))) &&
        allRange (ks₂.size - ks₁.size) (fun j hj =>
          let idx := ks₁.size + j
          have hidx : idx < ks₂.size := by omega
          validNew map₁ ks₂[idx] (vs₂[idx]'(heq₂ ▸ hidx)))
      else false, by
        intro h; cases h
        rw [dite_eq_left (Nat.le_refl _), Bool.and_eq_true, allRange_iff, allRange_iff]
        exact ⟨fun i hi => by simp [sameConst_iff], fun j hj => by omega⟩⟩
    | .collision ks₁ vs₁ heq₁, .entries es₂ =>
      ⟨allRange ks₁.size (fun i hi =>
        match PersistentHashMap.findAux (.entries es₂) (iterDiv d (hash ks₁[i]).toUSize) ks₁[i] with
        | some v₂ => sameConst (vs₁[i]'(heq₁ ▸ hi)) v₂
        | none => false) &&
      allNewExcept map₁ ks₁ (.entries es₂), fun h => nomatch h⟩
    | .entries .., .collision .. => ⟨false, fun h => nomatch h⟩
termination_by sizeOf n₁
decreasing_by all_goals assumption

@[inline] def checkNode (map₁ : @& ImportedConsts ConstantInfo) (d : Nat)
    (n₁ n₂ : @& PersistentHashMap.Node Name ConstantInfo) : Bool :=
  (checkNodeAux map₁ d n₁ n₂).1

theorem collision_prefix_sound {map₁ : ImportedConsts ConstantInfo}
    {ks₁ ks₂ : Array Name} {vs₁ vs₂ : Array ConstantInfo}
    (heq₁ : ks₁.size = vs₁.size) (heq₂ : ks₂.size = vs₂.size)
    (hle : ks₁.size ≤ ks₂.size)
    (hpre : ∀ i (hi : i < ks₁.size),
      ks₁[i] = ks₂[i]'(Nat.lt_of_lt_of_le hi hle) ∧
      vs₁[i]'(heq₁ ▸ hi) = vs₂[i]'(heq₂ ▸ Nat.lt_of_lt_of_le hi hle))
    (htail : ∀ j (hj : j < ks₂.size - ks₁.size),
      validNew map₁ (ks₂[ks₁.size + j]'(by omega)) (vs₂[ks₁.size + j]'(by omega)) = true)
    (idx : Nat) (k : Name) :
    NodeChange map₁ k (PersistentHashMap.findAtAux ks₁ vs₁ heq₁ idx k)
      (PersistentHashMap.findAtAux ks₂ vs₂ heq₂ idx k) := by
  by_cases hlt : idx < ks₁.size
  · have hi₂ : idx < ks₂.size := Nat.lt_of_lt_of_le hlt hle
    obtain ⟨hk, hv⟩ := hpre idx hlt
    rw [findAtAux_step ks₁ vs₁ heq₁ idx k, dite_eq_left hlt,
        findAtAux_step ks₂ vs₂ heq₂ idx k, dite_eq_left hi₂, ← hk, ← hv]
    by_cases hm : (k == ks₁[idx]) = true
    · rw [ite_eq_left hm, ite_eq_left hm]; exact .same
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact collision_prefix_sound heq₁ heq₂ hle hpre htail (idx + 1) k
  · rw [findAtAux_step ks₁ vs₁ heq₁ idx k, dite_eq_right hlt]
    apply findAtAux_allNew (skip? := none) heq₂ idx k _ (by intro _ h; contradiction)
    intro i hi hge
    have hj : i - ks₁.size < ks₂.size - ks₁.size := by omega
    have hsplit : ks₁.size + (i - ks₁.size) = i := by omega
    have hv := htail (i - ks₁.size) hj
    simp only [skipOrValid, Bool.false_or]
    simpa [hsplit] using hv
termination_by ks₁.size - idx
decreasing_by omega

theorem checkNode_sound {map₁ : ImportedConsts ConstantInfo}
    (d : Nat) (n₁ n₂ : PersistentHashMap.Node Name ConstantInfo) (k : Name)
    (hok : checkNode map₁ d n₁ n₂ = true) :
    NodeChange map₁ k
      (PersistentHashMap.findAux n₁ (iterDiv d (hash k).toUSize) k)
      (PersistentHashMap.findAux n₂ (iterDiv d (hash k).toUSize) k) := by
  unfold checkNode at hok
  rw [checkNodeAux.eq_def] at hok
  simp only [withPtrEqSub, withPtrEq] at hok
  cases n₁ with
  | entries es₁ =>
    cases n₂ with
    | collision => dsimp only at hok; contradiction
    | entries es₂ =>
      dsimp only at hok
      split at hok
      · rename_i hsz
        rw [allRange_iff] at hok
        rw [PersistentHashMap.findAux.eq_def, PersistentHashMap.findAux.eq_def]
        dsimp only
        let j := (PersistentHashMap.mod2Shift (iterDiv d (hash k).toUSize) PersistentHashMap.shift).toNat
        by_cases hj : j < es₁.size
        · have hj₂ : j < es₂.size := hsz ▸ hj
          rw [dite_eq_left hj, dite_eq_left hj₂]
          have cell : ∀ (hm : es₁[j] ∈ es₁),
              checkEntry map₁ d es₁ es₁[j] es₂[j] hm
                (fun sub₁ sub₂ _ => (checkNodeAux map₁ (d + 1) sub₁ sub₂).1) = true :=
            fun _ => hok j hj
          revert cell
          cases he₁ : es₁[j] <;> cases he₂ : es₂[j] <;> intro cell <;>
            specialize cell (he₁ ▸ Array.getElem_mem hj) <;>
            dsimp only [checkEntry] at cell ⊢ <;> try contradiction
          case entry.entry k₁ v₁ k₂ v₂ =>
            simp only [Bool.and_eq_true, beq_iff_eq, sameConst_iff] at cell
            rw [cell.1, cell.2]; exact .same
          case entry.ref k₁ v₁ sub₂ =>
            simp only [Bool.and_eq_true] at cell
            rcases cell with ⟨hfind, hall⟩
            by_cases hm : (k == k₁) = true
            · have hk : k = k₁ := eq_of_beq hm
              subst hk
              rw [ite_eq_left hm]
              cases hf : PersistentHashMap.findAux sub₂ (iterDiv (d + 1) (hash k).toUSize) k with
              | none => rw [hf] at hfind; contradiction
              | some v₂ =>
                rw [hf] at hfind
                rw [sameConst_iff.mp hfind]
                change NodeChange map₁ k (some v₂)
                  (PersistentHashMap.findAux sub₂ (iterDiv (d + 1) (hash k).toUSize) k)
                rw [hf]
                exact .same
            · rw [ite_eq_right hm]
              exact allNewNode_sound _ _ _ hall (fun _ hs => by
                cases hs; exact fun h => hm (beq_iff_eq.mpr h))
          case ref.ref sub₁ sub₂ =>
            have hlt_sub : sizeOf sub₁ < sizeOf (PersistentHashMap.Node.entries es₁) := by
              have hmem : PersistentHashMap.Entry.ref sub₁ ∈ es₁ := he₁ ▸ Array.getElem_mem hj
              have hlt := Array.sizeOf_lt_of_mem hmem
              exact Nat.lt_trans (by simp +arith : sizeOf sub₁ < sizeOf (PersistentHashMap.Entry.ref sub₁))
                (Nat.lt_trans hlt (by simp +arith))
            exact checkNode_sound (d + 1) sub₁ sub₂ k cell
          case null.entry =>
            exact validNew_change cell
          case null.ref =>
            exact allNewNode_sound _ _ _ cell (by intro _ h; contradiction)
          case null.null =>
            exact .same
        · have hnj₂ : ¬ (j < es₂.size) := by omega
          rw [dite_eq_right hj, dite_eq_right hnj₂]
          exact .same
      · contradiction
  | collision ks₁ vs₁ heq₁ =>
    cases n₂ with
    | entries es₂ =>
      dsimp only at hok
      simp only [Bool.and_eq_true, allRange_iff] at hok
      rcases hok with ⟨hpres, hall⟩
      rw [PersistentHashMap.findAux.eq_def]
      dsimp only
      rcases findAtAux_spec heq₁ 0 k with ⟨i, hi, _, hkeq, hfind₁⟩ | ⟨hnone, hfresh⟩
      · rw [hfind₁, hkeq]
        have hp := hpres i hi
        cases hf₂ : PersistentHashMap.findAux (.entries es₂) (iterDiv d (hash ks₁[i]).toUSize) ks₁[i] with
        | none => rw [hf₂] at hp; contradiction
        | some v₂ =>
          rw [hf₂] at hp
          rw [sameConst_iff.mp hp]
          exact .same
      · rw [hnone]
        exact allNewExcept_sound (.entries es₂) (iterDiv d (hash k).toUSize) k hall
          (fun i hi => hfresh i hi (Nat.zero_le _))
    | collision ks₂ vs₂ heq₂ =>
      dsimp only at hok
      split at hok
      · rename_i hle
        simp only [Bool.and_eq_true, allRange_iff] at hok
        rw [PersistentHashMap.findAux.eq_def, PersistentHashMap.findAux.eq_def]
        refine collision_prefix_sound heq₁ heq₂ hle ?_ hok.2 0 k
        intro i hi
        have hp := hok.1 i hi
        simp only [beq_iff_eq, sameConst_iff] at hp
        exact hp
      · contradiction
termination_by sizeOf n₁
decreasing_by simp_wf; subst_vars; assumption

public def checkStep (a b : @& Kernel.Environment)
    (hbase : a.constants.map₁ = b.constants.map₁) : Option (PLift (Snapshot a b)) :=
  if hok : checkNode a.constants.map₁ 0 a.constants.map₂.root b.constants.map₂.root then
    some ⟨fun k => by
      have hn := checkNode_sound 0 a.constants.map₂.root b.constants.map₂.root k hok
      exact hn.toChange hbase⟩
  else
    none

end Snapshot

public theorem Session.eval_snapshot {a b : Kernel.Environment} (s : Session a) {e : Expr}
    {fuel maxDepth compileDepth : Nat}
    (h : Snapshot a b) (ok : (s.eval e fuel maxDepth compileDepth).1 ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel b) e n = (s.eval e fuel maxDepth compileDepth).1 := by
  obtain ⟨k,success⟩ := s.eval_sound ok
  exact ⟨k,(h.evalBool_eq (success ▸ ok)).trans success⟩

public theorem Session.evalSliced_snapshot {a b : Kernel.Environment} (s : Session a) {e : Expr}
    {shouldStop : BaseIO Bool} {maxFuel maxDepth compileDepth : Nat}
    {w : ST.Internal.Void IO.RealWorld}
    (h : Snapshot a b)
    (ok : ((s.evalSliced e shouldStop maxFuel maxDepth compileDepth : BaseIO _) w).val.1 ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel b) e n =
      ((s.evalSliced e shouldStop maxFuel maxDepth compileDepth : BaseIO _) w).val.1 := by
  obtain ⟨k,success⟩ := s.evalSliced_sound ok
  exact ⟨k,(h.evalBool_eq (success ▸ ok)).trans success⟩

end Lean.Kernel.VM.Core
