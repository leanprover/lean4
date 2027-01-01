module

public import Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Basic
import all Init.Data.Array.QSort.Basic
import all Init.Data.Array.BasicAux
import Init.Data.Vector.Perm

/-!
`sizeOf` facts about the LCNF syntax tree, registered with `decreasing_trivial` so that the
translated passes terminate without explicit `decreasing_by` clauses. The `wf_preprocess` lemmas
expose membership of array elements (`Array.mapMonoM`, `Cases.alts`) and the recursive call inside
`Alt.mapCodeM` to the termination checker.
-/

@[expose] public section

namespace Array

open Vector in
private theorem qpartition_loop_perm {n} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2 ~ as := by
  fun_induction qpartition.loop lt lo hi hhi pivot as i k ilo ik w with
  | case1 => exact Vector.Perm.trans (by assumption) (Vector.swap_perm ..)
  | case2 => assumption
  | case3 => exact Vector.swap_perm (by omega) (by omega)

open Vector in
private theorem qpartition_perm {n} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : (qpartition as lt lo hi w hlo hhi).2 ~ as := by
  unfold qpartition
  refine (qpartition_loop_perm ..).trans ?_
  split <;> split <;> split <;>
    repeat first
      | exact Vector.Perm.refl _
      | refine (Vector.swap_perm ..).trans ?_

open Vector in
private theorem qsort_sort_perm {n} (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : qsort.sort lt as lo hi w hlo hhi ~ as := by
  fun_induction qsort.sort lt as lo hi w hlo hhi with
  | case1 as lo hi w hlo hhi _ _ _ _ heq _ =>
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [heq] at this
    exact this
  | case2 as lo hi w hlo hhi _ _ _ _ heq _ ih2 ih1 =>
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [heq] at this
    exact ih1.trans (ih2.trans this)
  | case3 => exact Vector.Perm.refl _

theorem mem_of_mem_qsort {as : Array α} {lt : α → α → Bool} {lo hi : Nat} {a : α}
    (h : a ∈ as.qsort lt lo hi) : a ∈ as := by
  unfold qsort at h
  split at h
  · exact h
  · simpa using (qsort_sort_perm ..).toArray.mem_iff.mp h

theorem sizeOf_lt_of_mem_qsort [SizeOf α] {as : Array α} {lt : α → α → Bool} {lo hi : Nat} {a : α}
    (h : a ∈ as.qsort lt lo hi) : sizeOf a < sizeOf as :=
  sizeOf_lt_of_mem (mem_of_mem_qsort h)

theorem size_sub_one_lt_of_not_isEmpty {xs : Array α} (h : ¬xs.isEmpty = true) :
    xs.size - 1 < xs.size := by
  simp only [isEmpty_iff_size_eq_zero] at h
  omega

@[wf_preprocess] theorem mapMonoM_wfParam [Monad m] [LawfulMonad m] {xs : Array α} {f : α → m α} :
    (wfParam xs).mapMonoM f = xs.attach.unattach.mapM f := by
  simp [wfParam, mapMonoM]

@[wf_preprocess] theorem anyM_wfParam [Monad m] {xs : Array α} {p : α → m Bool} :
    (wfParam xs).anyM p = xs.attach.unattach.anyM p := by
  simp only [wfParam, unattach_attach]

@[wf_preprocess] theorem anyM_unattach [Monad m] {P : α → Prop} {xs : Array (Subtype P)}
    {p : α → m Bool} :
    xs.unattach.anyM p = xs.anyM fun ⟨x, h⟩ =>
      binderNameHint x p <| binderNameHint h () <| p (wfParam x) := by
  rcases xs with ⟨xs⟩
  simp only [wfParam, binderNameHint, ← anyM_toList, toList_unattach]
  induction xs with
  | nil => simp
  | cons a as ih => simp [List.anyM_cons, ih]

@[wf_preprocess] theorem forM_wfParam [Monad m] {xs : Array α} {f : α → m PUnit} :
    (wfParam xs).forM f = xs.attach.unattach.forM f := by
  rw [unattach_attach]; rfl

@[wf_preprocess] theorem forM_unattach [Monad m] {P : α → Prop} {xs : Array (Subtype P)}
    {f : α → m PUnit} :
    xs.unattach.forM f = xs.forM fun ⟨x, h⟩ =>
      binderNameHint x f <| binderNameHint h () <| f (wfParam x) := by
  rw [Array.forM, Array.forM, foldlM_unattach]

end Array

namespace Lean.Compiler.LCNF

theorem FunDecl.sizeOf_value_lt_add (d : FunDecl pu) (k : Code pu) :
    sizeOf d.value < 1 + sizeOf d + sizeOf k := by
  have := FunDecl.sizeOf_value_lt d; omega

theorem Cases.sizeOf_lt_of_mem {a : Alt pu} {c : Cases pu} (h : a ∈ c.alts) : sizeOf a < sizeOf c :=
  Nat.lt_trans (Array.sizeOf_lt_of_mem h) (Cases.sizeOf_alts_lt c)

theorem Code.sizeOf_cases_alts_lt (c : Cases pu) : sizeOf c.alts < sizeOf (Code.cases c) := by
  have := Cases.sizeOf_alts_lt c; simp; omega

theorem Cases.sizeOf_getCode_lt_of_mem {a : Alt pu} {c : Cases pu} (h : a ∈ c.alts) :
    sizeOf a.getCode < 1 + sizeOf c :=
  Nat.lt_trans (Alt.sizeOf_getCode_lt a)
    (Nat.lt_trans (Array.sizeOf_lt_of_mem h) (by have := Cases.sizeOf_alts_lt c; omega))

@[wf_preprocess] theorem Cases.alts_wfParam (c : Cases pu) : (wfParam c).alts = wfParam c.alts := by
  simp [wfParam]

@[wf_preprocess] theorem Cases.alts_foldl_wfParam {c : Cases pu} {f : β → Alt pu → β} {x : β} {stop : Nat} :
    (wfParam c).alts.foldl f x 0 stop = (wfParam c.alts).foldl f x 0 stop := by
  simp [wfParam]

@[wf_preprocess] theorem Cases.alts_anyM_wfParam [Monad m] {c : Cases pu} {p : Alt pu → m Bool}
    {stop : Nat} : (wfParam c).alts.anyM p 0 stop = (wfParam c.alts).anyM p 0 stop := by
  simp [wfParam]

@[wf_preprocess] theorem Cases.alts_forM_wfParam [Monad m] {c : Cases pu} {f : Alt pu → m PUnit}
    {stop : Nat} : (wfParam c).alts.forM f 0 stop = (wfParam c.alts).forM f 0 stop := by
  simp [wfParam]

@[wf_preprocess] theorem Alt.forCodeM_wf_preprocess [Monad m] (alt : Alt pu) (f : Code pu → m Unit) :
    alt.forCodeM f = f alt.getCode := by
  cases alt <;> rfl

@[wf_preprocess] theorem Alt.mapCodeM_wf_preprocess [Monad m] (alt : Alt pu) (f : Code pu → m (Code pu)) :
    alt.mapCodeM f = do return alt.updateCode (← f alt.getCode) := by
  unfold Alt.mapCodeM; rfl

theorem Alt.sizeOf_getCode_lt_of_mem {a : Alt pu} {alts : Array (Alt pu)} (h : a ∈ alts) :
    sizeOf a.getCode < sizeOf alts :=
  Nat.lt_trans (Alt.sizeOf_getCode_lt a) (Array.sizeOf_lt_of_mem h)

mutual

/-- The nesting depth of `cases`, used as fuel by passes that recurse into rewritten code. -/
def Code.casesDepth : Code pu → Nat
  | .let _ k | .letValues _ _ _ k _ | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => Code.casesDepth k
  | .jp ⟨_, _, _, _, b⟩ k | .fun ⟨_, _, _, _, b⟩ k _ => max (Code.casesDepth b) (Code.casesDepth k)
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.casesDepth alts + 1
  | .jmp .. | .return .. | .returnValues .. | .unreach .. => 0

def Alts.casesDepth : List (Alt pu) → Nat
  | [] => 0
  | .alt _ _ k _ :: alts | .default k :: alts | .ctorAlt _ k _ :: alts =>
    max (Code.casesDepth k) (Alts.casesDepth alts)

end

mutual

/--
The number of `let` binders, join point parameters, and jump arguments of `c`. It bounds the number
of variables that a dataflow analysis over `c` assigns values to, used as fuel by fixpoint loops.
-/
def Code.numVarSlots : Code pu → Nat
  | .let _ k => Code.numVarSlots k + 1
  | .letValues ps _ _ k _ => ps.size + Code.numVarSlots k
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => Code.numVarSlots k
  | .jp ⟨_, _, ps, _, b⟩ k | .fun ⟨_, _, ps, _, b⟩ k _ =>
    ps.size + Code.numVarSlots b + Code.numVarSlots k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.numVarSlots alts
  | .jmp _ args => args.size
  | .return .. | .returnValues .. | .unreach .. => 0

def Alts.numVarSlots : List (Alt pu) → Nat
  | [] => 0
  | .alt _ ps k _ :: alts => ps.size + Code.numVarSlots k + Alts.numVarSlots alts
  | .default k :: alts | .ctorAlt _ k _ :: alts => Code.numVarSlots k + Alts.numVarSlots alts

end

/-- `Code.numVarSlots` of the body of `decl`, plus the number of its parameters. -/
def Decl.numVarSlots (decl : Decl pu) : Nat :=
  decl.params.size + match decl.value with
    | .code c => c.numVarSlots
    | .extern .. => 0

/-- The number of variables that `v` reads, counting each argument once. -/
def LetValue.numVarOccs : LetValue pu → Nat
  | .fvar _ args | .reuse _ _ _ args _ => args.size + 1
  | .const _ _ args _ | .pap _ args _ | .fap _ args _ | .ctor _ args _ => args.size
  | .proj .. | .oproj .. | .uproj .. | .sproj .. | .reset .. | .box .. | .unbox .. | .isShared .. => 1
  | .lit .. | .erased => 0

mutual

/--
The number of variable occurrences of `c`: its binders (`let` variables, join point and alternative
parameters) and the variables read by its `let` values, jumps, `cases` and `return`, counting each
argument once. Unlike `Code.numVarSlots`, it bounds the number of distinct variables occurring in
`c` without assuming that `c` is closed, which makes it usable as fuel for fixpoint loops whose
state grows by variables of `c`.
-/
def Code.numVarOccs : Code pu → Nat
  | .let decl k => decl.value.numVarOccs + 1 + Code.numVarOccs k
  | .letValues ps _ args k _ => args.size + ps.size + Code.numVarOccs k
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => Code.numVarOccs k
  | .jp ⟨_, _, ps, _, b⟩ k | .fun ⟨_, _, ps, _, b⟩ k _ =>
    ps.size + Code.numVarOccs b + Code.numVarOccs k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.numVarOccs alts + 1
  | .jmp _ args => args.size
  | .return .. => 1
  | .returnValues args _ => args.size
  | .unreach .. => 0

def Alts.numVarOccs : List (Alt pu) → Nat
  | [] => 0
  | .alt _ ps k _ :: alts => ps.size + Code.numVarOccs k + Alts.numVarOccs alts
  | .default k :: alts | .ctorAlt _ k _ :: alts => Code.numVarOccs k + Alts.numVarOccs alts

end

/-- `Code.numVarOccs` of the body of `decl`, plus the number of its parameters. -/
def Decl.numVarOccs (decl : Decl pu) : Nat :=
  decl.params.size + match decl.value with
    | .code c => c.numVarOccs
    | .extern .. => 0

end Lean.Compiler.LCNF

open Lean.Compiler.LCNF in
macro_rules
  | `(tactic| decreasing_trivial) => `(tactic| first
      | exact Array.size_sub_one_lt_of_not_isEmpty (by assumption)
      | exact FunDecl.sizeOf_value_lt _
      | exact FunDecl.sizeOf_value_lt_add _ _
      | exact Code.sizeOf_cases_alts_lt _
      | exact Alt.sizeOf_getCode_lt_of_mem (by assumption)
      | exact Cases.sizeOf_getCode_lt_of_mem (by assumption)
      | (have := Cases.sizeOf_lt_of_mem (by assumption); simp_all; omega)
      | (have := Array.sizeOf_lt_of_mem_qsort (by assumption); simp_all; omega)
      | (have := Array.sizeOf_lt_of_mem (by assumption); simp_all; omega))
