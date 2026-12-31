/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.FinFoldr
import all Lean.Kernel.VM.Refinement.Wrapper

/-!
Validate the zero and successor equations of Fin.cases. The proof of the
predecessor bound depends on the proof stored in the input constructor.
-/

namespace Lean.Kernel.VM.Refinement.FinCases
open Derive
open Soundness (Closed slots slots_closed fill run_ok)
open ForallFin (finTy index)

def root : Pattern :=
  .app (.app (.app (.app (.app (.const ``Fin.cases 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)) (.hole 4)

def fin : Assumption := ⟨.call 4 [],``Fin.mk,[.hole 5,.hole 6]⟩

-- Preserve any pending operands when a branch itself returns a function.
def extras (k : Nat) := (List.range k).map fun i => Pattern.hole (8+i)

def applied (k : Nat) := (extras k).foldl Pattern.app root

def keep (i : Nat) : Pattern := if i < 8 then .hole i else .stuck

def step (h : Pattern) (k : Nat) : Head :=
  .call 3 (.app (.app (.app (.const ``Fin.mk 0) (.hole 0)) (.hole 7)) h :: extras k)

structure Rules (c : Context) (extra : Nat := 0) : Prop where
  zero : Derive.run c.env c.limit (fin :: FinFoldr.zero 5) (applied extra) = some (.call 2 (extras extra))
  succ : ∃ h, h.bounded 0 ∧ h.replace keep = h ∧
    Derive.run c.env c.limit (fin :: FinFoldr.succ 5) (applied extra) = some (step h extra)
  layout : Layout c.env ``Fin.mk ``Fin 0 1 2

def check (c : Context) (extra : Nat := 0) : Option (PLift (Rules c extra)) := do
  let some (.call 3 (.app _ h :: _)) := Derive.run c.env c.limit (fin :: FinFoldr.succ 5) (applied extra) | none
  let ctor ← Definition.checkLayout c.env ``Fin.mk ``Fin 0 1 2
  if ok : Derive.run c.env c.limit (fin :: FinFoldr.zero 5) (applied extra) = some (.call 2 (extras extra)) ∧
      h.bounded 0 ∧ h.replace keep = h ∧
      Derive.run c.env c.limit (fin :: FinFoldr.succ 5) (applied extra) = some (step h extra) then
    return ⟨ok.1,⟨h,ok.2⟩,ctor.down⟩
  else none

def assign (σ : Nat → Spec.Term) (xs : List Spec.Term) (i : Nat) :=
  if i < 8 then σ i else xs[i - 8]?.getD .stuck

theorem assigned {σ : Nat → Spec.Term} {xs : List Spec.Term}
    (cl : ∀ i, Closed (σ i)) (closed : ∀ x ∈ xs, Closed x) : ∀ i, Closed (assign σ xs i) := by
  intro i
  simp only [assign]
  split
  · exact cl i
  cases h : xs[i - 8]? with
  | none => exact fun _ _ => rfl
  | some v => exact closed v (List.mem_of_getElem? h)

theorem proofFill (σ : Nat → Spec.Term) (xs : List Spec.Term) {q : Pattern} (fixed : q.replace keep = q) :
    fill (assign σ xs) q = fill σ q := by
  rw [←fixed,Soundness.fill_replace,Soundness.fill_replace]
  congr 1
  funext i
  by_cases h : i < 8 <;> simp [fill,keep,h,assign]

theorem extrasFill (σ : Nat → Spec.Term) (xs : List Spec.Term) :
    (extras xs.length).map (fill (assign σ xs)) = xs := by
  apply List.ext_getElem (by simp [extras])
  intro i h hi
  simp [extras,fill,assign,hi,show ¬8 + i < 8 by omega]

theorem appliedFill (σ : Nat → Spec.Term) (xs : List Spec.Term) :
    fill (assign σ xs) (applied xs.length) = apps (fill σ root) xs := by
  have aux (f : Pattern) (ps : List Pattern) :
      fill (assign σ xs) (ps.foldl Pattern.app f) =
        apps (fill (assign σ xs) f) (ps.map (fill (assign σ xs))) := by
    induction ps generalizing f with
    | nil => rfl
    | cons h t ih => exact ih (.app f h)
  rw [applied,aux,extrasFill]
  rfl

def After (c : Context) (extra : Nat) (t u : Spec.Term) :=
  ∀ xs : List Spec.Term, xs.length = extra → (∀ x ∈ xs, Closed x) → Observes c (apps t xs) (apps u xs)

variable {c : Context} {s : Store} {n a z f i x h : Spec.Term} {v : Value}

def source (n a z f i : Spec.Term) := apps (.const ``Fin.cases 1) [n,a,z,f,i]

inductive Result (c : Context) (extra : Nat) (t z f : Spec.Term) : Value → Prop where
  | zero (obs : After c extra t z) : Result c extra t z f (.nat 0)
  | succ {k : Nat} {u : Spec.Term} (cl : Closed u)
      (arg : ∀ s, (finTy.rep c).holds (.nat k,s) u)
      (obs : After c extra t (.app f u)) : Result c extra t z f (.nat (k+1))
  | stuck (reason : Name) : Result c extra t z f (.stuck reason)

theorem Rules.result {extra : Nat} (r : Rules c extra) (limit : EnoughBytes c)
    (cn : Closed n) (ca : Closed a) (cz : Closed z) (cf : Closed f) (ci : Closed i)
    (input : (finTy.rep c).holds (v,s) i) : Result c extra (source n a z f i) z f v := by
  rcases input with ⟨x,fs,ret,shape,payload⟩ | ⟨e,eq⟩
  · obtain ⟨cx,h,rfl,ch⟩ := shape.index rfl
    rcases payload with ⟨k,eq,small,value⟩ | ⟨e,eq⟩
    · change v = .nat k at eq
      subst v
      cases k with
      | zero =>
        refine .zero ?_
        intro xs len closed w hw
        subst extra
        let σ := slots n a z f i x h
        have cl : ∀ l, Closed (σ l) := slots_closed cn ca cz cf ci cx ch
        have val := (Returns.apps_iff _).mp hw
        rw [List.append_nil] at val
        have obs : Soundness.Gives (Soundness.job c.model (assign σ xs) (.call 2 (extras xs.length))) w := by
          simp only [Soundness.job,extrasFill]
          exact val.gives
        rw [show apps (source n a z f i) xs = fill (assign σ xs) (applied xs.length) by rw [appliedFill]; rfl]
        refine Returns.of_gives (run_ok (ctx := c.model) (assigned cl closed) ?_ r.zero obs)
        intro b hb
        simp only [FinFoldr.zero,List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨_,ret.gives,fun _ => rfl⟩
        · exact ⟨_,value.gives,fun _ => rfl⟩
        · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
      | succ k =>
        let j := Spec.Term.lit (.natVal k)
        let σ := slots n a z f i x h j
        have cj : Closed j := fun _ _ => rfl
        have cl : ∀ l, Closed (σ l) := slots_closed cn ca cz cf ci cx ch j cj
        obtain ⟨q,bound,fixed,rule⟩ := r.succ
        have cq := Soundness.fill_closed cl bound
        refine .succ (u := index n j (fill σ q)) ?_ ?_ ?_
        · intro y l
          simp only [index,Spec.subst,cn y l,cj y l,cq y l]
        · intro _
          obtain ⟨info,lookup,arity,_,hp,hf⟩ := r.layout
          exact .inl ⟨j,[fill σ q],Returns.ctor (params := [n]) (fields := [j,fill σ q])
            rfl lookup arity hp.symm hf.symm,.mkFin cj cq,
            .inl ⟨_,rfl,bounded_of_le small (by omega),1,rfl⟩⟩
        · intro xs len closed w hw
          subst extra
          have val := (Returns.apps_iff _).mp hw
          rw [List.append_nil] at val
          have obs : Soundness.Gives (Soundness.job c.model (assign σ xs) (step q xs.length)) w := by
            simp only [step,Soundness.job,List.map_cons,extrasFill,fill,proofFill σ xs fixed]
            exact val.unapp.gives
          rw [show apps (source n a z f i) xs = fill (assign σ xs) (applied xs.length) by rw [appliedFill]; rfl]
          refine Returns.of_gives (run_ok (ctx := c.model) (assigned cl closed) ?_ rule obs)
          intro b hb
          simp only [FinFoldr.succ,List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact ⟨_,ret.gives,fun _ => rfl⟩
          · exact ⟨_,value.gives,fun _ => rfl⟩
          · have lit : Returns c j [] (.nat k) := ⟨1,rfl⟩
            exact ⟨_,(lit.succ limit small).unapp.gives,fun _ => rfl⟩
    · change v = .stuck e at eq
      exact eq.symm ▸ .stuck _
  · change v = .stuck e at eq
    exact eq.symm ▸ .stuck _

end Lean.Kernel.VM.Refinement.FinCases
