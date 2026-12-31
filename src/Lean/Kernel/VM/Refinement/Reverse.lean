/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Number
import all Lean.Kernel.VM.Symbolic

/-! Check the two equations for list reversal and preserve the accumulator spine. -/

namespace Lean.Kernel.VM.Refinement.Reverse
open Lean Derive
open Soundness (fill run_ok slots slots_closed Closed fill_closed holds fill_replace)
open ArrayOps (Spine)

def start : Pattern := .app (.app (.app (.const ``List.reverseAux 1) (.hole 0)) (.hole 4)) (.hole 3)
def cons : Pattern := .app (.app (.app (.const ``List.cons 1) (.hole 0)) (.hole 5)) (.hole 3)

def rename : Nat → Pattern
  | 6 => .hole 4
  | _ => .hole 0

def update : Nat → Pattern
  | 4 => .hole 6
  | 3 => cons
  | i => .hole i

def body (f : Pattern) := Pattern.app (f.replace rename) (.hole 3)

def check (c : Context) : Bool :=
  let run := Derive.run c.env c.limit
  match run [Loop.consInput] start with
  | some (.jump (.app f acc)) =>
    let recCall := (body f).replace update
    decide (run [] cons = some (.ctor ``List.cons [.hole 5,.hole 3])) &&
      decide (.app f acc = recCall) &&
      decide (run [Loop.nilInput] start = some (.call 3 [])) &&
      decide (run [Loop.nilInput] (body f) = some (.call 3 [])) &&
      decide (run [Loop.consInput] (body f) = some (.jump recCall))
  | _ => false

variable {c : Context} {α : Type} {R : α → Spec.Term → Prop} {xs ys : List α} {rest : Option α}
  {a t z : Spec.Term} {f p : Pattern}

theorem fresh (f : Pattern) (a t z x y : Spec.Term) :
    fill (slots a a a z t x y) (body f) = fill (slots a a a z t) (body f) := by
  simp only [body,fill,fill_replace]
  suffices h : fill (fun i => fill (slots a a a z t x y) (rename i)) f =
      fill (fun i => fill (slots a a a z t) (rename i)) f by rw [h]; rfl
  congr 1
  funext k
  match k with
  | 6 | 0 | 1 | 2 | 3 | 4 | 5 | _+7 => rfl

theorem next (f : Pattern) (a t z x y : Spec.Term) :
    fill (slots a a a z t x y) ((body f).replace update) =
      fill (slots a a a (fill (slots a a a z t x y) cons) y) (body f) := by
  simp only [body,Pattern.replace,fill,fill_replace]
  congr 2
  funext k
  match k with
  | 6 | 0 | 1 | 2 | 3 | 4 | 5 | _+7 => rfl

theorem loop
    (hc : Derive.run c.env c.limit [] cons = some (.ctor ``List.cons [.hole 5,.hole 3]))
    (hn : Derive.run c.env c.limit [Loop.nilInput] (body f) = some (.call 3 []))
    (hs : Derive.run c.env c.limit [Loop.consInput] (body f) = some (.jump ((body f).replace update)))
    (ca : Closed a) (ct : Closed t) (cz : Closed z)
    (left : Spine c.model R xs none t) (right : Spine c.model R ys rest z)
    (hnil : Derive.run c.env c.limit [Loop.nilInput] p = some (.call 3 []))
    (step : Derive.run c.env c.limit [Loop.consInput] p = some (.jump ((body f).replace update)))
    (same : ∀ x y, fill (slots a a a z t x y) p = fill (slots a a a z t) p) :
    Spine c.model R (xs.reverse ++ ys) rest (fill (slots a a a z t) p) := by
  induction xs generalizing t z p ys with
  | nil =>
    cases left with
    | nil hg =>
      apply right.lift
      intro v hv
      apply run_ok (ctx := c.model) (ArrayOps.slots_default ca ca cz ct) _ hnil hv
      intro k hk
      simp only [List.mem_singleton] at hk
      subst k
      exact ⟨_,hg,fun _ => rfl⟩
  | cons x xs ih =>
    cases left with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      have cl := slots_closed ca ca ca cz ct cv cw
      have acc : Spine c.model R (x::ys) rest (fill (slots a a a z t v w) cons) :=
        .cons hv cv cz (run_ok cl (by simp [holds]) hc ⟨0,fun _ _ => rfl⟩) right
      have tail := ih cw (fill_closed cl (p := cons) rfl) hr acc hn hs (fresh f a w _)
      rw [← same v w, List.reverse_cons,List.append_assoc,List.singleton_append]
      apply tail.lift
      intro h hh
      apply run_ok cl _ step
      · change Soundness.Gives (Soundness.call c.model (fill _ _) []) _
        rw [next]
        exact hh
      intro k hk
      simp only [List.mem_singleton] at hk
      subst k
      exact ⟨_,hg,fun _ => rfl⟩

theorem spine (ok : check c) (ca : Closed a) (ct : Closed t) (cz : Closed z)
    (left : Spine c.model R xs none t) (right : Spine c.model R ys rest z) :
    Spine c.model R (xs.reverse ++ ys) rest (fill (slots a a a z t) start) := by
  unfold check at ok
  dsimp only at ok
  split at ok
  · rename_i f acc step
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hc,eq⟩,nil⟩,hn⟩,hs⟩ := ok
    rw [eq] at step
    exact loop hc hn hs ca ct cz left right nil step (fun _ _ => rfl)
  · contradiction
end Lean.Kernel.VM.Refinement.Reverse

namespace Lean.Kernel.VM.Refinement
open Lean

def reverse (x y : Value) := reverseList x y

theorem reverse_eq {xs ys : List Value} {v w : Value} {tail rest : Option Value}
    (l : Chunk.Layout v xs tail) (r : Chunk.Layout w ys rest) (n : Nat) (vs : Array Value) :
    (tail = none ∧ Chunk.Layout (reverseInto v w n vs) (xs.reverse ++ vs.toList.reverse ++ ys) rest) ∨
    reverseInto v w n vs = .stuck ``List.reverseAux := by
  induction l generalizing n vs with
  | nil =>
    refine .inl ⟨rfl,?_⟩
    rw [reverseInto]
    simp only [Value.consView,List.reverse_nil,List.nil_append]
    by_cases h : vs.size = 0
    · obtain rfl := Array.eq_empty_of_size_eq_zero h
      simpa using r
    · have ne : vs.isEmpty = false := by simp [Array.isEmpty,h]
      have size : 0 < vs.reverse.size := by simp; omega
      simpa [ne] using r.prepend size
  | blocked => exact .inr (by rw [reverseInto]; rfl)
  | @cons x xs v tail r head _ ih =>
    rw [reverseInto,head]
    cases n with
    | zero => exact .inr rfl
    | succ n =>
      rw [List.reverse_cons,List.append_assoc _ [_],List.singleton_append]
      have result := ih n (vs.push x)
      rw [Array.toList_push,List.reverse_append] at result
      exact result

section
variable {c : Context} {s : Store} {ty : ScalarType}
  {a t z : Spec.Term} {v w : Value}

theorem reverse_sound (ok : Reverse.check c)
    (ca : Soundness.Closed a) (ct : Soundness.Closed t) (cz : Soundness.Closed z)
    (left : (ChunkRep (ty.rep c)).holds (v,s) t) (right : (ChunkRep (ty.rep c)).holds (w,s) z) :
    (ChunkRep (ty.rep c)).holds (binaryResult reverse v w,s)
      (apps (.const ``List.reverseAux 1) [a,t,z]) := by
  unfold binaryResult
  split
  · exact .inr ⟨_,rfl⟩
  split
  · exact .inr ⟨_,rfl⟩
  obtain ⟨xs,tail,l,ls⟩ := Chunk.expose left
  obtain ⟨ys,rest,r,rs⟩ := Chunk.expose right
  rcases reverse_eq l r maxItems #[] with ⟨rfl,layout⟩|stuck
  · simp only [List.reverse_nil,List.append_nil] at layout
    exact .inl ⟨_,_,layout,fun store => Reverse.spine ok ca ct cz (ls store) (rs store)⟩
  · exact .inr ⟨_,stuck⟩

end

variable {c : Context} {p : Program} {id : Nat} {ty : ScalarType}
  {Γ : List Slot} {a t z : Expr} {x y : Code} {u : Level}

def Reverse.nilCheck (c : Context) : Bool :=
  decide (Derive.run c.env c.limit [Derive.Loop.nilInput] Reverse.start = some (.call 3 []))

theorem NatCode.nilReverse {elem : ScalarType} (link : TernaryLink p id reverse)
    (ok : Reverse.nilCheck c)
    (left : NatCode c p Γ x t (.emptyList elem)) (right : NatCode c p Γ y z ty) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.reverseAux [u]) a) t) z) ty := by
  apply NatCode.call
  intro env ρ limit bindings d s valid
  refine Realizes.typeBinary valid link (left.demand.sound limit bindings d) (right.demand.sound limit bindings d) ?_
  intro v w prev store hv hw
  obtain ⟨vs,hv,us,ret,fields⟩ | ⟨why,hv⟩ := hv
  case inr =>
    change v = .stuck why at hv
    subst v
    exact ty.stuck ..
  have eq : vs = #[] ∧ us = [] := by
    cases fields with
    | nil => simp_all
  obtain ⟨rfl,rfl⟩ := eq
  change v = .ctor ``List.nil 0 #[] at hv
  subst v
  rw [show binaryResult reverse (.ctor ``List.nil 0 #[]) w = w by cases w <;> rfl]
  refine ScalarType.observes hw ?_
  intro result resultOk
  simp only [Reverse.nilCheck,decide_eq_true_eq] at ok
  refine .of_gives (Soundness.run_ok (ctx := c.model)
    (ArrayOps.slots_default (ρ.read_closed a) (ρ.read_closed a) (ρ.read_closed z)
      (ρ.read_closed t)) ?_ ok resultOk.gives)
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨_,ret.gives,fun _ => rfl⟩

theorem NatCode.listReverse (link : TernaryLink p id reverse)
    (ok : Reverse.check c)
    (left : NatCode c p Γ x t (.chunk ty)) (right : NatCode c p Γ y z (.chunk ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.reverseAux [u]) a) t) z) (.chunk ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (left.demand.sound limit slots d) (right.demand.sound limit slots d) ?_
  intro v w prev store hv hw
  exact reverse_sound (ty := ty) ok (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
    (ScalarType.restate hv store) hw

end Lean.Kernel.VM.Refinement
