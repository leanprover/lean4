/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Chunk
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.ListSlice
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Check the countdown in List.range and construct a packed list in ascending order. -/

namespace Lean.Kernel.VM.Core.ListRange
open Lean Derive Refinement
open Soundness (Closed slots slots_closed fill run_ok)

def produce : Value → Value
  | .nat n => if n ≤ maxItems then
      Chunk.slice ((Array.range n).map Value.nat) 0 (.ctor ``List.nil 0 #[])
    else .stuck ``List.range
  | _ => .stuck ``List.range

-- Slot 2 is the current count, slot 3 the accumulator, and slot 7 the predecessor.
def arg (i j : Nat) : Pattern := if j == 7 then .hole i else .stuck

def start : Pattern := .app (.const ``List.range 0) (.hole 2)

def loop (p : Pattern) := Pattern.app (p.replace (arg 2)) (.hole 3)

def nil : Pattern := .app (.const ``List.nil 1) (.const ``Nat 0)

def step (p z : Pattern) := Head.jump (.app (p.replace (arg 7))
  (.app (.app (.app (.const ``List.cons 1) (.const ``Nat 0)) (.hole 7)) z))

def Equations (c : Model) (p : Pattern) : Prop :=
  Derive.run c.env c.maxBytes Loop.zeroCase start = some (.ctor ``List.nil []) ∧
  Derive.run c.env c.maxBytes Loop.succCase start = some (step p nil) ∧
  Derive.run c.env c.maxBytes Loop.zeroCase (loop p) = some (.call 3 []) ∧
  Derive.run c.env c.maxBytes Loop.succCase (loop p) = some (step p (.hole 3))

def check (c : Model) : Option {p // Equations c p} := do
  let some (.jump (.app p _)) := Derive.run c.env c.maxBytes Loop.succCase start | none
  let _ : Decidable (Equations c p) := by unfold Equations; infer_instance
  if ok : Equations c p then return ⟨p,ok⟩ else none

def inputs (n z : Spec.Term) (k : Spec.Term := .stuck) :=
  slots .stuck .stuck n z .stuck .stuck .stuck k

def empty : Spec.Term := .app (.const ``List.nil 1) (.const ``Nat 0)
def push (k z : Spec.Term) :=
  Spec.Term.app (.app (.app (.const ``List.cons 1) (.const ``Nat 0)) k) z

variable {p : Pattern} {c : Refinement.Context} {s : Store} {n z t : Spec.Term}

theorem child (p : Pattern) (k n z : Spec.Term) :
    fill (inputs n z k) (p.replace (arg 7)) =
      fill (inputs k (push k z)) (p.replace (arg 2)) := by
  rw [Soundness.fill_replace,Soundness.fill_replace]
  congr 1
  funext i
  unfold arg
  split <;> rfl

theorem fixed (p : Pattern) (k n z : Spec.Term) :
    fill (inputs n z k) (loop p) = fill (inputs n z) (loop p) := by
  unfold loop
  simp only [fill,Soundness.fill_replace]
  refine congrArg (fun σ => Spec.Term.app (fill σ p) z) ?_
  funext i
  unfold arg
  split <;> rfl

theorem closed (hn : Closed n) (hz : Closed z) (k : Spec.Term := .stuck)
    (hk : Closed k := by intro _ _; rfl) : ∀ i, Closed (inputs n z k i) :=
  slots_closed (fun _ _ => rfl) (fun _ _ => rfl) hn hz (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) k hk

abbrev Cells (c : Refinement.Context) (s : Store) :=
  ArrayOps.Spine c.model (fun x z => (NatRep c).holds (x,s) z)

theorem add {i : Nat} {xs : List Value} (lists : Packed.checkList c) (fit : Scalar.bounded i)
    (hz : Closed z) (tail : Cells c s xs none z) :
    Cells c s (.nat i :: xs) none (push (.lit (.natVal i)) z) := by
  simp only [Packed.checkList,Bool.and_eq_true,decide_eq_true_eq] at lists
  have hn : Closed (.const ``Nat 0) := fun _ _ => rfl
  have hi : Closed (.lit (.natVal i)) := fun _ _ => rfl
  refine .cons (.inl ⟨_,rfl,fit,1,rfl⟩) hi hz ?_ tail
  exact run_ok (ctx := c.model) (slots_closed hn hi hz hn hn hn hn)
    (by intro _ h; contradiction) lists.2 ⟨0,fun _ _ => rfl⟩

theorem build {i : Nat} {xs : List Value} (laws : Equations c.model p)
    (lists : Packed.checkList c) (lim : EnoughBytes c)
    (first : Bool) (initial : first → z = empty ∧ xs = []) (hn : Closed n) (hz : Closed z)
    (count : Returns c n [] (.nat i)) (fit : Scalar.bounded i)
    (tail : Cells c s xs none z) :
    Cells c s (((List.range i).map Value.nat) ++ xs) none
      (fill (inputs n z) (if first then start else loop p)) := by
  induction i generalizing first n z xs with
  | zero =>
    have zero : Soundness.holds c.model (inputs n z) Loop.zeroCase := by
      intro k hk
      simp [Loop.zeroCase] at hk
      rcases hk with rfl|rfl
      · exact ⟨_,count.gives,fun _ => rfl⟩
      · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
    cases first with
    | true =>
      obtain ⟨_,rfl⟩ := initial rfl
      exact .nil (run_ok (closed hn hz) zero laws.1 ⟨0,fun _ _ => rfl⟩)
    | false => exact tail.lift fun _ h => run_ok (closed hn hz) zero laws.2.2.1 h
  | succ i ih =>
    let k := Spec.Term.lit (.natVal i)
    have ck : Closed k := fun _ _ => rfl
    have cp : Closed (push k z) := by
      intro y d
      simp only [push,Spec.subst,ck y d,hz y d]
    have small := bounded_of_le fit (Nat.le_succ i)
    have rest := ih false (by simp) ck cp ⟨1,rfl⟩ small (add lists small hz tail)
    have succ : Soundness.holds c.model (inputs n z k) Loop.succCase :=
      Spine.succ count.gives (lim.bound fit) rfl
    rw [List.range_succ,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
    apply rest.lift
    intro v h
    cases first with
    | true =>
      obtain ⟨rfl,_⟩ := initial rfl
      change Soundness.Gives (Soundness.call c.model (fill (inputs n empty k) start) []) v
      refine run_ok (closed hn hz k ck) succ laws.2.1 ?_
      rw [step,Soundness.job,fill,child]
      exact h
    | false =>
      change Soundness.Gives (Soundness.call c.model (fill (inputs n z) (loop p)) []) v
      rw [← fixed p k]
      refine run_ok (closed hn hz k ck) succ laws.2.2.2 ?_
      rw [step,Soundness.job,fill,child]
      exact h

theorem code {prog : Program} {Γ : List Slot} {i : Nat} {x : Code} {e : Expr}
    (laws : Equations c.model p) (lists : Packed.checkList c)
    (bound : i < prog.decls.size) (impl : Implements prog.decls[i]!.op (.unary produce))
    (input : NatCode c prog Γ x e .nat) :
    NatCode c prog Γ (.call i #[x]) (.app (.const ``List.range []) e) (.chunk .nat) := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d st valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (input.ready limit bindings)) ?_
  intro v store hv
  rcases hv with ⟨n,eq,fit,ret⟩|⟨why,eq⟩
  · change v = .nat n at eq
    subst v
    change ((ScalarType.chunk .nat).rep c).holds (produce (.nat n),store) _
    rw [produce]
    split
    · have layout := Chunk.Layout.slice (Chunk.Layout.nil) ((Array.range n).map Value.nat) 0
      simp only [Array.toList_map,Array.toList_range,List.drop_zero,List.append_nil] at layout
      refine .inl ⟨_,none,layout,fun s => ?_⟩
      have emptyList : Cells c s [] none empty :=
        Packed.nil (P := NatRep c) (a := .const ``Nat []) (u := .zero) (ρ := ρ) lists s
      have cells := build laws lists limit true (fun _ => ⟨rfl,rfl⟩)
        (ρ.read_closed e) (fun _ _ => rfl) ret fit emptyList
      rw [List.append_nil] at cells
      exact cells
    · exact .inr ⟨_,rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨why,rfl⟩

abbrev Checks (env : Decls) :=
  Thunk (Option {p // Equations (context env).model p})

def lowerRange {env : Decls} (rules : Checks env)
    (packed : Thunk (Decidable (Packed.checkList (context env) = true))) (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.const ``List.range []) n => do
    let ⟨_, laws⟩ ← rules.get
    let .isTrue lists := packed.get | none
    let x ← next Γ n ds
    if ok : x.data? = some .nat then
      let decl : Decl := ⟨``List.range,1,1,0,.prim (.unary produce),false⟩
      return .scalar (x.decls.push decl) (.call x.decls.size #[x.code]) (.chunk .nat)
        (x.grows.trans (.push decl)) fun p fields hp => by
          obtain ⟨lt,atIndex⟩ := hp.last
          exact code laws lists lt ⟨_,_,by rw [atIndex]⟩
            (x.data ok p fields ((Extends.push decl).trans hp))
    else none
  | _ => none

end Lean.Kernel.VM.Core.ListRange
