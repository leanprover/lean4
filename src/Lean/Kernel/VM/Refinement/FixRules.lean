/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.Nat

/-!
The initial call of `WellFounded.Nat.fix` forces the measure, then takes
one step with the successor of the measure as fuel. Check this equation
and the successor equation of the resulting recursive function. Holes
0–3 are the type, motive, measure and step, 4 the input and 5–6 the fuel
before and after a recursive call.
-/

namespace Lean.Kernel.VM.Refinement.Fix
open Lean Derive
open Soundness (Closed Gives slots slots_closed fill fill_closed job run_ok)

def root : Pattern := ((List.range 5).map Pattern.hole).foldl Pattern.app (.const ``WellFounded.Nat.fix 2)
def size : Pattern := .app (.hole 2) (.hole 4)
def bound := Ranges.op ``HAdd.hAdd ``instHAdd ``instAddNat size (Ranges.num 1)
def start : Case := [⟨.op ``Nat.beq [bound,bound], ``Bool.true,[]⟩,⟨.inc size,``Nat.succ,[.hole 6]⟩]
def child (go : Pattern) : Pattern := .app (.app go (.hole 5)) (.hole 4)
def succ : Case := [⟨.call 5 [],``Nat.succ,[.hole 6]⟩]
def step (go : Pattern) : Head := .call 3 [.hole 4,.lam (.lam (.app (.app go (.hole 6)) (.var 1)))]

def keep : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 2
  | 3 => .hole 3
  | _ => .stuck

structure Rules (c : Context) (go : Pattern) : Prop where
  inc : Derive.run c.env c.limit [] bound = some (.inc size)
  base : Derive.run c.env c.limit start root = some (step go)
  recur : Derive.run c.env c.limit succ (child go) = some (step go)
  fresh : go.replace keep = go
  bounded : go.bounded 0

def check (c : Context) : Option {go : Pattern // Rules c go} := do
  let some (.call 3 [_,.lam (.lam (.app (.app go _) _))]) :=
    Derive.run c.env c.limit start root | none
  if ok : Derive.run c.env c.limit [] bound = some (.inc size) ∧
      Derive.run c.env c.limit start root = some (step go) ∧
      Derive.run c.env c.limit succ (child go) = some (step go) ∧
      go.replace keep = go ∧ go.bounded 0 = true then
    return ⟨go,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
  else none

def lit (k : Nat) := Spec.Term.lit (.natVal k)

def continuation (f : Spec.Term) (k : Nat) :=
  Spec.Term.lam (.lam (.app (.app f (lit k)) (.var 1)))

variable {c : Context} {a b h f x y proof g : Spec.Term} {go : Pattern} {k : Nat}

theorem continuation_closed (cg : Closed g) : Closed (continuation g k) := by
  intro t d
  simp [continuation,lit,Spec.subst,cg t (d+2)]

theorem continuation_beta (cg : Closed g) (cy : Closed y) :
    Reduces c (.app (.app (continuation g k) y) proof) (.app (.app g (lit k)) y) := by
  intro args v ret
  obtain ⟨n,hn⟩ := ret
  refine Returns.app (Returns.app ⟨n+2,?_⟩)
  simp only [continuation,lit,Spec.eval,Spec.step,Spec.subst,cg y 1,cg proof 0,BEq.rfl,ite_true,cy proof 0]
  exact hn

def fixed (go : Pattern) (a b h f : Spec.Term) := fill (slots a b h f .stuck) go

theorem Rules.filled (r : Rules c go) (a b h f x u v : Spec.Term) :
    fill (slots a b h f x u v) go = fixed go a b h f := by
  conv => lhs; arg 2; rw [← r.fresh]
  rw [Soundness.fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem Rules.closed (r : Rules c go) (ca : Closed a) (cb : Closed b) (ch : Closed h)
    (cf : Closed f) : Closed (fixed go a b h f) :=
  fill_closed (slots_closed ca cb ch cf (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)) r.bounded

theorem sizeFits (limit : EnoughBytes c) (small : Scalar.bounded k) :
    Spec.numeral c.limit (k+1) = some (.nat (k+1)) := by
  have lg : (k+1).log2 < Scalar.maxBits + 1 := (Nat.log2_lt (Nat.succ_ne_zero _)).mpr (by
    rw [Nat.pow_succ]
    exact Nat.lt_of_le_of_lt ((bounded_iff k).mp small)
      (by have : 0 < 2 ^ Scalar.maxBits := Nat.pow_pos (by decide); omega))
  unfold EnoughBytes Scalar.maxBits at *
  apply ite_eq_left
  unfold Spec.numBytes
  split <;> omega

theorem Rules.initial (r : Rules c go) (limit : EnoughBytes c) (ca : Closed a) (cb : Closed b)
    (ch : Closed h) (cf : Closed f) (cx : Closed x)
    (small : Scalar.bounded k) (ret : Returns c (.app h x) [] (.nat k)) :
    Observes c (apps (.const ``WellFounded.Nat.fix 2) [a,b,h,f,x])
      (.app (.app f x) (continuation (fixed go a b h f) k)) := by
  let σ := slots a b h f x .stuck (lit k)
  have cl : ∀ i, Closed (σ i) := slots_closed ca cb ch cf cx (fun _ _ => rfl) (fun _ _ => rfl)
  have inc : Gives (job c.model σ (.inc size)) (.nat (k+1)) := by
    obtain ⟨l,hl⟩ := ret.eventually
    refine ⟨l,?_⟩
    intro n hn
    simp [job,Soundness.call,size,σ,slots,fill,hl n hn,sizeFits limit small]
  have plus : Returns c (fill σ bound) [] (.nat (k+1)) :=
    .of_gives (run_ok cl (by simp [Soundness.holds]) r.inc inc)
  have eq : Returns c (bin ``Nat.beq (fill σ bound) (fill σ bound)) [] (.ctor ``Bool.true []) :=
    .binary (op := fun n m => Spec.bool (n == m)) rfl plus plus (by simp; rfl)
  have facts : Soundness.holds c.model σ start := by
    intro item mem
    simp [start] at mem
    rcases mem with rfl|rfl
    · exact ⟨_,eq.unapp.unapp.gives,fun _ => rfl⟩
    · exact ⟨_,inc,fun _ => rfl⟩
  intro v hv
  refine Returns.of_gives (run_ok cl facts r.base ?_)
  change Gives (Soundness.call c.model f [x,continuation (fill σ go) k]) v
  rw [r.filled]
  exact hv.unapp.unapp.gives

theorem Rules.next (r : Rules c go) (ca : Closed a) (cb : Closed b)
    (ch : Closed h) (cf : Closed f) (cx : Closed x) :
    Observes c (.app (.app (fixed go a b h f) (lit (k+1))) x)
      (.app (.app f x) (continuation (fixed go a b h f) k)) := by
  let σ := slots a b h f x (lit (k+1)) (lit k)
  have cl : ∀ i, Closed (σ i) := slots_closed ca cb ch cf cx (fun _ _ => rfl) (fun _ _ => rfl)
  have facts : Soundness.holds c.model σ succ := by
    intro item mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨.nat (k+1),⟨1,by intro n hn; cases n with | zero => omega | succ n => rfl⟩,fun _ => rfl⟩
  have old := r.filled a b h f x (lit (k+1)) (lit k)
  rw [← old]
  intro v hv
  exact Returns.of_gives (run_ok cl facts r.recur hv.unapp.unapp.gives)

end Lean.Kernel.VM.Refinement.Fix
