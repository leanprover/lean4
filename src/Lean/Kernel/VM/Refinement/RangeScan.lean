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
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Scalar

/-!
The split depth only affects the grouping of the tests. A scan records the
prefix evaluated by the VM, ending at the first test returning the stop bit.
-/

namespace Lean.Kernel.VM.Refinement.Ranges
open Derive
open Soundness (Closed Gives fill fill_closed job run_ok holds)

def Test (c : Context) (f : Spec.Term) (i : Nat) (b : Bool) :=
  ∀ x h, Closed x → Closed h → Returns c x [] (.nat i) →
    Returns c (.app (.app f x) h) [] (boolHead b)

inductive ScanOf (halt : Bool) (test : Nat → Bool → Prop) : Nat → Nat → Bool → Prop where
  | done {i} : ScanOf halt test i 0 (!halt)
  | stop {i k} : test i halt → ScanOf halt test i (k+1) halt
  | more {i k b} : test i (!halt) → ScanOf halt test (i+1) k b → ScanOf halt test i (k+1) b

abbrev Scan (c : Context) (halt : Bool) (f : Spec.Term) := ScanOf halt (Test c f)

variable {c : Context} {halt : Bool} {σ : Nat → Spec.Term} {d k i : Nat} {b : Bool} {gl gs p : Pattern}
  {f : Spec.Term} {ass : Case}

theorem ScanOf.cut {test : Nat → Bool → Prop} {m n : Nat} (s : ScanOf halt test i (m+n) b) :
    (ScanOf halt test i m halt ∧ b = halt) ∨
    (ScanOf halt test i m (!halt) ∧ ScanOf halt test (i+m) n b) := by
  induction m generalizing i b with
  | zero => rw [Nat.zero_add] at s; exact .inr ⟨.done, s⟩
  | succ m ih =>
    rw [Nat.succ_add] at s
    cases s with
    | stop h => exact .inl ⟨.stop h, rfl⟩
    | more h t =>
      rcases ih t with ⟨left, rfl⟩ | ⟨left, right⟩
      · exact .inl ⟨.more h left, rfl⟩
      · exact .inr ⟨.more h left, by rwa [show i + (m+1) = i+1+m by omega]⟩

structure Frame (c : Context) (σ : Nat → Spec.Term) (d k i : Nat) : Prop where
  closed : ∀ j, Closed (σ j)
  limit : EnoughBytes c
  size : Scalar.bounded (i+k)
  bound : Scalar.bounded d
  depth : Returns c (σ 2) [] (.nat d)
  len : Returns c (σ 3) [] (.nat k)
  start : Returns c (σ 4) [] (.nat i)
  pd : σ 8 = .lit (.natVal (d-1))
  pk : σ 9 = .lit (.natVal (k-1))

def inputs (n f d k i h : Spec.Term) (depth len : Nat) : Nat → Spec.Term
  | 0 => n
  | 1 => f
  | 2 => d
  | 3 => k
  | 4 => i
  | 5 => h
  | 8 => .lit (.natVal (depth-1))
  | 9 => .lit (.natVal (len-1))
  | _ => .stuck

theorem inputs_closed {n f z x y h : Spec.Term} (hn : Closed n) (hf : Closed f)
    (hz : Closed z) (hx : Closed x) (hy : Closed y) (hh : Closed h) :
    ∀ j, Closed (inputs n f z x y h d k j) := by
  intro j
  match j with
  | 0 => exact hn
  | 1 => exact hf
  | 2 => exact hz
  | 3 => exact hx
  | 4 => exact hy
  | 5 => exact hh
  | 6 | 7 | 8 | 9 | _+10 => intro _ _; rfl

theorem fixed {g : Pattern} (eq : g.replace keep = g) {d k i h : Spec.Term} {a b : Nat} :
    fill (inputs (σ 0) (σ 1) d k i h a b) g = fill σ g := by
  rw [← eq, Soundness.fill_replace, Soundness.fill_replace]
  congr 1
  funext j
  match j with
  | 0 | 1 | _+2 => rfl

theorem probe_ok {head : Head} {v : Spec.Value}
    (cl : ∀ j, Closed (σ j)) (facts : holds c.model σ ass)
    (checked : probe c ass p = some head) (ret : Gives (job c.model σ head) v) :
    Returns c (fill σ p) [] v := by
  obtain ⟨⟨_,_⟩, r, eq⟩ := Option.map_eq_some_iff.mp checked
  cases eq
  exact .of_gives (Soundness.reduce_ok cl facts r ret)

theorem append {a b : Case} (l : holds c.model σ a) (r : holds c.model σ b) :
    holds c.model σ (a ++ b) := by
  intro x mem
  exact (List.mem_append.mp mem).elim (l x) (r x)

theorem zero_ok {j : Nat} (r : Returns c (σ j) [] (.nat 0)) :
    holds c.model σ (zero j) := by
  intro x hx
  simp [zero] at hx
  rcases hx with rfl | rfl
  · exact ⟨_,r.gives,fun _ => rfl⟩
  · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem succ_ok {j a v : Nat} (limit : EnoughBytes c) (size : Scalar.bounded (v+1))
    (r : Returns c (σ j) [] (.nat (v+1))) (pred : σ a = .lit (.natVal v)) :
    holds c.model σ (succ j a) := by
  have lit : Returns c (σ a) [] (.nat v) := by rw [pred]; exact ⟨1,rfl⟩
  have fields : ∀ ind, Soundness.shape ind (.nat (v+1)) = some (``Nat.succ, [σ a]) := by
    intro ind; rw [pred]; rfl
  intro x hx
  simp [succ] at hx
  rcases hx with rfl | rfl
  · exact ⟨_,r.gives,fields⟩
  · exact ⟨_,(lit.succ limit size).unapp.gives,fields⟩

theorem Rules.numeral (r : Rules c halt gl gs) (cl : ∀ j, Closed (σ j))
    (mem : k ∈ [0,2,64]) : Returns c (fill σ (num k)) [] (.nat k) :=
  .of_gives (run_ok cl (by simp [holds]) (r.lit k mem) ⟨0,fun _ _ => rfl⟩)

theorem Rules.test_ok (r : Rules c halt gl gs) (fr : Frame c σ d k i)
    (eq : decide (k ≤ 64) = b) : holds c.model σ (test b) := by
  subst b
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  have ret : Returns c (bin ``Nat.ble (σ 3) (fill σ (num 64))) [] (boolHead (decide (k ≤ 64))) :=
    Returns.binary (op := fun a b => Spec.bool (a ≤ b)) rfl fr.len
      (r.numeral fr.closed (by simp)) rfl
  exact ⟨_,ret.unapp.unapp.gives,fun _ => rfl⟩

theorem combine_ok {x y : Pattern}
    (ok : checkShort c (.app (.app (.const (combiner halt) 0) (.hole 0)) (.hole 1)) halt halt)
    (cl : ∀ j, Closed (σ j)) (facts : holds c.model σ ass)
    (checked : probe c ass p = some (.apply (combiner halt) 0 [x,y]))
    (bx : x.bounded 0) (by' : y.bounded 0)
    (ret : (Returns c (fill σ x) [] (boolHead halt) ∧ b = halt) ∨
      (Returns c (fill σ x) [] (boolHead (!halt)) ∧ Returns c (fill σ y) [] (boolHead b))) :
    Returns c (fill σ p) [] (boolHead b) := by
  refine probe_ok cl facts checked ?_
  let args := fun i : Nat => if i = 0 then fill σ x else fill σ y
  have closed : ∀ i, Closed (args i) := by
    intro i
    unfold args
    split
    · exact fill_closed cl bx
    · exact fill_closed cl by'
  rcases ret with ⟨hx,rfl⟩ | ⟨hx,hy⟩
  · exact (checkShort_stop ok closed hx).unapp.unapp.gives
  · exact (checkShort_next ok closed hx hy).unapp.unapp.gives

theorem Rules.inc_ok (r : Rules c halt gl gs) (fr : Frame c σ d (k+1) i) :
    Returns c (fill σ (add (num 1))) [] (.nat (i+1)) := by
  obtain ⟨l,hl⟩ := fr.start.eventually
  refine Returns.of_gives (run_ok fr.closed (by simp [holds]) r.inc ⟨l,?_⟩)
  intro n hn
  simp [job, Soundness.call, fill, hl n hn,
    numeral_ok fr.limit (bounded_of_le fr.size (show i+1 ≤ i+(k+1) by omega))]

theorem Rules.loop_ok (r : Rules c halt gl gs) (fr : Frame c σ d k i)
    (facts : holds c.model σ ass) (equations : Loop c halt ass p gl)
    (scan : Scan c halt (σ 1) i k b) : Returns c (fill σ p) [] (boolHead b) := by
  induction k generalizing σ ass p i b with
  | zero =>
    cases scan
    exact probe_ok fr.closed (append facts (zero_ok fr.len)) equations.1 ⟨0,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨h,h',ch,ch',eq⟩ := equations.2
    have size : Scalar.bounded (k+1) := bounded_of_le fr.size (Nat.le_add_left _ _)
    have full := append facts (succ_ok fr.limit size fr.len fr.pk)
    have ba : (add (num 1)).bounded 0 := by decide
    refine combine_ok r.combine fr.closed full eq ?_ ?_ ?_
    · simp [Pattern.bounded,ch]
    · simp [Ranges.loop,Pattern.bounded,r.closedLoop,ba,ch']
    cases scan with
    | stop htest => exact .inl ⟨htest _ _ (fr.closed 4) (fill_closed fr.closed ch) fr.start,rfl⟩
    | more htest tail =>
      refine .inr ⟨htest _ _ (fr.closed 4) (fill_closed fr.closed ch) fr.start,?_⟩
      let τ := inputs (σ 0) (σ 1) (σ 2) (σ 9) (fill σ (add (num 1))) (fill σ h') d k
      have lit : Returns c (σ 9) [] (.nat k) := by rw [fr.pk]; exact ⟨1,rfl⟩
      have nextFrame : Frame c τ d k (i+1) :=
        ⟨inputs_closed (fr.closed 0) (fr.closed 1) (fr.closed 2) (fr.closed 9)
          (fill_closed fr.closed ba) (fill_closed fr.closed ch'), fr.limit,
          by rw [show i+1+k = i+(k+1) by omega]; exact fr.size, fr.bound, fr.depth, lit,
          r.inc_ok fr, rfl, rfl⟩
      have ret := ih nextFrame (by intro a ha; contradiction) r.loop tail
      have eq : fill τ gl = fill σ gl := fixed r.fixedLoop
      change Returns c (.app (.app (.proj ``PProd 0 (.app (fill τ gl) (σ 9)))
        (fill σ (add (num 1)))) (fill σ h')) [] (boolHead _) at ret
      rw [eq] at ret
      exact ret

theorem Rules.half_ok (r : Rules c halt gl gs) (fr : Frame c σ d k i) :
    Returns c (fill σ half) [] (.nat (k / 2)) := by
  have bound : Scalar.bounded (k / 2) := bounded_of_le fr.size (by omega)
  have div : Returns c (bin ``Nat.div (σ 3) (fill σ (num 2))) [] (.nat (k / 2)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a / b)) rfl fr.len
      (r.numeral fr.closed (by simp)) (numeral_ok fr.limit bound)
  exact .of_gives (run_ok fr.closed (by simp [holds]) r.halfRule div.unapp.unapp.gives)

theorem Rules.rest_ok (r : Rules c halt gl gs) (fr : Frame c σ d k i) :
    Returns c (fill σ rest) [] (.nat (k - k / 2)) := by
  have bound : Scalar.bounded (k - k / 2) := bounded_of_le fr.size (by omega)
  have sub : Returns c (bin ``Nat.sub (σ 3) (fill σ half)) [] (.nat (k - k / 2)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a - b)) rfl fr.len
      (r.half_ok fr) (numeral_ok fr.limit bound)
  exact .of_gives (run_ok fr.closed (by simp [holds]) r.restRule sub.unapp.unapp.gives)

theorem Rules.add_ok (r : Rules c halt gl gs) (fr : Frame c σ d k i) :
    Returns c (fill σ (add half)) [] (.nat (i + k / 2)) := by
  have bound : Scalar.bounded (i + k / 2) := bounded_of_le fr.size (by omega)
  have sum : Returns c (bin ``Nat.add (σ 4) (fill σ half)) [] (.nat (i + k / 2)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a + b)) rfl fr.start
      (r.half_ok fr) (numeral_ok fr.limit bound)
  exact .of_gives (run_ok fr.closed (by simp [holds]) r.addRule sum.unapp.unapp.gives)

theorem Rules.split_ok (r : Rules c halt gl gs) (fr : Frame c σ d k i)
    (equations : Split c halt p gl gs) (scan : Scan c halt (σ 1) i k b) :
    Returns c (fill σ p) [] (boolHead b) := by
  induction d generalizing σ p k i b with
  | zero => exact r.loop_ok fr (zero_ok fr.depth) equations.1 scan
  | succ d ih =>
    have step := succ_ok fr.limit fr.bound fr.depth fr.pd
    by_cases small : k ≤ 64
    · exact r.loop_ok fr (append step (r.test_ok fr (decide_eq_true small))) equations.2.1 scan
    have facts := append step (r.test_ok fr (decide_eq_false small))
    obtain ⟨h,h',ch,ch',eq⟩ := equations.2.2
    have bh : half.bounded 0 := by decide
    have br : rest.bounded 0 := by decide
    have ba : (add half).bounded 0 := by decide
    refine combine_ok r.combine fr.closed facts eq ?_ ?_ ?_
    · simp [Ranges.split,Pattern.bounded,r.closedSplit,bh,ch]
    · simp [Ranges.split,Pattern.bounded,r.closedSplit,br,ba,ch']
    have visit {a z l : Pattern} {j m : Nat} {b : Bool} (ca : a.bounded 0) (cz : z.bounded 0)
        (ch : l.bounded 0) (len : Returns c (fill σ a) [] (.nat m))
        (start : Returns c (fill σ z) [] (.nat j)) (size : j + m ≤ i+k)
        (s : Scan c halt (σ 1) j m b) :
        Returns c (fill σ (Ranges.split gs (.hole 8) a z l)) [] (boolHead b) := by
      let τ := inputs (σ 0) (σ 1) (σ 8) (fill σ a) (fill σ z) (fill σ l) d m
      have lit : Returns c (σ 8) [] (.nat d) := by rw [fr.pd]; exact ⟨1,rfl⟩
      have nextFrame : Frame c τ d m j :=
        ⟨inputs_closed (fr.closed 0) (fr.closed 1) (fr.closed 8) (fill_closed fr.closed ca)
          (fill_closed fr.closed cz) (fill_closed fr.closed ch), fr.limit,
          bounded_of_le fr.size size, bounded_of_le fr.bound (by omega), lit, len, start, rfl, rfl⟩
      have ret := ih nextFrame r.split s
      have eq : fill τ gs = fill σ gs := fixed r.fixedSplit
      change Returns c (.app (.app (.app (.proj ``PProd 0 (.app (fill τ gs) (σ 8)))
        (fill σ a)) (fill σ z)) (fill σ l)) [] (boolHead b) at ret
      rw [eq] at ret
      exact ret
    have s : Scan c halt (σ 1) i (k/2 + (k-k/2)) b := by rwa [Nat.add_sub_cancel' (Nat.div_le_self k 2)]
    rcases s.cut with ⟨left,rfl⟩ | ⟨left,right⟩
    · exact .inl ⟨visit (z := .hole 4) bh rfl ch (r.half_ok fr) fr.start (by omega) left,rfl⟩
    · exact .inr ⟨visit (z := .hole 4) bh rfl ch (r.half_ok fr) fr.start (by omega) left,
        visit br ba ch' (r.rest_ok fr) (r.add_ok fr) (by omega) right⟩

end Lean.Kernel.VM.Refinement.Ranges
