/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Expr
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.IntegerEq

import all Lean.Kernel.VM.Refinement.Order

import all Lean.Kernel.VM.Refinement.OrderProofs

/-!
Validate signed arithmetic by splitting on the two constructors. A mixed-sign
operation may also inspect a natural number to distinguish zero from a successor.
The checker reads both arms, including the predecessor returned in the latter.
-/

namespace Lean.Kernel.VM.Refinement.Integer.Arithmetic
open Lean Derive Order
open Soundness (Closed Gives fill holds slots slots_closed)

inductive Atom where
  | x | y | nextX | nextY
  | successorMod (negativeDivisor : Bool)

def Atom.check (c : Context) (facts : Case) (p : Pattern) : Atom → Bool
  | .x => decide (view c facts p = some (.call 2 []))
  | .y => decide (view c facts p = some (.call 3 []))
  | .nextX => decide (view c facts p = some (.op ``Nat.succ [.hole 2]))
  | .nextY => decide (view c facts p = some (.op ``Nat.succ [.hole 3]))
  | .successorMod neg => Id.run do
    let some (.op ``Nat.succ [r]) := view c facts p | return false
    let some (.op ``Nat.mod [aa,bb]) := view c facts r | return false
    return decide (view c facts aa = some (.call 2 [])) &&
      decide (view c facts bb = some (if neg then .op ``Nat.succ [.hole 3] else .call 3 []))

def Atom.val (x y : Nat) : Atom → Nat
  | .x => x
  | .y => y
  | .nextX => x+1
  | .nextY => y+1
  | .successorMod neg => x % (if neg then y+1 else y) + 1

inductive Op where
  | add | sub | mul | div | mod

def Op.name : Op → Name
  | .add => ``Nat.add
  | .sub => ``Nat.sub
  | .mul => ``Nat.mul
  | .div => ``Nat.div
  | .mod => ``Nat.mod

def Op.fn : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .div => Nat.div
  | .mod => Nat.mod

structure Calc where
  op : Op
  a : Atom
  b : Atom

def Calc.val (m : Calc) (x y : Nat) := m.op.fn (m.a.val x y) (m.b.val x y)

def Calc.args (m : Calc) (c : Context) (facts : Case) (a b : Pattern) : Bool :=
  m.a.check c facts a && m.b.check c facts b

def Calc.check (m : Calc) (c : Context) (facts : Case) (p : Pattern) : Bool :=
  match view c facts p with
  | some (.op op [a,b]) => decide (op = m.op.name) && m.args c facts a b
  | _ => false

variable {c : Context} {σ : Nat → Spec.Term} {facts : Case} {p q : Pattern} {s : Store}
  {t u a b : Spec.Term} {x y k : Nat} {m : Calc}

-- Intermediates include the product of two input magnitudes.
theorem fits (lim : EnoughBytes c) (h : k ≤ cap * cap) :
    Spec.numeral c.limit k = some (.nat k) := by
  have lg : k.log2 ≤ Scalar.maxBits + Scalar.maxBits := by
    by_cases zero : k = 0
    · simp [zero]
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt zero).2
    unfold cap at h
    rw [← Nat.pow_add] at h
    exact Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  apply ite_eq_left
  unfold Spec.numBytes
  have : 2 ≤ Scalar.maxBits := by decide
  unfold EnoughBytes at lim
  split <;> omega

structure Inputs (c : Context) (σ : Nat → Spec.Term) (x y : Nat) : Prop where
  limit : EnoughBytes c
  closed : ∀ i, Closed (σ i)
  bx : x < cap
  by' : y < cap
  left : Returns c (σ 2) [] (.nat x)
  right : Returns c (σ 3) [] (.nat y)

theorem Atom.bound (v : Atom) (hx : x < cap) (hy : y < cap) : v.val x y ≤ cap := by
  cases v <;> simp only [val] <;> try omega
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) hx)

theorem Atom.sound (v : Atom) (h : Inputs c σ x y) (ok : holds c.model σ facts)
    (test : v.check c facts p) : Returns c (fill σ p) [] (.nat (v.val x y)) := by
  cases v with
  | x => exact view_ok h.closed ok (of_decide_eq_true test) h.left.gives
  | y => exact view_ok h.closed ok (of_decide_eq_true test) h.right.gives
  | nextX =>
    exact view_ok h.closed ok (of_decide_eq_true test)
      (Order.succ h.limit h.left h.bx).unapp.gives
  | nextY =>
    exact view_ok h.closed ok (of_decide_eq_true test)
      (Order.succ h.limit h.right h.by').unapp.gives
  | successorMod neg =>
    simp only [check,Id.run,pure] at test
    split at test <;> try contradiction
    rename_i r hr
    split at test <;> try contradiction
    rename_i a b hab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    let n := if neg then y+1 else y
    have left := view_ok h.closed ok test.1 h.left.gives
    have right : Returns c (fill σ b) [] (.nat n) := by
      cases neg
      · exact view_ok h.closed ok test.2 h.right.gives
      · exact view_ok h.closed ok test.2 (Order.succ h.limit h.right h.by').unapp.gives
    have fit : x % n < cap := Nat.lt_of_le_of_lt (Nat.mod_le ..) h.bx
    have div : Returns c (bin ``Nat.mod (fill σ a) (fill σ b)) [] (.nat (x % n)) :=
      .binary (op := fun n k => Spec.numeral c.limit (n%k)) rfl left right
        (Order.numeral h.limit (Nat.le_of_lt fit))
    have rem := view_ok h.closed ok hab div.unapp.unapp.gives
    exact view_ok h.closed ok hr (Order.succ h.limit rem fit).unapp.gives

theorem Calc.soundArgs (inp : Inputs c σ x y) (ok : holds c.model σ facts)
    (test : m.args c facts p q) :
    Gives (Soundness.job c.model σ (.op m.op.name [p,q])) (.nat (m.val x y)) := by
  simp only [args,Bool.and_eq_true] at test
  have a := m.a.sound inp ok test.1
  have b := m.b.sound inp ok test.2
  have ax := m.a.bound inp.bx inp.by'
  have by' := m.b.bound inp.bx inp.by'
  have big : cap + cap ≤ cap * cap := by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : Scalar.maxBits ≠ 0) 2)
  have bound : m.val x y ≤ cap * cap := by
    unfold val
    cases m.op with
    | mul => exact Nat.mul_le_mul ax by'
    | add => exact Nat.le_trans (Nat.add_le_add ax by') big
    | sub => exact Nat.le_trans (Nat.sub_le ..) (by omega)
    | div => exact Nat.le_trans (Nat.div_le_self ..) (by omega)
    | mod => exact Nat.le_trans (Nat.mod_le ..) (by omega)
  have r : Returns c (bin m.op.name (fill σ p) (fill σ q)) [] (.nat (m.val x y)) :=
    .binary (op := fun n k => Spec.numeral c.limit (m.op.fn n k)) (by cases m.op <;> rfl)
      a b (fits inp.limit bound)
  exact r.unapp.unapp.gives

theorem Calc.sound (inp : Inputs c σ x y) (ok : holds c.model σ facts) (test : m.check c facts p) :
    Returns c (fill σ p) [] (.nat (m.val x y)) := by
  unfold check at test
  split at test
  · rename_i op l r eq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    rw [test.1] at eq
    exact view_ok inp.closed ok eq (soundArgs inp ok test.2)
  · contradiction

inductive Field where
  | zero
  | pred
  | divBySucc
  | arith (m : Calc)
  | succ (m : Calc)

def Field.val (x y k : Nat) : Field → Nat
  | .zero => 0
  | .pred => k
  | .divBySucc => x / (k + 1)
  | .arith m => m.val x y
  | .succ m => m.val x y + 1

def Field.check (c : Context) (facts : Case) (p : Pattern) : Field → Bool
  | .zero => decide (view c facts p = some (.num 0))
  | .pred => decide (view c facts p = some (.call 4 []))
  | .divBySucc =>
    match view c facts p with
    | some (.op ``Nat.div [a,b]) =>
      decide (view c facts a = some (.call 2 [])) &&
      decide (view c facts b = some (.op ``Nat.succ [.hole 4]))
    | _ => false
  | .arith m => m.check c facts p
  | .succ m =>
    match view c facts p with
    | some (.op ``Nat.succ [w]) => m.check c facts w
    | _ => false

theorem Field.sound {f : Field} (inp : Inputs c σ x y) (ok : holds c.model σ facts)
    (test : f.check c facts p) (pred : Returns c (σ 4) [] (.nat k))
    (small : f.val x y k ≤ cap) (bound : f = .divBySucc → k < cap) : Returns c (fill σ p) [] (.nat (f.val x y k)) := by
  cases f with
  | zero => exact view_ok inp.closed ok (of_decide_eq_true test) ⟨0,fun _ _ => rfl⟩
  | pred => exact view_ok inp.closed ok (of_decide_eq_true test) pred.gives
  | divBySucc =>
    simp only [check] at test
    split at test
    · rename_i a b eq
      have ⟨ta,tb⟩ := Bool.and_eq_true_iff.mp test
      have left := view_ok inp.closed ok (of_decide_eq_true ta) inp.left.gives
      have right := view_ok inp.closed ok (of_decide_eq_true tb)
        (Order.succ inp.limit pred (bound rfl)).unapp.gives
      have ret : Returns c (bin ``Nat.div (fill σ a) (fill σ b)) [] (.nat (x / (k+1))) :=
        .binary (op := fun n k => Spec.numeral c.limit (n/k)) rfl left right
          (Order.numeral inp.limit small)
      exact view_ok inp.closed ok eq ret.unapp.unapp.gives
    · exact False.elim (Bool.false_ne_true test)
  | arith m => exact Calc.sound inp ok test
  | succ m =>
    simp only [check] at test
    split at test
    · rename_i w eq
      have ret := Calc.sound inp ok test
      exact view_ok inp.closed ok eq (Order.succ inp.limit ret
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) small)).unapp.gives
    · exact False.elim (Bool.false_ne_true test)

def result (c : Context) (facts : Case) (p : Pattern) (name : Name) (f : Field) : Bool :=
  match view c facts p with
  | some (.ctor n [w]) => decide (n = name) && w.bounded 0 && f.check c facts w
  | _ => false

def Output (c : Context) (t : Spec.Term) (i : Int) :=
  ∃ field, Closed field ∧ Returns c t [] (.ctor (intCtor i) [field]) ∧
    Returns c field [] (.nat (intField i))

-- Comparisons need only the outer constructor. The payload is required
-- up to the cap, including the incremented left operand of a strict test.
def Observation (c : Context) (t : Spec.Term) (i : Int) :=
  ∃ field, Closed field ∧ Returns c t [] (.ctor (intCtor i) [field]) ∧
    (intField i ≤ cap → Returns c field [] (.nat (intField i)))

theorem result_ok {f : Field} {i : Int} (inp : Inputs c σ x y) (ok : holds c.model σ facts)
    (pred : Returns c (σ 4) [] (.nat k))
    (test : result c facts p (intCtor i) f) (eq : f.val x y k = intField i)
    (bound : f = .divBySucc → k < cap := by intro h; contradiction) :
    Observation c (fill σ p) i := by
  unfold result at test
  split at test
  · rename_i n w h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at test
    rw [test.1.1] at h
    refine ⟨fill σ w, Soundness.fill_closed inp.closed test.1.2,
      view_ok inp.closed ok h ⟨0,fun _ _ => rfl⟩,?_⟩
    intro bi
    rw [← eq]
    exact Field.sound inp ok test.2 pred (eq.symm ▸ bi) bound
  · contradiction

inductive Plan where
  | pos (m : Calc)
  | neg (m : Calc)
  | posSucc (m : Calc)
  | negDiv
  | split (m : Calc) (zero : Option Calc)

def Plan.counter (x y : Nat) : Plan → Nat
  | .negDiv => y - 1
  | .split m _ => m.val x y - 1
  | _ => 0

def Plan.val (x y : Nat) : Plan → Int
  | .pos m => .ofNat (m.val x y)
  | .neg m => .negSucc (m.val x y + 1)
  | .posSucc m => .ofNat (m.val x y + 1)
  | .negDiv => match y with
    | 0 => .ofNat 0
    | n+1 => .negSucc (x / (n+1))
  | .split m z => match m.val x y with
    | 0 => .ofNat ((z.map (·.val x y)).getD 0)
    | k+1 => .negSucc k

def Plan.check (c : Context) (facts : Case) (p : Pattern) : Plan → Bool
  | .pos m => result c facts p ``Int.ofNat (.arith m)
  | .neg m => result c facts p ``Int.negSucc (.succ m)
  | .posSucc m => result c facts p ``Int.ofNat (.succ m)
  | .negDiv =>
    result c (⟨.call 3 [],``Nat.zero,[]⟩ :: facts) p ``Int.ofNat .zero &&
    result c (⟨.call 3 [],``Nat.succ,[.hole 4]⟩ :: facts) p ``Int.negSucc .divBySucc
  | .split m z =>
    match view c facts p with
    | some (.test op [a,b]) =>
      let call := Head.op op [a,b]
      decide (op = m.op.name) && m.args c facts a b &&
      result c (⟨call,``Nat.zero,[]⟩ :: facts) p ``Int.ofNat ((z.map Field.arith).getD .zero) &&
      result c (⟨call,``Nat.succ,[.hole 4]⟩ :: facts) p ``Int.negSucc .pred
    | _ => false

theorem Plan.sound {plan : Plan} (inp : Inputs c σ x y) (ok : holds c.model σ facts)
    (test : plan.check c facts p)
    (pred : σ 4 = lit (plan.counter x y)) : Observation c (fill σ p) (plan.val x y) := by
  have hp : Returns c (σ 4) [] (.nat (plan.counter x y)) := by rw [pred]; exact ⟨1,rfl⟩
  cases plan with
  | pos m => exact result_ok (f := .arith m) inp ok hp test rfl
  | neg m => exact result_ok (f := .succ m) inp ok hp test rfl
  | posSucc m => exact result_ok (f := .succ m) inp ok hp test rfl
  | negDiv =>
    simp only [Plan.check, Bool.and_eq_true] at test
    cases y with
    | zero =>
      refine result_ok (i := .ofNat 0) inp ?_ hp test.1 rfl
      intro obs mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,inp.right.gives,fun _ => rfl⟩
      · exact ok obs mem
    | succ k =>
      refine result_ok (i := .negSucc (x / (k+1))) inp ?_ hp test.2 rfl
        (fun _ => Nat.lt_trans (Nat.lt_succ_self k) inp.by')
      intro obs mem
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨_,inp.right.gives,fun _ => ?_⟩
        change some (``Nat.succ, [lit k]) = some (``Nat.succ, [σ 4])
        rw [pred]
        rfl
      · exact ok obs mem
  | split m z =>
    simp only [Plan.check] at test
    split at test
    · rename_i op a b eq
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      obtain ⟨⟨⟨rfl,args⟩,zero⟩,step⟩ := test
      have ret := Calc.soundArgs inp ok args
      simp only [Plan.val,Plan.counter] at hp pred ⊢
      cases h : m.val x y with
      | zero =>
        rw [h] at ret
        refine result_ok inp ?_ hp zero (by cases z <;> rfl) (by cases z <;> simp)
        intro obs mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_,ret,fun _ => rfl⟩
        · exact ok obs mem
      | succ k =>
        rw [h] at ret pred hp
        refine result_ok inp ?_ hp step (by rfl)
        intro obs mem
        rcases List.mem_cons.mp mem with rfl | mem
        · refine ⟨_,ret,fun _ => ?_⟩
          change some (``Nat.succ, [lit k]) = some (``Nat.succ, [σ 4])
          rw [pred]
          rfl
        · exact ok obs mem
    · contradiction

inductive Binary where
  | add | mul | ediv | emod | tdiv | tmod

def Binary.name : Binary → Name
  | .add => ``Int.add
  | .mul => ``Int.mul
  | .ediv => ``Int.ediv
  | .emod => ``Int.emod
  | .tdiv => ``Int.tdiv
  | .tmod => ``Int.tmod

def Binary.fn : Binary → Int → Int → Int
  | .add => Int.add
  | .mul => Int.mul
  | .ediv => Int.ediv
  | .emod => Int.emod
  | .tdiv => Int.tdiv
  | .tmod => Int.tmod

def plan : Binary → Bool → Bool → Plan
  | .add, false, false => .pos ⟨.add,.x,.y⟩
  | .add, false, true => .split ⟨.sub,.nextY,.x⟩ (some ⟨.sub,.x,.nextY⟩)
  | .add, true, false => .split ⟨.sub,.nextX,.y⟩ (some ⟨.sub,.y,.nextX⟩)
  | .add, true, true => .neg ⟨.add,.x,.y⟩
  | .mul, false, false => .pos ⟨.mul,.x,.y⟩
  | .mul, false, true => .split ⟨.mul,.x,.nextY⟩ none
  | .mul, true, false => .split ⟨.mul,.nextX,.y⟩ none
  | .mul, true, true => .pos ⟨.mul,.nextX,.nextY⟩
  | .emod, false, false | .tmod, false, false => .pos ⟨.mod,.x,.y⟩
  | .emod, false, true | .tmod, false, true => .pos ⟨.mod,.x,.nextY⟩
  | .emod, true, false => .split ⟨.sub,.successorMod false,.y⟩ (some ⟨.sub,.y,.successorMod false⟩)
  | .emod, true, true => .split ⟨.sub,.successorMod true,.nextY⟩ (some ⟨.sub,.nextY,.successorMod true⟩)
  | .tmod, true, false => .split ⟨.mod,.nextX,.y⟩ none
  | .tmod, true, true => .split ⟨.mod,.nextX,.nextY⟩ none
  | .ediv, true, false => .negDiv
  | .ediv, true, true => .posSucc ⟨.div,.x,.nextY⟩
  | .ediv, false, false | .tdiv, false, false => .pos ⟨.div,.x,.y⟩
  | .ediv, false, true | .tdiv, false, true => .split ⟨.div,.x,.nextY⟩ none
  | .tdiv, true, false => .split ⟨.div,.nextX,.y⟩ none
  | .tdiv, true, true => .pos ⟨.div,.nextX,.nextY⟩

theorem plan_eq (op : Binary) (i j : Int) :
    (plan op (sign i) (sign j)).val (intField i) (intField j) = op.fn i j := by
  cases i <;> cases j <;> cases op <;> try rfl
  rename_i n
  cases n <;> rfl

def validate (c : Context) (op : Binary) (f : @& Expr) :=
  let c := { c with program := none }
  let rows := Rows.read c f
  [false,true].all fun x =>
    [false,true].all fun y => (plan op x y).check c (signs x y) (Rows.select rows x y).val

-- Slots 0–4 are the operands, their fields and the predecessor from a successor case.
def values (ρ : Locals) (t u a b : Spec.Term) (k i : Nat) :=
  if i < 6 then slots t u a b (lit k) t u .stuck i else ρ.subst (i-6)

theorem fill_op (ρ : Locals) (t u a b : Spec.Term) (k : Nat) (f : Expr) (d : Nat) :
    fill (values ρ t u a b k) (operator d f) = Spec.read f d ρ.subst := by
  induction f generalizing d <;> simp_all only [Spec.read, operator, Soundness.fill]
  split
  · rfl
  · simp [Soundness.fill, values] <;> omega

theorem validated (ρ : Locals) {f : Expr} {i j : Int} {op : Binary} (limit : EnoughBytes c)
    (test : validate c op f) (ct : Closed t) (cu : Closed u) (ca : Closed a) (cb : Closed b)
    (hi : intField i < cap) (hj : intField j < cap)
    (hx : Returns c t [] (.ctor (intCtor i) [a])) (fx : Returns c a [] (.nat (intField i)))
    (hy : Returns c u [] (.ctor (intCtor j) [b])) (fy : Returns c b [] (.nat (intField j))) :
    Observation c (.app (.app (ρ.read f) t) u) (op.fn i j) := by
  have yes (z : Bool) : z ∈ [false,true] := by cases z <;> simp
  have check := List.all_eq_true.mp (List.all_eq_true.mp test _ (yes (sign i))) _ (yes (sign j))
  let m := plan op (sign i) (sign j)
  let k := m.counter (intField i) (intField j)
  let σ := values ρ t u a b k
  have cl : Closed (lit k) := by intro _ _; rfl
  have hc : ∀ i, Closed (σ i) := by
    intro z
    unfold σ values
    split
    · exact slots_closed ct cu ca cb cl ct cu .stuck (by intro _ _; rfl) z
    · exact ρ.closed _
  have inp : Inputs c σ (intField i) (intField j) :=
    ⟨limit,hc,hi,hj,fx,fy⟩
  have ok : holds c.model σ (signs (sign i) (sign j)) := by
    intro z hz
    simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨_,hx.gives,fun _ => by cases i <;> rfl⟩
    · exact ⟨_,hy.gives,fun _ => by cases j <;> rfl⟩
  have ret : Observation c (fill σ (expr f)) (m.val (intField i) (intField j)) := by
    let row := Rows.select (Rows.read { c with program := none } f) (sign i) (sign j)
    obtain ⟨w,cw,ret,payload⟩ := Plan.sound (p := row.val) (plan := m) inp ok check rfl
    exact ⟨w,cw,row.property σ hc ok ret,payload⟩
  rw [plan_eq] at ret
  simp only [expr, Soundness.fill, σ, fill_op] at ret
  exact ret

end Lean.Kernel.VM.Refinement.Integer.Arithmetic
