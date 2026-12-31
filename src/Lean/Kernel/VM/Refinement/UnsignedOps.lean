/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.OrderProofs

/-!
Validate unsigned arithmetic against the natural number operations on the
payload. A reduction modulo the word size is required after multiplication
and left shift. The intermediate result can exceed the VM scalar limit.
-/

namespace Lean.Kernel.VM.Refinement.Unsigned
open Lean Derive Wrapper
open Soundness (Closed Gives fill run_ok holds)
open Integer.Order (cap)

variable {c : Context} {σ : Nat → Spec.Term} {w : Width} {pat : Pattern} {s : Store}

def Width.base (w : Width) := 1 <<< w.bits

structure Valid (w : Width) (x y : Nat) : Prop where
  positive : 0 < w.bits
  size : w.bits ≤ 64
  hx : Scalar.bounded x
  hy : Scalar.bounded y

abbrev Fn := Nat → Nat → Nat
abbrev Small (w : Width) (f : Fn) := ∀ {x y}, Valid w x y → Scalar.bounded (f x y)

structure Inputs (c : Context) (w : Width) (σ : Nat → Spec.Term) (x y : Nat)
    : Prop extends Valid w x y where
  limit : EnoughBytes c
  closed : ∀ i, Closed (σ i)
  first : ∀ {p}, read c w 0 p → Returns c (fill σ p) [] (.nat x)
  second : ∀ {p}, read c w 1 p → Returns c (fill σ p) [] (.nat y)

theorem payload {v : Value} {i : Nat} (cl : ∀ i, Closed (σ i))
    (arg : (w.ty.rep c).holds (v,s) (σ i)) (live : ∀ why, v ≠ .stuck why) :
    ∃ a, v = .nat a ∧ Scalar.bounded a ∧
      ∀ {p}, read c w i p → Returns c (fill σ p) [] (.nat a) := by
  have unpack {ls : List Layer} {t : Spec.Term}
      (h : (stack ls (NatRep c)).holds (v,s) t) : ∃ a, v = .nat a ∧ Scalar.bounded a := by
    induction ls generalizing t with
    | nil =>
      rcases h with ⟨a,eq,small,_⟩ | ⟨e,he⟩
      · exact ⟨a,eq,small⟩
      · exact False.elim (live e he)
    | cons l ls ih =>
      change (Wrapped l (stack ls (NatRep c))).holds _ _ at h
      rcases h with ⟨_,_,_,_,h⟩ | ⟨e,he⟩
      · exact ih h
      · exact False.elim (live e he)
  obtain ⟨x,eq,small⟩ := unpack (w.rep c ▸ arg : (stack w.layers (NatRep c)).holds (v,s) (σ i))
  refine ⟨x,eq,small,fun {p} ok => ?_⟩
  obtain ⟨y,ey,_,ret⟩ := project ok cl arg live
  exact (Value.nat.inj (ey.symm.trans eq)) ▸ ret

structure Formula (w : Width) (f : Fn) where
  check : Context → Pattern → Bool
  sound : ∀ {c : Context} {p : Pattern} {σ x y}, check c p → Inputs c w σ x y →
    Returns c (fill σ p) [] (.nat (f x y))

namespace Formula
variable {f g : Fn}

def lhs (w : Width) : Formula w (fun x _ => x) where
  check c := read c w 0
  sound ok e := e.first ok

def rhs (w : Width) : Formula w (fun _ y => y) where
  check c := read c w 1
  sound ok e := e.second ok

def lit (w : Width) (n : Nat) : Formula w (fun _ _ => n) where
  check c p := decide ((Derive.reduce c.env c.limit [] true 128 ⟨512,[]⟩ p []).map Prod.fst =
    some (.num n))
  sound := by
    intro c p σ x y ok e
    simp only [decide_eq_true_eq, Option.map_eq_some_iff] at ok
    obtain ⟨⟨head,b⟩, h, rfl⟩ := ok
    exact .of_gives (Soundness.reduce_ok (ctx := c.model) e.closed
      (by simp [holds]) h ⟨0,fun _ _ => rfl⟩)

def args (c : Context) (n : Name) (p : Pattern) :
    Option {ab : Pattern × Pattern // ∀ {σ}, (∀ i, Closed (σ i)) →
      Observes c (fill σ p) (bin n (fill σ ab.1) (fill σ ab.2))} := do
  match h : Derive.run c.env c.limit [] p with
  | some (.op k [a,b]) =>
    if eq : k = n then
      return ⟨(a,b), fun {σ} cl r ret => by
        subst k
        exact .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) h ret.unapp.unapp.gives)⟩
    else none
  | _ =>
    match hp : p with
    | .app (.app fn a) b =>
      if ok : operation c n fn ∧ a.bounded 0 ∧ b.bounded 0 then
        return ⟨(a,b), fun {_} cl => hp ▸ operation_ok ok.1 cl ok.2.1 ok.2.2⟩
      else none
    | _ => none

def binary (n : Name) (op : Fn) (a : Formula w f) (b : Formula w g)
    (step : ∀ {c : Context} {t u x y}, EnoughBytes c → Valid w x y →
      Returns c t [] (.nat (f x y)) → Returns c u [] (.nat (g x y)) →
      Returns c (bin n t u) [] (.nat (op (f x y) (g x y)))) :
    Formula w (fun x y => op (f x y) (g x y)) where
  check c p :=
    match args c n p with
    | some ⟨(l,r),_⟩ => a.check c l && b.check c r
    | none => false
  sound := by
    intro c p σ x y ok e
    split at ok <;> try contradiction
    rename_i l r ret _
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    exact ret e.closed (step e.limit e.toValid (a.sound ha e) (b.sound hb e))

theorem baseSmall : Small w (fun _ _ => w.base) := by
  intro x y v
  rw [Width.base,Nat.shiftLeft_eq,Nat.one_mul]
  exact bounded_of_le (a := 2^64) (by decide) (Nat.pow_le_pow_right (by decide) v.size)

theorem below {f g : Fn} (h : Small w g) (le : ∀ {x y}, Valid w x y → f x y ≤ g x y) :
    Small w f := fun v => bounded_of_le (h v) (le v)

theorem remSmall {f : Fn} : Small w (fun x y => f x y % w.base) := by
  apply below baseSmall
  intro x y _
  exact Nat.le_of_lt (Nat.mod_lt _ (by simp [Width.base,Nat.shiftLeft_eq]; exact Nat.two_pow_pos _))

def rem (a : Formula w f) (b : Formula w g)
    (h : Small w (fun x y => f x y % g x y)) : Formula w (fun x y => f x y % g x y) :=
  binary ``Nat.mod Nat.mod a b fun lim v ha hb =>
    .binary (op := fun n k => Spec.numeral _ (n%k)) rfl ha hb (numeral_ok lim (h v))

-- Most moduli are powers whose exponent is the embedded width.
-- Reuse the symbolic checks for the power and the numeral separately.
def modulus (w : Width) : Formula w (fun _ _ => w.base) where
  check c p :=
    (Word.checkPow c (Ranges.num w.bits) p &&
      decide (Derive.run c.env c.limit [] (Ranges.num w.bits) = some (.num w.bits))) ||
    (lit w w.base).check c p
  sound := by
    intro c p σ x y ok e
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · obtain ⟨pow,val⟩ := Bool.and_eq_true_iff.mp h
      have count : Returns c (fill σ (Ranges.num w.bits)) [] (.nat w.bits) :=
        .of_gives (run_ok (ctx := c.model) e.closed (by simp [holds]) (of_decide_eq_true val)
          ⟨0,fun _ _ => rfl⟩)
      rw [Width.base,Nat.shiftLeft_eq,Nat.one_mul]
      exact Word.power e.limit (Nat.le_trans e.size (by decide)) pow e.closed count
    · exact (lit w w.base).sound h e

def wrap (a : Formula w f) : Formula w (fun x y => f x y % w.base) :=
  rem a (modulus w) remSmall

def diff (a : Formula w f) (b : Formula w g) (small : Small w f) :
    Formula w (fun x y => f x y - g x y) :=
  binary ``Nat.sub Nat.sub a b fun lim v ha hb =>
    .binary (op := fun n k => Spec.numeral _ (n-k)) rfl ha hb
      (numeral_ok lim (bounded_of_le (small v) (Nat.sub_le ..)))

def add (a : Formula w f) (b : Formula w g) (small : Small w f) (small' : Small w g) :
    Formula w (fun x y => f x y + g x y) :=
  binary ``Nat.add Nat.add a b fun {c t u x y} lim v ha hb => by
    refine Returns.binary (op := fun n k => Spec.numeral c.limit (n+k)) rfl ha hb
      (Integer.Arithmetic.fits lim ?_)
    have le : 2 ≤ cap := Nat.le_trans (show 2 ≤ 2^1 by decide)
      (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ Scalar.maxBits))
    have sum : f x y + g x y ≤ cap + cap := Nat.add_le_add
      (Nat.le_of_lt ((bounded_iff _).mp (small v))) (Nat.le_of_lt ((bounded_iff _).mp (small' v)))
    rw [← Nat.mul_two] at sum
    exact Nat.le_trans sum (Nat.mul_le_mul_left _ le)

def mul (w : Width) : Formula w (fun x y => x * y) :=
  binary ``Nat.mul Nat.mul (lhs w) (rhs w) fun {c _ _ _ _} lim v ha hb =>
    .binary (op := fun n k => Spec.numeral c.limit (n*k)) rfl ha hb
      (Integer.Arithmetic.fits lim (Nat.mul_le_mul (Nat.le_of_lt ((bounded_iff _).mp v.hx))
        (Nat.le_of_lt ((bounded_iff _).mp v.hy))))


def width (w : Width) : Formula w (fun _ _ => w.bits) where
  check := (wrap (lit w w.bits)).check
  sound := by
    intro c p σ x y ok e
    have result := (wrap (lit w w.bits)).sound ok e
    simpa only [Width.base,Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt Nat.lt_two_pow_self] using result

def count (w : Width) : Formula w (fun _ y => y % w.bits) :=
  rem (rhs w) (width w) fun v => bounded_of_le v.hy (Nat.mod_le ..)

def shr (w : Width) : Formula w (fun x y => x >>> (y % w.bits)) :=
  binary ``Nat.shiftRight (· >>> ·) (lhs w) (count w) fun {c _ _ _ _} lim v ha hb =>
    .binary (op := fun n k => Spec.numeral c.limit (n >>> k)) rfl ha hb
      (numeral_ok lim (bounded_of_le v.hx (Nat.shiftRight_le ..)))

def shl (w : Width) : Formula w (fun x y => x <<< (y % w.bits)) :=
  binary ``Nat.shiftLeft (· <<< ·) (lhs w) (count w) fun {c _ _ x y} lim v ha hb => by
    have le : y % w.bits ≤ Scalar.maxBits := Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ v.positive))
      (Nat.le_trans v.size (by decide))
    have large : x <<< (y % w.bits) ≤ cap * cap := by
      rw [Nat.shiftLeft_eq]
      exact Nat.mul_le_mul (Nat.le_of_lt ((bounded_iff _).mp v.hx)) (Nat.pow_le_pow_right (by decide) le)
    refine Returns.binary (n := ``Nat.shiftLeft)
      (op := fun u k => if k > 0xffffffff || Spec.numBytes u + k / 8 + 1 > c.limit
        then none else Spec.numeral c.limit (u <<< k)) rfl ha hb ?_
    simp only [shift_ok lim v.hx le, Bool.false_eq_true, ite_false, Integer.Arithmetic.fits lim large]

def xor (a : Formula w f) (b : Formula w g) (small : Small w f) (small' : Small w g) :
    Formula w (fun x y => f x y ^^^ g x y) :=
  binary ``Nat.xor (· ^^^ ·) a b fun {c _ _ _ _} lim v ha hb =>
    .binary (op := fun n k => Spec.numeral c.limit (n ^^^ k)) rfl ha hb
      (numeral_ok lim (Plain.bound .xor (small v) (small' v)))

end Formula

structure Operation (w : Width) where
  fn : Fn
  formula : Formula w fn
  small : Small w fn

namespace Operation
open Unsigned.Formula

def wrapped {f : Fn} (q : Formula w f) : Operation w := ⟨_,wrap q,remSmall⟩

def add (w : Width) : Operation w :=
  wrapped (Formula.add (lhs w) (rhs w) (fun v => v.hx) (fun v => v.hy))

def sub (w : Width) : Operation w :=
  wrapped (Formula.add (diff (modulus w) (rhs w) baseSmall) (lhs w)
    (below baseSmall (fun _ => Nat.sub_le ..)) (fun v => v.hx))

def mul (w : Width) : Operation w :=
  wrapped (Formula.mul w)

def shiftLeft (w : Width) : Operation w :=
  wrapped (shl w)

def shiftRight (w : Width) : Operation w :=
  ⟨_, shr w, fun v => bounded_of_le v.hx (Nat.shiftRight_le ..)⟩

def neg (w : Width) : Operation w :=
  wrapped (diff (modulus w) (lhs w) baseSmall)

def complement (w : Width) : Operation w :=
  ⟨_, xor (diff (modulus w) (lit w 1) baseSmall) (lhs w)
    (below baseSmall (fun _ => Nat.sub_le ..)) (fun v => v.hx),
    fun v => Plain.bound .xor (bounded_of_le (baseSmall v) (Nat.sub_le ..)) v.hx⟩

def check (op : Operation w) (c : Context) (p : Pattern) : Bool :=
  match Wrapper.extract c w.layers p with
  | none => false
  | some q => 0 < w.bits && w.bits ≤ 64 && op.formula.check { c with program := none } q

def run (op : Operation w) (x y : Nat) : Value := .nat (op.fn x y)

theorem sound {op : Operation w} {s' : Store} {v u : Value}
    (ok : op.check c pat) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (ha : (w.ty.rep c).holds (v,s) (σ 0)) (hb : (w.ty.rep c).holds (u,s') (σ 1))
    (va : ∀ why, v ≠ .stuck why) (vb : ∀ why, u ≠ .stuck why) :
    (w.ty.rep c).holds (binaryResult (fun x y => match x, y with
      | .nat x, .nat y => op.run x y
      | _, _ => .stuck `expectedNat) v u,s') (fill σ pat) := by
  simp only [check] at ok
  split at ok <;> try contradiction
  rename_i q unpack
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨x,rfl,hx,r₁⟩ := payload cl ha va
  obtain ⟨y,rfl,hy,r₂⟩ := payload cl hb vb
  have scope : Valid w x y := ⟨ok.1.1,ok.1.2,hx,hy⟩
  rw [Width.rep]
  exact Wrapper.pack (P := NatRep c) (v := op.run x y) (s := s') unpack cl
    (.inl ⟨_,rfl,op.small scope, op.formula.sound (c := { c with program := none }) ok.2 ⟨scope,limit,cl,r₁,r₂⟩⟩)

end Operation
end Lean.Kernel.VM.Refinement.Unsigned
