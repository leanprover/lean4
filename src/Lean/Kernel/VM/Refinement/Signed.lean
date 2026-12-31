/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.OrderComparison
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Order
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.DecisionResult
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Refinement.RangeRules

/-!
Validate the sign test and the conversion to an integer. The word representation
only bounds the payload by the VM limit, so the proof also covers x ≥ 2^w.
-/
namespace Lean.Kernel.VM.Refinement.Word.Signed
open Lean Derive Wrapper Unsigned
open Integer.Order (cap view view_ok lit)
open Soundness (Closed Gives fill run_ok holds slots slots_closed)

def input : Pattern := .app (.app (.const ``BitVec.toInt 0) (.hole 0)) (.hole 1)
def payload : Pattern := .app (.app (.const ``BitVec.toNat 0) (.hole 0)) (.hole 1)
def two := Ranges.num 2
def twice := Ranges.op ``HMul.hMul ``instHMul ``instMulNat two payload
def size : Pattern :=
  let n := Pattern.const ``Nat 0
  .app (.app (.app (.app (.app (.app (.const ``HPow.hPow 3) n) n) n)
    (.app (.app (.app (.const ``instHPow 2) n) n)
      (.app (.app (.const ``instPowNat 1) n) (.const ``instNatPowNat 0)))) two) (.hole 0)
def pow : Pattern := .app (.app (.const ``Nat.pow 0) two) (.hole 0)
def modulus : Pattern := .app (.const ``Nat.succ 0) (.hole 3)
def neg := Ranges.op ``HSub.hSub ``instHSub ``instSubNat payload modulus

def bit (b : Bool) : Case :=
  [⟨.op ``Nat.ble [.app (.const ``Nat.succ 0) twice,size], boolName b, []⟩]
-- Split the conversion into the choice and the subtraction so both fit
-- the ordinary symbolic reduction budget. The body check links them.
def toIntArg (x : Pattern) : Pattern :=
  .app (.app (.app (.const ``Nat.cast 1) (.const ``Int 0)) (.const ``instNatCastInt 0)) x

def subtract (m : Pattern) : Pattern :=
  .app (.app Integer.Order.minus (toIntArg payload)) (toIntArg m)

def select (right : Pattern) : Pattern :=
  let lt := Pattern.app (.app (.app (.app (.const ``LT.lt 1) (.const ``Nat 0))
    (.const ``instLTNat 0)) twice) size
  let test := Pattern.app (.app (.const ``Nat.decLt 0) twice) size
  .app (.app (.app (.app (.app (.const ``ite 1) (.const ``Int 0)) lt) test)
    (toIntArg payload)) right

def conversion : Spec.Term :=
  .lam (.lam (fill (slots (.var 1) (.var 0) .stuck .stuck .stuck) (select (subtract size))))

def facts (over : Bool) : Case :=
  [⟨.call 2 [],``Nat.succ,[.hole 3]⟩,
    ⟨.op ``Nat.sub [modulus,payload], if over then ``Nat.zero else ``Nat.succ,
      if over then [] else [.hole 4]⟩]

structure Valid (c : Context) : Prop where
  read : readLayers c [bv,fin] 1 payload
  twoOk : Derive.run c.env c.limit [] two = some (.num 2)
  dbl : Derive.run c.env c.limit [] twice = some (.op ``Nat.mul [two,payload])
  power : checkPow c (.hole 0) pow
  sizeOk : Derive.run c.env c.limit [] size = some (.op ``Nat.pow [two,.hole 0])
  sub : Derive.run c.env c.limit [] neg = some (.op ``Nat.sub [payload,modulus])
  yes : view c (bit true) input = some (.ctor ``Int.ofNat [payload])
  source : Definition c.env ``BitVec.toInt 0 conversion
  no : Derive.run c.env c.limit (bit false) (select (.hole 5)) = some (.call 5 [])
  over : Derive.run c.env c.limit (facts true) (subtract (.hole 2)) = some (.ctor ``Int.ofNat [neg])
  minus : Derive.run c.env c.limit (facts false) (subtract (.hole 2)) = some (.ctor ``Int.negSucc [.hole 4])

def check (c : Context) : Option (PLift (Valid c)) := do
  let ⟨source⟩ ← Definition.checkBody c.env ``BitVec.toInt 0 conversion
  if ok : readLayers c [bv,fin] 1 payload ∧
      Derive.run c.env c.limit [] two = some (.num 2) ∧
      Derive.run c.env c.limit [] twice = some (.op ``Nat.mul [two,payload]) ∧
      checkPow c (.hole 0) pow ∧
      Derive.run c.env c.limit [] size = some (.op ``Nat.pow [two,.hole 0]) ∧
      Derive.run c.env c.limit [] neg = some (.op ``Nat.sub [payload,modulus]) ∧
      view c (bit true) input = some (.ctor ``Int.ofNat [payload]) ∧
      Derive.run c.env c.limit (bit false) (select (.hole 5)) = some (.call 5 []) ∧
      Derive.run c.env c.limit (facts true) (subtract (.hole 2)) = some (.ctor ``Int.ofNat [neg]) ∧
      Derive.run c.env c.limit (facts false) (subtract (.hole 2)) = some (.ctor ``Int.negSucc [.hole 4]) then
    return ⟨by obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := ok; exact ⟨a,b,c,d,e,f,g,source,h,i,j⟩⟩
  else none

variable {c : Context} {σ : Nat → Spec.Term} {n x : Nat} {s : Store} {v : Value}
  {width arg : Spec.Term}

theorem Valid.test (h : Valid c) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (hx : x < cap)
    (val : Returns c (fill σ payload) [] (.nat x))
    (p : Returns c (fill σ pow) [] (.nat (2^n))) :
    holds c.model σ (bit (2*x < 2^n)) := by
  have twoNat : Returns c (fill σ two) [] (.nat 2) :=
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) h.twoOk ⟨0,fun _ _ => rfl⟩)
  have bound : 2*x+1 ≤ cap*cap :=
    Nat.le_trans (show 2*x+1 ≤ 2*cap by omega)
      (Nat.mul_le_mul_right cap (Nat.le_self_pow (by decide : Scalar.maxBits ≠ 0) 2))
  have dbl : Returns c (bin ``Nat.mul (fill σ two) (fill σ payload)) [] (.nat (2*x)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a*b)) rfl twoNat val
      (Integer.Arithmetic.fits limit (Nat.le_of_succ_le bound))
  have ret : Returns c (fill σ twice) [] (.nat (2*x)) :=
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) h.dbl dbl.unapp.unapp.gives)
  have succ : Returns c (.app (.const ``Nat.succ 0) (fill σ twice)) [] (.nat (2*x+1)) := by
    obtain ⟨k,hk⟩ := ret.eventually
    apply Returns.app
    refine ⟨k+1, ?_⟩
    simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hk, Integer.Arithmetic.fits limit bound]
  have modulus : Returns c (fill σ size) [] (.nat (2^n)) :=
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) h.sizeOk p.unapp.unapp.gives)
  have cmp : Returns c (bin ``Nat.ble (.app (.const ``Nat.succ 0) (fill σ twice))
      (fill σ size)) [] (boolHead (2*x+1 ≤ 2^n)) :=
    .binary (op := fun a b => Spec.bool (a ≤ b)) rfl succ modulus rfl
  intro item member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨_,cmp.unapp.unapp.gives,fun _ => rfl⟩

theorem Valid.convert (h : Valid c) (limit : EnoughBytes c)
    (nw : n ≤ Scalar.maxBits) (cw : Closed width) (ca : Closed arg)
    (widthOk : Returns c width [] (.nat n)) (rep : (ty.rep c).holds (v,s) arg)
    (live : ∀ why, v ≠ .stuck why) :
    ∃ x, v = .nat x ∧ (IntRep c).holds (.int (Scalar.signed n x),s) (bin ``BitVec.toInt width arg) := by
  obtain ⟨x,rfl,bnd,retX⟩ := projectLayers h.read (slots_closed cw ca ca ca ca ca ca) rep live
  have hx : x < cap := (bounded_iff _).1 bnd
  have sizeBound : 2^n ≤ cap := Nat.pow_le_pow_right (by decide) nw
  have pos := Nat.two_pow_pos n
  -- Slot 2 denotes the power itself, even at maxBits where it is
  -- one greater than the largest representable payload.
  let ρ := slots width arg arg arg arg arg arg
  let σ := slots width arg (fill ρ size) (lit (2^n-1)) (lit (2^n-x-1)) (fill ρ (subtract size)) arg
  have closed : ∀ i, Closed (ρ i) := slots_closed cw ca ca ca ca ca ca
  have cl : ∀ i, Closed (σ i) := slots_closed cw ca
    (Soundness.fill_closed closed (by decide : size.bounded 0)) (by intro _ _; rfl)
    (by intro _ _; rfl) (Soundness.fill_closed closed (by decide : (subtract size).bounded 0)) ca
  have val : Returns c (fill σ payload) [] (.nat x) := retX
  have p := Word.power limit nw h.power cl widthOk
  have test := h.test limit cl hx val p
  refine ⟨x,rfl,?_⟩
  by_cases less : 2*x < 2^n
  · rw [decide_eq_true less] at test
    have eq : Scalar.signed n x = .ofNat x := by simp [Scalar.signed,Nat.shiftLeft_eq,less]
    rw [eq]
    exact .inl ⟨_,rfl,bnd,_,Soundness.fill_closed cl (by decide : payload.bounded 0),
      view_ok cl test h.yes ⟨0,fun _ _ => rfl⟩,val⟩
  rw [decide_eq_false less] at test
  have below {v : Spec.Value} (ret : Returns c (fill σ (subtract (.hole 2))) [] v) :
      Returns c (bin ``BitVec.toInt width arg) [] v := by
    have out : Returns c (fill σ (select (.hole 5))) [] v :=
      .of_gives (run_ok (ctx := c.model) cl test h.no ret.gives)
    apply Reduces.pair (x := width) (y := arg) (h.source.reduces (c := c) rfl)
    simpa only [conversion,σ,ρ,subtract,toIntArg,select,size,two,twice,payload,Ranges.op,
      Ranges.num,Integer.Order.minus,Integer.Order.intOp,fill,slots,Spec.subst,
      show 0 < (1 : Nat) from by decide,show (0 == (1 : Nat)) = false from rfl,
      ite_true,BEq.rfl,Bool.false_eq_true,ite_false,cw arg 0] using out
  have w : Returns c (fill σ modulus) [] (.nat (2^n)) := by
    have r : Returns c (lit (2^n-1)) [] (.nat (2^n-1)) := ⟨1,rfl⟩
    have m := Integer.Order.succ limit r (by omega)
    rw [Nat.sub_add_cancel pos] at m
    exact m
  have diff : Returns c (bin ``Nat.sub (fill σ modulus) (fill σ payload)) [] (.nat (2^n-x)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a-b)) rfl w val
      (Integer.Order.numeral limit (Nat.le_trans (Nat.sub_le ..) sizeBound))
  have ok : holds c.model σ (facts (2^n ≤ x)) := by
    intro item member
    rcases List.mem_cons.mp member with rfl|member
    · have value : Returns c (fill σ size) [] (.nat (2^n)) :=
        .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) h.sizeOk p.unapp.unapp.gives)
      refine ⟨_,value.gives,?_⟩
      have eq : 2^n = (2^n-1)+1 := by omega
      rw [eq]
      intro _; rfl
    · obtain rfl := List.mem_singleton.mp member
      refine ⟨_,diff.unapp.unapp.gives,?_⟩
      by_cases over : 2^n ≤ x
      · rw [decide_eq_true over,Nat.sub_eq_zero_of_le over]
        intro _; rfl
      · rw [decide_eq_false over]
        rw [show 2^n-x = 2^n-x-1+1 by omega]
        intro _; rfl
  by_cases over : 2^n ≤ x
  · rw [decide_eq_true over] at ok
    have eq : Scalar.signed n x = .ofNat (x-2^n) := by
      simp only [Scalar.signed,Nat.shiftLeft_eq,Nat.one_mul,ite_eq_right less]; exact (Int.ofNat_sub over).symm
    rw [eq]
    have fit := bounded_of_le bnd (Nat.sub_le x (2^n))
    have low : Returns c (bin ``Nat.sub (fill σ payload) (fill σ modulus)) [] (.nat (x-2^n)) :=
      .binary (op := fun a b => Spec.numeral c.limit (a-b)) rfl val w (numeral_ok limit fit)
    have r : Returns c (fill σ neg) [] (.nat (x-2^n)) :=
      .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) h.sub low.unapp.unapp.gives)
    exact .inl ⟨_,rfl,fit,_,Soundness.fill_closed cl (by decide : neg.bounded 0),
      below (.of_gives (run_ok (ctx := c.model) cl ok h.over ⟨0,fun _ _ => rfl⟩)),r⟩
  · rw [decide_eq_false over] at ok
    have eq : Scalar.signed n x = .negSucc (2^n-x-1) := by
      simp only [Scalar.signed,Nat.shiftLeft_eq,Nat.one_mul,ite_eq_right less,Int.negSucc_eq]; omega
    rw [eq]
    have fit : Scalar.bounded (2^n-x-1+1) := (bounded_iff _).2 (show 2^n-x-1+1 < cap by omega)
    exact .inl ⟨_,rfl,fit,_,cl 4,
      below (.of_gives (run_ok (ctx := c.model) cl ok h.minus ⟨0,fun _ _ => rfl⟩)),⟨1,rfl⟩⟩

def name (strict : Bool) := if strict then ``BitVec.slt else ``BitVec.sle

def body (strict : Bool) (prop : Spec.Term) : Spec.Term :=
  .lam (.lam (.lam (bin ``Decidable.decide prop (bin (Integer.Order.name strict)
    (bin ``BitVec.toInt (.var 2) (.var 1)) (bin ``BitVec.toInt (.var 2) (.var 0))))))

structure Rules (c : Context) (strict : Bool) : Prop where
  word : Valid c
  cmp : Integer.Order.validate c strict
  defn : ∃ prop, Definition c.env (name strict) 0 (body strict prop)
  decide : Definition c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0))))
  decision : Layout c.env ``Decidable.intro ``Decidable 0 1 2

def rules (c : Context) (strict : Bool) (source := check c)
    (order := Integer.Order.certify c strict) : Option (PLift (Rules c strict)) := do
  let word ← source
  let cmp ← order
  let defn ← Definition.readBody c.env (name strict) 0
  let .lam (.lam (.lam (.app (.app _ prop) _))) := defn.val | none
  let dec ← Definition.checkBody c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0))))
  let ctor ← Definition.checkLayout c.env ``Decidable.intro ``Decidable 0 1 2
  if ok : defn.val = body strict prop then
    return ⟨⟨word.down,cmp.down,⟨prop,ok ▸ defn.property⟩,dec.down,ctor.down⟩⟩
  else none

theorem dec {b : Bool} (res : (Integer.decision.rep c).holds (.dec b,s) arg) :
    ForallFin.Decides c arg b := by
  rcases ForallFin.read res with ⟨why,no⟩|⟨x,h,eq,rest⟩
  · cases b <;> contradiction
  cases b <;> cases eq <;> rcases rest with ⟨why,no⟩|⟨b,eq,ok⟩
  all_goals first | contradiction | cases b <;> cases eq <;> exact ok

theorem Rules.reflect {strict : Bool} {a b : Spec.Term} {i j : Int} {t : Store}
    (r : Rules c strict) (limit : EnoughBytes c)
    (cw : Closed width) (ca : Closed a) (cb : Closed b)
    (left : (IntRep c).holds (.int i,s) (bin ``BitVec.toInt width a))
    (right : (IntRep c).holds (.int j,t) (bin ``BitVec.toInt width b)) :
    Returns c (.app (bin (name strict) width a) b) [] (boolHead (Integer.Order.answer strict i j)) := by
  rcases left with ⟨i',eq,bi,_,cl,hi,fx⟩|⟨_,bad⟩
  · cases eq
    rcases right with ⟨j',eq,bj,_,cr,hj,fy⟩|⟨_,bad⟩
    · cases eq
      have ct : Closed (bin ``BitVec.toInt width a) := by
        intro x k
        simp only [bin,Spec.subst,cw x k,ca x k]
      have cu : Closed (bin ``BitVec.toInt width b) := by
        intro x k
        simp only [bin,Spec.subst,cw x k,cb x k]
      obtain ⟨x,pf,_,_,obj,ret⟩ := dec
        (Integer.Order.sound (s := s) limit r.cmp ct cu cl cr bi bj hi fx hj fy)
      obtain ⟨prop,defn⟩ := r.defn
      have prim : Spec.primitive? c.env c.limit (name strict) 0 = none := by cases strict <;> rfl
      have red := ((Reduces.pair (x := width) (y := a) (defn.reduces prim)).app b).trans Reduces.raw
      simp only [bin,Spec.subst,BEq.rfl,ite_true,show (0 == (1 : Nat)) = false from rfl,
        show (0 == (2 : Nat)) = false from rfl,show (1 == (2 : Nat)) = false from rfl,
        Bool.false_eq_true,ite_false,cw a 1,cw b 0,ca b 0] at red
      obtain ⟨info,lookup,_,ind,_⟩ := r.decision
      exact red ((Reduces.pair (r.decide.reduces rfl)).trans (Reduces.proj obj lookup ind rfl) ret)
    · contradiction
  · contradiction

end Lean.Kernel.VM.Refinement.Word.Signed
