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
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.WrapperCode

/-! Validate addition, subtraction and multiplication modulo n for Fin and modulo 2^w for BitVec. -/

namespace Lean.Kernel.VM.Refinement.Word
open Lean Derive Wrapper Unsigned
open Soundness (Closed Gives fill holds run_ok)
open Integer.Order (cap)

abbrev layers := [bv,fin]

inductive Modulus where
  | finite | bits

def Modulus.layers : Modulus → List Layer
  | .finite => [fin]
  | .bits => Word.layers

def Modulus.ty (m : Modulus) := Wrapper.scalarStack m.layers .nat

def Modulus.value (w : Nat) : Modulus → Nat
  | .finite => w
  | .bits => 2^w

def Modulus.valid (w : Nat) : Modulus → Bool
  | .finite => w != 0
  | .bits => w ≤ Scalar.maxBits

def Modulus.check (c : Context) (width p : Pattern) : Modulus → Bool
  | .finite => decide (p = width)
  | .bits => checkPow c width p

variable {m : Modulus} {c : Context} {σ : Nat → Spec.Term} {width p : Pattern} {w : Nat}

theorem Modulus.bounds (valid : m.valid w) (small : Scalar.bounded w) :
    0 < m.value w ∧ m.value w ≤ cap := by
  cases m with
  | finite =>
    simp only [Modulus.valid,bne_iff_ne] at valid
    exact ⟨Nat.pos_of_ne_zero valid,Nat.le_of_lt ((bounded_iff _).mp small)⟩
  | bits =>
    simp only [Modulus.valid,decide_eq_true_eq] at valid
    exact ⟨Nat.pow_pos (by decide),Nat.pow_le_pow_right (by decide) valid⟩

theorem Modulus.denote (limit : EnoughBytes c) (valid : m.valid w)
    (ok : m.check c width p) (cl : ∀ i, Closed (σ i)) (hw : Returns c (fill σ width) [] (.nat w)) :
    Returns c (fill σ p) [] (.nat (m.value w)) := by
  cases m with
  | finite =>
    simp only [Modulus.check,decide_eq_true_eq] at ok
    exact ok ▸ hw
  | bits =>
    simp only [Modulus.valid,decide_eq_true_eq] at valid
    exact power limit valid ok cl hw

inductive Arithmetic where
  | add | sub | mul

def Arithmetic.name : Arithmetic → Name
  | .mul => ``Nat.mul
  | _ => ``Nat.add

def Arithmetic.left (w x y : Nat) : Arithmetic → Nat
  | .sub => w - y
  | _ => x

def Arithmetic.right (x y : Nat) : Arithmetic → Nat
  | .sub => x
  | _ => y

def Arithmetic.fn : Arithmetic → Nat → Nat → Nat
  | .mul => (· * ·)
  | _ => (· + ·)

def Arithmetic.mid (op : Arithmetic) (w x y : Nat) := op.fn (op.left w x y) (op.right x y)

def Arithmetic.prim (op : Arithmetic) (m : Modulus) : Value → Value → Value → Value
  | .nat w, .nat x, .nat y =>
    match m with
    | .finite => if w = 0 then .stuck `Fin else .nat (op.mid w x y % w)
    | .bits =>
      if w ≤ Scalar.maxBits then Scalar.bits w (op.mid (1 <<< w) x y) else .stuck `scalarLimit
  | _, _, _ => .stuck `expectedNat

-- Fin arithmetic matches both operands, while BitVec arithmetic reads
-- projections. The four additional holes carry the fields of the matches.
def Modulus.facts : Modulus → Case
  | .finite => [⟨.call 0 [],``Fin.mk,[.hole 2,.hole 3]⟩,
                ⟨.call 1 [],``Fin.mk,[.hole 4,.hole 5]⟩]
  | .bits => []

def Modulus.read (m : Modulus) (c : Context) (i : Nat) (p : Pattern) :=
  match m with
  | .finite => decide (p = Pattern.hole (2*i+2))
  | .bits => readLayers c m.layers i p

def Modulus.payload (m : Modulus) (c : Context) (p : Pattern) : Option Pattern :=
  match m with
  | .bits => Wrapper.extract c m.layers p
  | .finite => do
    let some (.ctor ``Fin.mk (q :: fields)) := Derive.run c.env c.limit m.facts p | none
    guard (Wrapper.validFields fin q fields)
    return q

theorem Modulus.pack {q : Pattern} {s : Store} {v : Value} (cl : ∀ i, Closed (σ i))
    (h : holds c.model σ m.facts) (ok : m.payload c p = some q)
    (arg : (NatRep c).holds (v,s) (fill σ q)) :
    (stack m.layers (NatRep c)).holds (v,s) (fill σ p) := by
  cases m with
  | bits => exact Wrapper.pack ok cl arg
  | finite =>
    simp only [payload] at ok
    split at ok <;> try contradiction
    rename_i q' fs run
    by_cases valid : Wrapper.validFields fin q' fs
    · simp [valid,guard] at ok
      subst q'
      exact .inl ⟨_,_,Returns.of_gives (run_ok cl h run ⟨0,fun _ _ => rfl⟩),Wrapper.fields cl valid,arg⟩
    · exact False.elim (by simp [valid,guard] at ok; contradiction)

def Modulus.Input (m : Modulus) (c : Context) (σ : Nat → Spec.Term) (i : Nat) (v : Value) :=
  ∀ ⦃p⦄, m.read c i p → ∃ x, v = .nat x ∧ Scalar.bounded x ∧ Returns c (fill σ p) [] (.nat x)

def fields (ρ : Locals) (l r : Expr) (x h y k : Spec.Term) : Nat → Spec.Term
  | 0 => ρ.read l
  | 1 => ρ.read r
  | 2 => x
  | 3 => h
  | 4 => y
  | 5 => k
  | i+6 => ρ.subst i

theorem fields_fill (ρ : Locals) (l r : Expr) (x h y k : Spec.Term) (e : Expr) (d : Nat) :
    fill (fields ρ l r x h y k) (operator d e) = Spec.read e d ρ.subst := by
  induction e generalizing d <;> simp_all only [Spec.read,operator,fill]
  split <;> rfl

theorem Modulus.inputs {v u : Value} {s₁ s₂ : Store} (ρ : Locals) (l r : Expr)
    (hv : (stack m.layers (NatRep c)).holds (v,s₁) (ρ.read l))
    (hu : (stack m.layers (NatRep c)).holds (u,s₂) (ρ.read r))
    (va : ∀ why, v ≠ .stuck why) (vb : ∀ why, u ≠ .stuck why) :
    ∃ σ, (∀ i, Closed (σ i)) ∧ (∀ e, fill σ (operator 0 e) = ρ.read e) ∧
      σ 0 = ρ.read l ∧ σ 1 = ρ.read r ∧ holds c.model σ m.facts ∧
      m.Input c σ 0 v ∧ m.Input c σ 1 u := by
  cases m with
  | bits =>
    refine ⟨_,holeValues_closed ρ l r,fun e => operator_fill ρ l r e 0,rfl,rfl,?_,?_,?_⟩
    · intro _ h; contradiction
    · exact fun _ h => projectLayers h (holeValues_closed ρ l r) hv va
    · exact fun _ h => projectLayers h (holeValues_closed ρ l r) hu vb
  | finite =>
    rcases hv with ⟨x,fs,ret,shape,payload⟩ | ⟨why,eq⟩
    · obtain ⟨cx,h,rfl,ch⟩ := shape.index rfl
      rcases hu with ⟨y,gs,ret',shape',payload'⟩ | ⟨why,eq⟩
      · obtain ⟨cy,k,rfl,ck⟩ := shape'.index rfl
        refine ⟨fields ρ l r x h y k,?_,fun e => fields_fill ρ l r x h y k e 0,rfl,rfl,?_,?_,?_⟩
        · intro i
          unfold fields
          split <;> first | assumption | apply Locals.read_closed | apply Locals.closed
        · intro obs mem
          simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at mem
          rcases mem with rfl | rfl
          · exact ⟨_,ret.gives,fun _ => rfl⟩
          · exact ⟨_,ret'.gives,fun _ => rfl⟩
        · intro p hp
          simp only [Modulus.read,decide_eq_true_eq] at hp
          subst p
          exact payload.resolve_right (fun ⟨why,eq⟩ => va why eq)
        · intro p hp
          simp only [Modulus.read,decide_eq_true_eq] at hp
          subst p
          exact payload'.resolve_right (fun ⟨why,eq⟩ => vb why eq)
      · exact False.elim (vb why eq)
    · exact False.elim (va why eq)

def Arithmetic.checkArgs (m : Modulus) (c : Context) (width a b : Pattern) : Arithmetic → Bool
  | .sub => match Derive.run c.env c.limit [] a with
    | some (.op ``Nat.sub [n,y]) =>
      m.check c width n && m.read c 1 y && m.read c 0 b
    | _ => false
  | _ => m.read c 0 a && m.read c 1 b

def Arithmetic.check (op : Arithmetic) (m : Modulus) (c : Context) (width p : Pattern) : Bool := Id.run do
  let some q := m.payload c p | return false
  let some (.op ``Nat.mod [sum,n]) := Derive.run c.env c.limit [] q | return false
  let some (.op name [a,b]) := Derive.run c.env c.limit [] sum | return false
  return m.check c width n && decide (name = op.name) && op.checkArgs m c width a b

variable {op : Arithmetic} {a b : Pattern}
  {v u : Value} {s₂ : Store}

theorem Arithmetic.arguments (limit : EnoughBytes c) (valid : m.valid w) (small : Scalar.bounded w)
    (cl : ∀ i, Closed (σ i)) (hw : Returns c (fill σ width) [] (.nat w))
    (hv : m.Input c σ 0 v) (hu : m.Input c σ 1 u)
    (ok : op.checkArgs m c width a b) :
    ∃ x y, v = .nat x ∧ u = .nat y ∧
      op.left (m.value w) x y ≤ cap ∧ op.right x y ≤ cap ∧
      Returns c (fill σ a) [] (.nat (op.left (m.value w) x y)) ∧ Returns c (fill σ b) [] (.nat (op.right x y)) := by
  cases op with
  | sub =>
    simp only [checkArgs] at ok
    split at ok <;> try contradiction
    rename_i n q run
    simp only [Bool.and_eq_true] at ok
    obtain ⟨x, ex, fx, hx⟩ := hv ok.2
    obtain ⟨y, ey, _, hy⟩ := hu ok.1.2
    have modulus := Modulus.denote limit valid ok.1.1 cl hw
    have bound : m.value w - y ≤ cap :=
      Nat.le_trans (Nat.sub_le ..) (Modulus.bounds valid small).2
    have sub : Returns c (bin ``Nat.sub (fill σ n) (fill σ q)) [] (.nat (m.value w - y)) :=
      .binary (op := fun n k => Spec.numeral c.limit (n-k)) rfl modulus hy (Integer.Order.numeral limit bound)
    exact ⟨_,_,ex,ey,bound,Nat.le_of_lt ((bounded_iff _).mp fx),
      .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) run sub.unapp.unapp.gives),hx⟩
  | add | mul =>
    simp only [checkArgs,Bool.and_eq_true] at ok
    obtain ⟨x, ex, fx, hx⟩ := hv ok.1
    obtain ⟨y, ey, fy, hy⟩ := hu ok.2
    exact ⟨_,_,ex,ey,Nat.le_of_lt ((bounded_iff _).mp fx),Nat.le_of_lt ((bounded_iff _).mp fy),hx,hy⟩

theorem Arithmetic.sound (limit : EnoughBytes c) (valid : m.valid w) (small : Scalar.bounded w)
    (cl : ∀ i, Closed (σ i)) (hw : Returns c (fill σ width) [] (.nat w))
    (hv : m.Input c σ 0 v) (hu : m.Input c σ 1 u)
    (facts : holds c.model σ m.facts) (ok : op.check m c width p) :
    (stack m.layers (NatRep c)).holds (op.prim m (.nat w) v u,s₂) (fill σ p) := by
  simp only [check,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i q unpack
  split at ok <;> try contradiction
  rename_i sum n modOp
  split at ok <;> try contradiction
  rename_i name a b sumOp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨pow,rfl⟩,args⟩ := ok
  obtain ⟨x,y,rfl,rfl,fa,fb,ha,hb⟩ := arguments limit valid small cl hw hv hu args
  have large : cap + cap ≤ cap * cap := by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : Scalar.maxBits ≠ 0) 2)
  have size : op.mid (m.value w) x y ≤ cap * cap := by
    cases op with
    | mul => exact Nat.mul_le_mul fa fb
    | add | sub => exact Nat.le_trans (Nat.add_le_add fa fb) large
  have expr : Returns c (bin op.name (fill σ a) (fill σ b)) [] (.nat (op.mid (m.value w) x y)) :=
    .binary (op := fun n k => Spec.numeral c.limit (op.fn n k))
      (by cases op <;> rfl) ha hb (Integer.Arithmetic.fits limit size)
  have value : Returns c (fill σ sum) [] (.nat (op.mid (m.value w) x y)) :=
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) sumOp expr.unapp.unapp.gives)
  have modulus := Modulus.denote limit valid pow cl hw
  have bound : Scalar.bounded (op.mid (m.value w) x y % m.value w) :=
    (bounded_iff _).mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Modulus.bounds valid small).1)
      (Modulus.bounds valid small).2)
  have result : Returns c (bin ``Nat.mod (fill σ sum) (fill σ n)) [] (.nat (op.mid (m.value w) x y % m.value w)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a%b)) rfl value modulus (numeral_ok limit bound)
  have eval : op.prim m (.nat w) (.nat x) (.nat y) = .nat (op.mid (m.value w) x y % m.value w) := by
    cases m with
    | finite =>
      simp only [Modulus.valid,bne_iff_ne] at valid
      simp [prim,Modulus.value,valid]
    | bits =>
      simp only [Modulus.valid,decide_eq_true_eq] at valid
      simp [prim,Modulus.value,Scalar.bits,valid,Nat.shiftLeft_eq]
  rw [eval]
  exact Modulus.pack cl facts unpack (.inl ⟨_,rfl,bound,.of_gives (run_ok (ctx := c.model) cl (by simp [holds])
      modOp result.unapp.unapp.gives)⟩)

def Arithmetic.ofKey (name : Name) :
    Option {arg : Arithmetic × Modulus // builtin? name = some (.ternary 7 (arg.1.prim arg.2))} :=
  match name with
  | ``BitVec.add => some ⟨(.add,.bits),rfl⟩
  | ``BitVec.sub => some ⟨(.sub,.bits),rfl⟩
  | ``BitVec.mul => some ⟨(.mul,.bits),rfl⟩
  | ``Fin.add => some ⟨(.add,.finite),rfl⟩
  | ``Fin.sub => some ⟨(.sub,.finite),rfl⟩
  | ``Fin.mul => some ⟨(.mul,.finite),rfl⟩
  | _ => none

def operands (f : Expr) := Pattern.app (.app (operator 0 f) (.hole 0)) (.hole 1)

-- Both the ordinary call and a fused traversal use this representation.
theorem Arithmetic.result {f n l r : Expr} {t v u : Value} {s₀ s₁ s₂ : Store}
    (ρ : Locals) (ok : op.check m c (operator 0 n) (operands f))
    (limit : EnoughBytes c)
    (ht : (ScalarType.nat.rep c).holds (t,s₀) (ρ.read n))
    (hv : (m.ty.rep c).holds (v,s₁) (ρ.read l))
    (hu : (m.ty.rep c).holds (u,s₂) (ρ.read r)) :
    (m.ty.rep c).holds (op.prim m t v u,s₂) (ρ.read (.app (.app f l) r)) := by
  rcases ht with ⟨w, ht, small, hw⟩ | ⟨why,ht⟩
  · change t = .nat w at ht
    subst t
    by_cases dead : ∃ r, v = .stuck r
    · obtain ⟨_,rfl⟩ := dead
      exact m.ty.stuck _ _ _ _
    by_cases dead' : ∃ r, u = .stuck r
    · obtain ⟨_,rfl⟩ := dead'
      cases v <;> exact m.ty.stuck _ _ _ _
    have live := fun r hr => dead ⟨r, hr⟩
    have live' := fun r hr => dead' ⟨r, hr⟩
    by_cases accepted : m.valid w
    · rw [Modulus.ty, Wrapper.stack_rep] at hv hu ⊢
      obtain ⟨σ,cl,head,lhs,rhs,facts,left,right⟩ := Modulus.inputs (m := m) ρ l r hv hu live live'
      have h := sound (s₂ := s₂) limit accepted small cl
        (show Returns c (fill σ (operator 0 n)) [] (.nat w) by rw [head]; exact hw)
        left right facts ok
      simp only [operands,fill,head,lhs,rhs] at h
      exact h
    · unfold prim
      split
      · rename_i _ _ _ eq
        cases Value.nat.inj eq
        cases m with
        | finite =>
          simp only [Modulus.valid,bne_iff_ne] at accepted
          rw [ite_eq_left (show w = 0 by omega)]
          exact Modulus.finite.ty.stuck _ _ _ _
        | bits =>
          simp only [Modulus.valid,decide_eq_true_eq] at accepted
          rw [ite_eq_right accepted]
          exact Modulus.bits.ty.stuck _ _ _ _
      · exact m.ty.stuck _ _ _ _
  · change t = .stuck why at ht
    subst t
    exact m.ty.stuck _ _ _ _

def width? (f : Expr) : Option Expr :=
  match f with
  | .app (.app (.app (.app _ (.app _ n)) _) _) _ => some n
  | .app _ n => some n
  | _ => none

theorem Arithmetic.codeWith {pr : Program} {Γ : List Slot} {i : Nat}
    {x y z : Code} {f n l r : Expr}
    (run : ∀ (ρ : Locals) {t v u : Value} {s₀ s₁ s₂ : Store}, EnoughBytes c →
      (ScalarType.nat.rep c).holds (t,s₀) (ρ.read n) → (m.ty.rep c).holds (v,s₁) (ρ.read l) →
      (m.ty.rep c).holds (u,s₂) (ρ.read r) →
      (m.ty.rep c).holds (op.prim m t v u,s₂) (ρ.read (.app (.app f l) r)))
    (link : StrictLink pr i (op.prim m)) (d : NatCode c pr Γ x n .nat)
    (lhs : NatCode c pr Γ y l m.ty) (rhs : NatCode c pr Γ z r m.ty) :
    NatCode c pr Γ (.call i #[x,y,z]) (.app (.app f l) r) m.ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (d.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := m.ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := m.ty) h (rhs.ready limit bindings)) ?_
  intro t v u s₀ s₁ s₂ ht hv hu
  unfold unaryResult
  split
  · exact m.ty.stuck _ _ _ _
  · unfold binaryResult
    split
    · exact m.ty.stuck _ _ _ _
    · split
      · exact m.ty.stuck _ _ _ _
      · exact run ρ limit ht hv hu

theorem Arithmetic.code {pr : Program} {Γ : List Slot} {i : Nat}
    {x y z : Code} {f n l r : Expr}
    (ok : op.check m c (operator 0 n) (operands f))
    (link : StrictLink pr i (op.prim m)) (d : NatCode c pr Γ x n .nat)
    (lhs : NatCode c pr Γ y l m.ty) (rhs : NatCode c pr Γ z r m.ty) :
    NatCode c pr Γ (.call i #[x,y,z]) (.app (.app f l) r) m.ty :=
  codeWith (fun ρ _ _ _ _ _ _ => result ρ ok) link d lhs rhs

end Lean.Kernel.VM.Refinement.Word
