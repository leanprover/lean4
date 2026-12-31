/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Natural
import all Lean.Kernel.VM.Refinement.Order
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.WordComparison
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Certify all three outcomes of a comparison on natural numbers or unsigned words. -/

namespace Lean.Kernel.VM.Refinement.Unsigned.Ordering
open Lean Derive Wrapper
open Soundness (Closed fill holds)
open Integer.Order (view view_ok)

def reads (c : Context) (ls : List Layer) (i : Nat) (a : Pattern) : Bool :=
  if ls.isEmpty then decide (a = .hole i) else readLayers c ls i a

variable {c : Context} {σ : Nat → Spec.Term} {ls : List Layer} {pat : Pattern}

theorem project {v : Value} {i : Nat} {s : Store}
    (ok : reads c ls i pat) (cl : ∀ i, Closed (σ i))
    (arg : (stack ls (NatRep c)).holds (v,s) (σ i)) (live : ∀ why, v ≠ .stuck why) :
    ∃ a, v = .nat a ∧ Scalar.bounded a ∧ Returns c (fill σ pat) [] (.nat a) := by
  cases ls with
  | nil =>
    simp [reads] at ok
    subst pat
    rcases arg with h | ⟨why,h⟩
    · exact h
    · exact False.elim (live why h)
  | cons => exact projectLayers ok cl arg live

def result (c : Context) (p : Pattern) (facts : Case) (name : Name) (idx : Nat) :=
  match c.env.find? name with
  | some (.ctorInfo info) => info.cidx == idx &&
    (enumNames c ``Ordering)[idx]? == some name &&
    decide (view c facts p = some (Derive.Head.ctor name []))
  | _ => false

theorem result_ok {facts : Case} {name : Name} {idx : Nat} {s : Store}
    (valid : result c pat facts name idx) (cl : ∀ i, Closed (σ i)) (hc : holds c.model σ facts) :
    (EnumRep c ``Ordering).holds (.ctor name idx #[],s) (fill σ pat) := by
  unfold result at valid
  split at valid <;> try contradiction
  rename_i info he
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  exact .inl ⟨name,info,by rw [valid.1.1],he,by rw [valid.1.1]; exact valid.1.2,
    view_ok cl hc valid.2 ⟨0,fun _ _ => rfl⟩⟩

def test (r : Natural.Relation) (a b : Pattern) (v : Bool) : Assumption :=
  ⟨compareHead a b r, if v then ``Bool.true else ``Bool.false, []⟩

-- The two tests can project the same operands using different definitions.
structure Rule (c : Context) (ls : List Layer) (p : Pattern) where
  a : Pattern
  b : Pattern
  x : Pattern
  y : Pattern
  less : reads c ls 0 a ∧ reads c ls 1 b
  equal : reads c ls 0 x ∧ reads c ls 1 y
  lt : result c p [test .lt a b true] ``Ordering.lt 0
  eq : result c p [test .lt a b false, test .eq x y true] ``Ordering.eq 1
  gt : result c p [test .lt a b false, test .eq x y false] ``Ordering.gt 2

def rule (c : Context) (ls : List Layer) (p : Pattern) : Option (Rule c ls p) := do
  let .test ``Nat.ble [.app (.const ``Nat.succ 0) a,b] ← view c [] p | none
  let .test ``Nat.beq [x,y] ← view c [test .lt a b false] p | none
  if ok : (reads c ls 0 a ∧ reads c ls 1 b) ∧ (reads c ls 0 x ∧ reads c ls 1 y) ∧
      result c p [test .lt a b true] ``Ordering.lt 0 ∧
      result c p [test .lt a b false, test .eq x y true] ``Ordering.eq 1 ∧
      result c p [test .lt a b false, test .eq x y false] ``Ordering.gt 2 then
    return ⟨a,b,x,y,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
  else none

theorem extend {a b : Pattern} {r : Natural.Relation} {x y : Nat} {v : Bool}
    (limit : EnoughBytes c) (small : Scalar.bounded x)
    (left : Returns c (fill σ a) [] (.nat x)) (right : Returns c (fill σ b) [] (.nat y))
    (agree : r.answer x y = v) :
    holds c.model σ [test r a b v] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  have ret := r.ret limit small left right
  rw [agree] at ret
  refine ⟨boolHead v, ?_,fun _ => rfl⟩
  cases r <;> exact ret.unapp.unapp.gives

def cmp : Value → Value → Value
  | .nat x,.nat y => .ordering (compare x y)
  | _,_ => .stuck `expectedNat

theorem sound {s₁ s₂ : Store} {v u : Value} (ok : Rule c ls pat)
    (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (hv : (stack ls (NatRep c)).holds (v,s₁) (σ 0))
    (hu : (stack ls (NatRep c)).holds (u,s₂) (σ 1)) :
    (EnumRep c ``Ordering).holds (binaryResult cmp v u,s₂) (fill σ pat) := by
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨r,rfl⟩ := dead
    exact .inr ⟨r,rfl⟩
  by_cases dead' : ∃ r, u = .stuck r
  · obtain ⟨r,rfl⟩ := dead'
    cases v <;> exact .inr ⟨_,rfl⟩
  obtain ⟨x, ex, fx, hx⟩ := project ok.less.1 cl hv (fun r hr => dead ⟨r, hr⟩)
  obtain ⟨y, ey, _, hy⟩ := project ok.less.2 cl hu (fun r hr => dead' ⟨r, hr⟩)
  obtain ⟨x',ex',_,hx'⟩ := project ok.equal.1 cl hv (fun r hr => dead ⟨r, hr⟩)
  obtain ⟨y',ey',_,hy'⟩ := project ok.equal.2 cl hu (fun r hr => dead' ⟨r, hr⟩)
  cases ex
  cases ey
  cases ex'
  cases ey'
  change (EnumRep c ``Ordering).holds (.ordering (compare x y),s₂) _
  change (EnumRep c ``Ordering).holds (.ordering (if x < y then .lt else if x = y then .eq else .gt),s₂) _
  split
  · rename_i h
    exact result_ok ok.lt cl (extend limit fx hx hy (by simp [Natural.Relation.answer,h]))
  · rename_i h
    have no := extend (r := .lt) (v := false) limit fx hx hy (by simp [Natural.Relation.answer,h])
    split
    · rename_i eq
      apply result_ok ok.eq cl
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact no _ List.mem_cons_self
      · exact extend (r := .eq) (v := true) limit fx hx' hy' (by simp [Natural.Relation.answer,eq]) t ht
    · rename_i ne
      apply result_ok ok.gt cl
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact no _ List.mem_cons_self
      · exact extend (r := .eq) (v := false) limit fx hx' hy' (by simp [Natural.Relation.answer,ne]) t ht

def arguments (ρ : Locals) (a b : Spec.Term) (i : Nat) :=
  if i = 0 then a else if i = 1 then b else ρ.subst (i-6)

theorem operatorAt (ρ : Locals) (a b : Spec.Term) (e : Expr) (d : Nat) :
    fill (arguments ρ a b) (operator d e) = Spec.read e d ρ.subst := by
  induction e generalizing d <;> simp_all only [Spec.read, operator, fill]
  split
  · rfl
  · simp [fill, arguments]

end Lean.Kernel.VM.Refinement.Unsigned.Ordering
