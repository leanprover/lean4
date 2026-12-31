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
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Validate erased constructors and projections without inspecting type arguments. -/

namespace Lean.Kernel.VM.Refinement.Wrapper
open Lean Derive
open Soundness (fill Closed slots slots_closed)

structure Payload (e : Expr) where
  arg : Expr
  pat : Pattern
  valid : ∀ ρ : Locals, ∃ σ, (∀ i, Closed (σ i)) ∧ σ 4 = ρ.read arg ∧ fill σ pat = ρ.read e

def subst (ρ : Locals) (a t : Expr) (h : Expr := .sort .zero) :=
  slots (ρ.read a) (ρ.read h) .stuck .stuck (ρ.read t)

theorem subst_closed (ρ : Locals) (a t : Expr) (h : Expr := .sort .zero) :
    ∀ i, Closed (subst ρ a t h i) :=
  slots_closed (ρ.read_closed _) (ρ.read_closed _) (fun _ _ => rfl) (fun _ _ => rfl)
    (ρ.read_closed _) (fun _ _ => rfl) (fun _ _ => rfl)

def payload : (e : Expr) → Option (Payload e)
  | .app (.const n []) t =>
    some ⟨t, .app (.const n 0) (.hole 4),
      fun ρ => ⟨_, subst_closed ρ t t, rfl, rfl⟩⟩
  | .app (.app (.const n []) a) b =>
    if Scalar.identityArg? n == some (2, 0) then
      some ⟨a, .app (.app (.const n 0) (.hole 4)) (.hole 1),
        fun ρ => ⟨_, subst_closed ρ a a b, rfl, rfl⟩⟩
    else
      some ⟨b, .app (.app (.const n 0) (.hole 0)) (.hole 4),
        fun ρ => ⟨_, subst_closed ρ a b, rfl, rfl⟩⟩
  | .app (.app (.app (.const n []) a) t) h =>
    some ⟨t, .app (.app (.app (.const n 0) (.hole 0)) (.hole 4)) (.hole 1),
      fun ρ => ⟨_, subst_closed ρ a t h, rfl, rfl⟩⟩
  | .app (.app (.app (.app (.const n []) a) b) h) x =>
    some ⟨x, .app (.app (.app (.app (.const n 0) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 4),
      fun ρ => ⟨_, slots_closed (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed h)
        (ρ.read_closed x) (ρ.read_closed x) (ρ.read_closed x) (ρ.read_closed x), rfl, rfl⟩⟩
  | _ => none

def layerOf : Name → Option Layer
  | ``Vector.mk => some ⟨``Vector,``Vector.mk⟩
  | ``Fin.mk => some fin
  | ``BitVec.ofFin => some bv
  | ``UInt8.ofBitVec => some ⟨``UInt8,``UInt8.ofBitVec⟩
  | ``UInt16.ofBitVec => some ⟨``UInt16,``UInt16.ofBitVec⟩
  | ``UInt32.ofBitVec => some ⟨``UInt32,``UInt32.ofBitVec⟩
  | ``UInt64.ofBitVec => some ⟨``UInt64,``UInt64.ofBitVec⟩
  | ``Int8.ofUInt8 => some ⟨``Int8,``Int8.ofUInt8⟩
  | ``Int16.ofUInt16 => some ⟨``Int16,``Int16.ofUInt16⟩
  | ``Int32.ofUInt32 => some ⟨``Int32,``Int32.ofUInt32⟩
  | ``Int64.ofUInt64 => some ⟨``Int64,``Int64.ofUInt64⟩
  | _ => none

def scalarStack (ls : List Layer) (ty : ScalarType) := ls.foldr ScalarType.wrap ty

theorem stack_rep (c : Context) (ls : List Layer) (ty : ScalarType) :
    (scalarStack ls ty).rep c = stack ls (ty.rep c) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change Wrapped l ((scalarStack ls ty).rep c) = Wrapped l (stack ls (ty.rep c))
    rw [ih]

def unwrap (c : Context) (pat : Pattern) (ls : List Layer) :
    ScalarType → Option (List Layer × ScalarType)
  | .wrap l ty => if Wrapper.check c (ls ++ [l]) pat then some (ls ++ [l], ty)
    else unwrap c pat (ls ++ [l]) ty
  | _ => none

def layers (c : Context) : Nat → Pattern → List Layer
  | 0, _ => []
  | k+1, p => Id.run do
    let some (.ctor name (a :: _)) := Derive.run c.env c.limit [] p | return []
    let some l := layerOf name | return []
    return l :: layers c k a

theorem extractAt (c : Context) (prog : Option Program) (ls : List Layer) (pat : Pattern) :
    extract { c with program := prog } ls pat = extract c ls pat := by
  induction ls generalizing pat with
  | nil => rfl
  | cons l ls ih =>
    simp only [extract]
    split <;> try rfl
    simp only [ih]

def Payload.retypeAt {e : Expr} (a : Payload e) (c : Context) (src : ScalarType) :
    Option {out : ScalarType // ∀ (prog : Option Program) (ρ : Locals) v,
      (src.rep { c with program := prog }).holds v (ρ.read a.arg) →
      (out.rep { c with program := prog }).holds v (ρ.read e)} := do
  let dest := layers c 4 a.pat
  let inner ← Wrapper.extract c dest a.pat
  if ok : Wrapper.extract c dest a.pat = some (.hole 4) then
    return ⟨scalarStack dest src, by
      intro prog ρ v hv
      obtain ⟨σ, cl, input, output⟩ := a.valid ρ
      rw [← output, stack_rep]
      have ex := (extractAt c prog dest a.pat).trans ok
      exact Wrapper.pack ex cl (show (src.rep { c with program := prog }).holds v (σ 4) from input.symm ▸ hv)⟩
  let (ls,ty) ← unwrap c inner [] src
  if ok : Wrapper.check c ls inner ∧ Wrapper.extract c dest a.pat = some inner ∧
      src = scalarStack ls ty then
    return ⟨scalarStack dest ty, by
      intro prog ρ v hv
      obtain ⟨v,s⟩ := v
      by_cases dead : ∃ r, v = .stuck r
      · obtain ⟨r, rfl⟩ := dead
        exact (scalarStack dest ty).stuck _ _ _ _
      · obtain ⟨σ, cl, input, output⟩ := a.valid ρ
        rw [← output, stack_rep]
        rw [ok.2.2, stack_rep, ← input] at hv
        refine Wrapper.pack ((extractAt c prog dest a.pat).trans ok.2.1) cl ?_
        exact check_sound (c := { c with program := prog }) (ls := ls) (p := inner) ok.1 cl hv (fun r hr => dead ⟨r,hr⟩)
          (fun _ _ red hu => ScalarType.observes hu (fun _ => red _))⟩
  else none

def Payload.retype {e : Expr} (a : Payload e) (c : Context) (src : ScalarType) :
    Option {out : ScalarType // ∀ (ρ : Locals) v,
      (src.rep c).holds v (ρ.read a.arg) → (out.rep c).holds v (ρ.read e)} := do
  let ⟨ty,h⟩ ← a.retypeAt c src
  return ⟨ty,h c.program⟩

def natShape : ScalarType → Bool
  | .nat => true
  | .wrap _ rest => natShape rest
  | _ => false

theorem asNat {c : Context} {ty : ScalarType} {v : Value} {s : Store} {u : Spec.Term}
    (ok : natShape ty) (h : (ty.rep c).holds (v,s) u) : (∃ i, v = .nat i) ∨ ∃ e, v = .stuck e := by
  cases ty <;> try contradiction
  case nat =>
    rcases h with ⟨i,hi,_⟩ | stuck
    · exact .inl ⟨_,hi⟩
    · exact .inr stuck
  case wrap _ inner =>
    rcases h with ⟨u,_,_,_,item⟩ | stuck
    · exact asNat (ty := inner) ok item
    · exact .inr stuck
termination_by structural ty

theorem asField {l : Wrapper.Layer} (one : l.single) (a : Nat) :
    scalarFields? l.ind (.nat a) = some (l.ctor, #[.nat a]) := by
  obtain ⟨ind,ctor⟩ := l
  change scalarFields? ind (.nat a) = some (ctor, #[.nat a])
  unfold Wrapper.Layer.single scalarFields? at one
  unfold scalarFields?
  split <;> simp_all

end Lean.Kernel.VM.Refinement.Wrapper
