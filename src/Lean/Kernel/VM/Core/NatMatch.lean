/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Closed
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.DirectMinor
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Batch
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Branch
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.TransportRule
import all Lean.Kernel.VM.Spec

/-!
The successful arm of a natural number match may transport its result
using Eq.rec. The test must compare the same endpoints as the transport.
-/

namespace Lean.Kernel.VM.Core.NatMatch
open Lean Refinement

variable {env : Decls} {e cond no yes : Expr}

-- The motive of Eq.rec never contributes to its guard or its result.
theorem changeMotive {c : Refinement.Context} {α a motive other m b pf : Spec.Term}
    (eq : Spec.hasEqRec c.env) :
    Reduces c (apps (.const ``Eq.rec 2) [α,a,motive,m,b,pf])
      (apps (.const ``Eq.rec 2) [α,a,other,m,b,pf]) := by
  intro args z ret
  obtain ⟨k,hk⟩ := ((Returns.apps_iff _).mp ret).eventually
  apply (Returns.apps_iff _).mpr
  refine ⟨k+1,?_⟩
  have prim : Spec.primitive? c.env c.limit ``Eq.rec 2 = some (Spec.eqRec c.env) := by
    simp [Spec.primitive?,eq]
  simpa only [List.cons_append,List.nil_append,Spec.eval,Spec.step,Spec.constant,prim,Spec.eqRec]
    using hk (k+1) (Nat.le_succ _)

structure Transports (env : Decls) : Prop where
  eqRec : Spec.hasEqRec env
  forward : ∀ (α a motive m b pf : Expr) (ρ : Locals), Reduces (context env)
    (apps (.const ``Eq.ndrec 2) ([α,a,motive,m,b,pf].map ρ.read))
    (apps (.const ``Eq.rec 2) ([α,a,motive,m,b,pf].map ρ.read))
  backward : ∀ (v : Level) (α a motive m b pf : Expr) (ρ : Locals), Reduces (context env)
    (apps (.const ``Eq.ndrec_symm 2) ([α,a,motive,m,b,pf].map ρ.read))
    (apps (.const ``Eq.ndrec 2) ([α,a,motive,m,b,mkApp4 (.const ``Eq.symm [v]) α b a pf].map ρ.read))

-- Check the two wrappers once. The endpoint comparison still runs at the use site.
def transports (env : Decls) : Option (PLift (Transports env)) := do
  let ⟨d,h⟩ ← definition? env ``Eq.ndrec 2
  let ⟨r,k⟩ ← definition? env ``Eq.ndrec_symm 2
  let ⟨.app (.app (.app (.app (.app (.app (.const ``Eq.rec [_,_]) (.bvar 5))
      (.bvar 4)) p) (.bvar 2)) (.bvar 1)) (.bvar 0),f⟩ ← evidence (DirectMinor.peel 6 d.value) | none
  let ⟨.app (.app (.app (.app (.app (.app (.const ``Eq.ndrec [_,_]) (.bvar 5))
      (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
      (.app (.app (.app (.app (.const ``Eq.symm [_]) (.bvar 5)) (.bvar 1)) (.bvar 4)) (.bvar 0)),g⟩ ←
    evidence (DirectMinor.peel 6 r.value) | none
  if eq : Spec.hasEqRec env then
    return ⟨⟨eq,fun α a motive m b pf ρ => by
      let xs := [α,a,motive,m,b,pf]
      let σ := Batch.bindings ρ .empty xs.reverse
      refine ((h.unfold.applyMany _).trans
        (.betaMany (DirectMinor.peelBeta (xs := xs) f ρ .empty))).trans ?_
      exact changeMotive (α := ρ.read α) (a := ρ.read a) (motive := σ.read p)
        (other := ρ.read motive) (m := ρ.read m) (b := ρ.read b) (pf := ρ.read pf) eq,
    fun _ α a motive m b pf ρ => by
      exact (k.unfold.applyMany _).trans
        (.betaMany (DirectMinor.peelBeta (xs := [α,a,motive,m,b,pf]) g ρ .empty))⟩⟩
  else none

def asRec (rules : Transports env) (e : Expr) : Option (Reduced env fun ρ => ρ.read e) :=
  match e with
  | .app (.app (.app (.app (.app (.app (.const ``Eq.ndrec [u,v]) α) a) motive) m) b) pf =>
    some ⟨mkApp6 (.const ``Eq.rec [u,v]) α a motive m b pf,rules.forward α a motive m b pf⟩
  | .app (.app (.app (.app (.app (.app (.const ``Eq.ndrec_symm [u,v]) α) a) motive) m) b) pf =>
    let symm := mkApp4 (.const ``Eq.symm [v]) α b a pf
    some ⟨mkApp6 (.const ``Eq.rec [u,v]) α a motive m b symm,fun ρ =>
      (rules.backward v α a motive m b pf ρ).trans (rules.forward α a motive m b symm ρ)⟩
  | .app f x => do
    let r ← asRec rules f
    return ⟨.app r.expr x,fun ρ => (r.valid ρ).app (ρ.read x)⟩
  | _ => none

structure Test (env : Decls) (cond yes : Expr) where
  cmp : Expr
  body : Expr
  valid : ∀ (ρ : Locals) (b : Bool), Returns (context env) (ρ.read cmp) [] (boolHead b) →
    Returns (context env) (ρ.read cond) [] (boolHead b) ∧
    (b = true → Reduces (context env) (ρ.read yes) (ρ.read body))

def compare (rules : Thunk (Option (PLift (Transports env))))
    (std : Decisions env) (prop : Expr) {inst : Expr} (x y yes : Expr)
    (dec : Decision inst ``Nat.beq x y) :
    Option (Test env (.app (.app (.const ``Decidable.decide []) prop) inst) yes) := do
  match (dependent := true) yes with
  | .app (.app (.app (.app (.app (.app (.const ``Eq.ndrec_symm [_,v]) α) lhs) motive) m) rhs) h => do
    let ⟨laws⟩ ← rules.get
    if ok : Lean.Kernel.VM.Closed.same x rhs ∧ Lean.Kernel.VM.Closed.same y lhs then
      return ⟨.app (.app (.const ``Nat.beq []) x) y,m,fun ρ b ret => by
        refine ⟨dec.read (c := context env) std ρ prop ret,?_⟩
        rintro rfl
        obtain ⟨k,left,right⟩ := Transport.beqTrue (c := context env)
          (t := ρ.read x) (u := ρ.read y) ret
        rw [show ρ.read x = ρ.read rhs from Lean.Kernel.VM.Closed.same_agree ok.1 _ _] at left
        rw [show ρ.read y = ρ.read lhs from Lean.Kernel.VM.Closed.same_agree ok.2 _ _] at right
        let pf := mkApp4 (.const ``Eq.symm [v]) α rhs lhs h
        exact (laws.backward v α lhs motive m rhs h ρ).trans
          ((laws.forward α lhs motive m rhs pf ρ).trans (Transport.reduce (α := ρ.read α)
            (motive := ρ.read motive) (minor := ρ.read m) (pf := ρ.read pf) laws.eqRec right left
            (by simp [Spec.compareHead])))⟩
    else none
  | _ => none

def check (rules : Thunk (Option (PLift (Transports env))))
    (std : Decisions env) (prop d yes : Expr) :
    Option (Test env (.app (.app (.const ``Decidable.decide []) prop) d) yes) :=
  match d with
  | .app (.app (.const ``instDecidableEqNat []) x) y => compare rules std prop x y yes .aliasEq
  | .app (.app (.const ``Nat.decEq []) x) y => compare rules std prop x y yes .eq
  | _ => none

theorem Test.select (test : Test env cond yes) {p : Program}
    (src : Branch.Select (contextAt env p) e cond no yes) :
    Branch.Select (contextAt env p) e test.cmp no test.body := by
  intro ρ b h
  obtain ⟨ret,red⟩ := test.valid ρ b h
  have branch := src ρ b ret
  cases b
  · exact branch
  · exact fun _ value => branch (red rfl value)

end Lean.Kernel.VM.Core.NatMatch
