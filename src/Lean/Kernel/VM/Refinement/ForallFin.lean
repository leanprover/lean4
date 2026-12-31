/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.DecisionResult
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Refinement.Log2
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.RangeScan
import all Lean.Kernel.VM.Scalar

/-!
The instance for `∀ i : Fin n, p i` wraps the range loop in two decisions.
Check the Boolean field of each and the predicate passed to the loop.
-/

namespace Lean.Kernel.VM.Refinement.ForallFin
open Derive
open Soundness (Closed Gives fill fill_closed run_ok holds)

def splitBody (halt : Bool) : Spec.Term :=
  .lam (.lam (.app (.app (.app (.app (.app (.app (.const (Ranges.splitName halt) 0) (.var 1))
    (.var 0)) (.app (.const ``Nat.log2 0) (.var 1))) (.var 1)) (Spec.term (numExpr 0)))
      (.app (.const ``Nat.allLTTR._proof_1 0) (.var 1))))

def adapter (n : Nat) : Pattern :=
  .app (.app (.lam (.lam (.app (.hole n) (.app (.app (.app (.const ``Fin.mk 0) (.hole 0))
    (.var 1)) (.var 0))))) (.var 1)) (.var 0)

def pred : Pattern :=
  .lam (.lam (.app (.app (.const ``Decidable.decide 0) (adapter 1)) (adapter 2)))

def result (q : Pattern) : Pattern :=
  .app (.app (.const ``Decidable.decide 0) (.app (.app (.app (.const ``Eq 1) (.const ``Bool 0))
    q) (.const ``Bool.true 0))) (.app (.app (.const ``instDecidableEqBool 0) q) (.const ``Bool.true 0))

def field := result (.app (.app (.const ``Nat.allLTTR 0) (.hole 0)) pred)

def root : Pattern :=
  .app (.app (.app (.const ``Nat.decidableForallFin 0) (.hole 0)) (.hole 1)) (.hole 2)

def view (p i pf : Pattern) : Head :=
  .ctor ``Decidable.intro [.app (.app (.const ``Decidable.decide 0) p) i, pf]

structure Loop (c : Context) (halt : Bool) : Prop where
  equations : ∃ gl gs, Ranges.Rules c halt gl gs
  start : Definition c.env (Ranges.source halt) 0 (splitBody halt)
  depth : Log2.check c

structure Valid (c : Context) : Prop extends Loop c false where
  decide : Definition c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0))))
  decision : Layout c.env ``Decidable.intro ``Decidable 0 1 2
  fin : Layout c.env ``Fin.mk ``Fin 0 1 2
  boolEq : checkUnary c (result (.hole 0)) id
  entry : ∃ p inst pf h, p.bounded 0 ∧ inst.bounded 0 ∧ pf.bounded 0 ∧
    Derive.run c.env c.limit [] root = some (view p inst pf) ∧
    Derive.run c.env c.limit [] inst = some (.ctor ``Decidable.intro [field,h])

def checkLoop (c : Context) (halt : Bool) : Option (PLift (Loop c halt)) := do
  let ⟨⟨gl,gs⟩,eqs⟩ ← Ranges.check c halt
  let start ← Definition.checkBody c.env (Ranges.source halt) 0 (splitBody halt)
  if ok : Log2.check c then return ⟨⟨⟨gl,gs,eqs⟩,start.down,ok⟩⟩ else none

def check (c : Context) : Option (PLift (Valid c)) := do
  let loop ← checkLoop c false
  let dec ← Definition.checkBody c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0))))
  let ctor ← Definition.checkLayout c.env ``Decidable.intro ``Decidable 0 1 2
  let fin ← Definition.checkLayout c.env ``Fin.mk ``Fin 0 1 2
  let some (.ctor _ [.app (.app _ p) inst, pf]) := Derive.run c.env c.limit [] root | none
  let some (.ctor _ [_,h]) := Derive.run c.env c.limit [] inst | none
  if ok : checkUnary c (result (.hole 0)) id ∧
      p.bounded 0 ∧ inst.bounded 0 ∧ pf.bounded 0 ∧
      Derive.run c.env c.limit [] root = some (view p inst pf) ∧
      Derive.run c.env c.limit [] inst = some (.ctor ``Decidable.intro [field,h]) then
    return ⟨⟨loop.down, dec.down, ctor.down, fin.down, ok.1, p, inst, pf, h, ok.2⟩⟩
  else none

def index (n x h : Spec.Term) := Spec.Term.app (.app (.app (.const ``Fin.mk 0) n) x) h

variable {c : Context} {σ : Nat → Spec.Term} {n i : Nat} {b : Bool} {t f : Spec.Term}

theorem Loop.loop {halt : Bool} (ok : Loop c halt) (limit : EnoughBytes c)
    (ht : Closed t) (hf : Closed f) (value : Returns c t [] (.nat n))
    (small : Scalar.bounded n) (scan : Ranges.Scan c halt f 0 n b) :
    Returns c (bin (Ranges.source halt) t f) [] (boolHead b) := by
  obtain ⟨gl,gs,r⟩ := ok.equations
  let d := Spec.Term.app (.const ``Nat.log2 0) t
  let h := Spec.Term.app (.const ``Nat.allLTTR._proof_1 0) t
  let τ := Ranges.inputs t f d t (Spec.term (numExpr 0)) h n.log2 n
  have hd : Closed d := by intro x j; simp [d, Spec.subst, ht x j]
  have hh : Closed h := by intro x j; simp [h, Spec.subst, ht x j]
  have cl : ∀ j, Closed (τ j) := Ranges.inputs_closed ht hf hd ht (by intro _ _; rfl) hh
  have fr : Ranges.Frame c τ n.log2 n 0 :=
    ⟨cl, limit, by rwa [Nat.zero_add], bounded_of_le small (Nat.log2_le_self _),
      Log2.sound ok.depth limit ht value small, value, r.numeral cl (k := 0) (by simp), rfl, rfl⟩
  have red := Reduces.pair (x := t) (y := f) (ok.start.reduces (by cases halt <;> rfl))
  change Reduces c (bin (Ranges.source halt) t f)
    (.app (.app (.app (.app (.app (.app (.const (Ranges.splitName halt) 0) (Spec.subst t f))
      f) (.app (.const ``Nat.log2 0) (Spec.subst t f))) (Spec.subst t f))
      (Spec.term (numExpr 0))) (.app (.const ``Nat.allLTTR._proof_1 0) (Spec.subst t f))) at red
  rw [ht f 0] at red
  exact red (r.split_ok fr r.start scan)

theorem Valid.decide_ok (ok : Valid c) {u x pf : Spec.Term}
    (obj : Returns c t [] (.ctor ``Decidable.intro [x,pf]))
    (bit : Returns c x [] (boolHead b)) :
    Returns c (bin ``Decidable.decide u t) [] (boolHead b) := by
  have red : Reduces c (bin ``Decidable.decide u t) (.proj ``Decidable 0 t) :=
    Reduces.pair (ok.decide.reduces rfl)
  obtain ⟨info, lookup, _, ind, _⟩ := ok.decision
  exact (red.trans (Reduces.proj obj lookup ind rfl)) bit

theorem Valid.test (ok : Valid c) (cl : ∀ j, Closed (σ j))
    (call : ∀ x h, Closed x → Closed h → Returns c x [] (.nat i) →
      Decides c (.app (σ 2) (index (σ 0) x h)) b) :
    Ranges.Test c (fill σ pred) i b := by
  intro x h hx hh ret
  obtain ⟨field,pf,_,_,obj,bit⟩ := call x h hx hh ret
  have beta (g : Spec.Term) : Reduces c (.app (.app (.lam (.lam g)) x) h)
      (Spec.subst (Spec.subst g x 1) h) :=
    (Reduces.raw.app h).trans Reduces.raw
  let apply := fun j => Spec.Term.app (σ j) (index (σ 0) (.var 1) (.var 0))
  have red := beta (bin ``Decidable.decide (.app (.app (.lam (.lam (apply 1))) (.var 1)) (.var 0))
    (.app (.app (.lam (.lam (apply 2))) (.var 1)) (.var 0)))
  have arg := beta (apply 2)
  simp only [apply,index,bin,Spec.subst,cl _ _ _,hx _ _,BEq.rfl,ite_true,
    show (0 == (1 : Nat)) = false from rfl, show (1 == (3 : Nat)) = false from rfl,
    show (0 == (3 : Nat)) = false from rfl, show (1 == (2 : Nat)) = false from rfl,
    show (0 == (2 : Nat)) = false from rfl,Bool.false_eq_true,ite_false] at red arg
  exact red (ok.decide_ok (arg obj) bit)

theorem Valid.quantify (ok : Valid c) (limit : EnoughBytes c)
    (cl : ∀ j, Closed (σ j)) (value : Returns c (σ 0) [] (.nat n))
    (small : Scalar.bounded n) (scan : Ranges.Scan c false (fill σ pred) 0 n b) :
    Decides c (fill σ root) b := by
  obtain ⟨p,inst,pf,h,cp,ci,cf,v,w⟩ := ok.entry
  have obj : Returns c (fill σ root) [] (.ctor ``Decidable.intro
      [bin ``Decidable.decide (fill σ p) (fill σ inst),fill σ pf]) :=
    .of_gives (run_ok cl (by simp [holds]) v ⟨0,fun _ _ => rfl⟩)
  have inner : Returns c (fill σ inst) [] (.ctor ``Decidable.intro [fill σ field,fill σ h]) :=
    .of_gives (run_ok cl (by simp [holds]) w ⟨0,fun _ _ => rfl⟩)
  have closed : Closed (bin ``Decidable.decide (fill σ p) (fill σ inst)) :=
    fill_closed (p := .app (.app (.const ``Decidable.decide 0) p) inst)
      cl (by simp [Pattern.bounded,cp,ci])
  refine ⟨_,_,closed,fill_closed cl cf,obj,ok.decide_ok inner ?_⟩
  let src := Pattern.app (.app (.const ``Nat.allLTTR 0) (.hole 0)) pred
  have res := ok.loop limit (cl 0) (fill_closed cl (p := pred) (by decide)) value small scan
  have hx : Closed (fill σ src) := fill_closed cl (by decide)
  exact checkUnary_sound ok.boolEq (σ := fun _ => fill σ src) (fun _ => hx) res

end Lean.Kernel.VM.Refinement.ForallFin
