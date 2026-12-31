module
prelude
import all Lean.Kernel.VM.Core.Snapshot

/-! Reuse a compilation session across additions of proof declarations. -/

namespace Lean.Kernel.VM.Core
open Lean

example {a b : Kernel.Environment} (h : a.constants = b.constants) (s : Session a)
    (e : Expr) (k : Nat) (ok : (s.eval e k).1 ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel b) e n = (s.eval e k).1 := by
  apply s.eval_snapshot (e := e) (fuel := k) _ ok
  apply Snapshot.of_lookup
  intro i
  simp only [Kernel.Environment.find?, h]

example {a b : Kernel.Environment} (info : TheoremVal)
    (proof : ∀ i, Spec.returnsProp info.type i = false)
    (fresh : a.find? info.name = none)
    (added : b.find? info.name = some (.thmInfo info))
    (others : ∀ n, n ≠ info.name → a.find? n = b.find? n)
    (s : Session a) (e : Expr) (k : Nat) (ok : (s.eval e k).1 ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel b) e n = (s.eval e k).1 := by
  apply s.eval_snapshot (e := e) (fuel := k) _ ok
  intro n
  by_cases hn : n = info.name
  · subst n
    change Change (a.find? info.name) (b.find? info.name)
    rw [fresh, added]
    exact .proof proof
  · change Change (a.find? n) (b.find? n)
    rw [others n hn]
    exact .same

example (d : ConstantInfo) : ¬ Change (some d) none := by
  intro h
  cases h

example (d : DefinitionVal) : ¬ Change none (some (.defnInfo d)) := by
  intro h
  cases h

/-- info: 'Lean.Kernel.VM.Core.Session.eval_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Kernel.VM.Core.Session.eval_snapshot
end Lean.Kernel.VM.Core
namespace Lean.Kernel.VM.Core
open Lean
example (t : TheoremVal) (h : t.type.getForallBody.isProp = false) :
    Change none (some (.thmInfo t)) := Change.of_theorem h
example {a b c : Kernel.Environment} (u : Snapshot a b) (v : Snapshot b c)
    (s : Session a) (e : Expr) (k : Nat) (ok : (s.eval e k).1 ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel c) e n = (s.eval e k).1 :=
  s.eval_snapshot (u.trans v) ok
end Lean.Kernel.VM.Core
