/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Saturated calls that supply all strict arguments as values. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {P : ValueRep c} {p : Program} {s : Store} {n : Name}
  {d i arity mask : Nat} {xs env : Array Value} {t : Spec.Term}
  {args : Array Code} {f : Array Value → Value}

def Strict (xs : Array Value) := ∀ (i j : Nat), xs[i]! ≠ Value.thunk j

def StrictAt (mask : Nat) (xs : Array Value) :=
  ∀ i j, xs[i]! = .thunk j → mask.testBit i

theorem StrictAt.fields (h : StrictAt mask xs) :
    strictFields p (d+1) mask xs 0 s = (xs,s) := by
  rw [strictFields.eq_def]
  simp only [beq_self_eq_true, ite_true, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  generalize List.range' _ _ _ = indices
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.forIn_cons]
    cases he : xs[i]! <;> try exact ih
    rw [Nat.zero_add, h _ _ he]
    exact ih

theorem Strict.atMask (h : Strict xs) : StrictAt mask xs :=
  fun i j he => False.elim (h i j he)

theorem Strict.fields (h : Strict xs) :
    strictFields p (d+1) mask xs 0 s = (xs,s) :=
  h.atMask.fields

def countRead (read : Bool) (s : Store) : Store :=
  if read then {s with reads := s.reads + 1} else s

theorem general_call (bound : i < p.decls.size)
    (link : Implements p.decls[i]!.op (.general arity mask f))
    (size : p.decls[i]!.arity = xs.size) (ne : xs.size ≠ 0)
    (strict : Strict xs)
    (valid : ∀ why, f xs ≠ .stuck why) :
    call p (d+3) i xs s = (f xs, countRead p.decls[i]!.isRead (countCall s i)) := by
  obtain ⟨key, cert, entry⟩ := link
  rw [call.eq_def]
  simp [entry_eq p _ i bound, ignore_get, size, ne]
  rw [invoke.eq_def]
  change _ = ((Prim.general arity mask f).run xs, _)
  simp only [entry_eq p _ i bound, entry, get_bind_eq, countCall]
  split <;> simp only [bind_eq, strict.fields]
  all_goals
    cases p.decls[i]!.isRead <;> cases he : (Prim.general arity mask f).run xs <;> first | rfl | exact False.elim (valid _ he)

theorem Realizes.general (bound : i < p.decls.size)
    (link : Implements p.decls[i]!.op (.general arity mask f))
    (ne : p.decls[i]!.arity ≠ 0)
    (values : Arguments p env (fun vs u =>
      p.decls[i]!.arity = vs.size ∧ Strict vs ∧ (∀ why, f vs ≠ .stuck why) ∧
        P.holds (f vs, countRead p.decls[i]!.isRead (countCall u i)) t) (debit s) #[] args.toList) :
    Realizes P s (eval p (d+4) env (.call i args)) t := by
  obtain ⟨key, cert, entry⟩ := link
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish]
  rw [← evalArgs.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound, entry, beq_iff_eq, ne, Bool.and_eq_true, and_false, ite_false,
    ite_self, bind_eq, show ∀ u, (get : EvalM Store) u = (u,u) from fun _ => rfl] at live ⊢
  obtain ⟨len, strict, valid, result⟩ :=
    Realizes.evalArgs (d := d+3) values ((NoRefuel.call _ _ _ _).start live)
  rw [general_call bound ⟨key, cert, entry⟩ len (len ▸ ne) strict valid]
  exact result

theorem Arguments.mono {pre post : Array Value → Store → Prop} {codes : List Code}
    (h : Arguments p env pre s xs codes) (map : ∀ vs u, pre vs u → post vs u) :
    Arguments p env post s xs codes := by
  induction h with
  | nil done => exact .nil (map _ _ done)
  | cons head _ ih => exact .cons head ih

structure GeneralLink (p : Program) (i : Nat) (n : Name) (arity : Nat) where
  bound : i < p.decls.size
  size : p.decls[i]!.arity = arity
  ne : arity ≠ 0
  mask : Nat
  fn : Array Value → Value
  name : n ≠ .anonymous
  entry : ∃ h, p.decls[i]!.op = .prim (.general arity mask fn) n h

theorem Realizes.builtinCall {pre : Array Value → Store → Prop}
    (link : GeneralLink p i n arity)
    (values : Arguments p env pre (debit s) #[] args.toList)
    (valid : ∀ vs u, pre vs u → vs.size = arity ∧ Strict vs)
    (result : ∀ impl, builtin? n = some impl → ∀ vs u, pre vs u →
      (∀ why, impl.run vs ≠ .stuck why) ∧ P.holds (impl.run vs, countRead p.decls[i]!.isRead (countCall u i)) t) :
    Realizes P s (eval p (d+4) env (.call i args)) t := by
  obtain ⟨cert, entry⟩ := link.entry
  apply Realizes.general link.bound ⟨n, cert, entry⟩ (link.size ▸ link.ne)
  apply values.mono
  intro vs u h
  obtain ⟨len, strict⟩ := valid vs u h
  exact ⟨link.size.trans len.symm, strict, result _ (cert link.name) _ _ h⟩

end Lean.Kernel.VM.Refinement
