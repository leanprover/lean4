/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Compare
import all Lean.Kernel.VM.Spec

/-! Relate the data compared by casts between monomorphic types and arrows. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {t u : Spec.Term}

mutual
inductive Carrier (c : Context) : Value → Spec.Term → Prop where
  | num {n : Nat} {t} (ret : Returns c t [] (.nat n)) : Carrier c (.nat n) t
  | type {name : Option Name} {xs ts t} (ret : Returns c t [] (.type name ts))
      (children : Carriers c xs ts) : Carrier c (.type name xs.toArray) t
  | stuck (r : Name) (t) : Carrier c (.stuck r) t

inductive Carriers (c : Context) : List Value → List Spec.Term → Prop where
  | nil : Carriers c [] []
  | cons {x t xs ts} (hd : Carrier c x t) (tl : Carriers c xs ts) : Carriers c (x::xs) (t::ts)
end

theorem Carriers.append {xs ys ts us} (l : Carriers c xs ts) (r : Carriers c ys us) :
    Carriers c (xs ++ ys) (ts ++ us) := by
  induction xs generalizing ts with
  | nil => cases l; exact r
  | cons x xs ih => cases l with | cons a b => exact .cons a (ih b)

theorem Carrier.lift {x : Value} (h : Carrier c x u)
    (head : ∀ ⦃v⦄, Returns c u [] v → Returns c t [] v) : Carrier c x t := by
  cases h with
  | num ret => exact .num (head ret)
  | type ret children => exact .type (head ret) children
  | stuck r _ => exact .stuck r _

def CarrierRep (c : Context) : ValueRep c where
  holds v t := Carrier c v.1 t
  expand _ _ _ red h := h.lift (fun _ ret => red ret)

namespace Carrier

theorem pushPrefix {xs ys : Array Value} (sz : xs.size = ys.size)
    {n : Nat} (le : n ≤ xs.size) (r : Pending) :
    pushPairs xs ys n r = (xs.toList.take n).zip (ys.toList.take n) ++ r := by
  let step := fun (i : Nat) (r : Pending) =>
    pure (f := Id) (ForInStep.yield ((xs[n-1-i]!,ys[n-1-i]!)::r))
  have loop (k i : Nat) (len : i + k = n) (rest : Pending) :
      forIn (List.range' i k) rest step =
        (xs.toList.take k).zip (ys.toList.take k) ++ rest := by
    induction k generalizing i rest with
    | zero => rfl
    | succ k ih =>
      have xlt : k < xs.toList.length := by simpa using show k < xs.size by omega
      have ylt : k < ys.toList.length := by simpa using show k < ys.size by omega
      rw [List.range'_succ,List.forIn_cons]
      change forIn (List.range' (i+1) k) ((xs[n-1-i]!,ys[n-1-i]!)::rest) step = _
      rw [ih (i+1) (by omega),show n-1-i = k by omega,
        getElem!_pos xs k (by omega),getElem!_pos ys k (by omega),
        List.take_succ_eq_append_getElem xlt,List.take_succ_eq_append_getElem ylt,
        List.zip_append (by simp [sz]),List.append_assoc]
      rfl
  simp only [pushPairs,Std.Legacy.Range.forIn_eq_forIn_range',Id.run,bind_pure]
  rw [show [:n].size = n by simp [Std.Legacy.Range.size]]
  exact loop n 0 (by omega) r

theorem push {xs ys : Array Value} (sz : xs.size = ys.size) (r : Pending) :
    pushPairs xs ys xs.size r = xs.toList.zip ys.toList ++ r := by
  rw [pushPrefix sz (Nat.le_refl _),List.take_of_length_le (by simp),
    List.take_of_length_le (by simp [sz])]

def Matches (c : Context) (bound : Nat) (ts us : List Spec.Term) : Prop :=
  ∃ k, ∀ m ≥ k, Spec.sameData c.env (Spec.eval c.env c.limit m) bound ts us

theorem next {bound : Nat} {ts us as bs : List Spec.Term} {v w : Spec.Value}
    (lt : Returns c t [] v) (rt : Returns c u [] w)
    (pair : Spec.compareHead c.env v w = some (as,bs))
    (rest : Matches c bound (as ++ ts) (bs ++ us)) :
    Matches c (bound+1) (t::ts) (u::us) := by
  obtain ⟨i,hi⟩ := lt.eventually
  obtain ⟨j,hj⟩ := rt.eventually
  obtain ⟨k,hk⟩ := rest
  refine ⟨max (max i j) k,fun m le => ?_⟩
  rw [Spec.sameData,hi m (by omega),hj m (by omega)]
  simpa only [pair] using hk m (by omega)

theorem data {env : Decls} {bound fuel : Nat} {xs ys ts us}
    (le : fuel ≤ bound) (len : List.length xs = List.length ys)
    (left : Carriers c xs ts) (right : Carriers c ys us)
    (same : sameData env fuel (xs.zip ys)) : Matches c bound ts us := by
  induction bound generalizing fuel xs ys ts us with
  | zero =>
    cases left with
    | nil =>
      cases right <;> try contradiction
      exact ⟨0,fun _ _ => rfl⟩
    | cons hd tl =>
      cases right with
      | nil => contradiction
      | cons hd' tl' =>
        rw [List.zip_cons_cons,sameData.eq_def] at same
        split at same
        · contradiction
        split at same
        · contradiction
        split at same
        · rename_i h
          exact (Nat.not_lt_of_ge (Nat.le_trans h.2 le) h.1).elim
        · contradiction
  | succ bound ih =>
    cases left with
    | nil =>
      cases right <;> try contradiction
      exact ⟨0,fun _ _ => rfl⟩
    | @cons x a xs as left ls =>
      cases right with
      | nil => contradiction
      | @cons y b ys bs right rs =>
        have size : xs.length = ys.length := Nat.succ.inj len
        rw [List.zip_cons_cons,sameData.eq_def] at same
        cases left <;> cases right <;>
          simp only [Value.consView, compareHead] at same <;> try contradiction
        · rename_i n lt m rt
          by_cases eq : n = m
          · subst m
            simp at same
            exact next lt rt (as := []) (bs := []) (by simp [Spec.compareHead])
              (ih (fuel := fuel-5) (by omega) size ls rs same.2)
          · simp [eq] at same
        · rename_i n p ps lp hp m q qs rq hq
          by_cases eq : n = m ∧ p.length = q.length
          · obtain ⟨rfl,sameSize⟩ := eq
            simp [sameSize,guard] at same
            have prep := push (xs := p.toArray) (ys := q.toArray) (by simp [sameSize]) (xs.zip ys)
            simp [sameSize] at prep
            rw [prep,← List.zip_append sameSize] at same
            refine next (as := ps) (bs := qs) hp hq (by simp [Spec.compareHead]) ?_
            exact ih (fuel := fuel-1) (by omega) (by simp [sameSize,size]) (lp.append ls) (rq.append rs) same.2
          · simp [eq,guard] at same
            contradiction

theorem compared {env : Decls} {v w : Value} (left : Carrier c v t)
    (right : Carrier c w u) (same : sameData env Spec.maxDataChecks [(v,w)]) :
    ∃ k, ∀ m ≥ k, Spec.sameData c.env (Spec.eval c.env c.limit m) Spec.maxDataChecks [t] [u] :=
  data (xs := [v]) (ys := [w]) (Nat.le_refl _) rfl (.cons left .nil) (.cons right .nil) same

end Carrier
end Lean.Kernel.VM.Refinement
