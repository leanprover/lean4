/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.ListDecisionProofs

/-!
Verification of the table of prior results passed to the minor premise of
`List.brecOn`. The table preserves both projections and the reconstructed list.
-/

namespace Lean.Kernel.Nbe.Soundness.ListRecProof
open Machine Derive

variable {ctx : Context} {w : World} {p q : Pattern} {a b f xs : Spec.Term}
  {fn arg : Closure} {cs : Args} {ts : List Spec.Term}

theorem step {k : Closure → Closure → Action} {j : Job}
    (hw : w.ctx = ctx) (spec : ListRecSpec ctx p)
    (ha : Closed a) (hb : Closed b) (hf : Related w fn f) (hx : Related w arg xs)
    (first : ListRec.step ctx.env ctx.maxBytes q (p.replace DecideList.update))
    (fresh : DecideListProof.Fresh q)
    (done : ∀ u l r ys t, Ext w u → Related u l ys → Related u r t →
      Gives (call ctx (fill (slots a b f .stuck xs) q) [])
        (.ctor ``PProd.mk [.app (.app f ys) t,t]) → Sim ctx u (k l r) j) :
    Sim ctx w (listIHStep fn arg k) j := by
  subst ctx
  rw [ListRec.step, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at first
  unfold listIHStep
  refine sim_forceList spec.literal hx ?_
  intro u v d g hv hlist
  cases hv <;> try exact .stuck
  rename_i _ _ _ fields
  split <;> try exact .stuck
  · rename_i h; cases h; cases fields
    have hs := slots_closed ha hb hf.closed (z := .stuck) (fun _ _ => rfl) hx.closed
      (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
    let l := fill (slots a b f .stuck xs) ListRec.nil
    have he : Gives (call w.ctx l []) (.ctor ``List.nil []) :=
      run_ok hs (by simp [holds]) spec.nil ⟨0,fun _ _ => rfl⟩
    refine done u _ _ l (.const ``PUnit.unit 1) g
      (.nil (fill_closed hs (by rfl : ListRec.nil.bounded 0)) (g.1 ▸ he))
      (.term u (.const ``PUnit.unit [.zero])) ?_
    apply run_ok hs _ first.1 ⟨0,fun _ _ => rfl⟩
    intro d hd
    rw [List.mem_singleton] at hd
    subst d
    exact ⟨_,hlist,fun _ => rfl⟩
  · rename_i h; cases h
    cases fields with | @cons _ x _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    have hs := slots_closed ha hb hf.closed (z := .stuck) (fun _ _ => rfl) hx.closed hh.closed ht.closed
    let l := fill (slots a b f .stuck xs x t) ListRec.cons
    let ih := fill (slots a b f .stuck t) p
    have hl := slots_closed ha hh.closed ht.closed (z := .stuck) (xs := .stuck)
      (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have he : Gives (call w.ctx l []) (.ctor ``List.cons [x,t]) :=
      run_ok (σ := slots a x t .stuck .stuck) (p := Loop.literalCons) hl (by simp [holds]) spec.literal ⟨0,fun _ _ => rfl⟩
    refine .delay ih fun i hi => ?_
    have e := Ext.add hi ih
    have ge := g.trans e
    refine done _ _ _ l ih ge
      (.cell (fill_closed hs (by rfl : ListRec.cons.bounded 0)) (ge.1 ▸ he) (hh.ext e) (ht.ext e))
      (.listIH (ge.1 ▸ spec) ha hb (hf.ext ge) (ht.ext e) (by simp [add,ih])) ?_
    rw [← fresh a b f xs x t .stuck]
    refine run_ok hs ?_ first.2 ?_
    · intro d hd
      rw [List.mem_singleton] at hd
      subst d
      exact ⟨_,hlist,fun _ => rfl⟩
    simp only [ListRec.pair, job, List.map_cons, List.map_nil, fill, DecideListProof.tail]
    exact ⟨0,fun _ _ => rfl⟩

theorem value (hw : w.ctx = ctx) (spec : ListRecSpec ctx p)
    (ha : Closed a) (hb : Closed b) (hf : Related w fn f) (hx : Related w arg xs)
    (first : ListRec.step ctx.env ctx.maxBytes q (p.replace DecideList.update))
    (fresh : DecideListProof.Fresh q) :
    Sim ctx w (listIHValue fn arg) (call ctx (fill (slots a b f .stuck xs) q) []) := by
  refine step hw spec ha hb hf hx first fresh ?_
  intro u l r ys t g hys ht he
  have empty : Locals u #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have ls := ((empty.push (hf.ext g)).push hys).push ht
  exact .bindArg (.expr (e := listIHHead) ls.closed ls.bound) fun _ _ e h =>
    .done (.ctor (.cons h (.cons (ht.ext e) .nil))) he

theorem start {name : Name} {arity : Nat} (hw : w.ctx = ctx)
    (hd : ListRec.check ctx.env ctx.maxBytes name arity)
    (args : ArgsRel w cs ts) :
    Sim ctx w (listRec cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rw [ListRec.check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hd
  obtain ⟨⟨rfl,rfl⟩,hd⟩ := hd
  split at hd <;> try contradiction
  rename_i t info _ he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨hp,hb⟩,hl⟩,hn⟩,first⟩,inv⟩ := hd
  have spec : ListRecSpec ctx (t.replace DecideList.rename) :=
    ⟨⟨info,he,hp⟩,hb,DecideListProof.fresh t,hl,hn,inv⟩
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨x, _ | ⟨f, _ | _⟩⟩⟩⟩ <;> try exact .stuck
  apply (value hw spec a.closed b.closed f x first (fun _ _ _ _ _ _ _ => rfl)).map
  intro _ h
  simp only [ListRec.start, fill] at h
  exact h.unapp.unapp.unapp.unapp.constant

theorem project {c : Closure} {t : Spec.Term} {s : Name} {i : Nat}
    (hw : w.ctx = ctx) (hc : Related w c t) (args : ArgsRel w cs ts)
    (slow : Sim ctx w (.force c (Machine.project ctx s i cs)) (call ctx (.proj s i t) ts)) :
    Sim ctx w (projectWith s i cs c (Machine.project ctx s i cs)) (call ctx (.proj s i t) ts) := by
  unfold projectWith
  split <;> try exact slow
  split <;> try exact slow
  rename_i h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl,rfl⟩,_⟩ := h
  subst ctx
  cases hc with | listIH spec ha hb hf hx _ =>
  refine step rfl spec ha hb hf hx spec.step spec.fresh ?_
  rintro u l r ys t g hys ht ⟨k,hk⟩
  obtain ⟨info,hi,hp⟩ := spec.proj
  refine .eval (hf.ext g) (.cons hys (.cons ht (args.ext g))) ?_
  rintro v ⟨m,hm⟩
  apply Gives.step
  refine ⟨max k (m+2), fun n hn => ?_⟩
  simp only [call] at hk hm
  simp only [Spec.step, hk n (by omega), bind, Option.bind, Spec.project, hi, hp,
    guard, beq_self_eq_true, ↓reduceIte, pure]
  obtain _ | _ | n := n <;> try omega
  exact hm n (by omega)

end Lean.Kernel.Nbe.Soundness.ListRecProof
