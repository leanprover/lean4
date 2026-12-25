/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.ScalarProofs
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Expr  -- unfold mkConst for the expansion of byte array literals
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.Simulation

/-!
A cursor keeps residual appends in their original order. Prove the two operations
of consuming a cell and skipping an empty segment without normalizing any tails.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

variable {ctx : Context} {w : World} {arg : Closure} {xs x y t z : Spec.Term}
  {cs : Args} {ts : List Spec.Term}

theorem sim_forceList {k : Value → Action} {j : Job}
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hx : Related w arg xs)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx xs []) b → Sim ctx u (k v) j) :
    Sim ctx w (forceList arg k) j := by
  unfold forceList
  split <;> try exact .force hx next
  all_goals
    rename_i _ ty h t ls
    cases hx
  case' shared body key nested => clear key nested; cases body
  all_goals
    rename_i hc hb
    have hl := Locals.mk hc hb
    have hh := hl.close h
    have ht := hl.close t
    have hs := slots_closed (hl.close ty).closed hh.closed ht.closed (z := .stuck) (xs := .stuck)
      (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
    apply next _ _ _ (.refl _) (.ctor (.cons hh (.cons ht .nil)))
    exact run_ok hs (by simp [holds]) literal ⟨0,fun _ _ => rfl⟩

theorem Pending.change (p : Pending ctx ts y t)
    (f : ∀ v, Gives (call ctx x []) v → Gives (call ctx y []) v) :
    Pending ctx ts x t := by
  cases p with
  | last same => exact .last (fun v h => same v (f v h))
  | append spec ha hb hf hy hz same next =>
    exact .append spec ha hb hf hy hz (fun v h => same v (f v h)) next

theorem Pending.skip (p : Pending ctx (z::ts) x t)
    (hx : Gives (call ctx x []) (.ctor ``List.nil [])) : Pending ctx ts z t := by
  cases p with
  | @append a b f y _ _ _ _ _ spec ha hb hf hy hz same next =>
    have hc := slots_closed ha hb hf hz hy (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)
    have hl : holds ctx (slots a b f z y) [Loop.nilInput] := by
      intro d hd
      rw [List.mem_singleton] at hd
      subst d
      exact ⟨_,same _ hx,fun _ => rfl⟩
    exact next.change (fun _ g => run_ok hc hl spec.nil g)

theorem Pending.cons {h r : Spec.Term} (p : Pending ctx ts x t)
    (hx : Gives (call ctx x []) (.ctor ``List.cons [h,r])) (hh : Closed h) (hr : Closed r) :
    ∃ t', Closed t' ∧ Gives (call ctx t []) (.ctor ``List.cons [h,t']) ∧ Pending ctx ts r t' := by
  induction p generalizing r with
  | last same => exact ⟨_,hr,same _ hx,.last (fun _ g => g)⟩
  | @append a b f y x z t q zs spec ha hb hf hy hz same next ih =>
    let u := fill (slots a b f z r) q
    have hu : Closed u := fill_closed (slots_closed ha hb hf hz hr (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)) spec.closed
    have hl : holds ctx (slots a b f z y h r) [Loop.consInput] := by
      intro d hd
      rw [List.mem_singleton] at hd
      subst d
      exact ⟨_,same _ hx,fun _ => rfl⟩
    have he : Gives (call ctx (fill (slots a b f z y) q) []) (.ctor ``List.cons [h,u]) := by
      rw [←spec.fresh a b f z y h r .stuck]
      apply run_ok (slots_closed ha hb hf hz hy hh hr) hl spec.cons
      simp only [job, Loop.cons, List.map_cons, List.map_nil, tailPattern_eq spec]
      exact ⟨0,fun _ _ => rfl⟩
    obtain ⟨t',hc,hd,p'⟩ := ih he hu
    exact ⟨t',hc,hd,.append spec ha hb hf hr hz (fun _ g => g) p'⟩

theorem sim_cursor {k : Value → Action} {j : Job} (hw : w.ctx = ctx)
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hc : Closed t) (hx : Related w arg x) (args : ArgsRel w cs ts)
    (pend : Pending ctx ts x t) (n : Nat)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx t []) b → Sim ctx u (k v) j) :
    Sim ctx w (cursor n arg cs k) j := by
  induction n generalizing w arg x cs ts with
  | zero =>
    subst ctx
    exact .force (.cursor hc literal pend hx args.length args.each) next
  | succ n ih =>
    unfold cursor
    split <;> first | contradiction | skip
    all_goals first | rename_i he; cases Nat.succ.inj he | rename_i he _; cases Nat.succ.inj he
    · cases hx with
      | loop spec ha hb hf hz left =>
        exact ih hw left (.cons hz args)
          (.append (hw ▸ spec) ha hb hf.closed left.closed hz.closed (fun _ h => h) pend) next
    · cases args
      cases pend with
      | last same => exact sim_forceList literal hx (fun u v b g hv he => next u v b g hv (same b he))
    · refine sim_forceList literal hx ?_
      intro u v d g hv he
      cases hv <;> try exact .stuck
      rename_i _ _ _ fields
      split <;> try exact .stuck
      · rename_i h; cases h; cases fields
        cases args with
        | cons hz tail =>
          exact ih (g.1.symm.trans hw) (hz.ext g) (tail.ext g) (pend.skip he)
            (fun v a b e => next v a b (g.trans e))
      · rename_i h; cases h
        cases fields with | cons hh fields =>
        cases fields with | cons ht fields =>
        cases fields
        obtain ⟨t',hclosed,hd,p'⟩ := pend.cons he hh.closed ht.closed
        refine .delay .stuck fun _ hi => ?_
        have e := Ext.add hi .stuck
        have gu := g.trans e
        have hu := gu.1.symm.trans hw
        exact next _ _ _ gu (.ctor (.cons (hh.ext e)
          (.cons (.cursor hclosed (hu.symm ▸ literal) (hu.symm ▸ p') (ht.ext e)
            args.length (args.ext gu).each) .nil))) hd

theorem sim_stream {k : Value → Action} {j : Job} (hw : w.ctx = ctx)
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hx : Related w arg xs)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx xs []) b → Sim ctx u (k v) j) :
    Sim ctx w (stream arg k) j := by
  subst ctx
  have hc := hx.closed
  unfold stream
  split
  · cases hx with
    | loop spec ha hb hf hz left =>
      exact sim_cursor rfl literal hc left (.cons hz .nil)
        (.append spec ha hb hf.closed left.closed hz.closed (fun _ h => h) (.last (fun _ h => h))) _ next
  · cases hx with
    | cursor _ _ pend h len each =>
      exact sim_cursor rfl literal hc h (.ofPointwise len each) pend _ next
  · exact sim_forceList literal hx next

end Lean.Kernel.Nbe.Soundness
