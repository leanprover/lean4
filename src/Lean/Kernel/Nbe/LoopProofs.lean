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
import all Lean.Kernel.Nbe.CursorProofs

/-!
A delayed recursive call represents the residual term returned by symbolic execution.
The original and recursive calls use the same one-step equations.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

variable {ctx : Context} {w : World} {op : Loop} {p q : Pattern}
  {a b f z xs : Spec.Term} {fn init arg : Closure}
  {t : Spec.Term} {ts : List Spec.Term} {v : Spec.Value}

theorem sim_delay_loop {k : Closure → Action} {j : Job}
    (spec : LoopSpec w.ctx op p) (ha : Closed a) (hb : Closed b)
    (hf : Related w fn f) (hz : Related w init z) (hx : Related w arg xs)
    (next : ∀ u c, Ext w u → Related u c (fill (slots a b f z xs) p) → Sim ctx u (k c) j) :
    Sim ctx w (.delay (.loop 0 op fn init arg) k) j := by
  let t := fill (slots a b f z xs) p
  refine .delay t fun i hi => next _ _ (Ext.add hi t) ?_
  have g := Ext.add hi t
  exact .loop spec ha hb (hf.ext g) (hz.ext g) (hx.ext g) (by simp [add,t])

theorem related_foldHead {hd : Closure} {x : Spec.Term}
    (hf : Related w fn f) (hz : Related w init z) (hh : Related w hd x) :
    Related w (.mk foldHead #[fn,init,hd]) (.app (.app f z) x) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have l := ((empty.push hf).push hz).push hh
  exact Related.expr (e := foldHead) l.closed l.bound

theorem sim_loop_cons {hd tl : Closure} {x t : Spec.Term}
    (spec : LoopSpec w.ctx op p) (ha : Closed a) (hb : Closed b)
    (hf : Related w fn f) (hz : Related w init z)
    (hh : Related w hd x) (ht : Related w tl t) (xs : Spec.Term) (h : op ≠ .filterMap)
    (hsl : ¬op.slice) (hpred : ¬op.predicate) :
    Sim ctx w (loopStep ctx op fn init (.ctor ``List.cons [hd,tl]))
      (job ctx (slots a b f z xs x t) (op.cons (tailPattern op p))) := by
  cases op <;> first | contradiction | exact absurd rfl hsl | exact absurd rfl hpred | skip
  all_goals simp only [loopStep, Loop.cons, job, List.map_cons, List.map_nil,
    fill, tailPattern_eq spec, updated, Loop.slice, Bool.false_eq_true, ↓reduceIte]
  · apply sim_delay_loop spec ha hb hf hz ht
    intro u y g hy
    exact .pure (.ctor (.cons (hh.ext g) (.cons hy .nil)))
  · apply Sim.bindArg (related_mapHead hf hh)
    intro u h g rh
    apply sim_delay_loop (g.1 ▸ spec) ha hb (hf.ext g) (hz.ext g) (ht.ext g)
    intro z y e hy
    exact .pure (.ctor (.cons (rh.ext e) (.cons hy .nil)))
  · apply sim_delay_loop spec ha hb hf hz ht
    intro u y g hy
    exact .applyClosure (hf.ext g) (.cons (hh.ext g) (.cons hy .nil))

  · apply Sim.bindArg (related_foldHead hf hz hh)
    intro u acc g hacc
    apply sim_delay_loop (g.1 ▸ spec) ha hb (hf.ext g) hacc (ht.ext g)
    intro z y e hy
    exact .call hy .nil
  · apply sim_delay_loop spec ha hb hf hz ht
    intro u y g hy
    refine .force hy ?_
    rintro z v b g' hv ⟨i,hi⟩
    cases hv <;> try exact .stuck
    rename_i n
    apply (sim_result n.succ).same
    refine ⟨i, fun k hk => ?_⟩
    simp only [hi k hk, Number.val_succ, bind, Option.bind]

  · apply sim_delay_loop spec ha hb hf hz ht
    intro u y g hy
    exact .call (.term _ (.const ``List.append [.zero])) (.cons (hf.ext g) (.cons (hh.ext g) (.cons hy .nil)))

theorem succCase_holds {σ : Nat → Spec.Term} {n : Number}
    (h : Gives (call ctx (σ 2) []) (.nat n.val))
    (hl : 1 ≤ n.val) (hf : n.fits ctx.maxBytes)
    (hp : σ 7 = .lit (.natVal n.pred.val)) :
    holds ctx σ Loop.succCase := by
  intro d hd
  simp [Loop.succCase] at hd
  have he : n.val = n.pred.val + 1 := by rw [Number.val_pred]; omega
  have hu : ∀ ind, shape ind (.nat n.val) = some (``Nat.succ, [σ 7]) := by
    intro ind
    rw [he, hp]
    rfl
  rcases hd with rfl | rfl
  · exact ⟨_,h,hu⟩
  · refine ⟨_,?_,hu⟩
    rw [job, hp]
    rw [Number.fits_eq, decide_eq_true_eq] at hf
    refine ⟨2, fun i hi => ?_⟩
    obtain _ | _ | i := i <;> try omega
    change Spec.numeral ctx.maxBytes (n.pred.val + 1) = some (.nat n.val)
    rw [← he]
    exact ite_eq_left hf

theorem sim_slice (hw : w.ctx = ctx) (spec : LoopSpec ctx op p)
    (ha : Closed a) (hb : Closed b)
    (hf : Related w fn f) (hz : Related w init z) (hx : Related w arg xs)
    (hn : run ctx.env ctx.maxBytes op.nilCase q = some op.nil)
    (hs : run ctx.env ctx.maxBytes op.consCase q = some (op.cons (tailPattern op p)))
    (hzero : op.slice → run ctx.env ctx.maxBytes Loop.zeroCase q = some op.zero)
    (fresh : ∀ x t y, fill (slots a b f z xs x t y) q = fill (slots a b f z xs) q)
    (slice : op.slice) :
    Sim ctx w (loopBody ctx op fn init arg) (call ctx (fill (slots a b f z xs) q) []) := by
  have he : op = .take ∨ op = .drop := by cases op <;> simp_all [Loop.slice]
  rw [loopBody, ite_eq_left slice]
  apply Sim.forceNat hf
  intro u n g hg
  split
  · rename_i hl
    rw [Number.leFrom_eq, decide_eq_true_eq] at hl
    split <;> try exact .stuck
    rename_i hfit
    let pred := Spec.Term.lit (.natVal n.pred.val)
    have hc : Closed pred := by intro _ _; rfl
    refine sim_forceList spec.literal (hx.ext g) ?_
    intro z' v b' e hv hxs
    cases hv <;> try exact .stuck
    rename_i name cs ts fields
    unfold loopStep
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      have hh := slots_closed ha hb hf.closed hz.closed hx.closed (x := .stuck) (t := .stuck)
        (by intro _ _; rfl) (by intro _ _; rfl) pred hc
      have hn' : holds ctx (slots a b f z xs .stuck .stuck pred) op.nilCase := by
        intro d hd
        rw [Loop.nilCase, ite_eq_left slice, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact ⟨_, hxs, fun _ => rfl⟩
        · exact succCase_holds (σ := slots a b f z xs .stuck .stuck pred) hg hl hfit rfl d hd
      rw [← fresh .stuck .stuck pred]
      apply Sim.map _ (fun _ => run_ok hh hn' hn)
      rcases he with rfl | rfl <;> exact .pure (.ctor .nil)
    · rename_i h; cases h
      cases fields with | @cons _ x _ _ hh fields =>
      cases fields with | @cons _ t _ _ ht fields =>
      cases fields
      have hclosed := slots_closed ha hb hf.closed hz.closed hx.closed hh.closed ht.closed pred hc
      have hcons : holds ctx (slots a b f z xs x t pred) op.consCase := by
        have hcase : op.consCase = Loop.consInput :: Loop.succCase := by
          rcases he with rfl | rfl <;> rfl
        intro d hd
        rw [hcase, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact ⟨_, hxs, fun _ => rfl⟩
        · exact succCase_holds (σ := slots a b f z xs x t pred) hg hl hfit rfl d hd
      rw [← fresh x t pred]
      apply Sim.map _ (fun _ => run_ok hclosed hcons hs)
      have hr : Related z' (.nat n.pred) pred := .nat
      have spec' : LoopSpec z'.ctx op p := (g.trans e).1.symm.trans hw ▸ spec
      rcases he with rfl | rfl <;>
        simp only [Loop.cons, job, List.map_cons, List.map_nil, tailPattern_eq spec, slice, ↓reduceIte,
          updated]
      · apply sim_delay_loop spec' ha hb hr (hz.ext (g.trans e)) ht
        intro _ _ g' hy
        exact .pure (.ctor (.cons (hh.ext g') (.cons hy .nil)))
      · apply sim_delay_loop spec' ha hb hr (hz.ext (g.trans e)) ht
        intro _ _ _ hy
        exact .call hy .nil
  · rename_i hl
    simp [Number.leFrom_eq] at hl
    rw [show n.val = 0 by omega] at hg
    have hc := slots_closed ha hb hf.closed hz.closed hx.closed
      (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)
    have hz' : holds ctx (slots a b f z xs) Loop.zeroCase := by
      intro d hd
      simp [Loop.zeroCase] at hd
      rcases hd with rfl | rfl
      · exact ⟨_,hg,fun _ => rfl⟩
      · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
    apply Sim.map _ (fun _ => run_ok hc hz' (hzero slice))
    rcases he with rfl | rfl
    · exact .pure (.ctor .nil)
    · exact .applyClosure (hx.ext g) .nil

def resultHead (op : Loop) (t : Pattern) (b : Bool) :=
  if b == decide (op = .any) then op.other t else op.cons t

theorem sim_predResult {hd tl : Closure} {x t : Spec.Term}
    (spec : LoopSpec w.ctx op p) (ha : Closed a) (hb : Closed b)
    (hf : Related w fn f) (hz : Related w init z)
    (hh : Related w hd x) (ht : Related w tl t) (xs : Spec.Term) (h : op.predicate) (v : Bool) :
    Sim ctx w (predicateResult op hd (.loop 0 op fn init tl) v)
      (job ctx (slots a b f z xs x t) (resultHead op (tailPattern op p) v)) := by
  cases op <;> try contradiction
  all_goals
    cases v <;> try exact .pure (.ctor .nil)
    all_goals
      simp [resultHead, predicateResult, Loop.other, Loop.cons, job,
        fill, tailPattern_eq spec, updated, Loop.slice]
      apply sim_delay_loop spec ha hb hf hz ht
      intro u y g hy
      first | exact .call hy .nil | exact .pure (.ctor (.cons (hh.ext g) (.cons hy .nil)))

theorem selectTag_ok {s : Builtin.Switch} {e : Expr} {σ : Nat → Spec.Term}
    (hσ : ∀ i, Closed (σ i))
    (hs : Builtin.derive (Builtin.subplan ctx 1) 0 32 ctx 128 (.node e []) [.input 0] = some s)
    (x : Expr) (n : Name) (τ : Nat → Spec.Term) (hτ : ∀ i, Closed (τ i))
    (h : selectTag s x = some n) :
    Gives (call ctx (Spec.read e 0 σ) [Spec.read x 0 τ]) (.ctor n []) := by
  let w : World := ⟨ctx, fun _ => none⟩
  have hf : ∀ fs, Related w ((Builtin.Slot.node e []).build #[.mk x #[]] ([] ++ fs))
      (Spec.read e 0 σ) := fun _ => node_iff.mpr ⟨_, ⟨hσ, by simp [binding_eq]⟩, rfl⟩
  have hx : Stable w #[.mk x #[]] [] [.input 0] [Spec.read x 0 τ] := by
    intro fs
    simp [Builtin.build, Builtin.Slot.build, Builtin.input, local?_eq]
    exact .cons (Related.expr (w := w) (e := x) (locals := #[]) hτ (by simp [local?_eq])) .nil
  have sim := sim_derive (prior := []) (subplan_ok ctx 1) 128 hs hf hx .nil
  simp only [selectTag] at h
  split at h <;> try contradiction
  rename_i hm
  split at h <;> try contradiction
  rename_i he
  split at h <;> try contradiction
  rename_i hr
  split at h <;> try contradiction
  rename_i hc
  split at h <;> try contradiction
  rename_i hg
  cases h
  have hshare : Builtin.shareMajor (.mk x #[]) = false := by
    unfold Builtin.shareMajor
    split <;> try rfl
    rename_i h
    cases h
    simp [local?_eq]
  simp [hm, Builtin.Slot.build, Builtin.input, local?_eq, Builtin.choose, hshare,
    Builtin.dispatch, Builtin.literal, he, hr, hc, hg, Builtin.BranchBody.run, Builtin.Leaf.run,
    Builtin.delay] at sim
  cases sim with
  | done rel ok =>
    cases rel with
    | ctor fields => cases fields; exact ok

theorem related_specializeTest (hw : w.ctx = ctx) (hf : Related w fn f) :
    Related w (specializeTest ctx fn) f := by
  subst ctx
  cases fn <;> try exact hf
  all_goals
    simp only [specializeTest]
    split <;> try exact hf
    rename_i s hs
    refine .selector hf ?_
    cases hf
    try cases ‹Related w (.mk _ _) f›
    all_goals exact selectTag_ok (by assumption) hs

theorem sim_testBody {b : Expr} {ls : Array Closure} {k : Value → Action} {j : Job}
    (h : Related w (.mk b ls) t)
    (next : ∀ u v r, Ext w u → ValRel u v r → Gives (call ctx t []) r →
      Sim ctx u (k v) j) : Sim ctx w (testBody b ls k) j := by
  unfold testBody
  split <;> try exact .force h next
  split <;> try exact .force h next
  exact .delayExpr h fun _ _ g r => .force r fun _ _ _ e => next _ _ _ (g.trans e)

theorem related_partial {e : Expr} {σ : Nat → Spec.Term} {hd : Closure} {x : Spec.Term}
    (he : small 6 e) (hh : Related w hd x) :
    Related w (.mk (.app e (.bvar 0)) #[hd]) (.app (Spec.read e 0 σ) x) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have l := empty.push hh
  rw [read_small he σ (push (fun _ => .stuck) x)]
  exact Related.expr (e := .app e (.bvar 0)) l.closed l.bound

theorem sim_testLambda {hd : Closure} {x : Spec.Term} {k : Value → Action} {j : Job}
    (hf : Related w fn f) (hh : Related w hd x)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx (.app f x) []) b →
      Sim ctx u (k v) j) : Sim ctx w (testLambda fn hd k) j := by
  unfold testLambda
  dsimp only
  split <;> try exact .force (related_mapHead hf hh) next
  all_goals
    split <;> try exact .force (related_mapHead hf hh) next
    cases hf
    try cases ‹Related _ (.mk ..) _›
    try
      have h := ‹(_ && small 6 _) = true›
      exact sim_testBody (related_partial (Bool.and_eq_true _ _ |>.mp h).2 hh) next
  all_goals
    have hs := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have hl := (Locals.mk (w := w) hs (by assumption)).push hh
    refine sim_testBody (.expr hl.closed hl.bound) ?_
    intro u v d e hv he
    apply next _ _ _ e hv
    apply Gives.step
    apply Gives.step
    change Gives (call ctx (Spec.subst (Spec.read _ 1 _) x 0) []) _
    rw [read_push _ _ hs]
    exact he

theorem sim_testTag {hd : Closure} {x : Spec.Term} {k : Value → Action} {j : Job}
    (hw : w.ctx = ctx) (hf : Related w fn f) (hh : Related w hd x)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx (.app f x) []) b →
      Sim ctx u (k v) j) : Sim ctx w (testTag fn hd k) j := by
  cases fn <;> try exact sim_testLambda hf hh next
  cases hf with
  | selector hfn ok =>
    subst ctx
    cases hd <;> try exact sim_testLambda hfn hh next
    all_goals
      simp only [testTag]
      split <;> try exact sim_testLambda hfn hh next
      rename_i name hn
      cases hh
      try cases ‹Related w (.mk _ _) x›
      all_goals exact next w _ _ (.refl _) (.ctor .nil) (Gives.step (ok _ name _ (by assumption) hn))

theorem sim_predicate {hd tl : Closure} {x t : Spec.Term}
    (hw : w.ctx = ctx) (spec : LoopSpec ctx op p)
    (ha : Closed a) (hb : Closed b) (hf : Related w fn f) (hz : Related w init z)
    (hh : Related w hd x) (ht : Related w tl t) (hx : Closed xs)
    (he : Gives (call ctx xs []) (.ctor ``List.cons [x,t]))
    (hs : run ctx.env ctx.maxBytes op.consCase q = some (op.cons (tailPattern op p)))
    (ho : op.predicate → run ctx.env ctx.maxBytes op.otherCase q = some (op.other (tailPattern op p)))
    (fresh : ∀ x t y, fill (slots a b f z xs x t y) q = fill (slots a b f z xs) q)
    (hp : op.predicate) :
    Sim ctx w (loopStep ctx op fn init (.ctor ``List.cons [hd,tl]))
      (call ctx (fill (slots a b f z xs) q) []) := by
  have hc := slots_closed ha hb hf.closed hz.closed hx hh.closed ht.closed
  have step : ∀ (u : World), Ext w u → ∀ v : Bool,
      Gives (call ctx (.app f x) []) (.ctor (if v then ``Bool.true else ``Bool.false) []) →
      Sim ctx u (predicateResult op hd (.loop 0 op fn init tl) v)
        (call ctx (fill (slots a b f z xs) q) []) := by
    intro u g v hv
    have hc' : holds ctx (slots a b f z xs x t) (Loop.predCase v) := by
      intro d h
      simp only [Loop.predCase, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_,he,fun _ => rfl⟩
      · exact ⟨_,hv.unapp,fun _ => rfl⟩
    have hr : run ctx.env ctx.maxBytes (Loop.predCase v) q =
        some (resultHead op (tailPattern op p) v) := by
      specialize ho hp
      cases op <;> try contradiction
      all_goals cases v <;> first | exact hs | exact ho
    rw [← fresh x t .stuck]
    apply Sim.map _ (fun _ => run_ok hc hc' hr)
    exact sim_predResult (g.1.symm.trans hw ▸ spec) ha hb (hf.ext g) (hz.ext g) (hh.ext g) (ht.ext g) xs hp v
  have eq : loopStep ctx op fn init (.ctor ``List.cons [hd,tl]) =
      testLambda fn hd (fun
        | .ctor ``Bool.true [] => predicateResult op hd (.loop 0 op fn init tl) true
        | .ctor ``Bool.false [] => predicateResult op hd (.loop 0 op fn init tl) false
        | _ => .stuck) := by cases op <;> first | rfl | contradiction
  rw [eq]
  refine sim_testLambda hf hh ?_
  intro u v b g hv he
  cases hv <;> try exact .stuck
  rename_i name cs ts fields
  split <;> try exact .stuck
  · rename_i h; cases h; cases fields; exact step u g true he
  · rename_i h; cases h; cases fields; exact step u g false he

theorem sim_loop (hw : w.ctx = ctx) (spec : LoopSpec ctx op p)
    (ha : Closed a) (hb : Closed b)
    (hf : Related w fn f) (hz : Related w init z) (hx : Related w arg xs)
    (hn : run ctx.env ctx.maxBytes op.nilCase q = some op.nil)
    (hs : run ctx.env ctx.maxBytes op.consCase q = some (op.cons (tailPattern op p)))
    (hzero : op.slice → run ctx.env ctx.maxBytes Loop.zeroCase q = some op.zero)
    (ho : op.predicate → run ctx.env ctx.maxBytes op.otherCase q = some (op.other (tailPattern op p)))
    (hk : op = .filterMap → run ctx.env ctx.maxBytes Loop.skipCase q = some (.jump (tailPattern op p)))
    (fresh : ∀ x t y, fill (slots a b f z xs x t y) q = fill (slots a b f z xs) q) :
    Sim ctx w (loopBody ctx op fn init arg) (call ctx (fill (slots a b f z xs) q) []) := by
  by_cases hsl : op.slice
  · exact sim_slice hw spec ha hb hf hz hx hn hs hzero fresh hsl
  rw [loopBody, ite_eq_right hsl]
  refine sim_stream hw spec.literal hx ?_
  intro u v b' g hv he
  cases hv <;> try exact .stuck
  rename_i name cs ts fields
  unfold loopStep
  split <;> try exact .stuck
  · rename_i h; cases h; cases fields
    have hc := slots_closed ha hb hf.closed hz.closed hx.closed
      (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)
    have holdsNil : holds ctx (slots a b f z xs) op.nilCase := by
      intro a ha
      rw [Loop.nilCase, ite_eq_right hsl, List.mem_singleton] at ha
      subst a
      exact ⟨_,he,fun _ => rfl⟩
    apply Sim.map _ (fun _ => run_ok hc holdsNil hn)
    cases op <;> try exact absurd rfl hsl
    · exact .applyClosure (hz.ext g) .nil
    · exact .pure (.ctor .nil)
    · exact .applyClosure (hz.ext g) .nil
    · exact .applyClosure (hz.ext g) .nil
    · exact sim_numeral _ |>.map (fun _ h => by
        obtain ⟨k,hk⟩ := h
        have h0 := hk k (by omega)
        simp only [Spec.numeral] at h0
        split at h0 <;> first | contradiction | exact ⟨0,fun _ _ => h0⟩)
    · exact .pure (.ctor .nil)
    all_goals exact .pure (.ctor .nil)
  · rename_i h; cases h
    cases fields with | @cons _ x _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    have hc := slots_closed ha hb hf.closed hz.closed hx.closed hh.closed ht.closed
    by_cases hpred : op.predicate
    · exact sim_predicate (g.1.symm.trans hw) spec ha hb (hf.ext g) (hz.ext g)
        hh ht hx.closed he hs ho fresh hpred
    by_cases hop : op = .filterMap
    · subst op
      refine sim_testTag (g.1.symm.trans hw) (hf.ext g) hh ?_
      intro w' v b' e hv hopt
      cases hv <;> try exact .stuck
      rename_i name cs ts fields
      split <;> try exact .stuck
      · rename_i h; cases h; cases fields
        have hskip : holds ctx (slots a b f z xs x t) Loop.skipCase := by
          intro d hd
          simp [Loop.skipCase] at hd
          rcases hd with rfl | rfl
          · exact ⟨_,he,fun _ => rfl⟩
          · exact ⟨_, hopt.unapp, fun _ => rfl⟩
        rw [← fresh x t .stuck]
        apply Sim.map _ (fun _ => run_ok hc hskip (hk rfl))
        simp only [job, tailPattern_eq spec, updated, Loop.slice, Bool.false_eq_true, ↓reduceIte]
        apply sim_delay_loop ((g.trans e).1.symm.trans hw ▸ spec) ha hb
          (hf.ext (g.trans e)) (hz.ext (g.trans e)) (ht.ext e)
        intro _ _ _ hy
        exact .call hy .nil
      · rename_i h; cases h
        cases fields with | @cons _ y _ _ hy fields =>
        cases fields
        have hkeep : holds ctx (slots a b f z xs x t y) Loop.filterMap.consCase := by
          intro d hd
          simp [Loop.consCase] at hd
          rcases hd with rfl | rfl
          · exact ⟨_,he,fun _ => rfl⟩
          · exact ⟨_, hopt.unapp, fun _ => rfl⟩
        have hcy := slots_closed ha hb hf.closed hz.closed hx.closed hh.closed ht.closed y hy.closed
        rw [← fresh x t y]
        apply Sim.map _ (fun _ => run_ok hcy hkeep hs)
        simp only [job, Loop.cons, List.map_cons, List.map_nil, tailPattern_eq spec, updated, Loop.slice, Bool.false_eq_true, ↓reduceIte]
        apply sim_delay_loop ((g.trans e).1.symm.trans hw ▸ spec) ha hb
          (hf.ext (g.trans e)) (hz.ext (g.trans e)) (ht.ext e)
        intro _ _ g' hr
        exact .pure (.ctor (.cons (hy.ext g') (.cons hr .nil)))
    · have hcons : holds ctx (slots a b f z xs x t) op.consCase := by
        intro d hd
        have hc : op.consCase = [Loop.consInput] := by cases op <;> first | rfl | contradiction | exact absurd rfl hsl | exact absurd rfl hpred
        rw [hc, List.mem_singleton] at hd
        subst d
        exact ⟨_,he,fun _ => rfl⟩
      rw [← fresh x t .stuck]
      apply Sim.map _ (fun _ => run_ok hc hcons hs)
      exact sim_loop_cons (ctx := ctx) (g.1.symm.trans hw ▸ spec) ha hb (hf.ext g) (hz.ext g) hh ht xs hop hsl hpred

theorem Gives.constant {name : Name} {arity : Nat} (h : Gives (call ctx (.const name arity) ts) v) :
    Gives (fun n => Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n)
      name arity ts) v := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, fun n hn => hi (n+1) (by omega)⟩

theorem sim_length {j : Job} (hw : w.ctx = ctx) (spec : LoopSpec ctx .length p) (ha : Closed a)
    (hx : Related w arg xs)
    (hn : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.num 0))
    (hs : run ctx.env ctx.maxBytes [Loop.consInput] q = some (.inc (tailPattern .length p)))
    (fresh : ∀ x t, fill (slots a a a a xs x t) q = fill (slots a a a a xs) q)
    (fuel acc : Nat)
    (done : ∀ n, numBytes (n+acc) ≤ ctx.maxBytes →
      Gives (call ctx (fill (slots a a a a xs) q) []) (.nat n) → Gives j (.nat (n+acc))) :
    Sim ctx w (lengthLoop ctx fuel acc arg) j := by
  induction fuel generalizing w arg xs q acc with
  | zero => exact .stuck
  | succ fuel ih =>
    rw [lengthLoop]
    refine sim_stream hw spec.literal hx ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i _ _ _ fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      unfold numeral
      split <;> try exact .stuck
      rename_i hsize
      have hc := slots_closed ha ha ha ha hx.closed (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl)
      have hl : holds ctx (slots a a a a xs) [Loop.nilInput] := by
        intro x h
        rw [List.mem_singleton] at h
        subst x
        exact ⟨_,he,fun _ => rfl⟩
      have h := done 0 (by simpa using hsize) (run_ok hc hl hn ⟨0,fun _ _ => rfl⟩)
      rw [Nat.zero_add] at h
      exact .done .nat h
    · rename_i h; cases h
      cases fields with | @cons _ x _ _ hh fields =>
      cases fields with | @cons _ t _ _ ht fields =>
      cases fields
      have hc := slots_closed ha ha ha ha hx.closed hh.closed ht.closed
      have hl : holds ctx (slots a a a a xs x t) [Loop.consInput] := by
        intro x h
        rw [List.mem_singleton] at h
        subst x
        exact ⟨_,he,fun _ => rfl⟩
      have more : ∀ n, numBytes (n+(acc+1)) ≤ ctx.maxBytes →
          Gives (call ctx (fill (slots a a a a t) p) []) (.nat n) →
          Gives j (.nat (n+(acc+1))) := by
        intro n hsize hg
        rw [show n+(acc+1) = n+1+acc by omega] at hsize ⊢
        apply done _ hsize
        rw [← fresh x t]
        apply run_ok hc hl hs
        apply NumericProof.add_one_ok
        · rw [tailPattern_eq spec]; exact hg
        · exact Nat.le_trans (Number.numBytes_mono (Nat.le_add_right _ _)) hsize
      split
      · exact .delay .stuck fun _ hi => ih ((g.trans (Ext.add hi .stuck)).1.symm.trans hw) (ht.ext (Ext.add hi _)) spec.nil spec.cons
          (fun _ _ => spec.fresh ..) (acc+1) more
      · exact ih (g.1.symm.trans hw) ht spec.nil spec.cons (fun _ _ => spec.fresh ..) (acc+1) more

theorem sim_startLoop {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action}
    (hw : w.ctx = ctx) (hd : Loop.detect? ctx.env ctx.maxBytes name arity = some op)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (startLoop ctx op fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  obtain ⟨hf, p, spec, hn, hs, hzero, ho, hk⟩ := detect_ok hd
  unfold Loop.find? at hf
  split at hf <;> try contradiction
  · cases hf
    rcases args with _ | ⟨a, _ | ⟨x, _ | ⟨z, _ | _⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed a.closed z z x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.constant
  · cases hf
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨f, _ | ⟨x, _ | _⟩⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed b.closed f f x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.unapp.constant
  · cases hf
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨f, _ | ⟨z, _ | ⟨x, _ | _⟩⟩⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed b.closed f z x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.unapp.unapp.constant

  · cases hf
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨f, _ | ⟨z, _ | ⟨x, _ | _⟩⟩⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed b.closed f z x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.unapp.unapp.constant

  · cases hf
    rcases args with _ | ⟨a, _ | ⟨x, _ | _⟩⟩ <;> try exact slow
    apply sim_length hw spec a.closed x hn hs (fun _ _ => rfl) 100000000 0
    intro v _ h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.constant

  · cases hf
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨f, _ | ⟨x, _ | _⟩⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed b.closed (related_specializeTest hw f) f x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.unapp.constant

  · cases hf
    rcases args with _ | ⟨a, _ | ⟨n, _ | ⟨x, _ | _⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed a.closed n a x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.constant
  · cases hf
    rcases args with _ | ⟨a, _ | ⟨n, _ | ⟨x, _ | _⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed a.closed n a x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.constant

  · cases hf
    rcases args with _ | ⟨a, _ | ⟨x, _ | ⟨f, _ | _⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed a.closed f f x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.constant
  · cases hf
    rcases args with _ | ⟨a, _ | ⟨x, _ | ⟨f, _ | _⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed a.closed f f x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.constant
  · cases hf
    rcases args with _ | ⟨a, _ | ⟨f, _ | ⟨x, _ | _⟩⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed a.closed f f x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.unapp.constant
  · cases hf
    rcases args with _ | ⟨a, _ | ⟨x, _ | _⟩⟩ <;> try exact slow
    apply (sim_loop hw spec a.closed a.closed a a x hn hs hzero ho hk (fun _ _ _ => rfl)).map
    intro v h
    simp only [Loop.start, fill] at h
    exact h.unapp.unapp.constant

theorem baseInstance_eq {c : Closure} {name : Name} (h : Related w c t)
    (hb : baseInstance name c) : t = .const name 0 := by
  unfold baseInstance at hb
  split at hb <;> try contradiction
  · cases h; rw [beq_iff_eq.mp hb]; rfl
  · cases h with
    | shared _ _ body => cases body; rw [beq_iff_eq.mp hb]; rfl

theorem accepts_eq {c : Closure} {m : Derive.Method} (h : Related w c t)
    (ha : accepts m c) :
    ∃ ty, Closed ty ∧ t = .app (.app (.const m.wrapper 1) ty) (.const m.base 0) := by
  unfold accepts at ha
  split at ha <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
  · cases h with | expr hc hb =>
    have hl := Locals.mk hc hb
    simp only [Spec.read, ha.1, baseInstance_eq (hl.close _) ha.2]
    exact ⟨_,read_closed _ _ hc,rfl⟩
  · cases h with | shared _ _ body =>
    cases body with | expr hc hb =>
    have hl := Locals.mk hc hb
    simp only [Spec.read, ha.1, baseInstance_eq (hl.close _) ha.2]
    exact ⟨_,read_closed _ _ hc,rfl⟩

theorem sim_method {m : Machine.Method} {name : Name} {arity : Nat} {cs : Args}
    {fallback : Args → Action} (hm : method? ctx name arity = some m)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (m.run fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨self, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩⟩⟩ <;> try exact slow
  rw [Machine.Method.run]
  split <;> try exact slow
  rename_i h
  rw [method?, guarded] at hm
  obtain ⟨ha, hm⟩ := hm
  simp at ha
  subst arity
  rw [obind] at hm
  obtain ⟨spec,_,hm⟩ := hm
  split at hm <;> try contradiction
  rename_i prim hp
  rw [obind] at hm
  obtain ⟨fn,hfn,hm⟩ := hm
  cases hm
  obtain ⟨ty,hc,rfl⟩ := accepts_eq self h
  have hs := slots_closed a.closed b.closed c.closed hc x.closed y.closed
    (t := .stuck) (by intro _ _; rfl)
  have he := primitives ctx prim 0
  rw [hfn] at he
  cases hspec : Spec.primitive? ctx.env ctx.maxBytes prim 0 <;> rw [hspec] at he <;> try contradiction
  apply (he (.cons x (.cons y .nil))).map
  intro v hv
  have hres := run_ok (ctx := ctx) (v := v) hs (c := []) (by simp [holds]) hp
  simp only [Derive.Method.test, fill] at hres
  apply Gives.constant
  refine (hres ?_).unapp.unapp.unapp.unapp.unapp.unapp
  simp only [job, Spec.constant, hspec]
  exact hv


namespace LookupProof

open Derive.Lookup

theorem fresh (p : Pattern) (a i xs x t y : Spec.Term) :
    fill (slots a a i a xs x t y) (p.replace rename) =
    fill (slots a a i a xs) (p.replace rename) := by
  rw [fill_replace, fill_replace]
  congr 1
  funext k
  unfold rename
  split <;> try rfl
  split <;> rfl

theorem tail (p : Pattern) (a i xs x t y : Spec.Term) :
    fill (slots a a i a xs x t y) ((p.replace rename).replace Loop.drop.update) =
    fill (slots a a y a t) (p.replace rename) := by
  rw [fill_replace, fill_replace, fill_replace]
  congr 1
  funext k
  unfold rename
  split <;> try rfl
  split <;> rfl

theorem loop (ha : Closed a) (hf : Closed f) (hx : Related w arg xs)
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (recEq : equations ctx.env ctx.maxBytes (p.replace rename) (p.replace rename))
    (eq : equations ctx.env ctx.maxBytes (p.replace rename) q)
    (free : ∀ x t y, fill (slots a a f a xs x t y) q = fill (slots a a f a xs) q)
    (fuel i : Nat) (val : Gives (call ctx f []) (.nat i)) (fit : numBytes i ≤ ctx.maxBytes) :
    Sim ctx w (lookupLoop fuel i arg) (call ctx (fill (slots a a f a xs) q) []) := by
  induction fuel generalizing i w q arg f xs with
  | zero => exact .stuck
  | succ fuel ih =>
    simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at eq
    rw [lookupLoop]
    refine sim_forceList literal hx ?_
    intro u v b g hv hxs
    cases hv <;> try exact .stuck
    rename_i name cs ts fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      have empty : Closed .stuck := by intro _ _; rfl
      have hn : holds ctx (slots a a f a xs) [Loop.nilInput] := by
        intro z hz
        simp at hz
        subst z
        exact ⟨_,hxs,fun _ => rfl⟩
      apply Sim.map _ (fun _ => run_ok (slots_closed ha ha hf ha hx.closed empty empty) hn eq.1.1)
      exact .pure (.ctor .nil)
    · rename_i h; cases h
      cases fields with | @cons _ x _ _ hh fields =>
      cases fields with | @cons _ t _ _ ht fields =>
      cases fields
      split
      · rename_i hz
        rw [beq_iff_eq.mp hz] at val
        have hzero : holds ctx (slots a a f a xs x t) (Loop.consInput :: Loop.zeroCase) := by
          intro d hd
          simp [Loop.zeroCase] at hd
          rcases hd with rfl | rfl | rfl
          · exact ⟨_,hxs,fun _ => rfl⟩
          · exact ⟨_,val,fun _ => rfl⟩
          · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
        rw [← free x t .stuck]
        apply Sim.map _ (fun _ => run_ok (slots_closed ha ha hf ha hx.closed hh.closed ht.closed) hzero eq.1.2)
        exact .pure (.ctor (.cons hh .nil))
      · rename_i hz
        rw [beq_iff_eq] at hz
        let y := Spec.Term.lit (.natVal (i-1))
        have hy : Closed y := by intro _ _; rfl
        have hs : holds ctx (slots a a f a xs x t y) (Loop.consInput :: Loop.succCase) := by
          intro d hd
          rw [List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact ⟨_,hxs,fun _ => rfl⟩
          · apply succCase_holds (σ := slots a a f a xs x t y) (n := .lit i) val _ _ _ d hd
            · change 1 ≤ i; omega
            · rw [Number.fits_eq, decide_eq_true_eq]; exact fit
            · rw [Number.val_pred]; rfl
        rw [← free x t y]
        apply Sim.map _ (fun _ => run_ok (slots_closed ha ha hf ha hx.closed hh.closed ht.closed y hy) hs eq.2)
        rw [job,tail]
        have step := fun {w' : World} {c : Closure} (ht' : Related w' c t) =>
          ih hy ht' recEq (fresh p a y t) (i-1) (.step ⟨0,fun _ _ => rfl⟩)
            (Nat.le_trans (Number.numBytes_mono (Nat.sub_le ..)) fit)
        split
        · exact .delay .stuck fun _ hi => step (ht.ext (Ext.add hi _))
        · exact step ht

theorem start {name : Name} {arity : Nat} {cs : Args}
    (h : Lookup.check ctx.env ctx.maxBytes name arity) (args : ArgsRel w cs ts) :
    Sim ctx w (indexList ctx cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  unfold Lookup.check at h
  split at h <;> try contradiction
  rename_i hn
  simp at hn
  obtain ⟨rfl,rfl⟩ := hn
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases args with _ | ⟨a, _ | ⟨xs, _ | ⟨i, _ | _⟩⟩⟩ <;> try exact .stuck
  apply Sim.forceNat i
  intro u n g v
  split <;> try exact .stuck
  rename_i fit
  rw [Number.fits_eq, decide_eq_true_eq] at fit
  apply (loop a.closed i.closed (xs.ext g) h.2 h.1.2 h.1.1 (fun _ _ _ => rfl) 100000000 n.val v fit).map
  intro b ok
  simp only [Lookup.start,fill] at ok
  exact ok.unapp.unapp.unapp.constant

end LookupProof

end Lean.Kernel.Nbe.Soundness
