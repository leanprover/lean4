/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.LoopProofs

/-!
Symbolic checks for the three ordering outcomes, repackaged ordering instances
and comparisons on keys. The key function is applied to the original arguments.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

variable {ctx : Context} {w : World} {ts : List Spec.Term}

theorem order_holds {σ : Nat → Spec.Term} {x y : Number}
    (hx : Gives (call ctx (σ 1) []) (.nat x.val))
    (hy : Gives (call ctx (σ 2) []) (.nat y.val))
    (hb : x.succ.fits ctx.maxBytes) :
    holds ctx σ (Order.test (decide (x.val < y.val)) (x.val == y.val)) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  rw [Number.fits_eq, Number.val_succ, decide_eq_true_eq] at hb
  intro d hd
  simp only [Order.test, List.mem_cons, List.not_mem_nil, or_false] at hd
  simp only [call] at hi hj
  rcases hd with rfl | rfl
  · refine ⟨.ctor (if x.val < y.val then ``Bool.true else ``Bool.false) [], ?_, fun _ => ?_⟩
    · simp only [job, List.map_cons, List.map_nil, fill]
      apply Gives.step
      refine ⟨max (i+2) j, fun n hn => ?_⟩
      have h : Spec.eval ctx.env ctx.maxBytes n (.app (.const ``Nat.succ 0) (σ 1)) [] =
          some (.nat (x.val+1)) := by
        obtain _ | _ | n := n <;> try omega
        change (do
          let .nat a ← Spec.eval ctx.env ctx.maxBytes n (σ 1) [] | none
          Spec.numeral ctx.maxBytes (a + 1)) = _
        simp [hi n (by omega), bind, Option.bind, Spec.numeral, show Spec.numBytes = numBytes from rfl, hb]
      simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, h, hj n (by omega), Spec.bool,
        bind, Option.bind, Nat.succ_le_iff]
    · simp [shape, Spec.unpack]
  · refine ⟨.ctor (if x.val == y.val then ``Bool.true else ``Bool.false) [], ?_, fun _ => rfl⟩
    simp only [job, List.map_cons, List.map_nil, fill]
    apply Gives.step
    refine ⟨max i j, fun n hn => ?_⟩
    simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi n (by omega), hj n (by omega),
      Spec.bool, bind, Option.bind]

abbrev Ordered (ctx : Context) (name : Name) (arity : Nat) (args : List Spec.Term) : Job :=
  fun n => Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity args

theorem sim_numbers {cx cy : Closure} {ty a b : Spec.Term}
    (hlt : run ctx.env ctx.maxBytes (Order.test true false) Order.start = some (.ctor ``Ordering.lt []))
    (heq : run ctx.env ctx.maxBytes (Order.test false true) Order.start = some (.ctor ``Ordering.eq []))
    (hgt : run ctx.env ctx.maxBytes (Order.test false false) Order.start = some (.ctor ``Ordering.gt []))
    (ha : Closed ty) (x : Related w cx a) (y : Related w cy b) :
    Sim ctx w (Order.numbers ctx (checkedNatLiteral ctx) cx cy)
      (Ordered ctx ``Ord.compare 1 [ty,.const ``instOrdNat 0,a,b]) := by
  refine .operand x ?_
  intro u m g hx
  refine .operand (y.ext g) ?_
  intro _ n _ hy
  unfold Order.compare
  split <;> try exact .stuck
  rename_i hb
  have hs := slots_closed ha x.closed y.closed (z := .stuck) (xs := .stuck)
    (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine .done (.ctor .nil) ?_
  have step := fun {v h} => run_ok (ctx := ctx) (v := v) (h := h) (p := Order.start) hs
    (order_holds hx hy hb)
  by_cases lt : m.val < n.val
  · simp only [lt, decide_true, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt), ↓reduceIte] at step ⊢
    exact (step (v := .ctor ``Ordering.lt []) hlt ⟨0,fun _ _ => rfl⟩).unapp.unapp.unapp.unapp.constant
  · simp only [lt, decide_false, ↓reduceIte] at step ⊢
    cases he : (m.val == n.val) <;> rw [he] at step
    · exact (step (v := .ctor ``Ordering.gt []) hgt ⟨0,fun _ _ => rfl⟩).unapp.unapp.unapp.unapp.constant
    · exact (step (v := .ctor ``Ordering.eq []) heq ⟨0,fun _ _ => rfl⟩).unapp.unapp.unapp.unapp.constant

theorem method_eq {self f : Closure} {s : Spec.Term} (h : Related w self s)
    (e : Order.method? self = some f) :
    ∃ a b, Closed a ∧ Related w f b ∧ s = .app (.app (.const ``Ord.mk 1) a) b := by
  unfold Order.method? at e
  split at e <;> try contradiction
  all_goals
    cases e
    cases h
    try cases ‹Related _ (.mk ..) _›
    have hc := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have hl := Locals.mk hc (by assumption)
    exact ⟨_,_,read_closed _ _ hc,hl.close _,rfl⟩

theorem unwrap_eq {f t i : Closure} {b : Spec.Term} (h : Related w f b)
    (e : Order.unwrap? f = some (t,i)) :
    ∃ u v, Related w t u ∧ Related w i v ∧ b = .app (.app (.const ``Ord.compare 1) u) v := by
  unfold Order.unwrap? at e
  split at e <;> try contradiction
  all_goals
    cases e
    cases h
    try cases ‹Related _ (.mk ..) _›
    have hc := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have hl := Locals.mk hc (by assumption)
    exact ⟨_,_,hl.close _,hl.close _,rfl⟩

theorem mapped_eq {f x : Closure} {u v : Spec.Term}
    (hf : Related w f u) (hx : Related w x v) :
    Related w (Order.mapped f x) (.app u v) := by
  unfold Order.mapped
  split <;> try exact related_mapHead hf hx
  rename_i n us _
  cases hf
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have l := empty.push hx
  exact Related.expr (e := .app (.const n us) (.bvar 0)) l.closed l.bound

def keyFunction (a b f : Spec.Term) : Spec.Term :=
  .app (.app (.app (.app (.const ``compareOn 2) a) b) (.const ``instOrdNat 0)) f

theorem key_closed {a b f : Spec.Term} (ha : Closed a) (hb : Closed b) (hf : Closed f) :
    Closed (keyFunction a b f) := by
  intro x i
  simp only [keyFunction, Spec.subst, ha x i, hb x i, hf x i]

theorem lookupKey_eq {name : Name} {f : Closure}
    (hr : run ctx.env ctx.maxBytes [] Order.record = some (.ctor ``Ord.mk [.hole 1]))
    (e : Order.lookupKey? ctx name = some f) :
    ∃ a b t, Closed a ∧ Closed b ∧ Related w f t ∧
      Gives (call ctx (.const name 0) []) (.ctor ``Ord.mk [keyFunction a b t]) := by
  unfold Order.lookupKey? at e
  split at e <;> try contradiction
  rename_i d hd
  split at e <;> try contradiction
  rename_i _ c _ _ a b g hg
  rw [guarded] at e
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at e
  obtain ⟨⟨⟨safe,levels⟩,hp⟩,e⟩ := e
  cases e
  have hc : ∀ i, Closed ((fun _ : Nat => Spec.Term.stuck) i) := fun _ _ _ => rfl
  have ha := read_closed a _ hc
  have hb := read_closed b _ hc
  have hf := read_closed g _ hc
  refine ⟨_,_,Spec.term g,ha,hb,.expr hc (by simp [local?_eq]),?_⟩
  have hs := slots_closed (read_closed c _ hc) (key_closed ha hb hf)
    (f := .stuck) (z := .stuck) (xs := .stuck) (x := .stuck) (t := .stuck)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  change (ConstantInfo.defnInfo d).levelParams.length = 0 at levels
  apply Gives.step
  simp only [Spec.step, Spec.constant, hp, hd, bind, Option.bind, guard, levels, safe, ↓reduceIte,
    pure, hg]
  exact run_ok hs (by simp [holds]) hr ⟨0,fun _ _ => rfl⟩

theorem key_eq {c f : Closure} {s : Spec.Term} (self : Related w c s)
    (hr : run ctx.env ctx.maxBytes [] Order.record = some (.ctor ``Ord.mk [.hole 1]))
    (e : Order.key? ctx c = some f) :
    ∃ a b t, Closed a ∧ Closed b ∧ Related w f t ∧
      Gives (call ctx s []) (.ctor ``Ord.mk [keyFunction a b t]) := by
  unfold Order.key? at e
  split at e <;> try contradiction
  all_goals
    cases self
    try cases ‹Related _ (.mk ..) _›
    exact lookupKey_eq hr e

theorem sim_order {name : Name} {arity : Nat} {cs : Args}
    {fallback : Args → Action} (hm : Order.check ctx name arity)
    (args : ArgsRel w cs ts)
    (slow : ∀ {ds us}, ArgsRel w ds us → Sim ctx w (fallback ds) (Ordered ctx name arity us)) :
    Sim ctx w (Order.apply ctx (checkedNatLiteral ctx) (name == ``compareOn) fallback cs)
      (Ordered ctx name arity ts) := by
  simp only [Order.check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨cases',hk⟩,hlt⟩,heq⟩,hgt⟩ := hm
  have keys : ∀ {a b f x y t u v}, Closed a → Closed b → Related w f t → Related w x u →
      Related w y v → Sim ctx w (Order.keys ctx (checkedNatLiteral ctx) f x y)
        (call ctx (keyFunction a b t) [u,v]) := by
    intro _ _ _ _ _ _ _ _ ha hb f x y
    have hs := slots_closed ha x.closed y.closed hb (xs := .const ``instOrdNat 0)
      (fun _ _ => rfl) f.closed (t := .stuck) (fun _ _ => rfl)
    refine .bindArg (mapped_eq f x) fun _ _ g fx => ?_
    refine .bindArg ((mapped_eq f y).ext g) fun _ _ e fy => ?_
    apply (sim_numbers hlt heq hgt ha (fx.ext e) fy).map
    intro v hv
    have step := run_ok (ctx := ctx) (v := v) hs (by simp [holds]) hk
    exact (step (.step hv)).unapp.unapp
  have original := slow args
  rcases cases' with ⟨⟨⟨⟨⟨rfl,rfl⟩,hw⟩,hl⟩,hg⟩,hr⟩ | ⟨rfl,rfl⟩
  · have direct : ∀ {a s x y t u v z}, Related w a t → Related w s u → Related w x v → Related w y z →
        Sim ctx w (Order.direct ctx (checkedNatLiteral ctx) fallback a s x y)
          (Ordered ctx ``Ord.compare 1 [t,u,v,z]) := by
      intro _ _ _ _ _ _ _ _ ha hs hx hy
      unfold Order.direct
      split
      · rename_i h
        rw [baseInstance_eq hs h]
        exact sim_numbers hlt heq hgt ha.closed hx hy
      split <;> try exact slow (.cons ha (.cons hs (.cons hx (.cons hy .nil))))
      rename_i e
      obtain ⟨_,_,_,hc,hd,hf,hself⟩ := key_eq hs hr e
      have hσ := slots_closed ha.closed hx.closed hy.closed hc hd (key_closed hc hd hf.closed) hs.closed
      apply (keys hc hd hf hx hy).map
      intro v hv
      have step := run_ok (ctx := ctx) (v := v) hσ (by simp [holds]) hg
      refine (step ?_).unapp.unapp.unapp.unapp.constant
      simp only [job, Order.projection, fill, slots]
      apply Gives.step
      apply Gives.step
      apply Gives.step
      unfold Order.layout at hl
      split at hl <;> try contradiction
      rename_i info he
      obtain ⟨i,hi⟩ := hself
      obtain ⟨j,hj⟩ := hv
      refine ⟨max i j, fun k hk => ?_⟩
      simp only [call] at hi hj
      simp [Spec.step, hi k (by omega), Spec.project, he, hl, hj k (by omega), guard, bind, Option.bind]
    simp only [Order.apply, beq_iff_eq, (show ``Ord.compare ≠ ``compareOn by intro h; cases h), ↓reduceIte]
    rcases args with _ | ⟨a, _ | ⟨self, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩ <;> try exact original
    dsimp only
    split <;> try exact direct a self x y
    rename_i h
    obtain ⟨_,h1,h2⟩ := obind.mp h
    obtain ⟨_,_,hc,hf,rfl⟩ := method_eq self h1
    obtain ⟨_,_,ht,hi,rfl⟩ := unwrap_eq hf h2
    have hs := slots_closed a.closed x.closed y.closed hc hi.closed ht.closed (t := .stuck) (fun _ _ => rfl)
    apply (direct ht hi x y).map
    intro v hv
    have step := run_ok (ctx := ctx) (v := v) hs (by simp [holds]) hw
    exact (step (.step hv)).unapp.unapp.unapp.unapp.constant
  · simp only [Order.apply, beq_self_eq_true, ↓reduceIte]
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨self, _ | ⟨f, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩⟩⟩ <;> try exact original
    dsimp only
    split <;> try exact original
    rename_i h
    rw [baseInstance_eq self h]
    apply (keys a.closed b.closed f x y).map
    intro _ hv
    exact hv.unapp.unapp.unapp.unapp.constant

namespace DecideNatProof
open Machine.DecideNat

theorem dispatch {a : Spec.Term} {x y : Expr} {ls : Array Closure} {σ : Nat → Spec.Term}
    {f op : Name} {u : Pattern}
    (ha : Closed a) (hl : Locals w ls σ)
    (h : run ctx.env ctx.maxBytes [] (start f) = some (.op op
      [u,.hole 2]))
    (e : Expr)
    (eq : fill (slots a (Spec.read x 0 σ) (Spec.read y 0 σ) a a) (u) =
      Spec.read e 0 σ) :
    Sim ctx w (.eval (.mk (.const op []) #[]) [close e ls,close y ls]) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) ``Decidable.decide 0
        [a,Spec.read (.app (.app (.const f []) x) y) 0 σ]) := by
  have hc := slots_closed ha (read_closed x _ hl.closed) (read_closed y _ hl.closed) ha ha
    (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)
  apply (Sim.call (Related.term w (.const op [])) (.cons (hl.close e) (.cons (hl.close y) .nil))).map
  intro b g
  have hj : Gives (job ctx (slots a (Spec.read x 0 σ) (Spec.read y 0 σ) a a)
      (.op op [u,.hole 2])) b := by
    rw [job, List.map_cons, eq]
    exact g
  have ok := run_ok hc (by simp [holds]) h hj
  simp only [start,fill] at ok
  exact ok.unapp.unapp.constant

theorem sim {name : Name} {arity : Nat} {cs : Args} {slow : Args → Action}
    (h : DecideNat.check ctx name arity) (args : ArgsRel w cs ts)
    (fallback : Sim ctx w (slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (DecideNat.apply slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  unfold DecideNat.check at h
  split at h <;> try contradiction
  rename_i hn
  simp at hn
  obtain ⟨rfl,rfl⟩ := hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases args with _ | ⟨a, _ | ⟨v, _ | _⟩⟩ <;> try exact fallback
  all_goals unfold DecideNat.apply; split <;> try exact fallback
  all_goals
    rename_i f x y ls heq
    cases heq
  all_goals
    cases v
    try cases ‹Related _ (.mk ..) _›
    have hc := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have hl := Locals.mk hc (by assumption)
    split <;> try exact fallback
    · exact dispatch (x := x) (y := y) a.closed hl h.1.1.1 (.app (.const ``Nat.succ []) x) rfl
    · exact dispatch (x := x) (y := y) a.closed hl h.1.1.2 x rfl
    · exact dispatch (x := x) (y := y) a.closed hl h.1.2 x rfl
    · exact dispatch (x := x) (y := y) a.closed hl h.2 x rfl

end DecideNatProof

end Lean.Kernel.Nbe.Soundness
