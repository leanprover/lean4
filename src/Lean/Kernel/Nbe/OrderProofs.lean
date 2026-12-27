/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.CharacterProofs
import all Lean.Kernel.Nbe.Character
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.Plan
import all Lean.Kernel.Nbe.PlanProofs

/-!
Symbolic checks for the three ordering outcomes, repackaged ordering instances
and comparisons on keys. The key function is applied to the original arguments.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

variable {ctx : Context} {w : World} {ts : List Spec.Term}

theorem order_holds {σ : Nat → Spec.Term} {x y u v : Pattern} {m n : Nat}
    (hx : Gives (call ctx (fill σ x) []) (.nat m))
    (hy : Gives (call ctx (fill σ y) []) (.nat n))
    (hu : Gives (call ctx (fill σ u) []) (.nat m))
    (hv : Gives (call ctx (fill σ v) []) (.nat n))
    (hb : numBytes (m+1) ≤ ctx.maxBytes) :
    holds ctx σ (Order.testWith x y u v (decide (m < n)) (m == n)) := by
  intro d hd
  simp only [Order.testWith, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    simp only [call] at hi hj
    refine ⟨.ctor (if m < n then ``Bool.true else ``Bool.false) [], ?_, fun _ => ?_⟩
    · simp only [job, List.map_cons, List.map_nil, fill]
      apply Gives.step
      refine ⟨max (i+2) j, fun k hk => ?_⟩
      have h : Spec.eval ctx.env ctx.maxBytes k (.app (.const ``Nat.succ 0) (fill σ x)) [] =
          some (.nat (m+1)) := by
        obtain _ | _ | k := k <;> try omega
        change (do
          let .nat a ← Spec.eval ctx.env ctx.maxBytes k (fill σ x) [] | none
          Spec.numeral ctx.maxBytes (a + 1)) = _
        simp [hi k (by omega), bind, Option.bind, Spec.numeral, show Spec.numBytes = numBytes from rfl, hb]
      simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, h, hj k (by omega), Spec.bool,
        bind, Option.bind, Nat.succ_le_iff]
    · simp [shape, Spec.unpack]
  · obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := hv
    simp only [call] at hi hj
    refine ⟨.ctor (if m == n then ``Bool.true else ``Bool.false) [], ?_, fun _ => rfl⟩
    simp only [job, List.map_cons, List.map_nil]
    apply Gives.step
    refine ⟨max i j, fun k hk => ?_⟩
    simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi k (by omega), hj k (by omega),
      Spec.bool, bind, Option.bind]

def orderName (m n : Nat) : Name :=
  if m < n then ``Ordering.lt else if m == n then ``Ordering.eq else ``Ordering.gt

theorem order_result {σ : Nat → Spec.Term} {x y u v p : Pattern} {m n : Nat}
    (hs : ∀ i, Closed (σ i))
    (hx : Gives (call ctx (fill σ x) []) (.nat m))
    (hy : Gives (call ctx (fill σ y) []) (.nat n))
    (hu : Gives (call ctx (fill σ u) []) (.nat m))
    (hv : Gives (call ctx (fill σ v) []) (.nat n))
    (hb : numBytes (m+1) ≤ ctx.maxBytes)
    (hlt : run ctx.env ctx.maxBytes (Order.testWith x y u v true false) p = some (.ctor ``Ordering.lt []))
    (heq : run ctx.env ctx.maxBytes (Order.testWith x y u v false true) p = some (.ctor ``Ordering.eq []))
    (hgt : run ctx.env ctx.maxBytes (Order.testWith x y u v false false) p = some (.ctor ``Ordering.gt [])) :
    Gives (call ctx (fill σ p) []) (.ctor (orderName m n) []) := by
  refine run_ok hs (order_holds hx hy hu hv hb) (h := .ctor (orderName m n) []) ?_ ⟨0,fun _ _ => rfl⟩
  unfold orderName
  by_cases lt : m < n
  · simp only [lt, decide_true, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt lt), ↓reduceIte]
    exact hlt
  · simp only [lt, decide_false, ↓reduceIte]
    cases m == n
    · exact hgt
    · exact heq

def byteVal (t : Spec.Term) : Spec.Term := .proj ``Fin 0 (.proj ``BitVec 0 (.proj ``UInt8 0 t))

theorem byte_order {a t s : Spec.Term} {m n : Nat}
    (hc : Order.checkByte ctx) (ha : Closed a) (ht : Closed t) (hs : Closed s)
    (hx : Gives (call ctx (byteVal t) []) (.nat m))
    (hy : Gives (call ctx (byteVal s) []) (.nat n))
    (hb : numBytes (m+1) ≤ ctx.maxBytes) :
    Gives (call ctx (.app (.app (.const ``Ord.compare 1) a) (.const ``UInt8.instOrd 0)) [t,s])
      (.ctor (orderName m n) []) := by
  simp only [Order.checkByte, Id.run, pure] at hc
  split at hc <;> try contradiction
  split at hc <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,hlt⟩,heq⟩,hgt⟩ := hc
  have hσ := slots_closed ha ht hs ha ha ha ha
  have r := order_result hσ (run_ok hσ (by simp [holds]) h₁ hx)
    (run_ok hσ (by simp [holds]) h₂ hy) (run_ok hσ (by simp [holds]) h₃ hx)
    (run_ok hσ (by simp [holds]) h₄ hy) hb hlt heq hgt
  exact r.unapp.unapp

theorem unbox_eq {c : Closure} {t : Spec.Term} (h : Related w c t) :
    Related w (Order.unbox c) (byteVal t) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have l := empty.push h
  exact Related.expr (e := .proj ``Fin 0 (.proj ``BitVec 0 (.proj ``UInt8 0 (.bvar 0)))) l.closed l.bound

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
  rw [Number.fits_eq, Number.val_succ, decide_eq_true_eq] at hb
  have r := order_result (x := .hole 1) (y := .hole 2) (u := .hole 1) (v := .hole 2)
    hs hx hy hx hy hb hlt heq hgt
  exact r.unapp.unapp.unapp.unapp.constant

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
    Sim ctx w (Order.apply ctx (checkedNatLiteral ctx) (name == ``compareOn)
      (Thunk.mk fun _ => Order.checkByte ctx) (Thunk.mk fun _ => Order.checkKey ctx) fallback cs)
      (Ordered ctx name arity ts) := by
  simp only [Order.check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨cases',hlt⟩,heq⟩,hgt⟩ := hm
  have keys : Order.checkKey ctx → ∀ {a b f x y t u v}, Closed a → Closed b → Related w f t → Related w x u →
      Related w y v → Sim ctx w (Order.keys ctx (checkedNatLiteral ctx) f x y)
        (call ctx (keyFunction a b t) [u,v]) := by
    intro hk _ _ _ _ _ _ _ _ ha hb f x y
    rw [Order.checkKey, decide_eq_true_eq] at hk
    have hs := slots_closed ha x.closed y.closed hb (xs := .const ``instOrdNat 0)
      (fun _ _ => rfl) f.closed (t := .stuck) (fun _ _ => rfl)
    refine .bindArg (mapped_eq f x) fun _ _ g fx => ?_
    refine .bindArg ((mapped_eq f y).ext g) fun _ _ e fy => ?_
    apply (sim_numbers hlt heq hgt ha (fx.ext e) fy).map
    intro v hv
    have step := run_ok (ctx := ctx) (v := v) hs (by simp [holds]) hk
    exact (step (.step hv)).unapp.unapp
  have original := slow args
  rcases cases' with ⟨⟨⟨⟨⟨rfl,rfl⟩,hw⟩,hl⟩,hg⟩,hr⟩ | ⟨⟨rfl,rfl⟩,hk⟩
  · have direct : ∀ {a s x y t u v z}, Related w a t → Related w s u → Related w x v → Related w y z →
        Sim ctx w (Order.direct ctx (checkedNatLiteral ctx)
          (Thunk.mk fun _ => Order.checkByte ctx) (Thunk.mk fun _ => Order.checkKey ctx) fallback a s x y)
          (Ordered ctx ``Ord.compare 1 [t,u,v,z]) := by
      intro _ _ _ _ _ _ _ _ ha hs hx hy
      unfold Order.direct
      split
      · rename_i h
        rw [baseInstance_eq hs h]
        exact sim_numbers hlt heq hgt ha.closed hx hy
      split
      · rename_i h
        rw [Bool.and_eq_true] at h
        rw [baseInstance_eq hs h.1]
        refine .operand (unbox_eq hx) ?_
        intro u m g hm
        refine .operand ((unbox_eq hy).ext g) ?_
        intro _ n _ hn
        unfold Order.compare
        split <;> try exact .stuck
        rename_i hb
        rw [Number.fits_eq, Number.val_succ, decide_eq_true_eq] at hb
        exact .done (.ctor .nil) (byte_order h.2 ha.closed hx.closed hy.closed hm hn hb).unapp.unapp.constant
      split <;> try exact slow (.cons ha (.cons hs (.cons hx (.cons hy .nil))))
      rename_i e
      obtain ⟨_,_,_,hc,hd,hf,hself⟩ := key_eq hs hr e
      have hσ := slots_closed ha.closed hx.closed hy.closed hc hd (key_closed hc hd hf.closed) hs.closed
      split <;> try exact slow (.cons ha (.cons hs (.cons hx (.cons hy .nil))))
      rename_i hk
      apply (keys hk hc hd hf hx hy).map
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
    apply (keys hk a.closed b.closed f x y).map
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

theorem sim_base {name : Name} {arity : Nat} {cs : Args} {slow : Args → Action}
    (h : DecideNat.checkBase ctx name arity) (args : ArgsRel w cs ts)
    (fallback : Sim ctx w (slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (DecideNat.base slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  unfold DecideNat.checkBase at h
  split at h <;> try contradiction
  rename_i hn
  simp at hn
  obtain ⟨rfl,rfl⟩ := hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases args with _ | ⟨a, _ | ⟨v, _ | _⟩⟩ <;> try exact fallback
  all_goals unfold DecideNat.base; split <;> try exact fallback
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

theorem sim {name : Name} {arity : Nat} {cs : Args} {slow : Args → Action}
    (hw : w.ctx = ctx) (h : DecideNat.check ctx name arity) (args : ArgsRel w cs ts)
    (fallback : Sim ctx w (slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (DecideNat.apply ctx (Thunk.mk fun _ => Character.checkDecision ctx) slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  simp only [DecideNat.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn := h.1
  unfold DecideNat.checkBase at hn
  split at hn <;> try contradiction
  rename_i e
  simp at e
  obtain ⟨rfl,rfl⟩ := e
  apply Sim.map (j := call ctx (.const ``Decidable.decide 0) ts) _ (fun _ hv => hv.constant)
  apply CharacterProof.direct_ok hw args
  exact CharacterProof.BooleanProof.forward_ok h.2 args (Sim.step (sim_base h.1 args fallback))

end DecideNatProof

namespace OrderIndex

theorem literal_ok {s : Builtin.Switch} {e : Expr} {σ : Nat → Spec.Term}
    (hσ : ∀ i, Closed (σ i))
    (hs : Builtin.derive (Builtin.subplan ctx 1) 0 512 ctx 1024 (.node e []) [.input 0] = some s)
    (x : Expr) (n : Nat) (τ : Nat → Spec.Term) (hτ : ∀ i, Closed (τ i))
    (h : Order.literal? s x = some n) :
    Gives (call ctx (Spec.read e 0 σ) [Spec.read x 0 τ]) (.nat n) := by
  let w : World := ⟨ctx, fun _ => none⟩
  have hf : ∀ fs, Related w ((Builtin.Slot.node e []).build #[.mk x #[]] ([] ++ fs))
      (Spec.read e 0 σ) := fun _ => node_iff.mpr ⟨_, ⟨hσ, by simp [binding_eq]⟩, rfl⟩
  have hx : Stable w #[.mk x #[]] [] [.input 0] [Spec.read x 0 τ] := by
    intro fs
    simp [Builtin.build, Builtin.Slot.build, Builtin.input, local?_eq]
    exact .cons (Related.expr (w := w) (e := x) (locals := #[]) hτ (by simp [local?_eq])) .nil
  have sim := sim_derive (prior := []) (subplan_ok ctx 1) 1024 hs hf hx .nil
  simp only [Order.literal?] at h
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
  simp at hg
  simp [hm, Builtin.Slot.build, Builtin.input, local?_eq, Builtin.choose, Builtin.shareMajor,
    Builtin.dispatch, Builtin.literal, hr, hc, hg, Builtin.BranchBody.run, Builtin.Leaf.run,
    Builtin.delay, applyClosure, Expr.getAppFn, Expr.getAppNumArgs, Expr.getAppNumArgsAux] at sim
  cases sim
  case eval rel args ok =>
    cases rel
    cases args
    exact ok _ ⟨1,fun k hk => by cases k <;> first | rfl | omega⟩

variable {s : Builtin.Switch} {e : Expr} {n m : Nat}

abbrev Compiled (ctx : Context) (e : Expr) (s : Builtin.Switch) :=
  Builtin.derive (Builtin.subplan ctx 1) 0 512 ctx 1024 (.node e []) [.input 0] = some s

theorem read_ok {c : Closure} {t : Spec.Term} {σ : Nat → Spec.Term}
    (hσ : ∀ i, Closed (σ i)) (hs : Compiled ctx e s)
    (r : Related w c t) (h : Order.readKey? s c = some n) :
    Gives (call ctx (.app (Spec.read e 0 σ) t) []) (.nat n) := by
  apply Gives.step
  unfold Order.readKey? at h
  split at h <;> try contradiction
  all_goals
    cases r
    try cases ‹Related _ (.mk ..) _›
    exact literal_ok hσ hs _ _ _ (by assumption) h

theorem key_ok {name : Name} {ls : Array Closure} {x y : Closure} {a i u v : Spec.Term}
    (hc : Order.check ctx ``Ord.compare 1) (hk : Order.checkKey ctx)
    (hf : Order.lookupKey? ctx name = some (.mk e ls)) (hs : Compiled ctx e s)
    (hr : Closed a) (hu : Related w x u) (hv : Related w y v)
    (hx : Order.readKey? s x = some n) (hy : Order.readKey? s y = some m)
    (hi : i = .const name 0) (size : numBytes (n+1) ≤ ctx.maxBytes) :
    Gives (call ctx (.const ``Ord.compare 1) [a,i,u,v]) (.ctor (orderName n m) []) := by
  subst i
  simp only [Order.check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨cases',hlt⟩,heq⟩,hgt⟩ := hc
  rcases cases' with ⟨⟨⟨⟨⟨_,_⟩,_⟩,hl⟩,hg⟩,hrecord⟩ | h
  case inr => simp at h
  obtain ⟨b,c,t,hb,hc,rel,hself⟩ := lookupKey_eq (w := w) hrecord hf
  have hσ := slots_closed hr hu.closed hv.closed hb hc (key_closed hb hc rel.closed)
    (t := .const name 0) (fun _ _ => rfl)
  have computed : Gives (call ctx (keyFunction b c t) [u,v]) (.ctor (orderName n m) []) := by
    rw [Order.checkKey,decide_eq_true_eq] at hk
    have hs' := slots_closed hb hu.closed hv.closed hc (xs := .const ``instOrdNat 0)
      (fun _ _ => rfl) rel.closed (t := .stuck) (fun _ _ => rfl)
    have step := run_ok (ctx := ctx) (v := .ctor (orderName n m) []) hs' (by simp [holds]) hk
    cases rel with
    | @expr _ _ σ hσ' _ =>
      have gx := read_ok hσ' hs hu hx
      have gy := read_ok hσ' hs hv hy
      have hd := slots_closed hb (show Closed (.app (Spec.read e 0 σ) u) from
          fun x d => by simp only [Spec.subst, read_closed _ _ hσ' x d, hu.closed x d])
        (show Closed (.app (Spec.read e 0 σ) v) from
          fun x d => by simp only [Spec.subst, read_closed _ _ hσ' x d, hv.closed x d])
        (z := .stuck) (xs := .stuck) (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      have result := order_result (x := .hole 1) (y := .hole 2) (u := .hole 1) (v := .hole 2)
        hd gx gy gx gy size hlt heq hgt
      exact (step result.unapp.unapp.unapp.unapp).unapp.unapp
  have step := run_ok (ctx := ctx) (v := .ctor (orderName n m) []) hσ (by simp [holds]) hg
  refine (step ?_).unapp.unapp.unapp.unapp
  simp only [job,Order.projection,fill,slots]
  apply Gives.step
  apply Gives.step
  apply Gives.step
  unfold Order.layout at hl
  split at hl <;> try contradiction
  rename_i info he
  obtain ⟨i,hi⟩ := hself
  obtain ⟨j,hj⟩ := computed
  refine ⟨max i j, fun k h => ?_⟩
  simp only [call] at hi hj
  simp [Spec.step, hi k (by omega), Spec.project, he, hl, hj k (by omega), guard, bind, Option.bind]


theorem pair_ok {name : Name} {ls : Array Closure} {self x y : Closure} {a i u v : Spec.Term}
    (hc : Order.check ctx ``Ord.compare 1) (hk : Order.checkKey ctx)
    (hf : Order.lookupKey? ctx name = some (.mk e ls)) (hs : Compiled ctx e s)
    (hr : Closed a) (hi : Related w self i) (hu : Related w x u) (hv : Related w y v)
    (hp : Order.keyPair? s name self x y = some (n,m))
    (size : numBytes (n+1) ≤ ctx.maxBytes) :
    Gives (call ctx (.const ``Ord.compare 1) [a,i,u,v]) (.ctor (orderName n m) []) := by
  simp only [Order.keyPair?,obind,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hp
  obtain ⟨_,hb,_,hx,_,hy,rfl,rfl⟩ := hp
  simp only [guard] at hb
  split at hb <;> try contradiction
  rename_i hbase
  cases h : (Order.method? self).bind Order.unwrap? with
  | none =>
    rw [h] at hbase
    exact key_ok hc hk hf hs hr hu hv hx hy (baseInstance_eq hi hbase) size
  | some p =>
    rw [h] at hbase
    obtain ⟨_,h1,h2⟩ := obind.mp h
    obtain ⟨_,_,hd,hf',rfl⟩ := method_eq hi h1
    cases p
    obtain ⟨_,_,ht,hj,rfl⟩ := unwrap_eq hf' h2
    have result := key_ok hc hk hf hs ht.closed hu hv hx hy (baseInstance_eq hj hbase) size
    simp only [Order.check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨cases',_⟩,_⟩,_⟩ := hc
    rcases cases' with ⟨⟨⟨⟨⟨_,_⟩,hw⟩,_⟩,_⟩,_⟩ | h'
    case inr => simp at h'
    have hσ := slots_closed hr hu.closed hv.closed hd hj.closed ht.closed (t := .stuck) (fun _ _ => rfl)
    exact (run_ok (ctx := ctx) hσ (by simp [holds]) hw result).unapp.unapp.unapp.unapp

end OrderIndex

end Lean.Kernel.Nbe.Soundness
