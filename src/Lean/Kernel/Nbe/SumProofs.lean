/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.ScalarProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.CursorProofs
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Expr
import Init.Data.List.Find

/-!
The numeric accumulator changes the grouping of additions. The final bound
on the sum implies all intermediate size checks in the right fold. An input
can also represent a map without allocating the intermediate list.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive
namespace MapperProof

open Mapper NumericProof

variable {ctx : Context} {w : World} {f : Name} {u : Nat} {n : Nat}
  {e : Expr} {us : List Level} {σ : Nat → Spec.Term}

theorem pattern_eq {name : Name} {size : Nat} {τ : Nat → Spec.Term}
    (h : e.getAppFn = .const name us) (ha : size = e.getAppNumArgs)
    (he : ∀ i, i < size → τ i = Spec.read (getArg (size-1-i) e) 0 σ) :
    fill τ (pattern name us.length size) = Spec.read e 0 σ := by
  induction e generalizing size <;> simp only [Expr.getAppFn] at h <;> try contradiction
  case app g x ih _ =>
    rw [← Literal.length _ σ, Literal.terms, List.length_append, List.length_singleton,
      Literal.length] at ha
    subst size
    rw [pattern, fill, fill, Spec.read, he _ (Nat.lt_succ_self _)]
    congr 1
    · apply ih h rfl
      intro i hi
      rw [he i (by omega), show g.getAppNumArgs + 1 - 1 - i =
        (g.getAppNumArgs - 1 - i) + 1 by omega, getArg]
    · simp [getArg]
  cases h
  subst size
  rfl

theorem number_ok (hc : ∀ i, Closed (σ i)) (h : number ctx (checkedNatLiteral ctx) e = some n) :
    Computes ctx (Spec.read e 0 σ) n := by
  unfold number at h
  split at h <;> try contradiction
  · split at h <;> try contradiction
    cases h
    exact ⟨1, fun k hk => by cases k <;> first | contradiction | rfl⟩
  · split at h <;> try contradiction
    rename_i check
    cases h
    exact natLiteral_ok (Bool.and_eq_true_iff.mp check).1 (read_closed _ _ hc) (read_closed _ _ hc)

theorem select_ok {rules : List (Rule ctx f u)} (hc : ∀ i, Closed (σ i))
    (h : Mapper.select ctx (checkedNatLiteral ctx) rules e = some n) :
    Computes ctx (.app (.const f u) (Spec.read e 0 σ)) n := by
  unfold Mapper.select at h
  split at h <;> try contradiction
  rename_i name us he
  rw [obind] at h
  obtain ⟨r,hr,h⟩ := h
  have hn := List.find?_some hr
  simp only [beq_iff_eq] at hn
  rw [guarded, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, obind] at h
  obtain ⟨⟨ha,hsize⟩,head,hd,h⟩ := h
  let τ := fun i => Spec.read (getArg (r.size-1-i) e) 0 σ
  have ht : ∀ i, Closed (τ i) := fun _ => read_closed _ _ hc
  rw [r.ok, hn, ha] at hd
  rw [← pattern_eq (τ := τ) he hsize (fun _ _ => rfl)]
  apply run_ok ht (by simp [holds]) hd
  split at h <;> try contradiction
  · cases h; exact ⟨0,fun _ _ => rfl⟩
  · rw [guarded] at h
    exact number_ok hc h.2

theorem apply_ok {fn x : Closure} {t : Spec.Term} {rules : List (Rule w.ctx f u)}
    (hf : Related w fn (.const f u)) (hx : Related w x t) :
    Related w (Mapper.apply w.ctx (checkedNatLiteral w.ctx) rules fn x) (.app (.const f u) t) := by
  have fallback := related_mapHead hf hx
  have hc := fallback.closed
  unfold Mapper.apply
  split <;> try exact fallback
  all_goals
    split <;> try exact fallback
    rename_i n h
    apply Related.known hc
    cases hx
    try cases ‹Related w (.mk ..) t›
    all_goals exact select_ok (by assumption) h

theorem prepare_ok {fn x : Closure} {a t : Spec.Term} (hw : w.ctx = ctx)
    (hf : Related w fn a) (hx : Related w x t) :
    Related w ((prepare ctx fn).map x) (.app a t) := by
  subst ctx
  unfold prepare
  split <;> try exact related_mapHead hf hx
  all_goals
    have old := hf
    cases hf
    try cases ‹Related w (.mk ..) a›
    all_goals exact apply_ok old hx

end MapperProof

namespace SumProof
open NumericProof NatSum

variable {ctx : Context} {w u : World} {p q : Pattern} {mapper : Closure → Closure} {φ : Spec.Term → Spec.Term}
  {a b f xs x t l : Spec.Term} {arg fn hd tl : Closure}

inductive Input (ctx : Context) (w : World) : (Closure → Closure) → (Spec.Term → Spec.Term) → Spec.Term → Spec.Term → Prop where
  | plain (xs : Spec.Term) : Input ctx w id id xs xs
  | mapped {p q : Pattern} {a b f : Spec.Term} {fn : Closure} {xs : Spec.Term} (hw : w.ctx = ctx)
      (spec : LoopSpec ctx .map p)
      (ha : Closed a) (hb : Closed b) (hf : Related w fn f) (h : Pattern.bounded 0 q)
      (nil : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.ctor ``List.nil []))
      (cons : run ctx.env ctx.maxBytes [Loop.consInput] q =
        some (.ctor ``List.cons [.app (.hole 2) (.hole 5),tailPattern .map p]))
      (fresh : ∀ x t, fill (slots a b f f xs x t) q = fill (slots a b f f xs) q) :
      Input ctx w (Mapper.prepare ctx fn).map (.app f) xs (fill (slots a b f f xs) q)

theorem Input.ext (h : Input ctx w mapper φ xs l) (e : Ext w u) : Input ctx u mapper φ xs l := by
  cases h with
  | plain => exact .plain _
  | mapped hw spec ha hb hf h hn hs fresh => exact .mapped (e.1.symm.trans hw) spec ha hb (hf.ext e) h hn hs fresh

theorem Input.closed (h : Input ctx w mapper φ xs l) (hx : Closed xs) : Closed l := by
  cases h with
  | plain => exact hx
  | mapped hw spec ha hb hf h =>
    exact fill_closed (slots_closed ha hb hf.closed hf.closed hx (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)) h

theorem Input.head (h : Input ctx w mapper φ xs l) (hx : Related w hd x) : Related w (mapper hd) (φ x) := by
  cases h with
  | plain => exact hx
  | mapped hw _ _ _ hf => exact MapperProof.prepare_ok hw hf hx

theorem Input.nil (h : Input ctx w mapper φ xs l) (hx : Closed xs)
    (he : Gives (call ctx xs []) (.ctor ``List.nil [])) :
    Gives (call ctx l []) (.ctor ``List.nil []) := by
  cases h with
  | plain => exact he
  | mapped hw spec ha hb hf h hn =>
    refine run_ok (slots_closed ha hb hf.closed hf.closed hx (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)) ?_ hn ⟨0,fun _ _ => rfl⟩
    intro d hd
    rw [List.mem_singleton] at hd
    subst d
    exact ⟨_,he,fun _ => rfl⟩

theorem Input.cons (h : Input ctx w mapper φ xs l) (hx : Closed xs)
    (hh : Related w hd x) (ht : Closed t)
    (he : Gives (call ctx xs []) (.ctor ``List.cons [x,t])) :
    ∃ r, Related w (mapper hd) (φ x) ∧ Input ctx w mapper φ t r ∧
      Gives (call ctx l []) (.ctor ``List.cons [φ x,r]) := by
  cases h with
  | plain => exact ⟨_,hh,.plain _,he⟩
  | @mapped p q a b f fn _ hw spec ha hb hf h hn hs fresh =>
    refine ⟨fill (slots a b f f t) p, MapperProof.prepare_ok hw hf hh,
      .mapped hw spec ha hb hf spec.closed spec.nil spec.cons (fun _ _ => spec.fresh ..),?_⟩
    rw [← fresh x t]
    refine run_ok (slots_closed ha hb hf.closed hf.closed hx hh.closed ht) ?_ hs ?_
    · intro d hd
      rw [List.mem_singleton] at hd
      subst d
      exact ⟨_,he,fun _ => rfl⟩
    · simp only [job, List.map_cons, List.map_nil, tailPattern_eq spec]
      exact ⟨0,fun _ _ => rfl⟩

def env (a l : Spec.Term) (h t : Spec.Term := .stuck) := slots a .stuck .stuck .stuck l h t

def Fresh (p : Pattern) := ∀ a l x t, fill (env a l x t) p = fill (env a l) p

theorem fresh (p : Pattern) : Fresh (p.replace NatSum.rename) := by
  intro a l x t
  rw [fill_replace, fill_replace]
  congr 1
  funext i
  unfold NatSum.rename
  split <;> rfl

theorem tail (p : Pattern) (a l x t : Spec.Term) :
    fill (env a l x t) (p.replace NatSum.update) = fill (env a t) p := by
  rw [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

structure Step (ctx : Context) (q p : Pattern) : Prop where
  nil : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.num 0)
  cons : run ctx.env ctx.maxBytes [Loop.consInput] q =
    some (.op ``Nat.add [.hole 5, p.replace NatSum.update])
  fresh : Fresh q

theorem loop {j : Job} (hw : w.ctx = ctx) (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (inv : Step ctx p p)
    (ha : Closed a) (hx : Related w arg xs) (rep : Input ctx w mapper φ xs l)
    (first : Step ctx q p) (fuel acc : Nat)
    (done : ∀ n, numBytes (n+acc) ≤ ctx.maxBytes →
      Computes ctx (fill (env a l) q) n → Gives j (.nat (n+acc))) :
    Sim ctx w (sumLoop ctx mapper fuel acc arg) j := by
  induction fuel generalizing w arg xs l q acc with
  | zero => exact .stuck
  | succ fuel ih =>
    rw [sumLoop]
    refine sim_stream hw literal hx ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i _ _ _ fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      unfold numeral
      split <;> try exact .stuck
      rename_i hsize
      have hc := slots_closed ha (b := .stuck) (f := .stuck) (z := .stuck) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (rep.closed hx.closed) (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl)
      have hl : holds ctx (env a l) [Loop.nilInput] := by
        intro x h
        rw [List.mem_singleton] at h
        subst x
        exact ⟨_,rep.nil hx.closed he,fun _ => rfl⟩
      have h := done 0 (by simpa using hsize) (run_ok hc hl first.nil ⟨0,fun _ _ => rfl⟩)
      rw [Nat.zero_add] at h
      exact .done .nat h
    · rename_i h; cases h
      cases fields with | @cons _ x _ _ hh fields =>
      cases fields with | @cons _ t _ _ ht fields =>
      cases fields
      let y := φ x
      obtain ⟨r,hy,hr,hg⟩ := (rep.ext g).cons hx.closed hh ht.closed he
      have hc := slots_closed ha (b := .stuck) (f := .stuck) (z := .stuck) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (rep.closed hx.closed) hy.closed (hr.closed ht.closed)
      have hl : holds ctx (env a l y r) [Loop.consInput] := by
        intro x h
        rw [List.mem_singleton] at h
        subst x
        exact ⟨_,hg,fun _ => rfl⟩
      refine .force hy ?_
      intro u' v d e hv hd
      cases hv <;> try exact .stuck
      rename_i m
      dsimp only
      split <;> try exact .stuck
      apply ih ((g.trans e).1.symm.trans hw) (ht.ext e) (hr.ext e) inv
      intro n hsize hg
      rw [show n+(m.val+acc) = m.val+n+acc by omega] at hsize ⊢
      apply done _ hsize
      rw [← first.fresh a l y r]
      apply run_ok hc hl first.cons
      rw [← tail p a l y r] at hg
      exact add_ok hd hg (Nat.le_trans (Number.numBytes_mono (Nat.le_add_right _ _)) hsize)

-- The recursive call can have a different head from the initial call.
inductive Copies (ctx : Context) (x : Spec.Term) : Nat → Spec.Term → Prop where
  | nil {l : Spec.Term} (h : Gives (call ctx l []) (.ctor ``List.nil [])) : Copies ctx x 0 l
  | cons {l t : Spec.Term} {n : Nat} (h : Gives (call ctx l []) (.ctor ``List.cons [x,t]))
      (ht : Closed t) (tail : Copies ctx x n t) : Copies ctx x (n+1) l

namespace Copies

def args (a x k : Spec.Term) (n := Spec.Term.stuck) :=
  slots a x k .stuck .stuck .stuck .stuck n

structure Equations (ctx : Context) (q p : Pattern) : Prop where
  nil : run ctx.env ctx.maxBytes Loop.zeroCase q = some (.ctor ``List.nil [])
  cons : run ctx.env ctx.maxBytes Loop.succCase q =
    some (.ctor ``List.cons [.hole 1,p.replace Repeat.update])
  fresh : ∀ a x k n, fill (args a x k n) q = fill (args a x k) q

theorem next (a x k n : Spec.Term) :
    fill (args a x k n) (p.replace Repeat.update) = fill (args a x n) p := by
  rw [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem of_eqs {k : Spec.Term} {n : Nat} (hp : p.bounded 0)
    (inv : Equations ctx p p) (first : Equations ctx q p)
    (ha : Closed a) (hx : Closed x) (hk : Closed k)
    (hg : Computes ctx k n) (hs : numBytes n ≤ ctx.maxBytes) :
    Copies ctx x n (fill (args a x k) q) := by
  have st : Closed .stuck := fun _ _ => rfl
  induction n generalizing q k with
  | zero =>
    apply Copies.nil
    refine run_ok (slots_closed ha hx hk st st st st) ?_ first.nil ⟨0,fun _ _ => rfl⟩
    intro d hd
    simp [Loop.zeroCase] at hd
    rcases hd with rfl | rfl
    · exact ⟨_,hg,fun _ => rfl⟩
    · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | succ n ih =>
    let m := Spec.Term.lit (.natVal n)
    have hm : Closed m := fun _ _ => rfl
    have hc : ∀ i, Closed (args a x k m i) := slots_closed ha hx hk st st st st m hm
    have hd : holds ctx (args a x k m) Loop.succCase := by
      apply succCase_holds (σ := args a x k m) (n := .lit (n+1)) hg (Nat.succ_pos _)
      · rw [Number.fits_eq,decide_eq_true_eq]; exact hs
      · rw [Number.val_pred]; rfl
    refine .cons (t := fill (args a x m) p) ?_ (fill_closed (slots_closed ha hx hm st st st st) hp)
      (ih inv hm (.step ⟨0,fun _ _ => rfl⟩)
        (Nat.le_trans (Number.numBytes_mono (Nat.le_succ n)) hs))
    rw [← first.fresh a x k m]
    apply run_ok hc hd first.cons
    simp only [job, List.map_cons, List.map_nil, next]
    exact ⟨0,fun _ _ => rfl⟩

theorem of_check {k : Spec.Term} {n : Nat} (h : Repeat.check ctx)
    (ha : Closed a) (hx : Closed x) (hk : Closed k)
    (hg : Computes ctx k n) (hs : numBytes n ≤ ctx.maxBytes) :
    Copies ctx x n (fill (args a x k) Repeat.start) := by
  simp only [Repeat.check] at h
  split at h <;> try contradiction
  rename_i t he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,ht⟩,hz⟩,hn⟩,hc⟩ := h
  rw [ht] at he
  conv at hc => rhs; rw [ht]
  refine of_eqs hp ⟨hn,hc,?_⟩ ⟨hz,he,fun _ _ _ _ => rfl⟩ ha hx hk hg hs
  intro a x k n
  rw [fill_replace,fill_replace]
  congr 1
  funext i
  unfold Repeat.rename
  split <;> rfl

theorem total {n v : Nat} (h : Copies ctx x n xs) (rep : Input ctx w mapper φ xs l)
    (hx : Related w hd x) (hs : Closed xs) (ha : Closed a) (inv : Step ctx p p)
    (first : Step ctx q p) (hg : n ≠ 0 → Computes ctx (φ x) v)
    (hl : numBytes (n*v) ≤ ctx.maxBytes) :
    Computes ctx (fill (env a l) q) (n*v) := by
  have st : Closed .stuck := fun _ _ => rfl
  induction h generalizing l q with
  | nil he =>
    rw [Nat.zero_mul]
    refine run_ok (slots_closed ha st st st (rep.closed hs) st st) ?_ first.nil ⟨0,fun _ _ => rfl⟩
    intro d hd
    cases List.mem_singleton.mp hd
    exact ⟨_,rep.nil hs he,fun _ => rfl⟩
  | @cons _ t n he ht _ ih =>
    obtain ⟨r,hy,hr,hc⟩ := rep.cons hs hx ht he
    have hv := hg (Nat.succ_ne_zero _)
    rw [Nat.succ_mul, Nat.add_comm] at hl ⊢
    have hh := ih hr ht inv (fun _ => hv) (Nat.le_trans (Number.numBytes_mono (Nat.le_add_left _ _)) hl)
    rw [← first.fresh a l (φ x) r]
    apply run_ok (slots_closed ha st st st (rep.closed hs) hy.closed (hr.closed ht)) _ first.cons
    · rw [← tail p a l (φ x) r] at hh
      exact add_ok hv hh hl
    · intro d hd
      cases List.mem_singleton.mp hd
      exact ⟨_,hc,fun _ => rfl⟩

end Copies

theorem input {j : Job} (hw : w.ctx = ctx) (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (inv : Step ctx p p) (ha : Closed a) (hx : Related w arg xs)
    (rep : Input ctx w mapper φ xs l) (first : Step ctx q p)
    (done : ∀ n, numBytes n ≤ ctx.maxBytes → Computes ctx (fill (env a l) q) n → Gives j (.nat n)) :
    Sim ctx w (sumInput ctx mapper arg) j := by
  have slow := loop hw literal inv ha hx rep first 100000000 0 (fun n => done n)
  unfold sumInput
  split <;> try exact slow
  all_goals
    split <;> try exact slow
    rename_i ty n x ls chk
    cases hx
    try cases ‹Related w (.mk _ _) _›
    first | case' shared.expr => rename_i σ hc hb _ _ | rename_i σ hc hb
    have loc := Locals.mk hc hb
    refine .forceNat (loc.close n) fun u m g hg => ?_
    dsimp only
    split <;> try exact .stuck
    rename_i hsize
    simp at hsize
    have he := Copies.of_check chk (loc.close ty).closed (loc.close x).closed
      (loc.close n).closed hg (by unfold numBytes; rw [ite_eq_left hsize.1]; exact hsize.2)
    have hr := loc.close x
    have hs := (loc.close (mkApp3 (.const ``List.replicate [.zero]) ty n x)).closed
    split
    · rename_i h
      rw [beq_iff_eq] at h
      rw [h] at he
      simp only [numeral]
      split <;> try exact .stuck
      exact .done .nat (done 0 (by assumption) (by
        simpa using Copies.total (v := 0) he rep hr hs ha inv first (by simp) (by simpa using ‹numBytes 0 ≤ ctx.maxBytes›)))
    · refine .force ((rep.head hr).ext g) fun _ v _ _ hv hd => ?_
      cases hv <;> try exact .stuck
      simp only [numeral]
      split <;> try exact .stuck
      rename_i hl
      exact .done .nat (done _ hl (Copies.total he rep hr hs ha inv first (fun _ => hd) hl))

theorem zero_ok {c : Closure} (h : Related w c t) (hz : natZero c) :
    t = Spec.term NatSum.zero := by
  unfold natZero at hz
  split at hz <;> try contradiction
  all_goals
    rw [Bool.and_eq_true] at hz
    cases same_eq hz.1 (by decide : small 6 NatSum.zero) hz.2
    cases h
  case' shared body key nested => cases body
  all_goals exact read_small (by decide : small 6 NatSum.zero) _ _

end SumProof

open SumProof in
theorem sim_sum {ctx : Context} {w : World} {ts : List Spec.Term}
    {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action}
    (hw : w.ctx = ctx) (hd : NatSum.check ctx.env ctx.maxBytes name arity)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Machine.sum ctx fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rw [NatSum.check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hd
  obtain ⟨⟨rfl,rfl⟩,hd⟩ := hd
  split at hd <;> try contradiction
  rename_i t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨⟨⟨⟨he,hn⟩,hn'⟩,hs⟩,hm⟩ := hd
  obtain ⟨_,p,spec,mn,ms,_⟩ := detect_ok hm
  let body := t.replace NatSum.rename
  have inv : Step ctx body body := ⟨hn',hs,fresh t⟩
  have first : Step ctx NatSum.start body := ⟨hn,he ▸ ht,fun _ _ _ _ => by
    simp only [NatSum.start, fill, fill_quote]; rfl⟩
  rcases args with _ | ⟨a, _ | ⟨add, _ | ⟨zero, _ | ⟨x, _ | _⟩⟩⟩⟩ <;> try exact slow
  simp only [Machine.sum]
  split <;> try exact slow
  rename_i h
  rw [Bool.and_eq_true] at h
  rw [baseInstance_eq add h.1, zero_ok zero h.2]
  split
  · rename_i _ _ a' b' f l ls
    cases x with | shared _ _ hbody =>
    cases hbody with | @expr _ _ σ hc hb =>
    have loc := Locals.mk hc hb
    have mapped := Input.mapped hw spec (loc.close a').closed (loc.close b').closed (loc.close f)
      (q := Loop.start .map) (xs := Spec.read l 0 σ) (by decide) mn ms (fun _ _ => rfl)
    apply input hw spec.literal inv a.closed (loc.close l) mapped first
    intro n _ g
    simp only [NatSum.start, fill, fill_quote] at g
    exact g.unapp.unapp.unapp.unapp.constant
  · apply input hw spec.literal inv a.closed x (.plain _) first
    intro n _ g
    simp only [NatSum.start, fill, fill_quote] at g
    exact g.unapp.unapp.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness
