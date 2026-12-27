/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.MissProofs
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.CharacterBasicProofs
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Expr  -- unfold mkConst for the expansion of byte array literals
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs

import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.CursorProofs
import all Lean.Kernel.Nbe.ScalarProofs

/-!
Tail-recursive Boolean comparisons and bounded universal decisions on lists.
The decision proof field is an unusable closure related to the actual closed proof.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

variable {ctx : Context} {w : World} {op : Loop} {p q : Pattern}
  {a b f z xs : Spec.Term} {fn init arg : Closure}
  {t : Spec.Term} {ts : List Spec.Term} {v : Spec.Value}

theorem listTest_ok {ty self x y : Closure} {s : Spec.Term} {k : Value → Action}
    {slow : (Value → Action) → Action} {j : Job} {n : Nat}
    (hw : w.ctx = ctx) (ha : Related w ty a) (hb : Related w self b) (ht : Related w x t) (hs : Related w y s)
    (fallback : ∀ l, (∀ z v d, Ext w z → ValRel z v d →
      Gives (call ctx (MissProof.compare a b t s) []) d → Sim ctx z (l v) j) → Sim ctx w (slow l) j)
    (next : ∀ z v d, Ext w z → ValRel z v d →
      Gives (call ctx (MissProof.compare a b t s) []) d → Sim ctx z (k v) j) :
    Sim ctx w (listTest ctx (charCheck ctx) n self x y slow k) j := by
  unfold listTest
  split
  · rename_i h
    simp only [charCheck, Thunk.get, Bool.and_eq_true] at h
    apply CharacterProof.beq_call hw h.1.2.1 h.1.2.2 ha.closed hb h.1.1 ht hs
    intro u b e g
    exact next _ _ _ e (.ctor .nil) (.step (.step (.step (.step g))))
  · exact fallback _ next

namespace EqualProof

open Derive.Equal

def Fresh (p : Pattern) := ∀ a b l r x y t u,
    fill (slots a b l r x y t u) p = fill (slots a b l r .stuck) p

theorem fresh (p : Pattern) : Fresh (p.replace rename) := by
  intro a b l r x y t u
  rw [fill_replace, fill_replace]
  congr 1
  funext i
  unfold rename
  split <;> rfl

theorem tail (p : Pattern) (a b l r x y t u : Spec.Term) :
    fill (slots a b l r x y t u) (p.replace update) =
      fill (slots a b t u .stuck) p := by
  rw [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

open NumericProof

theorem byte_refl {self : Closure} (ha : Closed a) (hb : Related w self b)
    (hi : accepts ByteData.comparator self) (hc : ByteData.reflexive ctx) (d : Nat) :
    let x := Spec.Term.app (.const ``UInt8.ofNat 0) (.lit (.natVal d))
    Gives (call ctx (.const ``BEq.beq 1) [a,b,x,x]) (.ctor ``Bool.true []) := by
  obtain ⟨ty,ht,rfl⟩ := accepts_eq hb hi
  unfold ByteData.reflexive at hc
  split at hc <;> try contradiction
  rename_i x y he
  rw [Bool.and_eq_true] at hc
  let z := Spec.Term.lit (.natVal d)
  have hz : Closed z := fun _ _ => rfl
  have hs := slots_closed ha ht hz hz hz hz hz
  have hd : Computes ctx (slots a ty z z z z z .stuck 3) d := .step ⟨0,fun _ _ => rfl⟩
  have hx := byte_ok hs hd hc.1
  have hy := byte_ok hs hd hc.2
  suffices Gives (call ctx (fill (slots a ty z z z z z) ByteData.comparison) []) (.ctor ``Bool.true []) from
    this.unapp.unapp.unapp.unapp
  apply run_ok hs (by simp [holds]) he
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  simp only [job, List.map_cons, List.map_nil]
  apply Gives.step
  refine ⟨max i j, fun k hk => ?_⟩
  simp only [call] at hi hj
  simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi k (by omega), hj k (by omega),
    bind, Option.bind, Spec.bool]

theorem bytes {self : Closure} (inv : step ctx.env ctx.maxBytes p (p.replace update))
    (fp : Fresh p) (ha : Closed a) (hb : Related w self b)
    (hi : accepts ByteData.comparator self) (hc : ByteData.reflexive ctx) (buf : ByteArray)
    (i n : Nat) (h : buf.size ≤ n+i)
    (first : step ctx.env ctx.maxBytes q (p.replace update)) (fq : Fresh q) :
    let t := Spec.Term.byteList buf i
    Gives (call ctx (fill (slots a b t t .stuck) q) []) (.ctor ``Bool.true []) := by
  induction n using Nat.strongRecOn generalizing i q with
  | ind n ih =>
    dsimp only
    simp only [Derive.Equal.step, Bool.and_eq_true, decide_eq_true_eq] at first
    let l := Spec.Term.byteList buf i
    have hl : Closed l := fun _ _ => rfl
    by_cases hlt : i < buf.size
    · have hpos : 0 < n := by omega
      let x := Spec.Term.app (.const ``UInt8.ofNat 0) (.lit (.natVal buf[i].toNat))
      let t := Spec.Term.byteList buf (i+1)
      have hd : Gives (call ctx l []) (.ctor ``List.cons [x,t]) :=
        .step ⟨0,fun _ _ => by simp [Spec.step, l, x, t, hlt]⟩
      have hx : Closed x := fun _ _ => rfl
      have ht : Closed t := fun _ _ => rfl
      have hs := slots_closed ha hb.closed hl hl hx hx ht t ht
      rw [← fq a b l l x x t t]
      apply run_ok hs _ first.2
      · rw [job, tail]
        exact ih (n-1) (by omega) (i+1) (by omega) inv fp
      intro d hd'
      simp [both] at hd'
      rcases hd' with rfl | rfl | rfl
      · exact ⟨_,hd,fun _ => rfl⟩
      · exact ⟨_,hd,fun _ => rfl⟩
      · exact ⟨_,byte_refl ha hb hi hc buf[i].toNat,fun _ => rfl⟩
    · have hd : Gives (call ctx l []) (.ctor ``List.nil []) :=
        .step ⟨0,fun _ _ => by simp [Spec.step, l, hlt]⟩
      have hs := slots_closed ha hb.closed hl hl (x := .stuck) (t := .stuck) (xs := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine run_ok hs ?_ first.1.1.1.1 ⟨0, fun _ _ => rfl⟩
      intro d hd'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> exact ⟨_,hd,fun _ => rfl⟩

theorem loop {ty self l r : Closure} {s : Spec.Term} {cont : Bool → Action} {j : Job}
    (hw : w.ctx = ctx)
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (inv : step ctx.env ctx.maxBytes p (p.replace update)) (fp : Fresh p)
    (ht : Related w ty a) (hi : Related w self b) (hl : Related w l t) (hr : Related w r s)
    (first : step ctx.env ctx.maxBytes q (p.replace update)) (fq : Fresh q) (n : Nat) (packed : Bool) (hpack : packed → ByteData.reflexive ctx)
    (next : ∀ u v, Ext w u → Gives (call ctx (fill (slots a b t s .stuck) q) [])
      (.ctor (DecideList.boolName v) []) → Sim ctx u (cont v) j) :
    Sim ctx w (equalLoop ctx (charCheck ctx) cont n packed ty self l r) j := by
  induction n generalizing w l r t s q packed with
  | zero => exact .stuck
  | succ n ih =>
    rw [equalLoop]
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      have hc := hpack h.1
      have h := h.2
      unfold sameBytes at h
      split at h <;> try contradiction
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨rfl,hi'⟩,rfl⟩ := h
      cases hl; cases hr
      exact next _ true (.refl _) (bytes inv fp ht.closed hi hi' hc _ _ _ (Nat.le_add_right _ _) first fq)
    simp only [Derive.Equal.step, Bool.and_eq_true, decide_eq_true_eq] at first
    obtain ⟨⟨⟨⟨hnn, hnc⟩, hcn⟩, hne⟩, heq⟩ := first
    refine CharacterProof.readList_ok hw literal hl ?_
    intro u v d g hv hleft
    cases hv <;> try exact .stuck
    rename_i name cs ts fields
    split <;> try exact .stuck
    all_goals
      rename_i h
      cases h
      refine CharacterProof.readList_ok (g.1.symm.trans hw) literal (hr.ext g) ?_
      intro u' v' d' g' hv' hright
      cases hv' <;> try exact .stuck
      rename_i name' cs' ts' fields'
      split <;> try exact .stuck
      all_goals rename_i h; cases h
    · cases fields; cases fields'
      have hs := slots_closed ht.closed hi.closed hl.closed hr.closed
        (xs := .stuck) (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine next _ true (g.trans g') (run_ok hs ?_ hnn ⟨0,fun _ _ => rfl⟩)
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨_,hleft,fun _ => rfl⟩
      · exact ⟨_,hright,fun _ => rfl⟩
    · cases fields
      cases fields' with | @cons _ y _ _ hy fields' =>
      cases fields' with | @cons _ u _ _ hu fields' =>
      cases fields'
      have hs := slots_closed ht.closed hi.closed hl.closed hr.closed
        (xs := .stuck) (t := .stuck) (fun _ _ => rfl) hy.closed (fun _ _ => rfl) _ hu.closed
      rw [← fq a b t s .stuck y .stuck u] at next
      refine next _ false (g.trans g') (run_ok hs ?_ hnc ⟨0,fun _ _ => rfl⟩)
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨_,hleft,fun _ => rfl⟩
      · exact ⟨_,hright,fun _ => rfl⟩
    · cases fields'
      cases fields with | @cons _ x _ _ hx fields =>
      cases fields with | @cons _ z _ _ hz fields =>
      cases fields
      have hs := slots_closed ht.closed hi.closed hl.closed hr.closed
        (x := .stuck) hx.closed (fun _ _ => rfl) hz.closed
      rw [← fq a b t s x .stuck z .stuck] at next
      refine next _ false (g.trans g') (run_ok hs ?_ hcn ⟨0,fun _ _ => rfl⟩)
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨_,hleft,fun _ => rfl⟩
      · exact ⟨_,hright,fun _ => rfl⟩
    · cases fields with | @cons _ x _ _ hx fields =>
      cases fields with | @cons _ z _ _ hz fields =>
      cases fields
      cases fields' with | @cons _ y _ _ hy fields' =>
      cases fields' with | @cons _ k _ _ hk fields' =>
      cases fields'
      have hs := slots_closed ht.closed hi.closed hl.closed hr.closed hx.closed hy.closed hz.closed k hk.closed
      have gg := g.trans g'
      rw [← fq a b t s x y z k] at next
      refine listTest_ok (gg.1.symm.trans hw) (ht.ext gg) (hi.ext gg) (hx.ext g') hy
        (fun _ k => .force (related_head (ht.ext gg) (hi.ext gg) (hx.ext g') hy) k) ?_
      intro w' cv d e hcv cmp
      cases hcv <;> try exact .stuck
      rename_i _ _ _ fields
      split <;> try exact .stuck
      all_goals
        rename_i h; cases h; cases fields
        unfold MissProof.compare at cmp
        have hc := cmp.unapp.unapp.unapp.unapp
      · refine ih ((gg.trans e).1.symm.trans hw) (ht.ext (gg.trans e)) (hi.ext (gg.trans e))
          (hz.ext (g'.trans e)) (hk.ext e) inv fp _
          (fun h => hpack (by simp only [Bool.and_eq_true] at h; exact h.1)) ?_
        intro u b e' h
        apply next _ b ((gg.trans e).trans e')
        refine run_ok hs ?_ heq ?_
        case refine_2 => rw [job,tail]; exact h
        intro d hd
        simp [both] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨_,hleft,fun _ => rfl⟩
        · exact ⟨_,hright,fun _ => rfl⟩
        · exact ⟨_,hc,fun _ => rfl⟩
      · refine next _ false (gg.trans e) (run_ok hs ?_ hne ⟨0,fun _ _ => rfl⟩)
        intro d hd
        simp [both] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨_,hleft,fun _ => rfl⟩
        · exact ⟨_,hright,fun _ => rfl⟩
        · exact ⟨_,hc,fun _ => rfl⟩

end EqualProof

theorem sim_equal {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action}
    (hw : w.ctx = ctx) (hd : Derive.Equal.check ctx.env ctx.maxBytes name arity)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (equal ctx (charCheck ctx) (ByteData.reflexive ctx) fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rw [Derive.Equal.check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hd
  obtain ⟨⟨rfl,rfl⟩,hd⟩ := hd
  split at hd <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨l, _ | ⟨r, _ | _⟩⟩⟩⟩ <;> try exact slow
  refine EqualProof.loop hw hd.2 hd.1.2 (EqualProof.fresh _) a b l r hd.1.1
    (fun _ _ _ _ _ _ _ _ => rfl) 10000000 _ id ?_
  intro u v e h
  simp only [Derive.Equal.start, fill] at h
  exact .done (.ctor .nil) h.unapp.unapp.unapp.unapp.constant

theorem unpackListCmp {inst l r : Closure} (h : Related w inst t)
    (hu : Machine.ListCmp.unpack inst = some (l,r)) :
    ∃ a b, Related w l a ∧ Related w r b ∧ t = MissProof.listInst a b := by
  unfold Machine.ListCmp.unpack at hu
  split at hu <;> try contradiction
  all_goals
    rename_i _ _ a b _
    cases hu
    cases h
    try cases ‹Related _ (.mk ..) _›
    have hs := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have hl := Locals.mk (w := w) hs (by assumption)
    exact ⟨_,_,hl.close a,hl.close b,rfl⟩

open Machine.ListCmp in
theorem sim_listCmp {s : Name} {u : Nat} {cs : Args} {fallback : Args → Action}
    (hw : w.ctx = ctx) (hd : ListCmp.check ctx s u) (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) s u ts)) :
    Sim ctx w (ListCmp.apply ctx (charCheck ctx) s fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) s u ts) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨l, _ | ⟨r, _ | _⟩⟩⟩⟩ <;> try exact slow
  simp only [ListCmp.apply]
  split <;> try exact slow
  rename_i x y h
  obtain ⟨ty,beq,ht,hb,rfl⟩ := unpackListCmp b h
  simp only [ListCmp.check,Bool.and_eq_true,beq_iff_eq] at hd
  obtain ⟨⟨⟨_,rfl⟩,hd⟩,hc⟩ := hd
  rw [Derive.Equal.check] at hd
  simp only [beq_self_eq_true,Bool.true_and] at hd
  split at hd <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hd
  refine EqualProof.loop hw hd.2 hd.1.2 (EqualProof.fresh _) ht hb l r hd.1.1
    (fun _ _ _ _ _ _ _ _ => rfl) 10000000 false (by simp) ?_
  intro u v _ hv
  have hs := slots_closed a.closed ht.closed hb.closed r.closed l.closed l.closed l.closed
  let term {c : Closure} {t : Spec.Term} (_ : Related w c t) := t
  let σ := fun i => if i == 10 then term l else slots (term a) ty beq (term r) (term l) (term l) (term l) .stuck i
  have hσ : ∀ i, Closed (σ i) := by
    intro i
    unfold σ
    split
    · exact l.closed
    · exact hs i
  have g : Gives (job ctx σ ListCmp.target) (.ctor (DecideList.boolName v) []) :=
    hv.unapp.unapp.unapp.unapp
  split at hc
  · rename_i e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    subst s
    simp only [beq_self_eq_true,↓reduceIte]
    have hl : holds ctx σ (ListCmp.branch v) := by
      intro a ha
      cases List.mem_singleton.mp ha
      exact ⟨_,g,fun _ => rfl⟩
    cases v
    · exact .done (.ctor .nil) (run_ok hσ hl hc.2 ⟨0,fun _ _ => rfl⟩).unapp.unapp.unapp.unapp.constant
    · exact .done (.ctor .nil) (run_ok hσ hl hc.1 ⟨0,fun _ _ => rfl⟩).unapp.unapp.unapp.unapp.constant
  · rename_i e
    rw [decide_eq_true_eq] at hc
    simp only [beq_iff_eq,e,↓reduceIte]
    exact .done (.ctor .nil) (run_ok hσ (by simp [holds]) hc g).unapp.unapp.unapp.unapp.constant


namespace DecideListProof
open Derive.DecideList

def Returns (ctx : Context) (t : Spec.Term) (b : Bool) :=
  ∃ pf, Closed pf ∧ Gives (call ctx t [])
    (.ctor ``Decidable.intro [.const (boolName b) 0,pf])

theorem result_ok {σ : Nat → Spec.Term} {c : Case} {b : Bool}
    (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ c)
    (he : DecideList.result b (run ctx.env ctx.maxBytes c p)) :
    Returns ctx (fill σ p) b := by
  unfold DecideList.result at he
  split at he <;> try contradiction
  rename_i v pf hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨rfl,hp⟩ := he
  exact ⟨_,fill_closed hs hp,run_ok hs hc hr ⟨0,fun _ _ => rfl⟩⟩

theorem decideHead_ok (hf : Related w fn f) (hx : Related w arg xs) :
    Related w (.mk decideHead #[fn,arg]) (.proj ``Decidable 0 (.app f xs)) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have ls := (empty.push hf).push hx
  exact Related.expr (e := decideHead) ls.closed ls.bound

def Fresh (p : Pattern) := ∀ a b f l x t y,
    fill (slots a b f .stuck l x t y) p = fill (slots a b f .stuck l) p

theorem fresh (p : Pattern) : Fresh (p.replace rename) := by
  intro a b f l x t y
  rw [fill_replace, fill_replace]
  congr 1
  funext i
  unfold rename
  split <;> rfl

theorem tail (p : Pattern) (a b f l x t y : Spec.Term) :
    fill (slots a b f .stuck l x t y) (p.replace update) =
      fill (slots a b f .stuck t) p := by
  rw [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem loop {j : Job} (hw : w.ctx = ctx)
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (inv : DecideList.step ctx.env ctx.maxBytes p (p.replace update)) (fp : Fresh p)
    (ha : Closed a) (hb : Closed b) (hf : Related w fn f) (hx : Related w arg xs)
    (first : DecideList.step ctx.env ctx.maxBytes q (p.replace update)) (fq : Fresh q) (n : Nat)
    (done : ∀ u v, Returns ctx (fill (slots a b f .stuck xs) q) v → Sim ctx u (decision v) j) :
    Sim ctx w (decideLoop n fn arg) j := by
  induction n generalizing w arg xs q with
  | zero => exact .stuck
  | succ n ih =>
    simp only [DecideList.step, Bool.and_eq_true] at first
    obtain ⟨⟨⟨hn,hfals⟩,ht⟩,he⟩ := first
    rw [decideLoop]
    refine sim_stream hw literal hx ?_
    intro u v d g hv hlist
    cases hv <;> try exact .stuck
    rename_i _ _ _ fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      have hs := slots_closed ha hb hf.closed (z := .stuck) (fun _ _ => rfl) hx.closed
        (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
      refine done _ _ (result_ok hs ?_ hn)
      intro d hd
      rw [List.mem_singleton] at hd
      subst d
      exact ⟨_,hlist,fun _ => rfl⟩
    · rename_i h; cases h
      cases fields with | @cons _ x _ _ hh fields =>
      cases fields with | @cons _ t _ _ ht' fields =>
      cases fields
      have hs := fun pf hpf => slots_closed ha hb hf.closed (z := .stuck) (fun _ _ => rfl) hx.closed hh.closed ht'.closed pf hpf
      refine .force (decideHead_ok (hf.ext g) hh) ?_
      intro u' v d e hv hd
      cases hv <;> try exact .stuck
      rename_i _ _ _ fields
      split <;> try exact .stuck
      · rename_i h; cases h; cases fields
        refine ih ((g.trans e).1.symm.trans hw) (hf.ext (g.trans e)) (ht'.ext e) inv fp ?_
        rintro w' r ⟨pf,hpf,hrec⟩
        apply done
        rw [← fq a b f xs x t pf]
        have hc := hs pf hpf
        have hcase : holds ctx (slots a b f .stuck xs x t pf) (again (p.replace update) r) := by
          intro d h
          simp [again, test] at h
          rcases h with rfl | rfl | rfl
          · refine ⟨.ctor ``Decidable.intro [.const (boolName r) 0,pf],?_,fun _ => rfl⟩
            rw [job,tail]; exact hrec
          · exact ⟨_,hlist,fun _ => rfl⟩
          · exact ⟨_,hd,fun _ => rfl⟩
        apply result_ok hc hcase
        cases r <;> assumption
      · rename_i h; cases h; cases fields
        apply done
        rw [← fq a b f xs x t .stuck]
        refine result_ok (hs .stuck (fun _ _ => rfl)) ?_ hfals
        intro d h
        simp [test] at h
        rcases h with rfl | rfl
        · exact ⟨_,hlist,fun _ => rfl⟩
        · exact ⟨_,hd,fun _ => rfl⟩

end DecideListProof

theorem sim_decideList {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action}
    (hw : w.ctx = ctx) (hd : Derive.DecideList.check ctx.env ctx.maxBytes name arity)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (decideList fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rw [Derive.DecideList.check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hd
  obtain ⟨⟨rfl,rfl⟩,hd⟩ := hd
  split at hd <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨f, _ | ⟨x, _ | _⟩⟩⟩⟩ <;> try exact slow
  refine DecideListProof.loop hw hd.2 hd.1.2 (DecideListProof.fresh _) a.closed b.closed f x hd.1.1
    (fun _ _ _ _ _ _ _ => rfl) _ ?_
  rintro u v ⟨pf,hpf,h⟩
  simp only [Derive.DecideList.start, fill] at h
  exact .done (.ctor (.cons (.term _ (.const (DecideList.boolName v) [])) (.cons (related_dead hpf) .nil)))
    h.unapp.unapp.unapp.unapp.constant

open DecideListProof in
theorem elem_loop {ty self : Closure} {reject : Miss.Reject}
    (hw : w.ctx = ctx) (hr : MissProof.Rejects ctx a b f reject)
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (inv : Elem.step ctx.env ctx.maxBytes p (p.replace DecideList.update)) (fp : DecideListProof.Fresh p)
    (ha : Related w ty a) (hb : Related w self b) (hf : Related w fn f) (hx : Related w arg xs)
    (first : Elem.step ctx.env ctx.maxBytes q (p.replace DecideList.update)) (fq : DecideListProof.Fresh q) (n : Nat) :
    Sim ctx w (elemLoop ctx (charCheck ctx) reject n ty self fn arg) (call ctx (fill (slots a b f .stuck xs) q) []) := by
  induction n generalizing w arg xs q with
  | zero => exact .stuck
  | succ n ih =>
    simp only [Elem.step, Bool.and_eq_true, decide_eq_true_eq] at first
    obtain ⟨⟨hn,hit⟩,miss⟩ := first
    rw [elemLoop]
    refine CharacterProof.readList_ok hw literal hx ?_
    intro u v d g hv hlist
    cases hv <;> try exact .stuck
    rename_i _ _ _ fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      have hs := slots_closed ha.closed hb.closed hf.closed (z := .stuck) (fun _ _ => rfl) hx.closed
        (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
      refine .done (.ctor .nil) (run_ok hs ?_ hn ⟨0,fun _ _ => rfl⟩)
      intro d hd
      rw [List.mem_singleton] at hd
      subst d
      exact ⟨_,hlist,fun _ => rfl⟩
    · rename_i h; cases h
      cases fields with | @cons _ x _ _ hh fields =>
      cases fields with | @cons _ t _ _ ht fields =>
      cases fields
      have hs := slots_closed ha.closed hb.closed hf.closed (z := .stuck) (fun _ _ => rfl)
        hx.closed hh.closed ht.closed
      refine listTest_ok (g.1.symm.trans hw) (ha.ext g) (hb.ext g) (hf.ext g) hh
        (fun _ k => MissProof.test hr (ha.ext g) (hb.ext g) (hf.ext g) hh k) ?_
      intro u' v d e hv hd
      cases hv <;> try exact .stuck
      rename_i _ _ _ fields
      split <;> try exact .stuck
      all_goals
        rename_i h; cases h; cases fields
        rw [← fq a b f xs x t .stuck]
        unfold MissProof.compare at hd
        have he := hd.unapp.unapp.unapp.unapp
      · refine .done (.ctor .nil) (run_ok hs ?_ hit ⟨0,fun _ _ => rfl⟩)
        intro d h
        simp [Elem.test] at h
        rcases h with rfl | rfl
        · exact ⟨_,hlist,fun _ => rfl⟩
        · exact ⟨_,he,fun _ => rfl⟩
      · apply Sim.map _ (fun _ => run_ok hs ?_ miss)
        · rw [job, tail]
          exact ih ((g.trans e).1.symm.trans hw) (ha.ext (g.trans e)) (hb.ext (g.trans e)) (hf.ext (g.trans e)) (ht.ext e) inv fp
        intro d h
        simp [Elem.test] at h
        rcases h with rfl | rfl
        · exact ⟨_,hlist,fun _ => rfl⟩
        · exact ⟨_,he,fun _ => rfl⟩

theorem sim_elem {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action}
    (hw : w.ctx = ctx) (hd : Derive.Elem.check ctx.env ctx.maxBytes name arity)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (elem ctx (charCheck ctx) fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rw [Derive.Elem.check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hd
  obtain ⟨⟨rfl,rfl⟩,hd⟩ := hd
  split at hd <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨f, _ | ⟨x, _ | _⟩⟩⟩⟩ <;> try exact slow
  refine MissProof.start hd.2 a.closed b f x ?_
  intro u r g hr
  apply (elem_loop (g.1.symm.trans hw) hr hd.2 hd.1.2 (DecideListProof.fresh _) (a.ext g) (b.ext g) (f.ext g) (x.ext g) hd.1.1
    (fun _ _ _ _ _ _ _ => rfl) 10000000).map
  intro _ h
  simp only [Derive.Elem.start, fill] at h
  exact h.unapp.unapp.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness
