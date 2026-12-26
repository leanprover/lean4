/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.ScalarProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.LoopProofs

import all Lean.Kernel.Nbe.MergeProofs

/-!
Verification of recursive splits followed by a merge. A row pairs a computed
key with the original element closure. The spine relation keeps the exact
terms of the list and each tail, including intermediate take and drop calls.
-/

namespace Lean.Kernel.Nbe.Soundness.SortProof
open Machine Derive NumericProof MergeProof Machine.Sorted

variable {ctx : Context} {w : World} {pairs : Bool} {p q : Pattern} {n : Nat}
  {l r : Closure} {xs ys a b t u v : Spec.Term} {as bs : List Item}

inductive Rows (ctx : Context) (w : World) (pairs : Bool) : Spec.Term → List Item → Prop where
  | nil {xs : Spec.Term} (hc : Closed xs)
      (he : Gives (call ctx xs []) (.ctor ``List.nil [])) : Rows ctx w pairs xs []
  | cons {xs x t : Spec.Term} {h : Closure} {k : Nat} {rest : List Item} (hc : Closed xs)
      (he : Gives (call ctx xs []) (.ctor ``List.cons [x,t]))
      (hx : Related w h x) (hk : Computes ctx (projectKey pairs x) k)
      (ht : Rows ctx w pairs t rest) : Rows ctx w pairs xs ((k,h)::rest)

theorem Rows.closed (h : Rows ctx w pairs xs as) : Closed xs := by
  cases h <;> assumption

theorem Rows.map (h : Rows ctx w pairs xs as) (hc : Closed ys)
    (f : ∀ v, Gives (call ctx xs []) v → Gives (call ctx ys []) v) :
    Rows ctx w pairs ys as := by
  cases h with
  | nil _ he => exact .nil hc (f _ he)
  | cons _ he x k t => exact .cons hc (f _ he) x k t

theorem Rows.pack (h : Rows ctx w pairs xs as) (hw : w.ctx = ctx) :
    Related w (Sorted.pack as) xs := by
  subst ctx
  induction h with
  | nil hc he => exact .nil hc he
  | cons hc he x _ _ ih =>
    simp only [Sorted.pack, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact .cell hc he x ih

theorem collect_ok {j : Job}
    (lit : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (depth fuel : Nat) (h : Related w l xs) (acc : List Item)
    (done : ∀ u es, Ext w u → es.length < fuel → Rows ctx u pairs xs es →
      Sim ctx u (.eval (Sorted.pack (Sorted.sort depth (acc.reverse ++ es))) []) j) :
    Sim ctx w (collect ctx pairs depth fuel acc l) j := by
  induction fuel generalizing l xs w acc with
  | zero => exact .stuck
  | succ n ih =>
    rw [collect]
    refine sim_forceList lit h ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i _ _ _ fields
    split <;> try exact .stuck
    · rename_i hnil; cases hnil; cases fields
      simpa using done u [] g (by simp) (.nil h.closed he)
    · rename_i hcons; cases hcons
      cases fields with | @cons _ x _ _ hx fields =>
      cases fields with | @cons _ t _ _ ht fields =>
      cases fields
      rename_i hd tl
      refine .forceNat (key_ok pairs hx) ?_
      intro u' key e hk
      have more : ∀ w', Ext u' w' →
          Sim ctx w' (collect ctx pairs depth n ((key.val,hd)::acc) tl) j := by
        intro w' g'
        apply ih (ht.ext (e.trans g'))
        intro u'' es g'' hl hr
        have k := e.trans (g'.trans g'')
        simpa [List.reverse_cons] using done u'' ((key.val,hd)::es) (g.trans k)
          (by simpa using hl) (.cons h.closed he (hx.ext k) hk hr)
      split
      · exact .delay .stuck fun _ hi => more _ (Ext.add hi _)
      · exact more _ (.refl _)

theorem rev_eq (xs ys acc : List Item) (n : Nat) :
    mergeRev n xs ys acc = acc.reverse ++ Sorted.merge n xs ys := by
  induction n generalizing xs ys acc with
  | zero => simp [Sorted.merge, mergeRev]
  | succ n ih =>
    cases xs with
    | nil => simp [Sorted.merge, mergeRev]
    | cons x xs =>
      cases ys with
      | nil => simp [Sorted.merge, mergeRev]
      | cons y ys =>
        unfold Sorted.merge
        rw [mergeRev,mergeRev]
        split <;> rw [ih,ih _ _ [_]] <;> simp

theorem merge_eq (x y : Item) (xs ys : List Item) (n : Nat) :
    Sorted.merge (n+1) (x::xs) (y::ys) =
      if x.1.ble y.1 then x :: Sorted.merge n xs (y::ys)
      else y :: Sorted.merge n (x::xs) ys := by
  unfold Sorted.merge
  rw [mergeRev]
  split <;> rw [rev_eq] <;> rfl

theorem merge_length (xs ys : List Item) (n : Nat) :
    (Sorted.merge n xs ys).length = xs.length + ys.length := by
  induction n generalizing xs ys with
  | zero => simp [Sorted.merge,mergeRev]
  | succ n ih =>
    cases xs with
    | nil => simp [Sorted.merge,mergeRev]
    | cons x xs =>
      cases ys with
      | nil => simp [Sorted.merge,mergeRev]
      | cons y ys => rw [merge_eq]; split <;> simp [ih] <;> omega

theorem sort_length (xs : List Item) (n : Nat) : (Sorted.sort n xs).length = xs.length := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Sorted.sort]
    dsimp only
    split
    · rfl
    · rw [merge_length, ih, ih, List.length_take, List.length_drop]
      omega

theorem length_ok (spec : LoopSpec ctx .length p) (ha : Closed a)
    (h : Rows ctx w pairs xs as) (size : numBytes as.length ≤ ctx.maxBytes)
    (hn : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.num 0))
    (hs : run ctx.env ctx.maxBytes [Loop.consInput] q = some (.inc (tailPattern .length p)))
    (fresh : ∀ x t, fill (slots a a a a xs x t) q = fill (slots a a a a xs) q) :
    Computes ctx (fill (slots a a a a xs) q) as.length := by
  induction h generalizing q with
  | nil hc he =>
    have cl := slots_closed ha ha ha ha hc (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
    apply run_ok cl _ hn ⟨0,fun _ _ => rfl⟩
    intro d h
    rw [List.mem_singleton] at h
    subst d
    exact ⟨_,he,fun _ => rfl⟩
  | @cons l x t hd k rest hc he hx _ ht ih =>
    have cl := slots_closed ha ha ha ha hc hx.closed ht.closed
    have hl : holds ctx (slots a a a a l x t) [Loop.consInput] := by
      intro d h
      rw [List.mem_singleton] at h
      subst d
      exact ⟨_,he,fun _ => rfl⟩
    rw [← fresh x t]
    apply run_ok cl hl hs
    apply add_one_ok _ size
    rw [tailPattern_eq spec]
    exact ih (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) size)
      spec.nil spec.cons (fun _ _ => spec.fresh ..)

theorem slice_ok {op : Loop} (hop : op = .take ∨ op = .drop) (spec : LoopSpec ctx op p)
    (ha : Closed a) (hv : Closed v) (hg : Computes ctx v n)
    (h : Rows ctx w pairs xs as) (size : numBytes n ≤ ctx.maxBytes) (le : n ≤ as.length)
    (bound : q.bounded 0)
    (hz : run ctx.env ctx.maxBytes Loop.zeroCase q = some op.zero)
    (hs : run ctx.env ctx.maxBytes op.consCase q = some (op.cons (tailPattern op p)))
    (fresh : ∀ x t y, fill (slots a a v a xs x t y) q = fill (slots a a v a xs) q) :
    Rows ctx w pairs (fill (slots a a v a xs) q)
      (if op = .take then as.take n else as.drop n) := by
  have slice : op.slice := by rcases hop with rfl | rfl <;> rfl
  induction n generalizing v xs as q with
  | zero =>
    have hc := slots_closed ha ha hv ha h.closed (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)
    have hcase : holds ctx (slots a a v a xs) Loop.zeroCase := by
      intro d hd
      simp [Loop.zeroCase] at hd
      rcases hd with rfl | rfl
      · exact ⟨_,hg,fun _ => rfl⟩
      · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
    rcases hop with rfl | rfl
    · exact .nil (fill_closed hc bound) (run_ok hc hcase hz ⟨0,fun _ _ => rfl⟩)
    · exact h.map (fill_closed hc bound) (fun _ => run_ok hc hcase hz)
  | succ n ih =>
    cases h with
    | nil => simp at le
    | @cons l x t hd k rest hl he hx hk ht =>
      have hp : Closed (predTerm n) := fun _ _ => rfl
      have hc := slots_closed ha ha hv ha hl hx.closed ht.closed _ hp
      have hcase : holds ctx (slots a a v a xs x t (predTerm n)) op.consCase := by
        intro d h
        have hcs : op.consCase = Loop.consInput :: Loop.succCase := by
          rcases hop with rfl | rfl <;> rfl
        rw [hcs,List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨_,he,fun _ => rfl⟩
        · exact MergeProof.succ (σ := slots a a v a xs x t (predTerm n)) hg size rfl d h
      have tail := ih hp (.step ⟨0,fun _ _ => rfl⟩) ht
        (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) size)
        (Nat.le_of_succ_le_succ le) spec.closed (spec.zero slice) spec.cons (fun _ _ _ => spec.fresh ..)
      have hr := fun b => run_ok (v := b) hc hcase hs
      rw [← fresh x t (predTerm n)]
      rcases hop with rfl | rfl
      · simp only [job, Loop.cons, List.map_cons, List.map_nil, fill, tailPattern_eq spec,
          Loop.slice, updated, ↓reduceIte] at hr
        simp only [↓reduceIte] at tail ⊢
        exact .cons (fill_closed hc bound) (hr _ ⟨0,fun _ _ => rfl⟩) hx hk tail
      · simp only [job, Loop.cons, tailPattern_eq spec, Loop.slice, updated, ↓reduceIte] at hr
        simp only [reduceCtorEq, ↓reduceIte] at tail ⊢
        exact tail.map (fill_closed hc bound) (fun b => hr b)

theorem rebuild_ok {ty : Spec.Term} {i : Nat} (spec : MergeSpec ctx pairs p)
    (hty : Closed ty) (hx : Related w l a) (hk : Computes ctx (projectKey pairs a) i)
    (ht : Rows ctx w pairs t as) : Rows ctx w pairs (rebuild ty a t) ((i,l)::as) := by
  have hc := slots_closed hty hx.closed ht.closed ht.closed ht.closed ht.closed ht.closed
  exact .cons (fill_closed hc (p := Loop.literalCons) rfl)
    (run_ok hc (by simp [holds]) spec.literal ⟨0,fun _ _ => rfl⟩) hx hk ht

open Derive.Merge in
theorem merge_ok (spec : MergeSpec ctx pairs p)
    (hl : Rows ctx w pairs xs as) (hr : Rows ctx w pairs ys bs)
    (hv : Closed v) (hg : Computes ctx v n) (size : numBytes n ≤ ctx.maxBytes)
    (pos : 0 < n) (le : as.length + bs.length ≤ n)
    (bound : q.bounded 0) (hs : Merge.step ctx.env ctx.maxBytes pairs q p)
    (fresh : ∀ x y l r k, fill (mergeSlots xs ys v x y l r k) q = fill (mergeSlots xs ys v) q) :
    Rows ctx w pairs (fill (mergeSlots xs ys v) q) (Sorted.merge n as bs) := by
  induction n generalizing xs ys v as bs q with
  | zero => contradiction
  | succ n ih =>
    simp only [Merge.step, Id.run, pure] at hs
    split at hs <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨⟨⟨_,hn⟩,hm⟩,ka⟩,kb⟩,hleft⟩,hright⟩ := hs
    have hd : Closed .stuck := fun _ _ => rfl
    have hp : Closed (predTerm n) := fun _ _ => rfl
    cases hl with
    | nil hx he =>
      let σ := mergeSlots xs ys v .stuck .stuck .stuck .stuck (predTerm n)
      have hc : ∀ i, Closed (σ i) := slots_closed hx hr.closed hv hd hd hd hd _ hp
      have hcase : holds ctx σ noLeft := by
        intro d h
        rw [noLeft, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact MergeProof.succ (σ := σ) hg size rfl d h
        · exact ⟨_,he,fun _ => rfl⟩
      rw [← fresh .stuck .stuck .stuck .stuck (predTerm n)]
      exact hr.map (fill_closed hc bound) (fun _ => run_ok hc hcase hn)
    | @cons _ a t x i as hx he ha hi ht =>
      cases hr with
      | nil hy hf =>
        let σ := mergeSlots xs ys v a .stuck t .stuck (predTerm n)
        have hc : ∀ i, Closed (σ i) := slots_closed hx hy hv ha.closed hd ht.closed hd _ hp
        have hcase : holds ctx σ noRight := by
          intro d h
          simp only [noRight, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl | rfl
          · exact MergeProof.succ (σ := σ) hg size rfl d h
          · exact ⟨_,he,fun _ => rfl⟩
          · exact ⟨_,hf,fun _ => rfl⟩
        rw [← fresh a .stuck t .stuck (predTerm n)]
        exact .cons (fill_closed hc bound) (run_ok hc hcase hm ⟨0,fun _ _ => rfl⟩) ha hi ht
      | @cons _ b u y j bs hy hf hb hj hu =>
        let σ := mergeSlots xs ys v a b t u (predTerm n)
        have hc : ∀ i, Closed (σ i) := slots_closed hx hy hv ha.closed hb.closed ht.closed hu.closed _ hp
        have hcase : holds ctx σ both := by
          intro d h
          simp only [both, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl | rfl
          · exact MergeProof.succ (σ := σ) hg size rfl d h
          · exact ⟨_,he,fun _ => rfl⟩
          · exact ⟨_,hf,fun _ => rfl⟩
        have cmp := cmp_ok (i := .lit i) (j := .lit j) hc hcase ka kb hi hj
        have step : ∀ {l r : Spec.Term} {ls rs : List Item},
            Rows ctx w pairs l ls → Rows ctx w pairs r rs → ls.length + rs.length ≤ n →
            Rows ctx w pairs (mergeTerm p n l r) (Sorted.merge n ls rs) := by
          simp only [List.length_cons] at le
          intro l r ls rs hls hrs len
          refine ih hls hrs hp (.step ⟨0,fun _ _ => rfl⟩)
            (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) size) (by omega) len
            (by simp [Merge.cont, Pattern.bounded, spec.closed]) spec.step ?_
          intro a b c d k
          simp only [Merge.cont, fill, spec.fresh]
          rfl
        rw [← fresh a b t u (predTerm n),merge_eq]
        have eq : (Number.lit i).ble (.lit j) = i.ble j := by
          rw [Number.ble_eq]
          rw [Bool.eq_iff_iff]
          simp [Number.val]
          exact decide_eq_true_iff
        rw [eq] at cmp
        split
        · rename_i h
          rw [h] at cmp
          unfold checkLeft at hleft
          split at hleft <;> try contradiction
          rename_i f ty hbr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hleft
          rw [hleft.1] at hbr
          have tail := step ht (rebuild_ok spec (fill_closed hc hleft.2) hb hj hu)
            (by simp only [List.length_cons] at *; omega)
          refine .cons (fill_closed hc bound) ?_ ha hi tail
          apply run_ok hc cmp hbr
          simp only [job, List.map_cons, List.map_nil, fill, σ]
          rw [spec.advance _ _ _ _ _ _ _ _ t (rebuild (fill σ ty) b u)]
          exact ⟨0,fun _ _ => rfl⟩
        · rename_i h
          change ¬i.ble j = true at h
          rw [Bool.not_eq_true] at h
          rw [h] at cmp
          unfold checkRight at hright
          split at hright <;> try contradiction
          rename_i f ty hbr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hright
          rw [hright.1] at hbr
          have tail := step (rebuild_ok spec (fill_closed hc hright.2) ha hi ht) hu
            (by simp only [List.length_cons] at *; omega)
          refine .cons (fill_closed hc bound) ?_ hb hj tail
          apply run_ok hc cmp hbr
          simp only [job, List.map_cons, List.map_nil, fill, σ]
          rw [spec.advance _ _ _ _ _ _ _ _ (rebuild (fill σ ty) a t) u]
          exact ⟨0,fun _ _ => rfl⟩

open Derive.SortLoop

def inputs (v xs : Spec.Term) (k : Spec.Term := .stuck) :=
  slots .stuck .stuck v .stuck xs .stuck .stuck k

theorem inputs_closed (hv : Closed v) (hx : Closed xs) (hk : Closed t) :
    ∀ i, Closed (inputs v xs t i) :=
  slots_closed (fun _ _ => rfl) (fun _ _ => rfl) hv (fun _ _ => rfl) hx
    (fun _ _ => rfl) (fun _ _ => rfl) _ hk

structure Checked (ctx : Context) (pairs : Bool) (s : SortLoop.Plan) : Prop where
  ty : s.ty.bounded 0
  body : s.body.bounded 0
  half : s.half.bounded 0
  one : run ctx.env ctx.maxBytes [] s.one = some (.num 1)
  div : run ctx.env ctx.maxBytes [] s.half = some (.op ``Nat.div [count s.ty, s.two])
  two : run ctx.env ctx.maxBytes [] s.two = some (.num 2)
  step : SortLoop.step ctx.env ctx.maxBytes s (cont s.body)
  length : Loop.detect? ctx.env ctx.maxBytes ``List.length 1 = some .length
  take : Loop.detect? ctx.env ctx.maxBytes ``List.take 1 = some .take
  drop : Loop.detect? ctx.env ctx.maxBytes ``List.drop 1 = some .drop
  merge : Merge.detect? ctx.env ctx.maxBytes s.merge 0 = some pairs
  fresh : ∀ v xs k, fill (inputs v xs k) s.body = fill (inputs v xs) s.body
  advance : ∀ v xs k t, fill (inputs v xs k) (s.body.replace Merge.advance) = fill (inputs k t) s.body

theorem detect {name : Name} {arity : Nat}
    (hd : SortLoop.detect? ctx.env ctx.maxBytes name arity = some pairs) :
    arity = 0 ∧ ∃ s, Checked ctx pairs s ∧ SortLoop.step ctx.env ctx.maxBytes s (entry name) := by
  rw [SortLoop.detect?, guarded, beq_iff_eq] at hd
  refine ⟨hd.1,?_⟩
  have hd := hd.2
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  rw [guarded] at hd
  rw [obind] at hd
  obtain ⟨_,s,hs,hv⟩ := hd
  rw [guarded] at hv
  obtain ⟨hv,hm⟩ := hv
  simp only [SortLoop.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hb⟩,hh⟩,h1⟩,hv⟩,h2⟩,he⟩,hc⟩,hl⟩,ha⟩,hd⟩ := hv
  refine ⟨s,⟨ht,hb,hh,h1,hv,h2,hc,hl,ha,hd,hm,?_,?_⟩,he⟩
  all_goals
    simp only [discover?, obind] at hs
    obtain ⟨_,_,hs⟩ := hs
    split at hs <;> try contradiction
    rw [obind] at hs
    obtain ⟨_,_,hs⟩ := hs
    split at hs <;> try contradiction
    rw [obind] at hs
    obtain ⟨_,_,hs⟩ := hs
    split at hs <;> try contradiction
    simp only [pure, Option.some.injEq] at hs
    subst s
    dsimp only
    intros
    simp only [fill_replace]
    congr 1
    funext i
    unfold Merge.rename
    split <;> rfl

variable {s : SortLoop.Plan} {σ : Nat → Spec.Term}

theorem count_ok (checked : Checked ctx pairs s) (hc : ∀ i, Closed (σ i))
    (h : Rows ctx w pairs (σ 4) as) (size : numBytes as.length ≤ ctx.maxBytes) :
    Computes ctx (fill σ (count s.ty)) as.length := by
  obtain ⟨_,_,spec,hn,hs,_⟩ := detect_ok checked.length
  exact length_ok spec (fill_closed hc checked.ty) h size hn hs (fun _ _ => rfl)

theorem cmp_ok (checked : Checked ctx pairs s) (hc : ∀ i, Closed (σ i))
    (h : Computes ctx (σ 2) (n+1)) (size : numBytes (n+1) ≤ ctx.maxBytes)
    (hp : σ 7 = predTerm n) {k : Nat} (hl : Computes ctx (fill σ (count s.ty)) k) :
    holds ctx σ (SortLoop.cmp s.ty s.one (decide (k ≤ 1))) := by
  intro d hd
  rw [SortLoop.cmp,List.mem_cons] at hd
  rcases hd with rfl | hd
  · refine ⟨.ctor (if k ≤ 1 then ``Bool.true else ``Bool.false) [],?_,fun _ => ?_⟩
    · obtain ⟨i,hi⟩ := hl
      obtain ⟨j,hj⟩ := const_num hc checked.one
      apply Gives.step
      refine ⟨max i j,fun l h => ?_⟩
      simp only [call] at hi hj
      simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi l (by omega),
        hj l (by omega), bind, Option.bind, Spec.bool]
    · simp [shape, Spec.unpack]
  · exact MergeProof.succ h size hp d hd

theorem half_ok (checked : Checked ctx pairs s) (hc : ∀ i, Closed (σ i))
    {k : Nat} (hl : Computes ctx (fill σ (count s.ty)) k) (size : numBytes k ≤ ctx.maxBytes) :
    Computes ctx (fill σ s.half) (k/2) := by
  apply run_ok hc (by simp [holds]) checked.div
  have op := op_ok .div (x := .lit k) hl (const_num hc checked.two)
  simp only [Numeric.Op.apply, Number.val_div] at op
  exact op (Nat.le_trans (Number.numBytes_mono (Nat.div_le_self _ _)) size)

theorem zero_case (hg : Computes ctx v 0) : holds ctx (inputs v xs) Loop.zeroCase := by
  intro d h
  simp [Loop.zeroCase] at h
  rcases h with rfl | rfl
  · exact ⟨_,hg,fun _ => rfl⟩
  · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem sort_ok (checked : Checked ctx pairs s)
    (h : Rows ctx w pairs xs as) (size : numBytes as.length ≤ ctx.maxBytes)
    (hv : Closed v) (hg : Computes ctx v n) (hn : numBytes n ≤ ctx.maxBytes)
    (bound : q.bounded 0) (hs : SortLoop.step ctx.env ctx.maxBytes s q)
    (fresh : ∀ k, fill (inputs v xs k) q = fill (inputs v xs) q) :
    Rows ctx w pairs (fill (inputs v xs) q) (Sorted.sort n as) := by
  induction n generalizing xs v as q with
  | zero =>
    simp only [SortLoop.step, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hc := inputs_closed hv h.closed (t := .stuck) (fun _ _ => rfl)
    exact h.map (fill_closed hc bound) (fun _ => run_ok hc (zero_case hg) hs.1.1)
  | succ n ih =>
    simp only [SortLoop.step, Bool.and_eq_true, decide_eq_true_eq] at hs
    let σ := inputs v xs (predTerm n)
    have hp : Closed (predTerm n) := fun _ _ => rfl
    have hc : ∀ i, Closed (σ i) := inputs_closed hv h.closed hp
    have hl := count_ok checked hc h size
    have cmp := SortProof.cmp_ok checked hc hg hn rfl hl
    rw [← fresh (predTerm n), Sorted.sort]
    dsimp only
    split
    · rename_i hle
      rw [decide_eq_true hle] at cmp
      exact h.map (fill_closed hc bound) (fun _ => run_ok hc cmp hs.1.2)
    · rename_i hgt
      rw [decide_eq_false hgt] at cmp
      have hh := half_ok checked hc hl size
      have ha := fill_closed hc checked.ty
      have hd := fill_closed hc checked.half
      have hk := Nat.le_trans (Number.numBytes_mono (Nat.div_le_self _ 2)) size
      have next : ∀ {xs : Spec.Term} {es : List Item}, Rows ctx w pairs xs es → es.length ≤ as.length →
          Rows ctx w pairs (.app (fill σ (s.body.replace Merge.advance)) xs) (Sorted.sort n es) := by
        intro x es he le
        rw [show fill σ (s.body.replace Merge.advance) = fill (inputs (predTerm n) x) s.body from
          checked.advance ..]
        refine ih he (Nat.le_trans (Number.numBytes_mono le) size) hp (.step ⟨0,fun _ _ => rfl⟩)
          (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) hn)
          (by simp [cont,Pattern.bounded,checked.body]) checked.step ?_
        intro k
        simp only [cont,fill,checked.fresh]
        rfl
      obtain ⟨_,_,st,_,ht,hzt,_⟩ := detect_ok checked.take
      obtain ⟨_,_,sd,_,hdp,hzd,_⟩ := detect_ok checked.drop
      have left := next (slice_ok (.inl rfl) st ha hd hh h hk (Nat.div_le_self _ _)
        rfl (hzt rfl) ht (fun _ _ _ => rfl)) (by simp; omega)
      have right := next (slice_ok (.inr rfl) sd ha hd hh h hk (Nat.div_le_self _ _)
        rfl (hzd rfl) hdp (fun _ _ _ => rfl)) (by simp)
      obtain ⟨_,_,sm,hm⟩ := MergeProof.detect checked.merge
      have result := merge_ok sm left right (fill_closed hc (p := count s.ty)
        (by simp [count,Pattern.bounded,checked.ty])) hl size (by omega)
        (by simp [sort_length]; omega) rfl hm (fun _ _ _ _ _ => rfl)
      refine result.map (fill_closed hc bound) ?_
      intro val he
      simp only [Merge.entry, fill] at he
      exact run_ok hc cmp hs.2 he.unapp.unapp.unapp

theorem sim_sort {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action}
    {ts : List Spec.Term} (hw : w.ctx = ctx)
    (hd : SortLoop.detect? ctx.env ctx.maxBytes name arity = some pairs)
    (args : ArgsRel w cs ts)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Sorted.apply ctx pairs fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  obtain ⟨rfl,s,checked,hs⟩ := detect hd
  rcases args with _ | ⟨n, _ | ⟨l, _ | _⟩⟩ <;> try exact slow _ (.refl _)
  refine .forceNat n ?_
  intro u m e hg
  split
  · rename_i h
    rw [beq_iff_eq.mp h] at hg
    have hc := inputs_closed n.closed l.closed (t := .stuck) (fun _ _ => rfl)
    simp only [SortLoop.step, Bool.and_eq_true, decide_eq_true_eq] at hs
    apply (Sim.applyClosure (ctx := ctx) (l.ext e) .nil).map
    intro val h
    have he := run_ok hc (zero_case hg) hs.1.1 h
    simp only [entry,fill] at he
    exact he.unapp.unapp.constant
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_,_,spec,_⟩ := detect_ok checked.length
      apply collect_ok spec.literal _ _ (l.ext e)
      intro u' es g hl hx
      have ok := sort_ok checked hx (Nat.le_trans (Number.numBytes_mono (Nat.le_of_lt hl))
        (Nat.le_trans (by decide : numBytes 131073 ≤ 64) h.2))
        n.closed hg (Nat.le_trans (Number.numBytes_mono h.1)
          (Nat.le_trans (by decide : numBytes 64 ≤ 64) h.2)) rfl hs (fun _ => rfl)
      simp only [List.reverse_nil, List.nil_append]
      refine .eval (ok.pack ((e.trans g).1.symm.trans hw)) .nil ?_
      intro val he
      simp only [entry,fill] at he
      exact he.unapp.unapp.constant
    · exact slow _ e

end Lean.Kernel.Nbe.Soundness.SortProof
