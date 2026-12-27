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
import all Lean.Kernel.Nbe.TreeRecProofs
import all Lean.Kernel.Nbe.ListDecisionProofs
import all Lean.Kernel.Nbe.CursorProofs
import all Lean.Kernel.Nbe.NumericProofs
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.CharacterBasicProofs
import all Lean.Kernel.Nbe.Symbolic
import all Lean.Kernel.Nbe.PrefixFold

/-! Skipping keys with a different first character preserves the result of the fold. -/

namespace Lean.Kernel.Nbe.Soundness.PrefixFoldProof
open Machine Derive NumericProof CharacterProof Machine.PrefixFold

variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {a b d l x y t z key c r : Spec.Term} {n i : Nat} {s : Name} {j : Job}
  {σ : Nat → Spec.Term} {p q f xs : Pattern} {keys : List (Nat × Expr)} {fallback : Args → Action}

theorem encode_ok {e : Expr} {d : Nat} (σ : Nat → Spec.Term) (h : encode d p = some e) :
    Spec.read e d σ = fill (fun _ => σ 0) p := by
  induction p generalizing d e <;> rw [encode] at h <;> try contradiction
  · cases h; simp [Spec.read,fill]
  · split at h <;> try contradiction
    cases h; simp [Spec.read,fill, *]
  · rename_i f x ihf ihx
    simp only [obind,pure,Option.some.injEq] at h
    obtain ⟨_,hf,_,hx,rfl⟩ := h
    rw [Spec.read,ihf hf,ihx hx,fill]
  · rename_i b ih
    simp only [obind,pure,Option.some.injEq] at h
    obtain ⟨_,hb,rfl⟩ := h
    rw [Spec.read,ih hb,fill]
  · cases h; simp [Spec.read,fill]
  · cases h; rfl

theorem encoded {e : Expr} {v : Closure} (h : Related w v a) (he : encode 0 p = some e) :
    Related w (.mk e #[v]) (fill (fun _ => a) p) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have l := empty.push h
  have r := Related.expr (e := e) l.closed l.bound
  rw [encode_ok _ he] at r
  exact r


theorem seen {cs : Case} {h : Head} {v : Spec.Value}
    (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ cs) (he : observe ctx cs p = some h)
    (ok : Gives (job ctx σ h) v) : Gives (call ctx (fill σ p) []) v := by
  obtain ⟨⟨_,_⟩,hr,e⟩ := Option.map_eq_some_iff.mp he
  cases e
  exact reduce_ok hs hc hr ok

theorem skip {m : Nat} (hs : ∀ i, Closed (σ i)) (hc : PrefixFold.check ctx f)
    (hl : Gives (call ctx (σ 0) []) (.ctor ``List.cons [σ 2,σ 3]))
    (hk : Gives (call ctx (σ 4) []) (.ctor ``List.cons [σ 5,σ 6]))
    (hx : Computes ctx (value (σ 2)) i) (hy : Computes ctx (value (σ 5)) n)
    (hne : n ≠ i) (hz : Computes ctx (σ 1) m) :
    Computes ctx (fill σ (PrefixFold.step f)) m := by
  simp only [PrefixFold.check, Id.run, pure] at hc
  split at hc <;> try contradiction
  split at hc <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hr⟩,ho⟩,hc⟩ := hc
  rename_i a b _
  have g : holds ctx σ (miss a b) := by
    intro u hu
    simp [miss,input] at hu
    rcases hu with rfl | rfl | rfl
    · obtain ⟨l,hl⟩ := seen hs (by simp [holds]) ha (v := .nat n) hy
      obtain ⟨k,hk⟩ := seen hs (by simp [holds]) hb (v := .nat i) hx
      refine ⟨.ctor ``Bool.false [],?_,fun _ => rfl⟩
      apply Gives.step
      refine ⟨max l k,fun m hm => ?_⟩
      simp only [call] at hl hk
      simp [Spec.step,Spec.constant,Spec.primitive?,Spec.binary,hl m (by omega),hk m (by omega),
        Spec.bool,hne,bind,Option.bind]
    · exact ⟨_,hl,fun _ => rfl⟩
    · exact ⟨_,hk,fun _ => rfl⟩
  have v := seen hs g hr (v := .nat 0) ⟨0,fun _ _ => rfl⟩
  have hl := le hz v
  by_cases hm : m ≤ 0
  · rw [decide_eq_true hm] at hl
    have e : m = 0 := by omega
    rw [e]
    refine seen hs ?_ ho ⟨0,fun _ _ => rfl⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_,hl,fun _ => rfl⟩
    exact g u hu
  · rw [decide_eq_false hm] at hl
    refine seen hs ?_ hc hz
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_,hl,fun _ => rfl⟩
    exact g u hu

theorem step_ok {m : Nat} (hc : PrefixFold.check ctx f) (hf : f.replace (fun _ => .hole 0) = f)
    (ha : Closed a) (hx : Closed x) (ht : Closed t) (hk : Closed key) (hd : Closed d) (hr : Closed r)
    (hl : Gives (call ctx a []) (.ctor ``List.cons [x,t]))
    (hkey : Gives (call ctx key []) (.ctor ``List.cons [d,r]))
    (hn : Computes ctx (value x) i) (hm : Computes ctx (value d) n)
    (hne : n ≠ i) (hz : Closed z) (hg : Computes ctx z m) :
    Computes ctx (.app (.app (fill (fun _ => a) f) z) key) m := by
  have hs := slots_closed ha hz hx ht hk hd hr
  have h := skip hs hc hl hkey hn hm hne hg
  rw [PrefixFold.step,fill,fill,fill,← hf,fill_replace] at h
  exact h

theorem fold_ok {k : Nat} {b' : Spec.Term} {v fn : Closure} {m : Number} (hw : w.ctx = ctx)
    (hv : Related w v a) (hr : Related w fn (fill (fun _ => a) f))
    (hc : PrefixFold.check ctx f) (hf : f.replace (fun _ => .hole 0) = f)
    (ha : Closed a) (hx : Closed x) (ht : Closed t)
    (hl : Gives (call ctx a []) (.ctor ``List.cons [x,t])) (hn : Computes ctx (value x) i)
    (spec : LoopSpec ctx .foldl p) (hb : Closed b) (hb' : Closed b')
    (hfn : Closed (fill (fun _ => a) f))
    (hz : Closed z) (hg : Computes ctx z m.val)
    (hxs : xs.bounded 0) (h : collect ctx k xs = some keys)
    (hnil : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.call 3 []))
    (hcons : run ctx.env ctx.maxBytes [Loop.consInput] q = some (.jump (tailPattern .foldl p)))
    (fresh : ∀ x t, fill (slots b b' (fill (fun _ => a) f) z (fill (fun _ => a) xs) x t) q =
      fill (slots b b' (fill (fun _ => a) f) z (fill (fun _ => a) xs)) q) :
    Sim ctx w (PrefixFold.loop ctx i #[v] fn keys m) (call ctx (fill (slots b b' (fill (fun _ => a) f) z (fill (fun _ => a) xs)) q) []) := by
  induction k generalizing w z xs keys q m with
  | zero => contradiction
  | succ k ih =>
    have hs : ∀ i, Closed ((fun _ : Nat => a) i) := fun _ => ha
    have cs := fill_closed hs hxs
    rw [collect] at h
    dsimp only at h
    split at h <;> try contradiction
    · rename_i he
      have hh := slots_closed hb hb' hfn hz cs (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl)
      cases h
      rw [PrefixFold.loop]
      refine .done .nat (run_ok hh ?_ hnil hg)
      intro u hu
      cases List.mem_singleton.mp hu
      exact ⟨_,run_ok hs (by simp [holds]) he (v := .ctor ``List.nil []) ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
    rename_i key tail he
    rw [guarded] at h
    obtain ⟨hkt,h⟩ := h
    split at h <;> try contradiction
    rename_i d r hrKey
    rw [guarded] at h
    simp only [obind, Bool.and_eq_true, pure, Option.some.injEq] at h
    obtain ⟨⟨cd,cr⟩,n,hm,keyExpr,hen,ks,hk,rfl⟩ := h
    have ck := fill_closed hs (Bool.and_eq_true_iff.mp hkt).1
    have ct := fill_closed hs (Bool.and_eq_true_iff.mp hkt).2
    have hh := slots_closed hb hb' hfn hz cs ck ct
    rw [← fresh (fill (fun _ => a) key) (fill (fun _ => a) tail)]
    apply Sim.map _ (fun _ => run_ok hh ?_ hcons)
    · rw [job,tailPattern_eq spec]
      have cl : Closed (.app (.app (fill (fun _ => a) f) z) (fill (fun _ => a) key)) := by
        intro r i
        simp only [Spec.subst,hfn r i,hz r i,ck r i]
      rw [PrefixFold.loop]
      split
      · have hz' : Related w (.known m) z := .known hz (hw.symm ▸ hg)
        refine .forceNat (related_foldHead hr hz' (encoded hv hen)) ?_
        intro u m' g hstep
        exact ih (g.1.symm.trans hw) (hv.ext g) (hr.ext g) cl hstep
          (Bool.and_eq_true_iff.mp hkt).2 hk spec.nil spec.cons (fun x t => spec.fresh _ _ _ _ _ x t .stuck)
      · rename_i hne
        have hstep := step_ok hc hf ha hx ht ck (fill_closed hs cd) (fill_closed hs cr) hl
          (run_ok hs (by simp [holds]) hrKey ⟨0,fun _ _ => rfl⟩) hn (n := n)
          (ground_ok hs hm) (by simpa using hne) hz hg
        exact ih hw hv hr cl hstep (Bool.and_eq_true_iff.mp hkt).2 hk spec.nil spec.cons
          (fun x t => spec.fresh _ _ _ _ _ x t .stuck)
    intro u hu
    cases List.mem_singleton.mp hu
    exact ⟨_,run_ok hs (by simp [holds]) he
      (v := .ctor ``List.cons [fill (fun _ => a) key,fill (fun _ => a) tail]) ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem sim {plan : Plan} (hw : w.ctx = ctx) (ha : ArgsRel w cs ts)
    (h : PrefixFold.compile? ctx s i = some plan)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (call ctx (.const s i) ts)) :
    Sim ctx w (PrefixFold.apply ctx plan fallback cs) (call ctx (.const s i) ts) := by
  rcases ha with _ | ⟨x, _ | _⟩ <;> try exact slow _ (.refl _)
  rw [PrefixFold.compile?,guarded] at h
  obtain ⟨hi,h⟩ := h
  obtain rfl := beq_iff_eq.mp hi
  rw [obind] at h
  obtain ⟨info,_,h⟩ := h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i a b f z xs he
  rw [guarded,guarded,guarded,guarded] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ca,cb⟩,cf⟩,cz⟩,ct⟩,⟨hf,hc⟩,⟨hz,hf'⟩,hd,h⟩ := h
  obtain ⟨_,p,spec,hn,hs,_⟩ := detect_ok hd
  simp only [PrefixFold.apply]
  refine CharacterProof.readList_ok hw spec.literal x ?_
  intro u v d g hv hlist
  split <;> try exact slow _ g
  cases hv with | ctor fields =>
  cases fields with | @cons _ y _ _ hy fields =>
  cases fields with | @cons _ t _ _ ht fields =>
  cases fields
  apply read_ok (g.1.symm.trans hw) hf' hy
  intro u' m e hm
  simp only [obind,pure,Option.some.injEq] at h
  obtain ⟨fn,hfn,keys,hks,rfl⟩ := h
  have hc' := fun (_ : Nat) => x.closed
  apply Sim.map _ (fun _ v => (run_ok hc' (by simp [holds]) he v.unapp.unapp.unapp.unapp.unapp).unapp)
  have ex := g.trans e
  exact fold_ok (m := .lit 0) (ex.1.symm.trans hw) (x.ext ex) (encoded (x.ext ex) hfn)
    hc hf x.closed hy.closed ht.closed hlist hm spec (fill_closed hc' ca) (fill_closed hc' cb)
    (fill_closed hc' cf) (fill_closed hc' cz) (run_ok hc' (by simp [holds]) hz ⟨0,fun _ _ => rfl⟩)
    ct hks hn hs (fun _ _ => rfl)

end Lean.Kernel.Nbe.Soundness.PrefixFoldProof
