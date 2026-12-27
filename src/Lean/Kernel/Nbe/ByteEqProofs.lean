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
import all Lean.Kernel.Nbe.ScalarProofs

import all Lean.Kernel.Nbe.MissProofs

import all Lean.Kernel.Nbe.TextProofs
import all Lean.Kernel.Nbe.ListDecisionProofs
import all Lean.Kernel.Nbe.ByteEq

/-!
Validate literal string comparisons by induction on the byte list. Check the
data used by Eq.rec when both strings have the same bytes.
-/

namespace Lean.Kernel.Nbe.Soundness.ByteEqProof
open Machine Derive NumericProof Machine.ByteEq
open Derive.DecideList (boolName)
open TextProof (inputs)
variable {ctx : Context} {σ : Nat → Spec.Term} {p q : Pattern} {x y : String}
  {a b : UInt8} {c : Case} {s : Name}
variable {t u : Spec.Term}

theorem byte_cmp (ht : Closed t) (hu : Closed u) {l r : Pattern} (hl : ByteData.byte ctx l 8) (hr : ByteData.byte ctx r 9)
    (x y : String) (a b : UInt8) :
    Gives (job ctx (inputs x y a b t u) (.op ``Nat.beq [l,r])) (.ctor (boolName (a == b)) []) := by
  have hs := TextProof.closed x y a b ht hu
  have ha := byte_ok hs (n := a.toNat) (.step ⟨0,fun _ _ => rfl⟩) hl
  have hb := byte_ok hs (n := b.toNat) (.step ⟨0,fun _ _ => rfl⟩) hr
  rw [Nat.mod_eq_of_lt (show a.toNat < 256 from a.toFin.isLt)] at ha
  rw [Nat.mod_eq_of_lt (show b.toNat < 256 from b.toFin.isLt)] at hb
  obtain ⟨i,hi⟩ := ha
  obtain ⟨k,hk⟩ := hb
  simp only [job, List.map_cons,List.map_nil]
  apply Gives.step
  refine ⟨max i k,fun n hn => ?_⟩
  simp only [call] at hi hk
  simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi n (by omega), hk n (by omega),
    Spec.bool, boolName, UInt8.toNat_inj, bind, Option.bind]

def ty := Spec.Term.const ``UInt8 0
def inst := fill (fun _ => .stuck) byteInst

theorem elem_ok (hc : byteCheck ctx) (a b : UInt8) :
    Gives (call ctx (.const ``BEq.beq 1) [ty, inst, MissProof.byteTerm a, MissProof.byteTerm b])
      (.ctor (boolName (a == b)) []) := by
  unfold byteCheck at hc
  split at hc <;> try contradiction
  rename_i l r he
  rw [Bool.and_eq_true] at hc
  have st : Closed .stuck := fun _ _ => rfl
  have h := run_ok (TextProof.closed "" "" a b st st) (by simp [holds]) he
    (byte_cmp st st hc.1 hc.2 _ _ _ _)
  exact h.unapp.unapp.unapp.unapp

theorem list_step (buf : ByteArray) (i : Nat) (h : buf[i]? = some a) :
    Gives (call ctx (.byteList buf i) []) (.ctor ``List.cons
      [MissProof.byteTerm a, .byteList buf (i+1)]) := by
  rw [getElem?_def] at h
  split at h <;> try contradiction
  rename_i hi; cases h
  exact .step ⟨0, fun _ _ => by simp [Spec.step,hi,MissProof.byteTerm]⟩

theorem end_step (buf : ByteArray) (i : Nat) (h : buf[i]? = none) :
    Gives (call ctx (.byteList buf i) []) (.ctor ``List.nil []) := by
  rw [getElem?_def] at h
  split at h <;> try contradiction
  rename_i hi
  exact .step ⟨0, fun _ _ => by simp [Spec.step,hi]⟩

open Derive.Equal in
theorem loop (hc : byteCheck ctx) (l r : ByteArray)
    (inv : Equal.step ctx.env ctx.maxBytes p (p.replace update))
    (fp : EqualProof.Fresh p) (n i : Nat) (hn : n = l.size - i + 1)
    (first : Equal.step ctx.env ctx.maxBytes q (p.replace update)) (fq : EqualProof.Fresh q) :
    Gives (call ctx (fill (slots ty inst (.byteList l i) (.byteList r i) .stuck) q) [])
      (.ctor (boolName (scan l r n i)) []) := by
  induction n generalizing i q with
  | zero =>
    omega
  | succ n ih =>
    simp only [Equal.step, Bool.and_eq_true, decide_eq_true_eq] at first
    let u := Spec.Term.byteList l i
    let v := Spec.Term.byteList r i
    let us := Spec.Term.byteList l (i+1)
    let vs := Spec.Term.byteList r (i+1)
    have hs : ∀ a b j, Closed (slots ty inst u v (MissProof.byteTerm a) (MissProof.byteTerm b) us vs j) :=
      fun _ _ => slots_closed (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        _ (fun _ _ => rfl)
    rw [scan]
    split
    · rename_i a b ha hb
      rw [← fq ty inst u v (MissProof.byteTerm a) (MissProof.byteTerm b) us vs]
      have htest : holds ctx (slots ty inst u v (MissProof.byteTerm a) (MissProof.byteTerm b) us vs)
          (both (a == b)) := by
        intro d hd
        simp only [both, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨_,list_step _ _ ha,fun _ => rfl⟩
        · exact ⟨_,list_step _ _ hb,fun _ => rfl⟩
        · exact ⟨_,elem_ok hc a b,fun _ => rfl⟩
      cases he : (a == b) <;> rw [he] at htest
      · exact run_ok (hs a b) htest first.1.2 ⟨0, fun _ _ => rfl⟩
      · apply run_ok (hs a b) htest first.2
        rw [job, EqualProof.tail]
        exact ih (i+1) (by rw [getElem?_def] at ha; split at ha <;> first | contradiction | omega) inv fp
    · rename_i ha hb
      rw [← fq ty inst u v (MissProof.byteTerm 0) (MissProof.byteTerm 0) us vs]
      refine run_ok (hs 0 0) ?_ first.1.1.1.1 ⟨0, fun _ _ => rfl⟩
      intro d hd
      simp at hd
      rcases hd with rfl | rfl
      · exact ⟨_,end_step _ _ ha,fun _ => rfl⟩
      · exact ⟨_,end_step _ _ hb,fun _ => rfl⟩
    · rename_i a b ha hb
      cases hl : l[i]? <;> cases hr : r[i]?
      · exact False.elim (hb hl hr)
      · rename_i d
        rw [← fq ty inst u v (MissProof.byteTerm 0) (MissProof.byteTerm d) us vs]
        refine run_ok (hs 0 d) ?_ first.1.1.1.2 ⟨0,fun _ _ => rfl⟩
        intro e he
        simp at he
        rcases he with rfl | rfl
        · exact ⟨_,end_step _ _ hl,fun _ => rfl⟩
        · exact ⟨_,list_step _ _ hr,fun _ => rfl⟩
      · rename_i d
        rw [← fq ty inst u v (MissProof.byteTerm d) (MissProof.byteTerm 0) us vs]
        refine run_ok (hs d 0) ?_ first.1.1.2 ⟨0,fun _ _ => rfl⟩
        intro e he
        simp at he
        rcases he with rfl | rfl
        · exact ⟨_,list_step _ _ hl,fun _ => rfl⟩
        · exact ⟨_,end_step _ _ hr,fun _ => rfl⟩
      · exact False.elim (ha _ _ hl hr)

theorem rest_ok (hb : byteCheck ctx) (hc : Equal.check ctx.env ctx.maxBytes ``List.beq 1)
    (hx : x.toUTF8[0]? = some a) (y : String) (b : UInt8) :
    Gives (job ctx (inputs x y a b .stuck .stuck) (rest (scan x.toUTF8 y.toUTF8 x.toUTF8.size 1)).head)
      (.ctor (boolName (scan x.toUTF8 y.toUTF8 x.toUTF8.size 1)) []) := by
  simp only [Equal.check, Bool.and_eq_true] at hc
  replace hc := hc.2
  split at hc <;> try contradiction
  simp only [Bool.and_eq_true] at hc
  have h := loop hb x.toUTF8 y.toUTF8 hc.1.2 (EqualProof.fresh _)
    x.toUTF8.size 1 (by rw [getElem?_def] at hx; split at hx <;> first | contradiction | omega)
    hc.1.1 (by intro _ _ _ _ _ _ _ _; rfl)
  exact h.unapp.unapp.unapp.unapp

theorem finish_ok {n : Nat}
    (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ (bits true))
    (hr : Spec.hasEqRec ctx.env) (hp : Spec.propConst ctx.env ``Eq 3)
    (hxy : σ 6 = σ 7) (hd : Same ctx Spec.maxDataChecks [σ 6])
    (hf : finish ctx n p) : DecideListProof.Returns ctx (fill σ p) true := by
  induction n generalizing p with
  | zero => exact DecideListProof.result_ok hs hc hf
  | succ n ih =>
    rw [finish] at hf
    split at hf <;> try contradiction
    rename_i ty x mot v y pf args he
    rw [Bool.and_eq_true] at hf
    obtain ⟨q,hq,h⟩ := ih hf.2
    have hv := jump_ok _ _ _ h
    rw [List.append_nil] at hv
    refine ⟨q,hq,run_ok hs hc he ?_⟩
    simp only [job, List.map_cons]
    apply Gives.step
    have hguard : ∃ k, ∀ i ≥ k, (fill σ ty).isProp ctx.env 0 ||
        Spec.sameData ctx.env (Spec.eval ctx.env ctx.maxBytes i) Spec.maxDataChecks
          [fill σ x] [fill σ y] := by
      have hh := hf.1
      unfold castOK at hh
      split at hh <;> try contradiction
      · simp only [fill, ← hxy]
        exact ⟨hd.choose,fun i hi => by simp [hd.choose_spec i hi]⟩
      · exact ⟨0, fun _ _ => by simp [fill, Spec.Term.isProp,hp]⟩
    obtain ⟨k,hk⟩ := hguard
    obtain ⟨m,hm⟩ := hv
    refine ⟨max k m, fun i hi => ?_⟩
    have hag := hk i (by omega)
    simp only [Spec.step,Spec.constant,Spec.primitive?,hr,↓reduceIte,Spec.eqRec]
    simp only [call] at hm
    rcases Bool.or_eq_true_iff.mp hag with hh | hh <;> simp [hh,guard,hm i (by omega)]
theorem project {info : ConstructorVal} {b : Bool} {t : Spec.Term}
    (h : DecideListProof.Returns ctx t b)
    (hi : ctx.env.find? ``Decidable.intro = some (.ctorInfo info)) (ht : info.induct = ``Decidable)
    (hf : run ctx.env ctx.maxBytes [] (.const (boolName b) 0) = some (.ctor (boolName b) [])) :
    Gives (call ctx (.proj ``Decidable 0 t) []) (.ctor (boolName b) []) := by
  obtain ⟨pf,_,i,he⟩ := h
  have hs : ∀ i : Nat, Closed ((fun _ => Spec.Term.stuck) i) := fun _ _ _ => rfl
  have g : Gives (call ctx (.const (boolName b) 0) []) (.ctor (boolName b) []) :=
    run_ok hs (by simp [holds]) hf ⟨0,fun _ _ => rfl⟩
  obtain ⟨j,hg⟩ := g
  apply Gives.step
  refine ⟨max i j,fun n hn => ?_⟩
  simp only [call] at he hg
  simp [Spec.step, he n (by omega), Spec.project, hi, ht, guard, hg n (by omega)]

theorem computed_ok {b : Bool} (ht : Closed t) (hu : Closed u)
    (gt : Gives (call ctx t []) (.str x)) (gu : Gives (call ctx u []) (.str y))
    (hc : ByteEq.check ctx s) (hcmp : compare? x y = some b) :
    DecideListProof.Returns ctx (.app (.app (.const s 0) t) u) b := by
  simp only [compare?,Option.pure_def] at hcmp
  rw [obind] at hcmp
  obtain ⟨a,ha,hcmp⟩ := hcmp
  rw [obind] at hcmp
  simp only [guarded,Option.some.injEq] at hcmp
  obtain ⟨d,hd,hs,hg,rfl⟩ := hcmp
  simp only [ByteEq.check, Id.run,pure] at hc
  split at hc <;> try contradiction
  rename_i info hi
  split at hc <;> try contradiction
  rename_i l r _
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hind,hr⟩,hp⟩,⟨⟨hcheck,hbyte⟩,heq⟩⟩,⟨hl,hm⟩⟩,⟨⟨ht₁,hf₁⟩,hdiff⟩⟩,⟨ht₂,hf₂⟩⟩,hno⟩,hyes⟩ := hc
  let σ := inputs x y a d t u
  let res := a == d && scan x.toUTF8 y.toUTF8 x.toUTF8.size 1
  have hσ := TextProof.closed x y a d ht hu
  have hdec : holds ctx σ conditions := TextProof.decode_ok gt gu ha hd
  have he : DecideListProof.Returns ctx (fill σ bytes) res := by
    have hc := byte_cmp ht hu hl hm x y a d
    unfold res
    cases e : (a == d) <;> rw [e] at hc
    · refine DecideListProof.result_ok hσ ?_ hdiff
      intro c h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_,hc,fun _ => rfl⟩
      · exact hdec _ h
    · rw [Bool.true_and]
      have hnext := rest_ok hbyte heq ha y d
      have hh : ∀ b, DecideList.result b
          (run ctx.env ctx.maxBytes (rest b :: equal l r :: conditions) bytes) := by
        intro b; cases b <;> assumption
      refine DecideListProof.result_ok hσ ?_ (hh _)
      intro c h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_,hnext,fun _ => rfl⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_,hc,fun _ => rfl⟩
      · exact hdec _ h
  have hb : holds ctx σ (bits res) := by
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨_,project he hi hind ?_,fun _ => rfl⟩
      cases res <;> assumption
    · exact hdec _ h
  change DecideListProof.Returns ctx (fill σ (entry s)) res
  change (!res || decide (x.toUTF8 = y.toUTF8)) = true at hg
  cases h : res <;> rw [h] at hb hg
  · exact DecideListProof.result_ok hσ hb hno
  · simp at hg
    have he : σ 6 = σ 7 := congrArg (fun buf => Spec.Term.byteList buf 0) hg
    exact finish_ok hσ hb hr hp he (same_bytes (b := x.toUTF8) (i := 0)
      (n := 65535) hcheck (by simpa [Spec.maxDataChecks, Nat.lt_succ_iff] using hs)) hyes

theorem check_ok {b : Bool} (hc : ByteEq.check ctx s) (hcmp : compare? x y = some b) :
    DecideListProof.Returns ctx (.app (.app (.const s 0) (.lit (.strVal x))) (.lit (.strVal y))) b :=
  computed_ok (fun _ _ => rfl) (fun _ _ => rfl)
    (.step ⟨0,fun _ _ => rfl⟩) (.step ⟨0,fun _ _ => rfl⟩) hc hcmp

end Lean.Kernel.Nbe.Soundness.ByteEqProof

namespace Lean.Kernel.Nbe.Soundness
open Machine

theorem sim_text {ctx : Context} {w : World} {ts : List Spec.Term}
    {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action}
    (hd : Text.check ctx name arity) (args : ArgsRel w cs ts)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Text.apply fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rcases args with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ <;> try exact slow _ (.refl _)
  simp only [Text.check, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨rfl,_⟩,hd⟩ := hd
  rw [Text.apply]
  refine .force hx fun u v _ g hv gx => ?_
  cases hv <;> try exact slow _ g
  refine .force (hy.ext g) fun z v _ f hv gy => ?_
  cases hv <;> try exact slow _ (g.trans f)
  simp only
  split <;> try exact slow _ (g.trans f)
  rename_i b he
  obtain ⟨pf,hpf,hc⟩ := ByteEqProof.computed_ok hx.closed hy.closed gx gy hd he
  exact .done (.ctor (.cons (.term z (.const (Derive.DecideList.boolName b) []))
    (.cons (related_dead hpf) .nil))) hc.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness
