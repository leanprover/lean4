/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.ScalarProofs
import Init.ByCases
import Init.Data.List.Find
import Init.Data.Option.Lemmas
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.Numeric

/-!
Verification of numeric loops. A computed state denotes the result of an
unevaluated argument in the specification. A successful return discharges
every pending successor, including its numeral size check.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive
namespace NumericProof
open Machine.Numeric

variable {ctx : Context} {σ : Nat → Spec.Term} {p f : Pattern} {x : Number}
  {a : Atom} {v : Spec.Value} {n : Nat} {t : Spec.Term}

theorem atom_ok (hs : ∀ i, Closed (σ i)) (hx : Computes ctx (σ 4) x.val)
    (he : atom ctx p = some a) (hb : numBytes (a.apply x).val ≤ ctx.maxBytes) :
    Computes ctx (fill σ p) (a.apply x).val := by
  rw [atom, obind] at he
  obtain ⟨h,hh,he⟩ := he
  apply run_ok hs (by simp [holds]) hh
  split at he <;> try contradiction
  · cases he; exact hx
  · cases he; exact ⟨0,fun _ _ => rfl⟩
  · rw [guarded] at he
    cases he.2
    simp only [Atom.apply, Number.val_succ] at hb ⊢
    exact inc_ok (state hs hx (of_decide_eq_true he.1)) hb
  · rw [guarded] at he
    cases he.2
    simp only [Atom.apply, Number.val_succ] at hb ⊢
    exact add_one_ok (state hs hx (of_decide_eq_true he.1)) hb
  · rw [obind] at he
    obtain ⟨op,ho,he⟩ := he
    rw [guarded, obind] at he
    obtain ⟨ha,_,hy,he⟩ := he
    split at he <;> try contradiction
    cases he
    have he := List.find?_some ho
    simp only [beq_iff_eq] at he
    rw [← he]
    exact op_ok op (state hs hx (of_decide_eq_true ha)) (const_num hs hy) hb

def added (n : Nat) (inc : Bool) := if inc then n+1 else n

theorem recursive_ok {h : Head} {q : Pattern} {inc : Bool} (hr : recursiveCall h = some (q,inc))
    (hv : Computes ctx (fill σ q) n) (hb : numBytes (added n inc) ≤ ctx.maxBytes) :
    Gives (job ctx σ h) (.nat (added n inc)) := by
  unfold recursiveCall at hr
  split at hr <;> try contradiction
  · cases hr; exact add_one_ok hv hb
  · cases hr; exact inc_ok hv hb
  · cases hr; exact hv

def Correct (ctx : Context) (σ : Nat → Spec.Term) (x : Number) (p f : Pattern) : Branch → Prop
  | .stop atom => Computes ctx (fill σ p) (atom.apply x).val
  | .again atom inc =>
    numBytes (atom.apply x).val ≤ ctx.maxBytes →
    ∃ t, Closed t ∧ Computes ctx t (atom.apply x).val ∧
      ∀ n, numBytes (added n inc) ≤ ctx.maxBytes →
        Computes ctx (.app (fill σ (f.replace advance)) t) n →
        Computes ctx (fill σ p) (added n inc)

theorem branch_ok {c : Case} {b : Branch} (hs : ∀ i, Closed (σ i))
    (hx : Computes ctx (σ 4) x.val) (hc : holds ctx σ c)
    (he : Numeric.branch ctx p f c = some b) :
    Correct ctx σ x p f b := by
  rw [Numeric.branch, obind] at he
  obtain ⟨h,hh,he⟩ := he
  split at he
  · rename_i g arg inc hr
    rw [guarded, guarded, obind] at he
    obtain ⟨heq,hb,a,ha,he⟩ := he
    have := of_decide_eq_true heq
    subst g
    cases he
    intro bound
    exact ⟨fill σ arg, fill_closed hs hb, atom_ok hs hx ha bound, fun n hn ret =>
      run_ok hs hc hh (recursive_ok hr ret hn)⟩
  · split at he <;> try contradiction
    · cases he; exact run_ok hs hc hh hx
    · cases he; exact run_ok hs hc hh ⟨0,fun _ _ => rfl⟩

def cmp (eq : Bool) (x y : Number) : Bool := if eq then x.equal y else x.ble y

theorem cmp_ok {name : Name} {a b : Pattern} {l r : Atom}
    (hs : ∀ i, Closed (σ i)) (hx : Computes ctx (σ 4) x.val)
    (hn : (name == ``Nat.ble || name == ``Nat.beq) = true)
    (hl : atom ctx a = some l) (hr : atom ctx b = some r)
    (bl : numBytes (l.apply x).val ≤ ctx.maxBytes) (br : numBytes (r.apply x).val ≤ ctx.maxBytes) :
    Gives (job ctx σ (.op name [a,b]))
      (.ctor (if cmp (name == ``Nat.beq) (l.apply x) (r.apply x) then ``Bool.true else ``Bool.false) []) := by
  obtain ⟨i,hi⟩ := atom_ok hs hx hl bl
  obtain ⟨j,hj⟩ := atom_ok hs hx hr br
  simp only [job, List.map_cons, List.map_nil]
  apply Gives.step
  refine ⟨max i j, fun k hk => ?_⟩
  simp only [call] at hi hj
  simp only [Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with rfl | rfl <;>
    simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi k (by omega), hj k (by omega),
      Spec.bool, cmp, Number.ble_eq, Number.equal_eq, bind, Option.bind]

variable {prog : Program} {u : Bool}

theorem program_ok (hs : ∀ i, Closed (σ i)) (hx : Computes ctx (σ 4) x.val)
    (he : program ctx p f u = some prog) :
    (holds ctx σ (zeroCase u) → Computes ctx (fill σ p) (prog.zero.apply x).val) ∧
    (holds ctx σ (succCase u) →
      numBytes (prog.lhs.apply x).val ≤ ctx.maxBytes →
      numBytes (prog.rhs.apply x).val ≤ ctx.maxBytes →
      Correct ctx σ x p f (if cmp prog.eq (prog.lhs.apply x) (prog.rhs.apply x)
        then prog.yes else prog.no)) := by
  rw [program, obind] at he
  obtain ⟨h,_,he⟩ := he
  split at he <;> try contradiction
  rename_i name a b _
  rw [guarded] at he
  simp only [obind] at he
  obtain ⟨hn,r,hz,z,hz',l,hl,m,hm,yes,hy,no,hno,h⟩ := he
  cases h
  constructor
  · intro hc
    unfold base at hz'
    split at hz' <;> try contradiction
    · cases hz'; exact run_ok hs hc hz hx
    · cases hz'; exact run_ok hs hc hz ⟨0,fun _ _ => rfl⟩
  · intro hc bl br
    have hg : holds ctx σ (choice u (.op name [a,b]) (cmp (name == ``Nat.beq) (l.apply x) (m.apply x))) := by
      intro asm he
      simp only [choice, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨_,cmp_ok hs hx hn hl hm bl br, fun _ => rfl⟩
      · exact hc _ he
    simp only
    split
    · rename_i htest
      rw [htest] at hg
      exact branch_ok hs hx hg hy
    · rename_i htest
      rw [Bool.eq_false_iff.mpr htest] at hg
      exact branch_ok hs hx hg hno

def inputs (fuel state pred : Spec.Term) : Nat → Spec.Term :=
  slots .stuck .stuck fuel .stuck state .stuck .stuck pred

theorem next_fn (g : Pattern) (σ : Nat → Spec.Term) (arg pred : Spec.Term) :
    fill σ (g.replace advance) =
      fill (inputs (σ 7) arg pred) (g.replace pin) := by
  rw [fill_replace, fill_replace]
  apply congrArg (fun h => fill h g)
  funext i
  simp only [advance, pin]
  split <;> simp_all [fill, inputs, slots]

theorem cases_ok (v : Number) (hf : Computes ctx (σ (if u then 4 else 2)) v.val)
    (hb : numBytes v.val ≤ ctx.maxBytes) (hp : σ 7 = .lit (.natVal v.pred.val)) :
    if v.leFrom 1 then holds ctx σ (succCase u) else holds ctx σ (zeroCase u) := by
  rw [Number.leFrom_eq]
  rw [Number.val_pred] at hp
  cases h : v.val with
  | zero =>
    rw [h] at hf
    change holds ctx σ (zeroCase u)
    intro a ha
    simp only [zeroCase, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨_,hf,fun _ => rfl⟩
    · exact ⟨.nat 0, ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | succ k =>
    rw [h] at hf hp hb
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, ↓reduceIte]
    intro a ha
    simp only [succCase, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨_,hf,fun _ => by simp [shape, Spec.unpack, fill, hp]⟩
    · refine ⟨.nat (k+1),?_,fun _ => by simp [shape, Spec.unpack, fill, hp]⟩
      simp only [job, hp, Nat.add_sub_cancel]
      apply inc_ok (i := k) ⟨1,fun n hn => by cases n <;> first | contradiction | rfl⟩
      exact hb

-- The continuation accounts for the stack of additions represented by the offset.
def Returns (ctx : Context) (a : Action) (off : Nat) (t : Spec.Term) : Prop :=
  ∀ (w : World) (j : Job), (∀ n, numBytes (n+off) ≤ ctx.maxBytes →
    Computes ctx t n → Gives j (.nat (n+off))) → Sim ctx w a j

theorem finish_ok {off : Nat} (h : Computes ctx t x.val) : Returns ctx (finish ctx x off) off t := by
  intro w j k
  simp only [finish]
  split
  · exact .done .nat (k _ (by assumption) h)
  · exact .stuck

theorem execute_ok (steps : Nat) (fuel x : Number) (off : Nat)
    (ht : program ctx (.app (f.replace pin) (.hole 4)) f false = some prog)
    (he : program ctx p f u = some prog)
    (hs : ∀ i, Closed (σ i))
    (hf : Computes ctx (σ (if u then 4 else 2)) fuel.val)
    (hb : numBytes fuel.val ≤ ctx.maxBytes)
    (hp : σ 7 = .lit (.natVal fuel.pred.val))
    (hx : Computes ctx (σ 4) x.val) :
    Returns ctx (execute ctx prog steps fuel x off) off (fill σ p) := by
  induction steps generalizing σ p u x fuel off with
  | zero => exact fun _ _ _ => .stuck
  | succ steps ih =>
    obtain ⟨hz,hsucc⟩ := program_ok hs hx he
    have hc := cases_ok fuel hf hb hp
    rw [execute]
    split
    case isFalse h =>
      rw [ite_eq_right h] at hc
      exact finish_ok (hz hc)
    rename_i h
    rw [ite_eq_left h] at hc
    simp only [Number.fits_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    split
    · exact fun _ _ _ => .stuck
    rename_i hsize
    have hb' := hsucc hc (by omega) (by omega)
    simp only [cmp] at hb'
    split
    · rename_i atom ha
      erw [ha] at hb'
      exact finish_ok hb'
    · rename_i atom inc ha
      erw [ha] at hb'
      split
      · exact fun _ _ _ => .stuck
      rename_i hsize'
      obtain ⟨arg,harg,hy,hret⟩ := hb' (by omega)
      let pred := Spec.Term.lit (.natVal fuel.pred.pred.val)
      let τ := inputs (σ 7) arg pred
      have hτ : ∀ i, Closed (τ i) := slots_closed (fun _ _ => rfl) (fun _ _ => rfl)
        (hs 7) (fun _ _ => rfl) harg (fun _ _ => rfl) (fun _ _ => rfl) pred (fun _ _ => rfl)
      have hpred : Computes ctx (τ 2) fuel.pred.val := by
        change Computes ctx (σ 7) _
        rw [hp]
        exact ⟨1,fun n hn => by cases n <;> first | contradiction | rfl⟩
      have hbound := Nat.le_trans (Number.numBytes_mono (show fuel.pred.val ≤ fuel.val by
        rw [Number.val_pred]; exact Nat.sub_le ..)) hb
      have hstep := ih fuel.pred (atom.apply x) (if inc then off+1 else off) ht hτ hpred hbound rfl hy
      have hgo : Returns ctx
          (execute ctx prog steps fuel.pred (atom.apply x) (if inc then off+1 else off))
          off (fill σ p) := by
        intro w j k
        apply hstep w j
        intro i hi hv
        have eq : i + (if inc then off+1 else off) = added i inc + off := by
          cases inc <;> simp [added] <;> omega
        rw [eq] at hi ⊢
        apply k _ hi
        apply hret i (Nat.le_trans (Number.numBytes_mono (Nat.le_add_right ..)) hi)
        rw [next_fn f σ arg pred]
        exact hv
      split
      · exact fun w j k => .delay .stuck fun _ _ => hgo _ j k
      · exact hgo

theorem divisor_ok {d k x : Nat} {inc : Bool}
    (shape : divisor? prog = some (d,k,inc)) (hd : d ≤ x)
    (bx : numBytes (x+1) ≤ ctx.maxBytes) :
    numBytes (prog.lhs.apply (.lit x)).val ≤ ctx.maxBytes ∧
    numBytes (prog.rhs.apply (.lit x)).val ≤ ctx.maxBytes ∧
    (if cmp prog.eq (prog.lhs.apply (.lit x)) (prog.rhs.apply (.lit x))
      then prog.yes else prog.no) = .again (.binary .div k) inc := by
  unfold divisor? at shape
  split at shape <;> try contradiction
  all_goals
    cases shape
    simp only [Atom.apply, cmp, Bool.false_eq_true, ↓reduceIte, Number.ble_eq, Number.val_succ,
      show ∀ n, (Number.lit n).val = n from fun _ => rfl, decide_eq_true_eq]
    refine ⟨Nat.le_trans (Number.numBytes_mono (by omega)) bx,
      Nat.le_trans (Number.numBytes_mono (by omega)) bx, ?_⟩
    split <;> first | rfl | omega

theorem divisions_ok (d k : Nat) (inc : Bool) (count fuel x off : Nat)
    (ht : program ctx (.app (f.replace pin) (.hole 4)) f false = some prog)
    (he : program ctx p f u = some prog)
    (shape : divisor? prog = some (d,k,inc))
    (hs : ∀ i, Closed (σ i))
    (hf : Computes ctx (σ (if u then 4 else 2)) fuel)
    (hb : numBytes fuel ≤ ctx.maxBytes)
    (hp : σ 7 = .lit (.natVal (fuel-1)))
    (hx : Computes ctx (σ 4) x) (bx : numBytes (x+1) ≤ ctx.maxBytes)
    (hcount : count ≤ fuel) (hguard : d ≤ x / k^count) :
    Returns ctx (execute ctx prog (10000000 - count) (.lit (fuel - count)) (.lit (x / k^count))
      (if inc then off + count else off)) off (fill σ p) := by
  suffices ∀ steps, Returns ctx
      (execute ctx prog steps (.lit (fuel - count)) (.lit (x / k^count))
        (if inc then off + count else off)) off (fill σ p) from this _
  intro steps
  induction count generalizing σ p u fuel x off with
  | zero =>
    simp only [Nat.sub_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero, ite_self]
    apply execute_ok steps (.lit fuel) (.lit x) off ht he hs hf hb _ hx
    rw [Number.val_pred]
    exact hp
  | succ n ih =>
    have hc := cases_ok (.lit fuel) hf hb (by rw [Number.val_pred]; exact hp)
    rw [Number.leFrom_eq, Number.val, ite_eq_left (decide_eq_true (by omega))] at hc
    have hd := Nat.le_trans hguard (Nat.div_le_self ..)
    obtain ⟨bl,br,step⟩ := divisor_ok shape hd bx
    have h := (program_ok (x := .lit x) hs hx he).2 hc bl br
    rw [step] at h
    have hx' := Nat.le_trans (Number.numBytes_mono (Nat.succ_le_succ (Nat.div_le_self x k))) bx
    simp only [Correct, Atom.apply, Op.apply, Number.val_div, show (Number.lit x).val = x from rfl] at h
    obtain ⟨arg,harg,hy,hret⟩ := h (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) hx')
    let pred := Spec.Term.lit (.natVal (fuel-1-1))
    let τ := inputs (σ 7) arg pred
    have hτ : ∀ i, Closed (τ i) := slots_closed (fun _ _ => rfl) (fun _ _ => rfl)
      (hs 7) (fun _ _ => rfl) harg (fun _ _ => rfl) (fun _ _ => rfl) pred (fun _ _ => rfl)
    have hpred : Computes ctx (τ 2) (fuel-1) := by
      change Computes ctx (σ 7) _
      rw [hp]
      exact ⟨1,fun n hn => by cases n <;> first | contradiction | rfl⟩
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hguard ⊢
    have hi := ih (fuel-1) (x/k) (if inc then off+1 else off) ht hτ hpred
      (Nat.le_trans (Number.numBytes_mono (Nat.sub_le ..)) hb) rfl hy hx' (by omega) hguard
    rw [show fuel - (n+1) = fuel-1-n by omega,
      show (if inc then off+(n+1) else off) =
        (if inc then (if inc then off+1 else off)+n else (if inc then off+1 else off)) by
          cases inc <;> simp <;> omega]
    intro w j next
    apply hi w j
    intro i hi hv
    have eq : i + (if inc then off+1 else off) = added i inc + off := by
      cases inc <;> simp [added] <;> omega
    rw [eq] at hi ⊢
    apply next _ hi
    apply hret i (Nat.le_trans (Number.numBytes_mono (Nat.le_add_right ..)) hi)
    rw [next_fn f σ arg pred]
    exact hv

theorem accelerate_ok (fuel x : Number)
    (ht : program ctx (.app (f.replace pin) (.hole 4)) f false = some prog)
    (he : program ctx p f u = some prog)
    (hs : ∀ i, Closed (σ i))
    (hf : Computes ctx (σ (if u then 4 else 2)) fuel.val)
    (hb : numBytes fuel.val ≤ ctx.maxBytes)
    (hp : σ 7 = .lit (.natVal fuel.pred.val))
    (hx : Computes ctx (σ 4) x.val) :
    Returns ctx (accelerate ctx prog fuel x) 0 (fill σ p) := by
  have slow := execute_ok 10000000 fuel x 0 ht he hs hf hb hp hx
  unfold accelerate
  dsimp only
  split <;> try exact slow
  rename_i d k inc shape
  split <;> try exact slow
  rename_i hsize
  split <;> try exact slow
  rename_i h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', Number.fits_eq, Number.val_succ, decide_eq_false_iff_not] at hsize
  rw [Number.val_pred] at hp
  have hi := divisions_ok d k inc _ _ _ 0 ht he shape hs hf hb hp hx (by omega) h.2 h.1
  simpa only [Nat.zero_add] using hi

theorem initial {fuel : Number} {t s : Spec.Term}
    (ht : program ctx (.app (f.replace pin) (.hole 4)) f false = some prog)
    (he : program ctx p f u = some prog) (hs : Closed s) (hc : Closed t)
    (hf : Computes ctx (if u then s else t) fuel.val)
    (hx : Computes ctx s x.val) (hb : fuel.fits ctx.maxBytes) :
    Returns ctx (accelerate ctx prog fuel x) 0
      (fill (inputs t s (.lit (.natVal fuel.pred.val))) p) := by
  rw [Number.fits_eq, decide_eq_true_eq] at hb
  apply accelerate_ok _ _ ht he _ _ hb rfl hx
  · exact slots_closed (fun _ _ => rfl) (fun _ _ => rfl) hc (fun _ _ => rfl) hs
      (fun _ _ => rfl) (fun _ _ => rfl) _ (fun _ _ => rfl)
  · cases u <;> exact hf

end NumericProof
open NumericProof

theorem sim_numeric {w : World} {ctx : Context} {plan : Numeric.Plan} {name : Name}
    {arity : Nat} {cs : Args} {ts : List Spec.Term} {fallback : Args → Action}
    (hm : Numeric.compile? ctx name arity = some plan) (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (plan.run ctx fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rw [Numeric.compile?, guarded] at hm
  obtain ⟨ha, hm⟩ := hm
  simp at ha
  subst arity
  split at hm <;> try contradiction
  split at hm <;> try contradiction
  split at hm
  rename_i e u _
  simp only [guarded, Numeric.check] at hm
  obtain ⟨_,hm⟩ := hm
  rw [obind] at hm
  obtain ⟨f,_,hm⟩ := hm
  rw [guarded, obind] at hm
  obtain ⟨_,prog,he,hm⟩ := hm
  rw [guarded] at hm
  obtain ⟨ht,hm⟩ := hm
  cases hm
  have ht := of_decide_eq_true ht
  cases u with
  | false =>
    rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try exact slow
    simp only [Numeric.Plan.run]
    refine .forceNat x ?_
    intro z n g hn
    refine .forceNat (y.ext g) ?_
    intro z a _ hy
    split <;> try exact .stuck
    rename_i hb
    apply initial ht he y.closed x.closed hn hy hb
    intro i _ h
    exact h.unapp.unapp.constant
  | true =>
    rcases args with _ | ⟨x, _ | _⟩ <;> try exact slow
    simp only [Numeric.Plan.run]
    refine .forceNat x ?_
    intro z n _ hn
    split <;> try exact .stuck
    rename_i hb
    apply initial ht he x.closed x.closed hn hn hb
    intro i _ h
    exact h.unapp.constant

end Lean.Kernel.Nbe.Soundness
