/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.ScalarProofs
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.OrderProofs
import all Lean.Kernel.Nbe.ListDecisionProofs

/-!
A packed comparison simulates the initial and recursive equations of
`List.compareLex`. Each head is the reduction of a separate `UInt8.ofNat`
application and each remaining tail is a byte list in the specification.
-/

namespace Lean.Kernel.Nbe.Soundness.ByteLexProof

open Machine Machine.ByteLex Derive NumericProof

variable {ctx : Context} {w : World} {p q : Pattern} {a b t s : Spec.Term}

def digit (n : Nat) : Spec.Term := .app (.const ``UInt8.ofNat 0) (.lit (.natVal n))

inductive Matches (ctx : Context) (t : Spec.Term) : View → Prop where
  | nil (h : Gives (call ctx t []) (.ctor ``List.nil [])) : Matches ctx t .nil
  | cons {n buf i} (h : Gives (call ctx t []) (.ctor ``List.cons [digit n, .byteList buf i])) :
      Matches ctx t (.cons (n % 256) buf i)

theorem view_ok {v : Value} {z : Spec.Value} {x : View}
    (hv : ValRel w v z) (hg : Gives (call ctx t []) z) (he : view? v = some x) :
    Matches ctx t x := by
  unfold view? at he
  split at he <;> try contradiction
  · cases he
    cases hv with | ctor fs => cases fs; exact .nil hg
  · cases he
    cases hv with | ctor fs =>
    cases fs with | cons hh fs =>
    cases fs with | cons ht fs =>
    cases fs
    cases ht
    cases hh with | shared _ _ body =>
    cases body
    exact .cons hg

def read (b : ByteArray) (i : Nat) : View :=
  if h : i < b.size then .cons b[i].toNat b (i+1) else .nil

theorem advance_eq (a b : ByteArray) (i j : Nat) (next : Next) :
    advance a i b j next = compareHeads next (read a i) (read b j) := by
  unfold advance read
  split <;> split <;> rfl

theorem read_ok (buf : ByteArray) (i : Nat) :
    Matches ctx (.byteList buf i) (read buf i) := by
  unfold read
  split
  · rename_i h
    have hm : buf[i].toNat < 256 := buf[i].toFin.isLt
    have r : Matches ctx (.byteList buf i) (.cons (buf[i].toNat % 256) buf (i+1)) :=
      .cons (.step ⟨0,fun _ _ => by simp [Spec.step, h, digit]⟩)
    rwa [Nat.mod_eq_of_lt hm] at r
  · rename_i h
    exact .nil (.step ⟨0,fun _ _ => by simp [Spec.step, h]⟩)

def cmp (a : Spec.Term) : Spec.Term :=
  .app (.app (.const ``Ord.compare 1) a) (.const ``UInt8.instOrd 0)

structure Checked (ctx : Context) (p : Pattern) : Prop where
  ord : Order.checkByte ctx
  byte : ByteData.byte ctx (Order.byteValue (.app (.const ``UInt8.ofNat 0) (.hole 3)))
  next : step ctx p (p.replace Equal.update)
  fresh : EqualProof.Fresh p

theorem head_ok (hc : Checked ctx p) (hb : Closed b) (x y : Nat) :
    Gives (call ctx (cmp b) [digit x,digit y]) (.ctor (orderName (x % 256) (y % 256)) []) := by
  have d : ∀ n, Computes ctx (byteVal (digit n)) (n % 256) := by
    intro n
    have hs : ∀ _ : Nat, Closed (.lit (.natVal n)) := fun _ _ _ => rfl
    exact byte_ok (σ := fun _ => .lit (.natVal n)) (slot := 3) hs (.step ⟨0,fun _ _ => rfl⟩) hc.byte
  refine byte_order hc.ord hb (fun _ _ => rfl) (fun _ _ => rfl) (d x) (d y) ?_
  have h := hc.byte
  simp only [ByteData.byte, Id.run, pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.le_trans (Number.numBytes_mono (Nat.mod_lt x (by decide : 0 < 256)))
    (Nat.le_trans (by decide : numBytes 256 ≤ 64) h.2)

def NextOK (ctx : Context) (w : World) (a b : Spec.Term) (p : Pattern) (next : Next) :=
  ∀ u i v j, Sim ctx w (next u i v j)
    (call ctx (fill (slots a (cmp b) (.byteList u i) (.byteList v j) .stuck) p) [])

theorem compareHeads_ok {l r : View} {next : Next} (hc : Checked ctx p) (ha : Closed a) (hb : Closed b)
    (ht : Closed t) (hs : Closed s) (hl : Matches ctx t l) (hr : Matches ctx s r)
    (first : step ctx q (p.replace Equal.update)) (fq : EqualProof.Fresh q) (hn : NextOK ctx w a b p next) :
    Sim ctx w (compareHeads next l r) (call ctx (fill (slots a (cmp b) t s .stuck) q) []) := by
  have hf : Closed (cmp b) := by
    intro x i
    simp only [cmp, Spec.subst, hb x i]
  simp only [ByteLex.step, Bool.and_eq_true, decide_eq_true_eq] at first
  obtain ⟨⟨⟨⟨⟨hnn,hnc⟩,hcn⟩,hlt⟩,hgt⟩,heq⟩ := first
  cases hl with
  | nil hx =>
    cases hr with
    | nil hy =>
      have hσ := slots_closed ha hf ht hs (xs := .stuck) (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine .done (.ctor .nil) (run_ok hσ ?_ hnn ⟨0,fun _ _ => rfl⟩)
      intro d hd
      simp at hd
      rcases hd with rfl | rfl
      · exact ⟨_,hx,fun _ => rfl⟩
      · exact ⟨_,hy,fun _ => rfl⟩
    | @cons y v j hy =>
      rw [← fq a (cmp b) t s .stuck (digit y) .stuck (.byteList v j)]
      have hσ := slots_closed ha hf ht hs (xs := .stuck) (x := digit y) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.byteList v j)
      refine .done (.ctor .nil) (run_ok hσ ?_ hnc ⟨0,fun _ _ => rfl⟩)
      intro d hd
      simp at hd
      rcases hd with rfl | rfl
      · exact ⟨_,hx,fun _ => rfl⟩
      · exact ⟨_,hy,fun _ => rfl⟩
  | @cons x u i hx =>
    cases hr with
    | nil hy =>
      rw [← fq a (cmp b) t s (digit x) .stuck (.byteList u i) .stuck]
      have hσ := slots_closed ha hf ht hs (xs := digit x) (x := .stuck) (t := .byteList u i)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine .done (.ctor .nil) (run_ok hσ ?_ hcn ⟨0,fun _ _ => rfl⟩)
      intro d hd
      simp at hd
      rcases hd with rfl | rfl
      · exact ⟨_,hx,fun _ => rfl⟩
      · exact ⟨_,hy,fun _ => rfl⟩
    | @cons y v j hy =>
      let σ := slots a (cmp b) t s (digit x) (digit y) (.byteList u i) (.byteList v j)
      have hσ : ∀ i, Closed (σ i) := slots_closed ha hf ht hs
        (xs := digit x) (x := digit y) (t := .byteList u i)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (.byteList v j)
      have h : holds ctx σ (both (orderName (x % 256) (y % 256))) := by
        intro d hd
        simp [both] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨_,hx,fun _ => rfl⟩
        · exact ⟨_,hy,fun _ => rfl⟩
        · exact ⟨_,head_ok hc hb x y,fun _ => rfl⟩
      rw [← fq a (cmp b) t s (digit x) (digit y) (.byteList u i) (.byteList v j), compareHeads]
      unfold orderName at h
      split
      · rename_i lt
        rw [ite_eq_left lt] at h
        exact .done (.ctor .nil) (run_ok hσ h hlt ⟨0,fun _ _ => rfl⟩)
      rename_i lt
      rw [ite_eq_right lt] at h
      split
      · rename_i eq
        rw [ite_eq_left eq] at h
        apply Sim.map _ (fun _ => run_ok hσ h heq)
        unfold σ
        rw [job, EqualProof.tail]
        exact hn u i v j
      · rename_i eq
        rw [ite_eq_right eq] at h
        exact .done (.ctor .nil) (run_ok hσ h hgt ⟨0,fun _ _ => rfl⟩)

theorem scan_ok (hc : Checked ctx p) (ha : Closed a) (hb : Closed b) (fuel : Nat) :
    NextOK ctx w a b p (scan fuel) := by
  induction fuel generalizing w with
  | zero => exact fun _ _ _ _ => .stuck
  | succ fuel ih =>
    intro u i v j
    rw [scan, advance_eq]
    refine compareHeads_ok hc ha hb (fun _ _ => rfl) (fun _ _ => rfl) (read_ok ..) (read_ok ..)
      hc.next hc.fresh ?_
    intro u i v j
    split
    · exact .delay .stuck fun _ _ => ih u i v j
    · exact ih u i v j

theorem sim {ts : List Spec.Term} {name : Name} {arity : Nat} {cs : Args}
    {fallback : Args → Action} (hn : name == ``List.compareLex && arity == 1)
    (args : ArgsRel w cs ts)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (Ordered ctx name arity ts)) :
    Sim ctx w (ByteLex.apply (Thunk.mk fun _ => ByteLex.check ctx) fallback cs) (Ordered ctx name arity ts) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨rfl,rfl⟩ := hn
  rcases args with _ | ⟨a, _ | ⟨f, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩ <;> try exact slow _ (.refl _)
  simp only [ByteLex.apply]
  split <;> try exact slow _ (.refl _)
  rename_i hu
  obtain ⟨_,_,ht,hi,rfl⟩ := unwrap_eq f hu
  split <;> try exact slow _ (.refl _)
  rename_i he
  rw [Bool.and_eq_true] at he
  have hc : ByteLex.check ctx := he.2
  simp only [ByteLex.check, Bool.and_eq_true] at hc
  obtain ⟨⟨ho,hb⟩,hc⟩ := hc
  split at hc <;> try contradiction
  rename_i t _
  rw [Bool.and_eq_true] at hc
  have inv : Checked ctx (t.replace Equal.rename) := ⟨ho,hb,hc.2,EqualProof.fresh _⟩
  have h := baseInstance_eq hi he.1
  subst_vars
  refine .force x fun _ _ _ g hv hg => ?_
  split <;> try exact slow _ g
  rename_i hx
  refine .force (y.ext g) fun _ _ _ e hw hk => ?_
  split <;> try exact slow _ (g.trans e)
  rename_i hy
  apply (compareHeads_ok inv a.closed ht.closed x.closed y.closed (view_ok hv hg hx)
    (view_ok hw hk hy) hc.1 (fun _ _ _ _ _ _ _ _ => rfl)
    (next := tails) (fun _ _ _ _ => scan_ok inv a.closed ht.closed _ _ _ _ _)).map
  intro _ h
  simp only [ByteLex.start, fill] at h
  exact h.unapp.unapp.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness.ByteLexProof
