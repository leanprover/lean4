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

import all Lean.Kernel.Nbe.CharacterProofs
import all Lean.Kernel.Nbe.Symbolic
import all Lean.Kernel.Nbe.Span
import all Lean.Kernel.Nbe.SpanProofs
import all Lean.Kernel.Nbe.PrefixFold
import all Lean.Kernel.Nbe.PrefixFoldProofs
import all Lean.Kernel.Nbe.Stream

/-! Soundness of the checked traversals in `Stream`. -/

namespace Lean.Kernel.Nbe.Soundness.StreamProof
open Machine Derive NumericProof CharacterProof Machine.Stream
open Character (ground)

variable {ctx : Context} {w u : World} {ts : List Spec.Term} {cs : Args}
  {a b d l x y t : Spec.Term} {c f : Closure} {n i : Nat} {s : Name} {j : Job}
  {σ : Nat → Spec.Term} {p q r : Pattern} {plan : Plan} {fallback : Args → Action}

theorem charGuard (hs : ∀ i, Closed (σ i)) (ho : plan.op.byte = false)
    (hc : Computes ctx (fill σ (field plan.op)) n) (hn : n ≠ plan.limit)
    (hl : validLeft ctx plan.op p) (hr : ground ctx q = some plan.limit) :
    holds ctx σ [guardCase plan.op p q] := by
  simp [validLeft,ho] at hl
  obtain ⟨i,hi⟩ := run_ok hs (by simp [holds]) hl (v := .nat n) hc
  obtain ⟨k,hk⟩ := ground_ok hs hr
  intro z hz
  cases List.mem_singleton.mp hz
  simp only [guardCase,ho,Bool.false_eq_true,↓reduceIte]
  refine ⟨.ctor ``Bool.false [],?_,fun _ => rfl⟩
  apply Gives.step
  refine ⟨max i k,fun m hm => ?_⟩
  simp only [call] at hi hk
  simp [Spec.step,Spec.constant,Spec.primitive?,Spec.binary,hi m (by omega),hk m (by omega),
    Spec.bool, hn, bind, Option.bind]

theorem byteGuard (hs : ∀ i, Closed (σ i)) (ho : plan.op.byte)
    (hc : Computes ctx (σ 2) n) (hn : n%256 < plan.limit)
    (hl : validLeft ctx plan.op p) (hr : ground ctx q = some plan.limit) :
    holds ctx σ [guardCase plan.op p q] := by
  simp only [validLeft,ho,↓reduceIte] at hl
  split at hl <;> try contradiction
  rename_i r he
  have h := NumericProof.byte_ok hs hc hl
  have hm := hl
  simp only [ByteData.byte,Id.run,pure] at hm
  split at hm <;> try contradiction
  split at hm <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
  have size := Number.numBytes_mono (show n%256+1 ≤ 256 from Nat.mod_lt _ (by decide))
  have g : Computes ctx (fill σ p) (n%256+1) :=
    run_ok hs (by simp [holds]) he (inc_ok h (Nat.le_trans size (Nat.le_trans (by decide) hm.2)))
  have hv := le g (ground_ok hs hr)
  rw [show decide (n%256+1 ≤ plan.limit) = true by exact decide_eq_true hn] at hv
  intro z hz
  cases List.mem_singleton.mp hz
  simp only [guardCase,ho,↓reduceIte]
  exact ⟨_,hv,fun _ => rfl⟩

theorem character_ok (hw : w.ctx = ctx) (hs : ∀ i, Closed (σ i))
    (h : Character.checkOfNat ctx) (hc : Computes ctx (σ 2) n)
    (hl : ByteData.byte ctx (.app (.const ``UInt8.toNat 0) (Character.ByteLiteral.byte 0)) 2) :
    Related w (character (n%256)) (fill σ outputByte) := by
  simp only [character,characters,Array.getElem_ofFn]
  split <;> try omega
  have hn := NumericProof.byte_ok hs hc hl
  have hm := hl
  simp only [ByteData.byte,Id.run,pure] at hm
  split at hm <;> try contradiction
  split at hm <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
  have size := Number.numBytes_mono (show n%256+1 ≤ 256 from Nat.mod_lt _ (by decide))
  have hp := pack_ok hw (n := .lit (n%256)) (fill_closed hs rfl) hn h
    (by change n%256 < 55296; omega) (Nat.le_trans size (Nat.le_trans (by decide) hm.2))
  cases hp with
  | done hr hg =>
    cases hr; rename_i hfs
    exact TreeProof.record (fill_closed (p := outputByte) hs rfl) (hw.symm ▸ Gives.step hg) hfs


variable {op : Op} {k : Spec.Term}

def Fresh (op : Op) (p : Pattern) :=
  ∀ σ τ : Nat → Spec.Term, σ 4 = τ 4 → (op = .count → σ 2 = τ 2) → fill σ p = fill τ p

theorem fresh (op : Op) (p : Pattern) : Fresh op (p.replace (Stream.rename op)) := by
  intro σ τ hx hk
  rw [fill_replace,fill_replace]
  congr 1
  funext i
  simp only [Stream.rename]
  split <;> try rfl
  · exact hx
  split
  · exact hk (by assumption)
  rfl

def origin (l k : Spec.Term) := slots .stuck .stuck k .stuck l

theorem tail (h : Fresh op p) (ht : σ 6 = t) (hk : σ 7 = k) :
    fill σ (p.replace Stream.update) = fill (origin t k) p := by
  rw [fill_replace]
  exact h _ _ ht fun _ => hk

def Shift (ctx : Context) (op : Op) (k : Spec.Term) (n : Nat) :=
  Closed k ∧ (op = .count → Computes ctx k n ∧ numBytes n ≤ ctx.maxBytes)

structure Correct (ctx : Context) (plan : Plan) (p : Pattern) : Prop where
  bounded : p.bounded 0
  fresh : Fresh plan.op p
  again : Stream.step ctx plan p (p.replace Stream.update)
  literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields
  fields : Character.fieldsOK ctx
  ofNat : Character.checkOfNat ctx
  byte : ByteData.byte ctx (.app (.const ``UInt8.toNat 0) (Character.ByteLiteral.byte 0)) 2

def Element (w : World) (op : Op) (σ : Nat → Spec.Term) (c : Closure) :=
  if op = .pairs then ∀ a, Closed a → Gives (call w.ctx a []) (.ctor ``Prod.mk [σ 0,σ 1]) → Related w c a
  else if op.byte then Related w c (fill σ outputByte)
  else Related w c (σ 5)

theorem Element.ext (h : Element w op σ c) (g : Ext w u) : Element u op σ c := by
  by_cases hp : op = .pairs
  · simp only [Element,hp,↓reduceIte] at *
    exact fun _ hc he => (h _ hc (g.1 ▸ he)).ext g
  cases hb : op.byte <;> simp only [Element,hp,hb,Bool.false_eq_true,↓reduceIte] at * <;> exact h.ext g

abbrev predTerm (n : Nat) := Spec.Term.lit (.natVal (n-1))

def Accepted (ctx : Context) (w : World) (plan : Plan) (l k t : Spec.Term) (n : Nat)
    (left right : Pattern) (y : Closure) :=
  ∃ σ, (∀ i, Closed (σ i)) ∧ σ 4 = l ∧ (plan.op = .count → σ 2 = k) ∧
    σ 6 = t ∧ σ 7 = predTerm n ∧ Element w plan.op σ y ∧
    holds ctx σ (guardCase plan.op left right :: stepCase plan.op)

theorem holds_cons {a : Assumption} {cs : Case}
    (h : holds ctx σ [a]) (hs : holds ctx σ cs) : holds ctx σ (a::cs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | he
  · exact h b (by simp)
  exact hs b he

theorem acceptedChar {m : Nat} (hc : plan.op.byte = false) (hp : plan.op ≠ .pairs)
    (hv : validLeft ctx plan.op q) (hr : ground ctx r = some plan.limit)
    (ha : Computes ctx (value x) m) (hm : m ≠ plan.limit)
    (hx : Related w c x) (hk : Shift ctx plan.op k n) (hn : plan.op = .count → n ≠ 0)
    (hl : Closed l) (ht : Closed t) (he : Gives (call ctx l []) (.ctor ``List.cons [x,t])) :
    Accepted ctx w plan l k t n q r c := by
  let σ := slots .stuck .stuck k .stuck l x t (predTerm n)
  have st : Closed .stuck := fun _ _ => rfl
  have hs : ∀ i, Closed (σ i) := slots_closed st st hk.1 st hl hx.closed ht _ (fun _ _ => rfl)
  refine ⟨σ,hs,rfl,fun _ => rfl,rfl,rfl,?_,holds_cons (charGuard hs hc ?_ hm hv hr) ?_⟩
  · simp only [Element,hp,hc,Bool.false_eq_true,↓reduceIte]; exact hx
  · simp only [field,hp,↓reduceIte]; exact ha
  have h : holds ctx σ [Loop.consInput] := by
    intro z hz
    cases List.mem_singleton.mp hz
    exact ⟨_,he,fun _ => rfl⟩
  by_cases e : plan.op = .count
  · rw [e,stepCase]
    have h' := hk.2 e
    exact holds_cons h (succCase_holds (n := .lit n) h'.1 (Nat.pos_of_ne_zero (hn e))
      (by rw [Number.fits_eq]; exact decide_eq_true h'.2) (by rw [Number.val_pred]; rfl))
  cases h' : plan.op <;> simp [h',Op.byte] at e hc hp <;> exact h


variable {slow : Unit → Action} {m : Nat}

theorem acceptedPair {v : Closure} (hp : plan.op = .pairs)
    (hv : validLeft ctx plan.op q) (hr : ground ctx r = some plan.limit)
    (ha : Computes ctx (value a) m) (hm : m ≠ plan.limit)
    (hx : Closed x) (hu : Related w c a) (hb : Related w v b)
    (hl : Closed l) (ht : Closed t) (he : Gives (call ctx l []) (.ctor ``List.cons [x,t]))
    (hg : Gives (call ctx x []) (.ctor ``Prod.mk [a,b])) :
    Accepted ctx w plan l k t n q r (.record ``Prod.mk [c,v]) := by
  let σ := slots a b .stuck .stuck l x t (predTerm n)
  have st : Closed .stuck := fun _ _ => rfl
  have hs : ∀ i, Closed (σ i) := slots_closed hu.closed hb.closed st st hl hx ht _ (fun _ _ => rfl)
  refine ⟨σ,hs,rfl,by simp [hp],rfl,rfl,?_,holds_cons (charGuard hs (by rw [hp]; rfl) ?_ hm hv hr) ?_⟩
  · simp only [Element,hp,↓reduceIte]
    exact fun _ hc he => TreeProof.record hc he (.cons hu (.cons hb .nil))
  · simp only [field,hp,↓reduceIte]; exact ha
  · rw [hp]
    intro z hz
    simp [stepCase] at hz
    rcases hz with rfl | rfl
    · exact ⟨_,he,fun _ => rfl⟩
    · exact ⟨_,hg,fun _ => rfl⟩

theorem acceptedByte (hw : w.ctx = ctx) (h : Correct ctx plan p) (ho : plan.op.byte)
    (hv : validLeft ctx plan.op q) (hr : ground ctx r = some plan.limit)
    (hx : Related w c x) (ha : Character.ByteLiteral.num? c = some m) (hm : m%256 < plan.limit)
    (hl : Closed l) (ht : Closed t) (he : Gives (call ctx l []) (.ctor ``List.cons [x,t])) :
    Accepted ctx w plan l k t n q r (character (m%256)) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := ByteLiteralProof.num_ok hx ha
  let σ := slots a b (.lit (.natVal m)) .stuck l .stuck t (predTerm n)
  have st : Closed .stuck := fun _ _ => rfl
  have hs : ∀ i, Closed (σ i) := slots_closed ha hb (fun _ _ => rfl) st hl st ht _ (fun _ _ => rfl)
  have hc : Computes ctx (σ 2) m := .step ⟨0,fun _ _ => rfl⟩
  refine ⟨σ,hs,rfl,?_,rfl,rfl,?_,holds_cons (byteGuard hs ho hc hm hv hr) ?_⟩
  · intro e; rw [e] at ho; contradiction
  · have hp : plan.op ≠ .pairs := by intro e; rw [e] at ho; contradiction
    simp only [Element,hp,ho,↓reduceIte]
    exact character_ok hw hs h.ofNat hc h.byte
  · cases e : plan.op <;> simp [e,Op.byte] at ho
    all_goals
      intro z hz
      cases List.mem_singleton.mp hz
      exact ⟨_,he,fun _ => rfl⟩

theorem test_ok {next : Closure → Action} (hw : w.ctx = ctx) (h : Correct ctx plan p)
    (hv : validLeft ctx plan.op q) (hr : ground ctx r = some plan.limit)
    (hx : Related w c x) (hk : Shift ctx plan.op k n) (hn : plan.op = .count → n ≠ 0)
    (hl : Closed l) (ht : Closed t) (he : Gives (call ctx l []) (.ctor ``List.cons [x,t]))
    (fallback : ∀ u, Ext w u → Sim ctx u (slow ()) j)
    (cont : ∀ u y, Ext w u → Accepted ctx u plan l k t n q r y → Sim ctx u (next y) j) :
    Sim ctx w (Stream.test ctx plan c slow next) j := by
  unfold Stream.test
  split
  · rename_i ho
    split <;> try exact fallback _ (.refl _)
    dsimp only
    split <;> try exact fallback _ (.refl _)
    exact cont _ _ (.refl _) (acceptedByte hw h ho hv hr hx (by assumption) (by assumption) hl ht he)
  rename_i h'
  split
  · rename_i hp
    apply Sim.force hx
    intro u v z g hv' hh
    cases hv' <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    rename_i e; cases e
    cases fields; rename_i h₁ fields
    cases fields; rename_i h₂ fields; cases fields
    apply read_ok (g.1.symm.trans hw) h.fields h₁
    intro o i g' ha
    split
    · exact fallback _ (g.trans g')
    rename_i hn
    exact cont _ _ (g.trans g') (acceptedPair hp hv hr ha (by simpa using hn) hx.closed
      (h₁.ext g') (h₂.ext g') hl ht he hh)
  rename_i hp
  apply read_ok hw h.fields hx
  intro u m g ha
  split
  · exact fallback _ g
  rename_i hm
  exact cont _ _ g (acceptedChar (by simpa using h') hp hv hr ha (by simpa using hm)
    (hx.ext g) hk hn hl ht he)


-- The result of the suffix is a constructor. Its representation can be
-- reused for any expression which reduces to the same constructor.
def Produced (w : World) (c : Closure) (l : Spec.Term) :=
  ∀ t, Closed t → (∀ v, Gives (call w.ctx l []) v → Gives (call w.ctx t []) v) → Related w c t

def Restore (ctx : Context) (w : World) (j : Job) (acc : Args) (l : Spec.Term) :=
  ∀ u c, Ext w u → Produced u c l → Sim ctx u (.eval (wrap acc c) []) j

variable {acc : Args}

theorem Restore.ext (g : Ext w u) (h : Restore ctx w j acc l) : Restore ctx u j acc l :=
  fun _ _ g' => h _ _ (g.trans g')

theorem origin_closed (hl : Closed l) (hk : Closed k) : ∀ i, Closed (origin l k i) := by
  have st : Closed .stuck := fun _ _ => rfl
  exact slots_closed st st hk st hl st st

theorem done (hs : ∀ i, Closed (σ i)) (hw : w.ctx = ctx) (hn : checkEmpty ctx plan p)
    (hc : holds ctx σ (empty plan.op)) (ha : Gives (call ctx (σ 4) []) (.ctor ``List.nil [])) :
    Produced w (last plan) (fill σ p) := by
  intro t ht hv
  subst ctx
  simp only [checkEmpty,last] at *
  split
  · split at hn <;> try contradiction
    rw [decide_eq_true_eq] at hn
    exact TreeProof.record ht (hv _ (run_ok hs hc hn ⟨0,fun _ _ => rfl⟩)) .nil
  · split at hn <;> try contradiction
    rw [decide_eq_true_eq] at hn
    apply Related.nil ht
    apply hv
    rcases hn with h | h
    · exact run_ok hs hc h ⟨0,fun _ _ => rfl⟩
    · exact run_ok hs hc h ha

theorem empty_ok (hw : w.ctx = ctx) (hk : Shift ctx plan.op k 0) (hl : Closed l)
    (he : Gives (call ctx l []) (.ctor ``List.nil [])) (hn : checkEmpty ctx plan p) :
    Produced w (last plan) (fill (origin l k) p) := by
  apply done (origin_closed hl hk.1) hw hn _ he
  intro z hz
  simp only [empty] at hz
  split at hz
  · rename_i h
    simp [Loop.zeroCase] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨_,he,fun _ => rfl⟩
    · exact ⟨_,(hk.2 h).1,fun _ => rfl⟩
    · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · cases List.mem_singleton.mp hz
    exact ⟨_,he,fun _ => rfl⟩

theorem advance {y : Closure} {v : Head} (hw : w.ctx = ctx) (hs : ∀ i, Closed (σ i))
    (h : Restore ctx w j acc l)
    (he : ∀ b, Gives (job ctx σ v) b → Gives (call ctx l []) b)
    (hv : expected ctx plan.op p v) (hy : Element w plan.op σ y)
    (hp : Closed (fill σ p)) :
    Restore ctx w j (if plan.op.test then acc else y::acc) (fill σ p) := by
  intro u c g hc
  replace hy := hy.ext g
  have hu := g.1.symm.trans hw
  rw [← hu] at hv he
  unfold expected at hv
  split at hv
  · rename_i ht
    simp only [decide_eq_true_eq] at hv
    subst v
    rw [ite_eq_left ht]
    apply h _ _ g
    intro t ht hl
    exact hc t ht (fun v h' => hl _ (he v h'))
  rename_i ht
  split at hv <;> try contradiction
  rename_i x t
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨rfl,hx⟩ := hv
  rw [ite_eq_right ht]
  apply h _ (.cell y c) g
  intro a ha hl
  refine Related.cell ha (hl _ (he _ ⟨0,fun _ _ => rfl⟩)) ?_ (hc _ hp (fun _ h => h))
  unfold Element at hy
  split at hx
  · rename_i e
    rw [ite_eq_left e] at hy
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hx
    exact hy _ (fill_closed hs hx.1) (run_ok hs (by simp [holds]) hx.2 ⟨0,fun _ _ => rfl⟩)
  rename_i hn
  rw [ite_eq_right hn] at hy
  split at hx
  · rename_i e; rw [decide_eq_true_eq] at hx; subst x; rw [ite_eq_left (show plan.op.byte from by rw [e]; rfl)] at hy; exact hy
  · rw [decide_eq_true_eq] at hx; subst x
    have hh : ¬plan.op.byte := by cases e : plan.op <;> simp [e,Op.byte,Op.test] at *
    rw [ite_eq_right hh] at hy; exact hy


theorem step_ok (h : Stream.step ctx plan q p) :
    checkEmpty ctx plan q ∧ ∃ a b v, validLeft ctx plan.op a ∧ ground ctx b = some plan.limit ∧
      run ctx.env ctx.maxBytes (guardCase plan.op a b :: stepCase plan.op) q = some v ∧
      expected ctx plan.op p v := by
  simp only [Stream.step,Id.run,pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i h'
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at h h'
  exact ⟨h.2,_,_,_,h'.1,h'.2,by assumption,h.1⟩

theorem loop_ok {arg : Closure} (hw : w.ctx = ctx) (h : Correct ctx plan p)
    (hf : Fresh plan.op q) (hs : Stream.step ctx plan q (p.replace Stream.update))
    (hk : Shift ctx plan.op k n) (hl : Related w arg l)
    (fallback : ∀ u, Ext w u → Sim ctx u (slow ()) j)
    (restore : Restore ctx w j acc (fill (origin l k) q)) (fuel : Nat) :
    Sim ctx w (Stream.loop ctx plan slow fuel n arg acc) j := by
  induction fuel generalizing w q arg l n k acc with
  | zero => exact .stuck
  | succ fuel ih =>
    rw [Stream.loop]
    split
    · apply Sim.delay .stuck
      intro i hv
      have g := Ext.add hv .stuck
      exact ih (g.1.symm.trans hw) hf hs hk (hl.ext g) (fun u e => fallback u (g.trans e)) (restore.ext g)
    obtain ⟨hend,a,b,v,hv,hr,he,hout⟩ := step_ok hs
    refine CharacterProof.readList_ok hw h.literal hl ?_
    intro u v' z g hz hg
    cases hz <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    · rename_i h'; cases h'; cases fields
      split
      · rename_i hn
        rw [beq_iff_eq] at hn
        subst n
        exact restore _ _ g (empty_ok (g.1.symm.trans hw) hk hl.closed hg hend)
      exact fallback _ g
    rename_i h'; cases h'
    cases fields with | @cons _ x _ _ hx fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    split
    · exact fallback _ g
    rename_i hn
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,not_and] at hn
    refine test_ok (g.1.symm.trans hw) h hv hr hx hk hn hl.closed ht.closed hg
      (fun z e => fallback z (g.trans e)) ?_
    rintro o y go' ⟨σ,hσ,h₄,h₂,h₆,h₇,hy,hh⟩
    have e := g.trans go'
    have hq := restore.ext e
    rw [← hf σ (origin l k) h₄ h₂] at hq
    have hp : Closed (fill σ (p.replace Stream.update)) := by
      rw [tail h.fresh h₆ h₇]
      exact fill_closed (origin_closed ht.closed (fun _ _ => rfl)) h.bounded
    have ha := advance (e.1.symm.trans hw) hσ hq (fun _ h => run_ok hσ hh he h) hout hy hp
    rw [tail h.fresh h₆ h₇] at ha
    have hk' : Shift ctx plan.op (predTerm n) (n-1) := by
      exact ⟨fun _ _ => rfl,fun hc =>
        ⟨.step ⟨0,fun _ _ => rfl⟩, Nat.le_trans (Number.numBytes_mono (Nat.sub_le n 1)) (hk.2 hc).2⟩⟩
    exact ih (e.1.symm.trans hw) h.fresh h.again hk' (ht.ext go')
      (fun _ g => fallback _ (e.trans g)) ha


theorem start_ok (hw : w.ctx = ctx) (ha : ArgsRel w cs ts) (hc : Stream.check ctx s plan p)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (call ctx (.const s 0) ts)) :
    Sim ctx w (Stream.apply ctx plan fallback cs) (call ctx (.const s 0) ts) := by
  simp only [Stream.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hp,first⟩,hs⟩,hl⟩,hf⟩,ho⟩,hb⟩ := hc
  have h : Correct ctx plan (p.replace (Stream.rename plan.op)) :=
    ⟨hp,fresh _ _,hs,hl,hf,ho,hb⟩
  have hq : Fresh plan.op (start s plan.op) := by
    intro σ τ hx hk
    unfold start
    split
    · rename_i e; simp only [fill,hx,hk e]
    · simp only [fill,hx]
  unfold Stream.apply
  split
  · rename_i e
    split <;> try exact slow _ (.refl _)
    cases ha; rename_i hn ha; cases ha; rename_i hx ha; cases ha
    apply Sim.forceNat hn
    intro u a g hv
    split <;> try exact slow _ g
    refine loop_ok (g.1.symm.trans hw) h hq first ⟨hn.closed,fun _ => ⟨hv,by assumption⟩⟩
      (hx.ext g) (fun _ g' => slow _ (g.trans g')) ?_ _
    intro z c _ hc
    have hh := hc _ (fill_closed (origin_closed hx.closed hn.closed)
      (by unfold start; rw [ite_eq_left e]; rfl)) (fun _ h => h)
    simp only [start,e,↓reduceIte] at hh
    exact .eval hh .nil (fun _ h => h.unapp.unapp)
  · rename_i e
    split <;> try exact slow _ (.refl _)
    cases ha; rename_i hx ha; cases ha
    refine loop_ok hw h hq first (k := .stuck) ⟨fun _ _ => rfl,fun he => False.elim (e he)⟩ hx slow ?_ _
    intro z c _ hc
    have hh := hc _ (fill_closed (origin_closed hx.closed (fun _ _ => rfl))
      (by unfold start; rw [ite_eq_right e]; rfl)) (fun _ h => h)
    simp only [start,e,↓reduceIte] at hh
    exact .eval hh .nil (fun _ h => h.unapp)

theorem sim (hw : w.ctx = ctx) (ha : ArgsRel w cs ts) (hc : Stream.compile? ctx s i = some plan)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (call ctx (.const s i) ts)) :
    Sim ctx w (Stream.apply ctx plan fallback cs) (call ctx (.const s i) ts) := by
  rw [Stream.compile?,guarded,beq_iff_eq,obind] at hc
  obtain ⟨rfl,_,_,hc⟩ := hc
  split at hc <;> try contradiction
  simp only [obind] at hc
  obtain ⟨_,_,⟨a,p⟩,_,_,h,hc⟩ := hc
  simp [guard] at h
  cases hc
  exact start_ok hw ha h slow

namespace IndexProof
open Stream.Index

variable {limit : Nat}

theorem branch_ok {m : Nat} {b : Bool} (hs : ∀ i, Closed (σ i))
    (ha : run ctx.env ctx.maxBytes [] p = some (.jump (Character.bits (.hole 5))))
    (hb : ground ctx q = some limit) (hx : Computes ctx (value (σ 5)) m)
    (he : (m == limit) = b) : holds ctx σ (Index.branch p q b) := by
  subst b
  obtain ⟨i,hi⟩ := run_ok hs (by simp [holds]) ha (v := .nat m) hx
  obtain ⟨k,hk⟩ := ground_ok hs hb
  intro z hz
  cases List.mem_singleton.mp hz
  refine ⟨.ctor (DecideList.boolName (m == limit)) [],?_,fun _ => rfl⟩
  apply Gives.step
  refine ⟨max i k,fun n hn => ?_⟩
  simp only [call] at hi hk
  simp [Spec.step,Spec.constant,Spec.primitive?,Spec.binary,hi n (by omega),hk n (by omega),
    Spec.bool,DecideList.boolName,bind,Option.bind]

theorem loop_ok {arg : Closure} (hw : w.ctx = ctx) (hf : Fresh .copy p) (hp : p.bounded 0)
    (inv : Index.step ctx limit (.app p (.hole 2)) p)
    (lit : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hc : Character.fieldsOK ctx)
    (fq : Fresh .count q) (first : Index.step ctx limit q p)
    (hk : Closed k) (hn : Computes ctx k n) (hl : Related w arg l)
    (restore : Restore ctx w j acc (fill (origin l k) q)) (fuel : Nat) :
    Sim ctx w (Index.loop ctx limit fuel n arg acc) j := by
  induction fuel generalizing w q arg l n k acc with
  | zero => exact .stuck
  | succ fuel ih =>
    rw [Index.loop]
    split
    · apply Sim.delay .stuck
      intro i hv
      have g := Ext.add hv .stuck
      exact ih (g.1.symm.trans hw) fq first hk hn (hl.ext g) (restore.ext g)
    simp only [Index.step,Id.run,pure] at first
    split at first <;> try contradiction
    split at first <;> try contradiction
    rename_i _ _ v' he' _ _ _ _
    simp only [Bool.and_eq_true,decide_eq_true_eq] at first
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨cx,cu⟩,rfl⟩,hpair⟩,ha⟩,hb⟩,hit⟩,miss⟩,hend⟩ := first
    refine CharacterProof.readList_ok hw lit hl ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      apply restore _ .nil g
      intro a ca h
      refine .nil ca ?_
      rw [g.1.symm.trans hw] at h ⊢
      refine h _ (run_ok (origin_closed hl.closed hk) ?_ hend ⟨0,fun _ _ => rfl⟩)
      intro a ha
      cases List.mem_singleton.mp ha
      exact ⟨_,he,fun _ => rfl⟩
    rename_i elem tail h; cases h
    cases fields with | @cons _ x _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    refine read_ok (g.1.symm.trans hw) hc hh ?_
    intro u' m e hm
    have gg := g.trans e
    have hw' := gg.1.symm.trans hw
    let σ := slots .stuck .stuck k .stuck l x t
    have st : Closed .stuck := fun _ _ => rfl
    have hs : ∀ i, Closed (σ i) := slots_closed st st hk st hl.closed hh.closed ht.closed
    have eq := fq (origin l k) σ rfl (fun _ => rfl)
    rw [eq] at restore
    have fk : Fresh .count (.app p (.hole 2)) := by
      intro σ τ hx hk
      simp only [fill,hf σ τ hx (by simp),hk rfl]
    have key : Related u' (.known (.lit n)) k := .known hk (by rw [hw']; exact hn)
    have pair := TreeProof.record (w := u') (fill_closed hs cx)
      (by rw [hw']; exact run_ok hs (by simp [holds]) hpair (v := .ctor ``Prod.mk [x,k]) ⟨0,fun _ _ => rfl⟩) (.cons (hh.ext e) (.cons key .nil))
    have ct := fill_closed hs cu
    have htail : Restore ctx u' j (.record ``Prod.mk [elem,.known (.lit n)] :: acc)
        (fill (origin t (fill σ v')) (.app p (.hole 2))) := by
      intro u'' c ge h
      apply restore _ (.cell (.record ``Prod.mk [elem,.known (.lit n)]) c) (gg.trans ge)
      intro a ca h'
      refine .cell (t := fill σ (.app (p.replace Stream.update) v')) ca ?_ (pair.ext ge) ?_
      · apply h'
        rw [ge.1.symm.trans hw']
        refine run_ok hs ?_ he' ⟨0,fun _ _ => rfl⟩
        intro a ha
        cases List.mem_singleton.mp ha
        exact ⟨_,he,fun _ => rfl⟩
      · have tail : fill σ (.app (p.replace Stream.update) v') =
            fill (origin t (fill σ v')) (.app p (.hole 2)) := by
          simp only [fill,fill_replace]
          rw [hf (fun i => fill σ (Stream.update i)) (origin t (fill σ v')) rfl (by simp)]
          rfl
        rw [tail]
        apply h _ _ (fun _ h => h)
        have hcp := fill_closed (origin_closed ht.closed ct) hp
        intro y i
        simp only [fill,Spec.subst,hcp y i]
        exact congrArg _ (ct y i)
    split
    · rename_i hy
      split <;> try exact .stuck
      refine ih hw' fk inv ct ?_ (ht.ext e) htail
      exact run_ok hs (branch_ok hs ha hb hm hy) hit (add_one_ok hn (by assumption))
    · rename_i hy
      refine ih hw' fk inv ct ?_ (ht.ext e) htail
      exact run_ok hs (branch_ok hs ha hb hm (Bool.eq_false_iff.mpr hy)) miss hn

theorem sim (hw : w.ctx = ctx) (ha : ArgsRel w cs ts) (hc : Index.compile? ctx s i = some limit)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (call ctx (.const s i) ts)) :
    Sim ctx w (Index.apply ctx limit fallback cs) (call ctx (.const s i) ts) := by
  rw [Index.compile?,guarded,beq_iff_eq,obind] at hc
  obtain ⟨rfl,_,_,hc⟩ := hc
  split at hc <;> try contradiction
  rw [guarded] at hc
  obtain ⟨_,hc⟩ := hc
  dsimp only at hc
  split at hc <;> try contradiction
  split at hc <;> try contradiction
  rename_i _ f x _ _ _ _ _
  rw [obind] at hc
  obtain ⟨l,_,hc⟩ := hc
  rw [guarded] at hc
  obtain ⟨h,hc⟩ := hc
  cases hc
  simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp,first⟩,inv⟩,hl⟩,hf⟩ := h
  unfold Index.apply
  split <;> try exact slow _ (.refl _)
  cases ha; rename_i hn ha; cases ha; rename_i hx ha; cases ha
  apply Sim.forceNat hn
  intro u a g hv
  have hq : Fresh .count (Index.entry s) := by
    intro σ τ hx hk
    simp only [Index.entry,fill,hx,hk rfl]
  refine loop_ok (g.1.symm.trans hw) (fresh .copy f) hp inv hl hf hq first hn.closed hv (hx.ext g) ?_ _
  intro z c _ hc
  have hh := hc _ (fill_closed (p := Index.entry s) (origin_closed hx.closed hn.closed) (by rfl)) (fun _ h => h)
  exact .eval hh .nil (fun _ h => h.unapp.unapp)

end IndexProof

theorem shortcut_ok {op : Character.Shortcut} (hw : w.ctx = ctx) (ha : ArgsRel w cs ts)
    (h : Stream.shortcut? ctx s i = some op)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (call ctx (.const s i) ts)) :
    Sim ctx w (op fallback cs) (call ctx (.const s i) ts) := by
  unfold Stream.shortcut? at h
  split at h
  · rename_i p he
    cases h
    exact sim hw ha he slow
  split at h
  · rename_i keys he
    cases h
    exact PrefixFoldProof.sim hw ha he slow
  split at h
  · cases h
    exact SpanProof.sim hw ha (by assumption) (slow _ (.refl _))
  split at h
  · rename_i limit he
    cases h
    exact IndexProof.sim hw ha he slow
  exact CharacterProof.sim hw ha h slow

end Lean.Kernel.Nbe.Soundness.StreamProof
