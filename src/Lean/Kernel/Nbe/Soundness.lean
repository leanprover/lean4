/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.NbeProofs
public import Lean.Kernel.Nbe.Spec
import Init.ByCases
import all Lean.Expr  -- unfold mkConst for the expansion of byte array literals
import all Lean.Kernel.Nbe
import all Lean.Kernel.NbeProofs
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs
import all Lean.Kernel.Nbe.Spec

/-!
Every definite answer from the sharing evaluators is reproduced by direct substitution
with sufficient fuel. The specification bounds depth, while the other evaluators
count steps and can reuse cached answers.

`Related` interprets a closure as a closed term. The substitution lemma `read_push`
justifies extending its local environment. A world assigns each sharing key its
original term, and `Valid` requires a successful substitution run for every cached value.

`sim_step` relates the individual reduction rules. `simulate` lifts this relation to
recursive evaluation by induction on fuel. We use eventual agreement so that the
maximum of two fuel thresholds suffices when combining two successful computations.
-/

namespace Lean.Kernel.Nbe

open Machine hiding evalBool

namespace Soundness

def Closed (t : Spec.Term) := ∀ x d, Spec.subst t x d = t

def push (σ : Nat → Spec.Term) (x : Spec.Term) : Nat → Spec.Term
  | 0 => x
  | i+1 => σ i

theorem read_closed (e : Expr) (σ : Nat → Spec.Term) (h : ∀ i, Closed (σ i)) :
    Closed (Spec.read e 0 σ) := by
  suffices ∀ d k x, d ≤ k → Spec.subst (Spec.read e d σ) x k = Spec.read e d σ from
    fun x k => this 0 k x (Nat.zero_le _)
  induction e <;> intro d k x hk <;> simp only [Spec.read, Spec.subst]
  case bvar i =>
    split
    · simp [Spec.subst, show i ≠ k by omega]
    · exact h _ _ _
  all_goals simp_all [Nat.succ_le_succ hk]

theorem read_push (e : Expr) (σ : Nat → Spec.Term) (h : ∀ i, Closed (σ i))
    (x : Spec.Term) (d : Nat) :
    Spec.subst (Spec.read e (d+1) σ) x d = Spec.read e d (push σ x) := by
  induction e generalizing d <;> simp only [Spec.read, Spec.subst]
  case bvar i =>
    by_cases h₁ : i < d
    · simp [h₁, show i < d+1 by omega, Spec.subst, show i ≠ d by omega]
    by_cases h₂ : i = d
    · subst i; simp [Spec.subst, push]
    · simp only [ite_eq_right h₁, ite_eq_right (show ¬i < d+1 by omega), h _ x d]
      conv => rhs; rw [show i - d = i - (d+1) + 1 by omega, push]
  all_goals simp_all

-- A world records the closed argument allocated at each delay, even after eviction.
abbrev World := Nat → Option Spec.Term
def Ext (w u : World) := ∀ ⦃k t⦄, w k = some t → u k = some t
def add (w : World) (k : Nat) (t : Spec.Term) : World := fun i => if i = k then some t else w i

variable {w u z : World} {ctx : Context} {c : Closure} {t : Spec.Term}
  {cs : Args} {ts : List Spec.Term} {v : Value} {b : Spec.Value}

theorem Ext.refl (w : World) : Ext w w := fun _ _ h => h
theorem Ext.trans (h : Ext w u) (g : Ext u z) : Ext w z := fun _ _ a => g (h a)

theorem Ext.add {k : Nat} (h : w k = none) (t : Spec.Term) : Ext w (add w k t) := by
  intro i x hi
  by_cases e : i = k
  · subst i; simp [h] at hi
  · simp [Soundness.add, e, hi]

theorem read_small {e : Expr} {n : Nat} (h : small n e)
    (σ τ : Nat → Spec.Term) : Spec.read e 0 σ = Spec.read e 0 τ := by
  induction n generalizing e with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try first | contradiction | rfl
    simp only [small, Bool.and_eq_true] at h
    simp only [Spec.read, ih h.1, ih h.2]

def denotation (w : World) : Key → Option Spec.Term
  | .fresh i | .recent i => w i
  | .fixed e _ => some (Spec.term e)
  | .app f _ x => (denotation w x).map (.app (Spec.term f) ·)

theorem Ext.key {k : Key} (g : Ext w u) (h : denotation w k = some t) :
    denotation u k = some t := by
  induction k generalizing t with
  | fresh | recent => exact g h
  | fixed => exact h
  | app f _ x ih =>
    cases hx : denotation w x with
    | none => simp [denotation, hx] at h
    | some a =>
      simp only [denotation, hx] at h
      simpa only [denotation, ih hx] using h

inductive Related (w : World) : Closure → Spec.Term → Prop where
  | expr {e : Expr} {locals : Array Closure} {σ : Nat → Spec.Term}
      (closed : ∀ i, Closed (σ i))
      (bound : ∀ i c, local? locals i = some c → Related w c (σ i)) :
      Related w (.mk e locals) (Spec.read e 0 σ)
  | nat {n} : Related w (.nat n) (.lit (.natVal n.val))
  | bytes {a i} : Related w (.byteList a i) (.byteList a i)
  | shared {k : Nat} {e : Expr} {locals : Array Closure} {t : Spec.Term}
      (key : denotation w (bindingKey k e locals) = some t)
      (nested : ∀ n, denotation w (callKey k e locals n) = some t)
      (body : Related w (.mk e locals) t) : Related w (.thunk k e locals) t

theorem Related.closed (h : Related w c t) : Closed t := by
  induction h with
  | expr hc => exact read_closed _ _ hc
  | shared _ _ _ ih => exact ih
  | _ => intro x d; rfl

theorem Related.ext (h : Related w c t) (g : Ext w u) : Related u c t := by
  induction h with
  | expr hc _ ih => exact .expr hc ih
  | shared key nested _ ih => exact .shared (g.key key) (fun n => g.key (nested n)) ih
  | nat => exact .nat
  | bytes => exact .bytes

theorem baseKey_eq {id : Nat} {e : Expr} {xs : Array Closure} (key : w id = some t)
    (body : Related w (.mk e xs) t) : denotation w (keyFor id e xs.isEmpty) = some t := by
  unfold keyFor
  split
  · split
    · rename_i h
      cases body
      exact congrArg some (read_small h _ _)
    · exact key
  · exact key

theorem callKey_eq {id : Nat} {e : Expr} {xs : Array Closure} (key : w id = some t)
    (body : Related w (.mk e xs) t) (n : Nat) : denotation w (callKey id e xs n) = some t := by
  cases n with
  | zero => exact baseKey_eq key body
  | succ n =>
    unfold callKey
    split
    · rename_i f i
      split
      · rename_i hf
        split
        · rename_i k g ys hl
          split <;> try exact key
          cases body with
          | @expr _ _ σ _ bound =>
            cases bound i _ hl with
            | shared _ nested _ =>
              simp only [denotation, nested n, Spec.read, Nat.not_lt_zero, ↓reduceIte,
                Nat.sub_zero, Option.map_some]
              rw [read_small hf σ]
              rfl
        · rename_i g ys hl
          split
          · rename_i hg
            cases body with
            | @expr _ _ σ _ bound =>
              have ht : σ i = Spec.term g := by
                have hr := bound i _ hl
                generalize σ i = t' at hr ⊢
                cases hr
                exact read_small hg _ _
              simp only [denotation, Spec.read, Nat.not_lt_zero, ↓reduceIte,
                Nat.sub_zero, Option.map_some, ht]
              rw [read_small hf σ]
              rfl
          · exact key
        · exact key
      · exact key
    · exact baseKey_eq key body

theorem closeSmall?_eq {xs : Array Closure} {σ : Nat → Spec.Term}
    (bound : ∀ i c, local? xs i = some c → Related w c (σ i)) {n : Nat} {e f : Expr}
    (h : closeSmall? xs n e = some f) : Spec.term f = Spec.read e 0 σ := by
  induction n generalizing e f with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try contradiction
    case app a b =>
      rw [closeSmall?] at h
      cases hb : closeSmall? xs n b <;> rw [hb] at h
      · contradiction
      cases ha : closeSmall? xs n a <;> rw [ha] at h
      · contradiction
      cases h
      exact congr (congrArg Spec.Term.app (ih ha)) (ih hb)
    case bvar i =>
      simp only [closeSmall?] at h
      split at h <;> try contradiction
      all_goals
        rename_i hl
        split at h <;> try contradiction
        rename_i hs
        cases h
        simp only [Spec.read, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        have hr := bound i _ hl
        generalize σ i = t' at hr ⊢
        cases hr
        first
        | exact read_small hs _ _
        | cases ‹Related w (.mk f _) _›; exact read_small hs _ _
    all_goals cases h; rfl

theorem closedCallKey_eq {id : Nat} {e : Expr} {xs : Array Closure} (key : w id = some t)
    (body : Related w (.mk e xs) t) : denotation w (closedCallKey id e xs) = some t := by
  unfold closedCallKey
  repeat' first | exact key | split
  rename_i f hf
  unfold keyFor
  split <;> try exact key
  split <;> try exact key
  cases body with
  | expr _ bound => exact congrArg some (closeSmall?_eq bound hf)

theorem Related.key {id : Nat} {e : Expr} {xs : Array Closure} (key : w id = some t)
    (body : Related w (.mk e xs) t) : denotation w (bindingKey id e xs) = some t := by
  unfold bindingKey withBindingKey
  split
  · split
    · exact closedCallKey_eq key body
    · exact callKey_eq key body _
  · exact baseKey_eq key body

theorem Related.term (w : World) (e : Expr) : Related w (.mk e #[]) (Spec.term e) :=
  .expr (fun _ _ _ => rfl) (by simp [local?_eq])

inductive ArgsRel (w : World) : Args → List Spec.Term → Prop where
  | nil : ArgsRel w [] []
  | cons {c : Closure} {t : Spec.Term} {cs : Args} {ts : List Spec.Term}
      (hd : Related w c t) (tl : ArgsRel w cs ts) : ArgsRel w (c :: cs) (t :: ts)

theorem ArgsRel.ext (h : ArgsRel w cs ts) (g : Ext w u) : ArgsRel u cs ts := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.ext g) ih

theorem ArgsRel.length (h : ArgsRel w cs ts) : cs.length = ts.length := by
  induction h <;> simp_all

theorem ArgsRel.append {cs' ts'} (h : ArgsRel w cs ts) (h' : ArgsRel w cs' ts') :
    ArgsRel w (cs ++ cs') (ts ++ ts') := by
  induction h with
  | nil => exact h'
  | cons hd _ ih => exact .cons hd ih

theorem ArgsRel.take (h : ArgsRel w cs ts) (n) : ArgsRel w (cs.take n) (ts.take n) := by
  induction h generalizing n with
  | nil => cases n <;> exact .nil
  | cons hd _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons hd (ih n)

theorem ArgsRel.drop (h : ArgsRel w cs ts) (n) : ArgsRel w (cs.drop n) (ts.drop n) := by
  induction h generalizing n with
  | nil => cases n <;> exact .nil
  | cons hd tl ih => cases n with
    | zero => exact .cons hd tl
    | succ n => exact ih n

theorem ArgsRel.get (h : ArgsRel w cs ts) {i : Nat} (hi : cs[i]? = some c) :
    ∃ t, ts[i]? = some t ∧ Related w c t := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hd _ ih =>
    cases i with
    | zero => simp at hi; subst c; exact ⟨_, rfl, hd⟩
    | succ i => exact ih hi

inductive ValRel (w : World) : Value → Spec.Value → Prop where
  | nat {n} : ValRel w (.nat n) (.nat n.val)
  | str {s} : ValRel w (.str s) (.str s)
  | bytes {a} : ValRel w (.bytes a) (.bytes a)
  | quot {c : Closure} {t : Spec.Term} (h : Related w c t) : ValRel w (.quot c) (.quot t)
  | ctor {n : Name} {cs : Args} {ts : List Spec.Term} (h : ArgsRel w cs ts) :
      ValRel w (.ctor n cs) (.ctor n ts)

theorem ValRel.ext (h : ValRel w v b) (g : Ext w u) : ValRel u v b := by
  cases h with
  | nat => exact .nat
  | str => exact .str
  | bytes => exact .bytes
  | quot h => exact .quot (h.ext g)
  | ctor h => exact .ctor (h.ext g)

abbrev Job := Nat → Option Spec.Value

def Gives (j : Job) (b : Spec.Value) := ∃ k, ∀ n ≥ k, j n = some b

abbrev call (ctx : Context) (t : Spec.Term) (args : List Spec.Term) : Job :=
  fun n => Spec.eval ctx.env ctx.maxBytes n t args

-- A force can allocate more bindings before resuming the continuation. Its result
-- must therefore be usable in every extension of the current world.
inductive Sim (ctx : Context) : World → Action → Job → Prop where
  | stuck {w : World} {j} : Sim ctx w .stuck j
  | done {w : World} {v : Value} {b : Spec.Value} {j} (rel : ValRel w v b)
      (ok : Gives j b) : Sim ctx w (.done v) j
  | eval {w : World} {c : Closure} {t : Spec.Term} {cs : Args} {ts : List Spec.Term} {j}
      (rel : Related w c t) (args : ArgsRel w cs ts)
      (ok : ∀ b, Gives (call ctx t ts) b → Gives j b) : Sim ctx w (.eval c cs) j
  | force {w : World} {c : Closure} {t : Spec.Term} {k j} (rel : Related w c t)
      (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx t []) b → Sim ctx u (k v) j) :
      Sim ctx w (.force c k) j
  | delay {w : World} {c : Closure} {k j} (t : Spec.Term)
      (next : ∀ i, w i = none → Sim ctx (add w i t) (k (.shared i c)) j) :
      Sim ctx w (.delay c k) j

variable {a : Action} {j j' : Job}

theorem Sim.map (h : Sim ctx w a j) (f : ∀ b, Gives j b → Gives j' b) : Sim ctx w a j' := by
  induction h with
  | stuck => exact .stuck
  | done rel ok => exact .done rel (f _ ok)
  | eval rel args ok => exact .eval rel args (fun b h => f b (ok b h))
  | force rel _ ih => exact .force rel (fun u v b e hv g => ih u v b e hv g f)
  | delay t _ ih => exact .delay t (fun i hi => ih i hi f)

theorem Sim.same (h : Sim ctx w a j) (he : ∃ k, ∀ n ≥ k, j' n = j n) : Sim ctx w a j' := by
  apply h.map
  rintro b ⟨i, hi⟩
  obtain ⟨k, hk⟩ := he
  exact ⟨max i k, fun n hn => (hk n (by omega)).trans (hi n (by omega))⟩

theorem Sim.step (h : Sim ctx w a (fun n =>
    Spec.step ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) t ts)) :
    Sim ctx w a (call ctx t ts) := by
  apply h.map
  rintro b ⟨k, hk⟩
  refine ⟨k+1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact hk n (by omega)

theorem Sim.call (h : Related w c t) (args : ArgsRel w cs ts) :
    Sim ctx w (.eval c cs) (call ctx t ts) := .eval h args (fun _ g => g)

theorem Sim.applyClosure (h : Related w c t) (args : ArgsRel w cs ts) :
    Sim ctx w (Machine.applyClosure c cs) (Soundness.call ctx t ts) := by
  unfold Machine.applyClosure
  split
  · cases args
    exact .force h (fun _ _ _ _ hv ok => .done hv ok)
  · exact .call h args

theorem Sim.pure (h : ValRel w v b) : Sim ctx w (.done v) (fun _ => some b) :=
  .done h ⟨0, fun _ _ => rfl⟩

theorem Sim.bindArg {k : Closure → Action} (h : Related w c t)
    (next : ∀ u x, Ext w u → Related u x t → Sim ctx u (k x) j) :
    Sim ctx w (Machine.bindArg c k) j := by
  rw [Machine.bindArg]
  split
  · refine .delay t fun i hi => next _ _ (Ext.add hi t) ?_
    have he := h.ext (Ext.add hi t)
    cases c with
    | mk e locals =>
      have key : add w i t i = some t := by simp [add]
      exact .shared (Related.key key he) (callKey_eq key he) he
    | _ => exact he
  · exact next _ _ (.refl _) h

-- A hit must denote the result of evaluating the original, unshared argument.
def Valid (ctx : Context) (w : World) (cache : Cache) :=
  ∀ k v, lookup cache k = some v →
    ∃ t b, denotation w k = some t ∧ ValRel w v b ∧ Gives (call ctx t []) b

def Fresh (w : World) (n : Nat) := ∀ i ≥ n, w i = none

variable {cache : Cache} {n : Nat}

theorem Valid.ext (h : Valid ctx w cache) (g : Ext w u) : Valid ctx u cache := by
  intro k v hkv
  obtain ⟨t, b, ht, hv, ok⟩ := h k v hkv
  exact ⟨t, b, g.key ht, hv.ext g, ok⟩

theorem Valid.probe (h : Valid ctx w cache) {key : Key}
    (hv : probeKey (lookup cache) key = some v) :
    ∃ t b, denotation w key = some t ∧ ValRel w v b ∧ Gives (call ctx t []) b := by
  cases key with
  | fresh i =>
    simp only [probeKey] at hv
    split at hv
    · exact h _ _ hv
    · split at hv
      · rename_i r hr
        cases hv
        exact h (.recent i) _ hr
      · exact h _ _ hv
  | _ => exact h _ _ hv

theorem denotation_place (w : World) (k : Key) (p : Hint) (next : Nat) (v : Value) :
    denotation w (place k p next v) = denotation w k := by
  cases k <;> try rfl
  simp only [place]
  split <;> rfl

attribute [local instance 5] instDecidableEqOfLawfulBEq in
theorem Valid.save (h : Valid ctx w cache) (rel : Related w c t) (hv : ValRel w v b)
    (ok : Gives (call ctx t []) b) (next : Nat) :
    Valid ctx w (Machine.save cache (place c.key c.hint next v) v) := by
  by_cases hk : c.key = .fresh 0
  · simpa [Machine.save, hk, place, initialSlots]
  have key : denotation w (place c.key c.hint next v) = some t := by
    rw [denotation_place]
    cases rel <;> first | exact absurd rfl hk | exact ‹denotation w (bindingKey ..) = some t›
  have hn : place c.key c.hint next v ≠ .fresh 0 := by
    generalize c.key = k at hk ⊢
    cases k <;> simp only [place] <;> try exact hk
    split <;> simp [hk]
  intro i x hi
  by_cases hs : 0 < cache.size
  · rw [lookup_save _ _ _ _ hn hs] at hi
    split at hi
    · rename_i e; subst i
      cases hi
      exact ⟨_, _, key, hv, ok⟩
    · split at hi
      · contradiction
      · exact h i x hi
  · have he : cache = #[] := by simpa using show cache.size = 0 by omega
    subst cache
    simp [Machine.save, lookup, hn, bind, Option.bind] at hi

theorem simulate
    (step_sim : ∀ {w cache c t cs ts}, Valid ctx w cache → Related w c t → ArgsRel w cs ts →
      Sim ctx w (step ctx cache c cs) (call ctx t ts))
    (n : Nat) {a : Action} {j : Job} {left : Nat} {cache out : Heap}
    (sim : Sim ctx w a j) (valid : Valid ctx w cache.cells) (fresh : Fresh w cache.next)
    (h : Machine.eval ctx n a cache = some (v, left, out)) :
    ∃ u b, Ext w u ∧ Fresh u out.next ∧ Valid ctx u out.cells ∧ ValRel u v b ∧ Gives j b := by
  induction n using Nat.strongRecOn generalizing w cache a j v left out with
  | ind n ih =>
    cases n with
    | zero => simp [Machine.eval] at h
    | succ n =>
      cases sim with
      | stuck => simp [Machine.eval] at h
      | done rel ok =>
        rw [Machine.eval] at h
        cases h
        exact ⟨_, _, .refl _, fresh, valid, rel, ok⟩
      | eval rel args ok =>
        rw [Machine.eval] at h
        obtain ⟨u, b, g, f, hv, r, hb⟩ := ih n (Nat.lt_succ_self _)
          (step_sim valid rel args) valid fresh h
        exact ⟨u, b, g, f, hv, r, ok _ hb⟩
      | delay t next =>
        rw [Machine.eval] at h
        have hf := fresh cache.next (Nat.le_refl _)
        have g := Ext.add hf t
        have f : Fresh (add w cache.next t) cache.advance.next := by
          intro i hi
          have lt : cache.next < i := hi
          simp [add, Nat.ne_of_gt lt, fresh i (Nat.le_of_lt lt)]
        obtain ⟨u, b, g', p⟩ := ih n (Nat.lt_succ_self _) (cache := cache.advance)
          (next _ hf) (valid.ext g) f h
        exact ⟨u, b, g.trans g', p⟩
      | @force _ c t k _ rel next =>
        rw [Machine.eval] at h
        cases he : Machine.eval ctx n (.eval c []) cache with
        | none => simp [he] at h
        | some res =>
          obtain ⟨x, m, cache'⟩ := res
          have hm := Machine.eval_le ctx he
          simp only [he, dite_eq_left hm] at h
          obtain ⟨u, y, g, f, hv, r, hb⟩ := ih n (Nat.lt_succ_self _)
            (.call rel .nil) valid fresh he
          obtain ⟨z, b, g', p⟩ := ih m (Nat.lt_succ_of_le hm)
            (cache := cache'.write (place c.key c.hint cache'.next x) x) (next u x y g r hb)
            (hv.save (rel.ext g) r hb cache'.next) f h
          exact ⟨z, b, g.trans g', p⟩

theorem sim_bool (p : Bool) : Sim ctx w (bool p) (fun _ => Spec.bool p) :=
  .pure (.ctor .nil)

theorem sim_numeral (n : Nat) :
    Sim ctx w (numeral ctx n) (fun _ => Spec.numeral ctx.maxBytes n) := by
  simp only [numeral, Spec.numeral, show Spec.numBytes = numBytes from rfl]
  split
  · exact .pure .nat
  · exact .stuck

theorem sim_result (n : Number) :
    Sim ctx w (result ctx n) (fun _ => Spec.numeral ctx.maxBytes n.val) := by
  simp only [result, Spec.numeral, Number.fits_eq, decide_eq_true_eq,
    show Spec.numBytes = numBytes from rfl]
  split
  · exact .pure .nat
  · exact .stuck

theorem Sim.forceNat {k : Number → Action} (h : Related w c t)
    (next : ∀ u (a : Number), Ext w u → Gives (Soundness.call ctx t []) (.nat a.val) →
      Sim ctx u (k a) j) :
    Sim ctx w (Machine.forceNat ctx c k) j := by
  unfold Machine.forceNat
  split
  · cases h
    exact next _ _ (.refl _) ⟨1, fun n hn => by cases n <;> first | contradiction | rfl⟩
  · cases h
    split
    · exact next _ _ (.refl _) ⟨1, fun n hn => by cases n <;> first | contradiction | rfl⟩
    · exact .stuck
  · refine .force h ?_
    intro u v b g hv hb
    cases hv <;> first | exact .stuck | exact next _ _ g hb

theorem sim_binary {op : Number → Number → Action} {op' : Nat → Nat → Option Spec.Value}
    (h : ∀ {w}, ∀ a b, Sim ctx w (op a b) (fun _ => op' a.val b.val)) (args : ArgsRel w cs ts) :
    Sim ctx w (binary ctx cs op) (fun n =>
      Spec.binary op' (Spec.eval ctx.env ctx.maxBytes n) ts) := by
  rcases args with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ <;> try exact .stuck
  refine .forceNat hx ?_
  rintro u a g ⟨i, hi⟩
  refine .forceNat (hy.ext g) ?_
  rintro z b _ ⟨k, hk⟩
  apply (h a b).same
  refine ⟨max i k, fun n hn => ?_⟩
  simp only [call] at hi hk
  simp [Spec.binary, hi n (by omega), hk n (by omega)]
  rfl

theorem sim_force_bind {k : Value → Action} {op : Nat → Spec.Value → Option Spec.Value}
    (arg : Related w c t)
    (next : ∀ u v b, Ext w u → ValRel u v b → Sim ctx u (k v) (fun n => op n b)) :
    Sim ctx w (.force c k) (fun n => (call ctx t [] n).bind (op n)) := by
  refine .force arg ?_
  rintro u v b g hv ⟨i, hi⟩
  apply (next u v b g hv).same
  exact ⟨i, fun n hn => by rw [hi n hn]; rfl⟩

theorem compareHead_sim {v' b' cs'} (hx : ValRel w v b) (hy : ValRel w v' b')
    (h : compareHead ctx v v' = some (cs, cs')) :
    ∃ ts ts', Spec.compareHead ctx.env b b' = some (ts, ts') ∧
      ArgsRel w cs ts ∧ ArgsRel w cs' ts' := by
  cases hx <;> cases hy <;> simp only [compareHead, Number.equal_eq] at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    rename_i he
    cases h
    first
    | exact ⟨[], [], by simp only [Spec.compareHead, he, ↓reduceIte], .nil, .nil⟩
    | rename_i _ _ _ a _ _ _ b
      exact ⟨_, _, by simp only [Spec.compareHead, ← a.length, ← b.length, he, ↓reduceIte],
        a.take _, b.take _⟩

theorem sim_checkData {cs' ts' extra more} (n : Nat) (hx : ArgsRel w cs ts)
    (hy : ArgsRel w cs' ts') (f : Related w c t) (args : ArgsRel w extra more) :
    Sim ctx w (checkData ctx (.eval c extra) n cs cs') (fun i =>
      if Spec.sameData ctx.env (Spec.eval ctx.env ctx.maxBytes i) n ts ts' then
        call ctx t more i else none) := by
  induction n generalizing w cs cs' ts ts' with
  | zero =>
    cases hx <;> cases hy <;> first | exact .stuck | exact .call f args
  | succ n ih =>
    cases hx <;> cases hy <;> first | exact .stuck | exact .call f args | skip
    rename_i x xs _ _ _ _ y ys
    refine .force x ?_
    rintro u a a' g ha ⟨i, hi⟩
    refine .force (y.ext g) ?_
    rintro z b b' g' hb ⟨j, hj⟩
    split <;> try exact .stuck
    rename_i as bs he
    obtain ⟨as', bs', he', pa, pb⟩ := compareHead_sim (ha.ext g') hb he
    have e := g.trans g'
    apply (ih (pa.append (xs.ext e)) (pb.append (ys.ext e)) (f.ext e) (args.ext e)).same
    refine ⟨max i j, fun k hk => ?_⟩
    simp only [call] at hi hj
    rw [Spec.sameData, hi k (by omega), hj k (by omega)]
    simp only [he']

theorem read_isAppOfArity (name : Name) (σ : Nat → Spec.Term) {e : Expr} {k : Nat}
    (h : e.isAppOfArity name k) : (Spec.read e 0 σ).isAppOfArity name k := by
  induction k generalizing e with
  | zero => cases e <;> first | contradiction | exact h
  | succ k ih => cases e <;> first | contradiction | exact ih h

theorem Related.isAppOfArity (h : Related w c t) {name : Name} {k : Nat} (hc : c.isAppOfArity name k) :
    t.isAppOfArity name k := by
  induction h with
  | expr => exact read_isAppOfArity _ _ hc
  | shared _ _ _ ih => exact ih hc
  | _ => contradiction

theorem sim_eqRec (args : ArgsRel w cs ts) :
    Sim ctx w (eqRec ctx cs) (fun n =>
      Spec.eqRec ctx.env (Spec.eval ctx.env ctx.maxBytes n) ts) := by
  rcases args with _ | ⟨ty, _ | ⟨x, _ | ⟨_, tail⟩⟩⟩ <;> try exact .stuck
  rcases tail with _ | ⟨f, _ | ⟨y, _ | ⟨pf, extra⟩⟩⟩ <;> try exact .stuck
  rw [eqRec]
  split
  · rename_i h
    apply (Sim.call (ctx := ctx) f extra).same
    refine ⟨0, fun n _ => ?_⟩
    rcases Bool.or_eq_true _ _ |>.mp h with hp | ht
    · simp [Spec.eqRec, guard, pf.isAppOfArity hp, call]
    · simp [Spec.eqRec, guard, ty.isAppOfArity ht, call]
  · apply (sim_checkData (ctx := ctx) Spec.maxDataChecks (.cons x .nil) (.cons y .nil) f extra).map
    rintro b ⟨i, hi⟩
    refine ⟨i, fun n hn => ?_⟩
    specialize hi n hn
    simp only at hi
    split at hi <;> try contradiction
    rename_i h
    simp [Spec.eqRec, guard, h]
    exact hi

theorem sim_unfoldBytes (name : Name) (args : ArgsRel w cs ts) :
    Sim ctx w (unfoldBytes ctx name cs) (fun n =>
      Spec.unfoldBytes ctx.env (Spec.eval ctx.env ctx.maxBytes n) name ts) := by
  simp only [unfoldBytes, Id.run, pure, Pure.pure]
  split <;> try exact .stuck
  rename_i d hd
  split <;> try exact .stuck
  rename_i h
  simp [Spec.unfoldBytes, hd, guard, h]
  exact .call (.term w d.value) args

def PrimsAgree (ctx : Context) (p : Option (Args → Action))
    (q : Option (Spec.Eval → List Spec.Term → Option Spec.Value)) : Prop :=
  match p, q with
  | none, none => True
  | some f, some g => ∀ {w cs ts}, ArgsRel w cs ts →
      Sim ctx w (f cs) (fun n => g (Spec.eval ctx.env ctx.maxBytes n) ts)
  | _, _ => False

theorem primitives (ctx : Context) (name : Name) (arity : Nat) :
    PrimsAgree ctx (primitive? ctx name arity) (Spec.primitive? ctx.env ctx.maxBytes name arity) := by
  unfold primitive? Spec.primitive?
  split <;> simp only [PrimsAgree]
  all_goals first
    | trivial
    | intro w cs ts args; exact sim_binary (fun _ _ => sim_numeral _) args
    | intro w cs ts args; exact sim_binary (fun _ _ => sim_bool _) args
    | cases h : Spec.hasEqRec ctx.env <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | trivial | intro w cs ts args; exact sim_eqRec args
    | skip

  all_goals intro w cs ts args
  · cases args
    · exact .pure .nat
    · exact .stuck
  · rcases args with _ | ⟨h, _ | _⟩ <;> try exact .stuck
    apply sim_force_bind h
    intro u v b _ hv
    cases hv <;> try exact .stuck
    rename_i a
    simpa only [Number.val_succ] using sim_result (ctx := ctx) (w := u) a.succ
  · refine sim_binary ?_ args
    intro u a b
    rw [Number.equal_eq]
    exact sim_bool _
  · refine sim_binary ?_ args
    intro u a b
    rw [Number.ble_eq]
    exact sim_bool _
  · refine sim_binary ?_ args
    intro u a b
    simpa only [Number.val_add] using sim_result (ctx := ctx) (w := u) (a.add b)
  · refine sim_binary ?_ args
    intro u a b
    simpa only [Number.val_sub] using sim_result (ctx := ctx) (w := u) (a.sub b.val)
  · refine sim_binary ?_ args
    intro u a b
    simpa only [Number.val_mul] using sim_result (ctx := ctx) (w := u) (a.mul b)
  · refine sim_binary ?_ args
    intro u a b
    simpa only [Number.val_div] using sim_result (ctx := ctx) (w := u) (a.div b.val)
  · refine sim_binary ?_ args
    intro u a b
    simp only [pow, show Spec.numBytes = numBytes from rfl]
    split <;> first | exact .stuck | exact sim_numeral _
  · refine sim_binary ?_ args
    intro u a b
    simp only [shiftLeft, Number.shiftTooBig_eq, show Spec.numBytes = numBytes from rfl]
    split
    · exact .stuck
    · simpa only [Number.val_shiftLeft] using sim_result (ctx := ctx) (w := u) (a.shiftLeft b.val)
  · refine sim_binary ?_ args
    intro u a b
    simpa only [Number.val_shiftRight] using sim_result (ctx := ctx) (w := u)
      (a.shiftRight b.val)
  · rcases args with _ | ⟨h, _ | _⟩ <;> try exact .stuck
    apply sim_force_bind h
    intro u v b g hv
    cases hv <;> first | exact sim_numeral _ | exact sim_unfoldBytes _ (.cons (h.ext g) .nil)
  · rcases args with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ <;> try exact .stuck
    apply sim_force_bind hx
    intro u a b g ha
    cases ha <;> try exact sim_unfoldBytes _ (.cons (hx.ext g) (.cons (hy.ext g) .nil))
    apply sim_force_bind (hy.ext g)
    intro z b b' _ hb
    cases hb <;> first | exact .stuck | exact sim_numeral _

structure Locals (w : World) (ρ : Array Closure) (σ : Nat → Spec.Term) : Prop where
  closed : ∀ i, Closed (σ i)
  bound : ∀ i c, local? ρ i = some c → Related w c (σ i)

variable {ρ : Array Closure} {σ : Nat → Spec.Term}

theorem Locals.ext (h : Locals w ρ σ) (g : Ext w u) : Locals u ρ σ :=
  ⟨h.closed, fun i c hi => (h.bound i c hi).ext g⟩

theorem Locals.push (h : Locals w ρ σ) (r : Related w c t) :
    Locals w (ρ.push c) (Soundness.push σ t) := by
  constructor
  · intro i
    cases i with
    | zero => exact r.closed
    | succ i => exact h.closed i
  · intro i x hi
    cases i with
    | zero =>
      simp [local?_eq] at hi
      subst x
      exact r
    | succ i =>
      apply h.bound i
      simp only [local?_eq, Array.size_push, Nat.succ_lt_succ_iff] at hi ⊢
      split at hi
      · rename_i hlt
        rw [Array.getElem?_push_lt (by omega)] at hi
        rw [ite_eq_left hlt, show ρ.size - 1 - i = ρ.size + 1 - 1 - (i+1) by omega]
        rwa [Array.getElem?_eq_getElem (by omega)]
      · contradiction

theorem local_trim {i : Nat} {e : Expr} (h : local? (trim e ρ) i = some c) :
    local? ρ i = some c := by
  unfold trim at h
  dsimp only at h
  split at h
  · simp only [local?_eq, Array.size_extract, Nat.min_self] at h ⊢
    split at h
    · rw [ite_eq_left (by omega), Array.getElem?_eq_getElem (by omega)]
      rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem_extract] at h
      rw [← h]
      congr 2
      omega
    · contradiction
  · exact h

theorem Locals.close (h : Locals w ρ σ) (e : Expr) :
    Related w (Machine.close e ρ) (Spec.read e 0 σ) := by
  unfold Machine.close
  split
  · rename_i i
    cases hi : local? ρ i with
    | some c => simpa [Spec.read] using h.bound i c hi
    | none => exact .expr h.closed h.bound
  · split
    · exact .expr h.closed fun i c hi => h.bound i c (local_trim hi)
    · exact .expr h.closed (by simp [local?_eq])

theorem sim_beta (e : Expr) (locals : Locals w ρ σ) (args : ArgsRel w cs ts) :
    Sim ctx w (beta e ρ cs) (call ctx (Spec.read e 0 σ) ts) := by
  induction e generalizing ρ σ cs ts with
  | lam _ _ body _ _ ih =>
    cases args with
    | nil => exact .stuck
    | cons h tail =>
      apply Sim.step
      simp only [Spec.read, Spec.step, read_push _ _ locals.closed]
      exact ih (locals.push h) tail
  | bvar i =>
    simp only [beta]
    split
    · rename_i c hi
      exact .applyClosure (locals.bound i c hi) args
    · exact .stuck
  | _ => exact .call (.expr locals.closed locals.bound) args

noncomputable def branch (r : RecursorVal) (args : Args) (ctor : Name) (fields : Args) :
    Action := Id.run do
  let some rule := r.rules.find? (·.ctor == ctor) | return .stuck
  if rule.nfields != fields.length then return .stuck
  let extra := args.drop (r.getMajorIdx + 1)
  return bindRule rule.rhs r.getFirstIndexIdx args fields extra

theorem sim_branch (r : RecursorVal) (ctor : Name) (args : ArgsRel w cs ts)
    {fs gs} (fields : ArgsRel w fs gs) :
    Sim ctx w (branch r cs ctor fs) (fun n =>
      Spec.branch (Spec.eval ctx.env ctx.maxBytes n) r ts ctor gs) := by
  cases he : r.rules.find? (·.ctor == ctor) with
  | none => simp only [branch, he]; exact .stuck
  | some rule =>
    by_cases h : rule.nfields = gs.length
    · simp only [branch, Spec.branch, he, fields.length, h, guard, bind, Option.bind,
        beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact sim_beta rule.rhs (σ := fun _ => .stuck)
        ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩ (((args.take _).append fields).append (args.drop _))
    · simp [branch, he, fields.length, h]
      exact .stuck

theorem sim_rule (r : RecursorVal) (ind : InductiveVal) (args : ArgsRel w cs ts)
    (hv : ValRel w v b) :
    Sim ctx w (applyRule r ind cs v) (fun n => (Spec.unpack ind b).bind fun (ctor, fields) =>
      Spec.branch (Spec.eval ctx.env ctx.maxBytes n) r ts ctor fields) := by
  cases hv with
  | ctor h => exact sim_branch _ _ args h
  | quot => exact .stuck
  | nat =>
    rename_i m
    cases he : m.val with
    | zero =>
      simp only [applyRule, applyRuleWith, selectRule, Number.leFrom_eq, he]
      exact sim_branch _ _ args .nil
    | succ n =>
      have h : Related w (.nat m.pred) (.lit (.natVal n)) := by
        simpa only [Number.val_pred, he, Nat.add_sub_cancel] using
          (Related.nat (w := w) (n := m.pred))
      simp only [applyRule, applyRuleWith, selectRule, Number.leFrom_eq, he, Nat.succ_le_succ_iff, Nat.zero_le,
        decide_true, ↓reduceIte]
      exact sim_branch _ _ args (.cons h .nil)
  | str =>
    rename_i s
    simp only [applyRule, applyRuleWith, selectRule, Spec.unpack]
    split
    · exact sim_branch _ _ args (.cons (.term _ (.lit (.byteArrayVal s.toUTF8)))
        (.cons (.term _ (.proj ``String 1 (.lit (.strVal s)))) .nil))
    · exact .stuck
  | bytes =>
    rename_i a
    simp only [applyRule, applyRuleWith, selectRule, Spec.unpack]
    split
    · exact sim_branch _ _ args
        (.cons (.term _ (.proj ``ByteArray 0 (.lit (.byteArrayVal a)))) .nil)
    · exact .stuck

theorem sim_recursor (r : RecursorVal) (args : ArgsRel w cs ts) :
    Sim ctx w (reduceRec ctx r cs) (fun n =>
      Spec.recursor ctx.env (Spec.eval ctx.env ctx.maxBytes n) r ts) := by
  simp only [reduceRec, Id.run, pure, Pure.pure]
  split <;> try exact .stuck
  rename_i major hm
  obtain ⟨t, ht, rel⟩ := args.get hm
  split <;> try exact .stuck
  rename_i ind hi
  unfold recInduct? at hi
  split at hi <;> try contradiction
  rename_i ind' he
  split at hi <;> try contradiction
  rename_i u hu
  split at hi <;> try contradiction
  rename_i hp
  cases hi
  simp at hp
  refine .force rel ?_
  rintro z v b g hv ⟨i, hi⟩
  apply (sim_rule r ind (args.ext g) hv).same
  refine ⟨i, fun n hn => ?_⟩
  simp only [call] at hi
  simp [Spec.recursor, ht, he, hu, hp, guard, hi n hn, bind, Option.bind]

  rfl

theorem sim_constant (name : Name) (arity : Nat) (args : ArgsRel w cs ts) :
    Sim ctx w (constant ctx name arity cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  have hp := primitives ctx name arity
  unfold constant Spec.constant
  generalize primitive? ctx name arity = p at *
  generalize Spec.primitive? ctx.env ctx.maxBytes name arity = q at *
  cases p <;> cases q <;> try contradiction
  case some.some => exact hp args
  simp only [Id.run, pure, Pure.pure, bind, Option.bind]
  split <;> try exact .stuck
  rename_i info he
  split <;> try exact .stuck
  rename_i ha
  simp at ha
  simp only [he, guard, ha, beq_self_eq_true, ↓reduceIte]
  cases info <;> simp only <;> try exact .stuck
  case defnInfo d =>
    split <;> try exact .stuck
    rename_i h
    simp [bne] at h
    simp only [h, ↓reduceIte]
    exact .call (.term w d.value) args
  case ctorInfo c =>
    split <;> try exact .stuck
    rename_i h
    simp [args.length] at h
    simp only [h, beq_self_eq_true, ↓reduceIte]
    exact .pure (.ctor (args.drop _))
  case recInfo r => exact sim_recursor r args
  case quotInfo q =>
    cases q.kind <;> try exact .stuck
    case ctor =>
      rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨x, _ | _⟩⟩⟩ <;> try exact .stuck
      exact .pure (.quot x)
    case lift =>
      rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, tail⟩⟩⟩ <;> try exact .stuck
      rcases tail with _ | ⟨f, _ | ⟨_, _ | ⟨major, extra⟩⟩⟩ <;> try exact .stuck
      refine .force major ?_
      rintro z v b g hv ⟨i, hi⟩
      cases hv <;> try exact .stuck
      rename_i x
      apply (Sim.call (ctx := ctx) (f.ext g) (.cons x (extra.ext g))).same
      refine ⟨i, fun n hn => ?_⟩
      simp only [call] at hi
      simp only [hi n hn]
      rfl

theorem sim_enter (e : Expr) (locals : Locals w ρ σ) (args : ArgsRel w cs ts) :
    Sim ctx w (enter ctx e ρ cs) (call ctx (Spec.read e 0 σ) ts) := by
  induction e generalizing w ρ σ cs ts <;> simp only [enter, Spec.read]
  case app f a ih _ =>
    apply Sim.step
    exact .bindArg (locals.close a) (fun u x g r =>
      ih (locals.ext g) (.cons r (args.ext g)))
  case lam _ _ body _ _ ih =>
    cases args with
    | nil => exact .stuck
    | cons h tail =>
      apply Sim.step
      simp only [Spec.step, read_push _ _ locals.closed]
      exact ih (locals.push h) tail
  case letE _ _ value body _ _ _ ih =>
    apply Sim.step
    simp only [Spec.step]
    apply Sim.step
    simp only [Spec.step, read_push _ _ locals.closed]
    exact .bindArg (locals.close value) (fun u x g r =>
      ih ((locals.ext g).push r) (args.ext g))
  case mdata _ _ ih => exact ih locals args
  case bvar i =>
    split
    · rename_i c hi
      exact .applyClosure (locals.bound i c hi) args
    · exact .stuck
  case const name us => exact .step (sim_constant name us.length args)
  case lit l =>
    cases l <;> cases args <;> try exact .stuck
    · simp only [enter, List.isEmpty_nil, ↓reduceIte, numeral]
      split
      · exact .step (.pure .nat)
      · exact .stuck
    · exact .step (.pure .str)
    · exact .step (.pure .bytes)
  case proj s i receiver _ =>
    apply Sim.step
    refine .force (locals.close receiver) ?_
    rintro u v b g hv ⟨k, hk⟩
    suffices Sim ctx u _ (fun n =>
        Spec.project ctx.env (Spec.eval ctx.env ctx.maxBytes n) s i ts b) by
      apply this.same
      refine ⟨k, fun n hn => ?_⟩
      simp only [Spec.step, call] at hk ⊢
      rw [hk n hn]; rfl
    cases hv <;> simp only [project, Spec.project] <;> try exact .stuck
    case str =>
      cases args <;> simp only [List.isEmpty_nil, List.isEmpty_cons] <;>
        split <;> first | exact .pure .bytes | exact .stuck
    case bytes =>
      cases args <;> simp only [List.isEmpty_nil, List.isEmpty_cons] <;>
        split <;> first | exact .pure (.ctor (.cons .bytes .nil)) | exact .stuck
    case ctor fields =>
      simp only [Id.run, pure, Pure.pure]
      split <;> try exact .stuck
      rename_i info he
      split <;> try exact .stuck
      rename_i h
      split <;> try exact .stuck
      rename_i field hi
      obtain ⟨x, hx, rel⟩ := fields.get hi
      simp at h
      simp only [he, hx, guard, h, beq_self_eq_true, ↓reduceIte, bind, Option.bind]
      exact .applyClosure rel (args.ext g)
  all_goals exact .stuck

theorem sim_step (valid : Valid ctx w cache) (rel : Related w c t) (args : ArgsRel w cs ts) :
    Sim ctx w (step ctx cache c cs) (call ctx t ts) := by
  cases rel with
  | expr hc bound => exact sim_enter _ ⟨hc, bound⟩ args
  | nat => cases args with
    | nil => exact .step (.pure .nat)
    | cons => exact .stuck
  | @bytes a i =>
    cases args with
    | cons => exact .stuck
    | nil =>
      apply Sim.step
      simp only [step, stepWith, Spec.step, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      split
      · let e := mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit a[i].toNat)
        simp only [byteHead, byteTable, Array.getElem_ofFn]
        exact .pure (.ctor (.cons (.shared rfl (fun n => by cases n <;> rfl) (.term w e))
          (.cons .bytes .nil)))
      · exact .pure (.ctor .nil)
  | shared key _ body =>
    cases args with
    | cons h tail => exact .call body (.cons h tail)
    | nil =>
      simp only [step, stepWith, List.isEmpty_nil, ↓reduceIte]
      split
      · rename_i v hv
        obtain ⟨s, b, hs, rv, ok⟩ := valid.probe hv
        rw [key] at hs
        cases hs
        exact .done rv ok
      · exact .call body .nil

theorem observe_eq (rel : ValRel w v b) (n : Nat) (cache : Heap) :
    Spec.observe (some b) = observe (some (v, n, cache)) := by
  cases rel <;> try rfl
  case ctor fields =>
    cases fields with
    | nil =>
      simp only [Spec.observe, observe]
      split <;> split <;> simp_all
    | cons => simp [Spec.observe, observe]

end Soundness

open Soundness

variable {env : Environment} {e : Expr} {fuel maxBytes cacheSize : Nat} {r : LBool}

theorem Machine.evalBool_eventually (h : Machine.evalBool env e fuel maxBytes cacheSize = r)
    (hr : r ≠ .undef) : ∃ k, ∀ n ≥ k, Spec.evalBool env e n maxBytes = r := by
  unfold Machine.evalBool at h
  split at h
  · rename_i hc
    let ctx : Context := ⟨env, maxBytes⟩
    let w : World := fun _ => none
    have valid : Valid ctx w (Array.replicate cacheSize .empty) := by
      intro i v hv
      rw [lookup_empty] at hv
      contradiction
    cases he : Machine.eval ctx fuel (.eval (.mk e #[]) []) ⟨Array.replicate cacheSize .empty, 1⟩ with
    | none =>
      rw [he] at h
      exact False.elim (hr h.symm)
    | some res =>
      obtain ⟨v, left, out⟩ := res
      rw [he] at h
      obtain ⟨u, b, _, _, _, rel, k, hk⟩ :=
        simulate sim_step fuel (cache := ⟨Array.replicate cacheSize .empty, 1⟩)
          (.call (.term w e) .nil) valid (fun _ _ => rfl) he
      simp [closed] at hc
      refine ⟨k, fun n hn => ?_⟩
      simp [Spec.evalBool, hc]
      rw [show Spec.eval env maxBytes n (Spec.term e) [] = some b from hk n hn]
      exact (observe_eq rel left out).trans h
  · exact False.elim (hr h.symm)

/-- Unsharing a successful evaluation may require a different fuel budget. -/
public theorem Machine.evalBool_sound (h : Machine.evalBool env e fuel maxBytes cacheSize = r)
    (hr : r ≠ .undef) : ∃ n, Spec.evalBool env e n maxBytes = r := by
  obtain ⟨k, hk⟩ := Machine.evalBool_eventually h hr
  exact ⟨k, hk k (Nat.le_refl k)⟩

/-- Every definite result of the optimized evaluator is obtained by direct substitution. -/
public theorem evalBool_sound (h : evalBool env e fuel maxBytes cacheSize = r)
    (hr : r ≠ .undef) : ∃ n, Spec.evalBool env e n maxBytes = r := by
  rw [evalBool_eq_machine env e fuel maxBytes cacheSize] at h
  exact Machine.evalBool_sound h hr

/-- Polling can interrupt the exported evaluator, but cannot change a definite answer. -/
theorem evalBoolForKernel_sound {max : USize} {s : ST.Internal.Void IO.RealWorld}
    (h : (evalBoolForKernel env e max s).val = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n max.toNat = r := by
  rcases evalBoolForKernel_refines env e max s with stop | ok
  · exact False.elim (hr (h.symm.trans stop))
  · exact Machine.evalBool_sound (ok.symm.trans h) hr

end Lean.Kernel.Nbe
