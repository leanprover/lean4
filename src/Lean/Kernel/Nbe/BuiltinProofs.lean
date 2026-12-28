/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Expr
import Init.ByCases
import Std.Data.HashMap.Lemmas
import Init.Data.List.Find
import Init.Data.List.Range
import Init.Data.List.TakeDrop
import all Lean.Declaration
import Init.Data.Option.Lemmas
import Init.Data.List.Nat.TakeDrop
import Init.Data.Array.Bootstrap
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation

/-!
Correctness of specialized case distinctions. Inputs and constructor fields stand for
arbitrary closed terms. At a successful split the selected rule must reproduce the
specification's branch with these terms substituted for its arguments.
-/

namespace Lean.Kernel.Nbe.Soundness

open Machine Machine.Builtin

variable {w u z : World} {ctx : Context} {c : Closure} {t : Spec.Term}
  {cs : Args} {ts : List Spec.Term} {v : Value} {b : Spec.Value}
variable {xs : Array Closure} {fs extra : Args} {ls ys : Slots} {f : Slot}
  {σ : Nat → Spec.Term} {us : List Spec.Term} {e : Expr}

theorem related_dead (h : Closed t) : Related w dead t := by
  have he : Spec.read (.bvar 0) 0 (fun _ => t) = t := rfl
  exact he ▸ Related.expr (e := .bvar 0) (σ := fun _ => t) (locals := #[])
    (w := w) (fun _ => h) (by simp [local?_eq])

def bindings (xs : Array Closure) (fs : Args) (ls : Slots) : Array Closure :=
  ls.foldr (fun s arr => arr.push (s.build xs fs)) (Array.emptyWithCapacity 6)

theorem binding_eq (xs : Array Closure) (fs : Args) (ls : Slots) (i : Nat) :
    local? (bindings xs fs ls) i = (ls[i]?).map (Slot.build xs fs) := by
  induction ls generalizing i with
  | nil => simp [bindings, local?_eq]
  | cons s ls ih =>
    change local? ((bindings xs fs ls).push _) i = _
    cases i with
    | zero => simp [local?_eq]
    | succ i =>
      rw [List.getElem?_cons_succ, ← ih]
      simp only [local?_eq, Array.size_push, Nat.succ_lt_succ_iff]
      split
      · rw [Array.getElem?_push_lt (by omega)]
        rw [Array.getElem?_eq_getElem (by omega)]
        simp [Nat.sub_sub, Nat.add_comm]
      · rfl

theorem node_iff :
    Related w ((Slot.node e ls).build xs fs) t ↔
      ∃ σ, Locals w (bindings xs fs ls) σ ∧ t = Spec.read e 0 σ := by
  constructor
  · intro h
    rw [Slot.build] at h
    cases h with
    | expr hc hb => exact ⟨_, ⟨hc, hb⟩, rfl⟩
  · rintro ⟨σ, h, rfl⟩
    rw [Slot.build]
    exact Related.expr (e := e) h.closed h.bound

theorem Locals.captureSlot (h : Locals w (bindings xs fs ls) σ) (e : Expr) :
    Related w ((capture e ls).build xs fs) (Spec.read e 0 σ) := by
  unfold capture
  split
  · rename_i i
    simp only [Spec.read, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    rw [lookup_eq]
    cases he : ls[i]? with
    | some s => exact h.bound i _ (by simp [binding_eq, he])
    | none => exact node_iff.mpr ⟨σ, ⟨h.closed, by simp [binding_eq]⟩, rfl⟩
  · dsimp only
    split
    · exact node_iff.mpr ⟨_, h, rfl⟩
    apply node_iff.mpr
    refine ⟨σ, ⟨h.closed, fun i c hi => h.bound i c ?_⟩, rfl⟩
    simp only [binding_eq, List.getElem?_take] at hi ⊢
    split at hi <;> first | exact hi | contradiction

theorem Locals.captureHead (h : Locals w (bindings xs fs ls) σ) (e : Expr) :
    Related w ((Builtin.captureHead e ls).build xs fs) (Spec.read e 0 σ) := by
  unfold Builtin.captureHead
  split
  · exact node_iff.mpr ⟨_, h, rfl⟩
  · exact h.captureSlot e

theorem liveVars_mem {s : Slot} {i j n : Nat} {mask : UInt64}
    (h : (j,s) ∈ liveVars e mask n i ls) :
    ∃ k, ls[k]? = some s ∧ j = n-1-(i+k) := by
  induction ls generalizing i with
  | nil => simp [liveVars] at h
  | cons a ls ih =>
    rw [liveVars] at h
    split at h
    · rcases List.mem_cons.mp h with he | h
      · cases he; exact ⟨0,rfl,rfl⟩
      obtain ⟨k,hk,hj⟩ := ih h
      exact ⟨k+1,hk,by omega⟩
    · obtain ⟨k,hk,hj⟩ := ih h
      exact ⟨k+1,hk,by omega⟩

theorem Locals.set {ρ : Array Closure} {i : Nat} (h : Locals w ρ σ)
    (hi : i < ρ.size) (r : Related w c (σ i)) : Locals w (ρ.setIfInBounds (ρ.size-1-i) c) σ := by
  refine ⟨h.closed, ?_⟩
  intro j x hx
  simp only [local?_eq, Array.size_setIfInBounds, Array.getElem?_setIfInBounds] at hx
  split at hx <;> try contradiction
  rename_i hj
  split at hx
  · have : i = j := by omega
    subst j
    split at hx <;> try contradiction
    cases hx; exact r
  · exact h.bound j x (by rw [local?_eq, ite_eq_left hj]; exact hx)

theorem fillLive_ok {live : List (Nat × Slot)} {n : Nat}
    (hc : ∀ i, Closed (σ i))
    (ok : ∀ j s, (j,s) ∈ live → ∃ i, i < n ∧ j = n-1-i ∧ Related w (s.build xs fs) (σ i)) :
    Locals w (fillLive n live xs fs) σ := by
  have init : Locals w (Array.replicate n dead) σ := by
    refine ⟨hc, ?_⟩
    intro i c hi
    simp only [local?_eq, Array.size_replicate, Array.getElem?_replicate] at hi
    split at hi <;> try contradiction
    split at hi <;> try contradiction
    cases hi
    exact related_dead (hc i)
  unfold fillLive
  generalize he : Array.replicate n dead = ar at *
  have len : ar.size = n := by simp [← he]
  clear he
  induction live generalizing ar with
  | nil => exact init
  | cons p live ih =>
    obtain ⟨i,hi,hj,hs⟩ := ok p.1 p.2 (List.mem_cons_self ..)
    rw [List.foldl_cons]
    apply ih (fun j s h => ok j s (List.mem_cons_of_mem _ h))
    · rw [hj, ← len]
      exact init.set (len.symm ▸ hi) hs
    · simp [len]

theorem lower_slot {f : Slot} {t : Spec.Term} (h : Related w (f.build xs fs) t) :
    Related w ((lower f).build xs fs) t := by
  match f with
  | .input _ | .field _ | .fixed _ | .sparse .. => simpa [lower] using h
  | .node e [] => simpa [Slot.build, lower] using h
  | .node e (s :: ss) =>
    obtain ⟨σ, hl, rfl⟩ := node_iff.mp h
    rw [lower]
    case x_1 => simp
    rw [Slot.build]
    refine .expr hl.closed (fillLive_ok hl.closed ?_).bound
    intro j z hz
    obtain ⟨i,hi,hj⟩ := liveVars_mem hz
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    refine ⟨i,(List.getElem?_eq_some_iff.mp ha).choose,by simpa using hj,?_⟩
    exact lower_slot (f := a) (hl.bound i _ (by simp [binding_eq, ha]))
termination_by sizeOf f
decreasing_by
  have hm := List.mem_of_getElem? ha
  have := List.sizeOf_lt_of_mem hm
  simp only [Slot.node.sizeOf_spec]
  omega

theorem args_of_map {ys : List Slot} (h : ArgsRel w (build xs fs ys) ts)
    (fn : Slot → Slot) (he : ∀ {s t}, Related w (s.build xs fs) t → Related w ((fn s).build xs fs) t) :
    ArgsRel w (build xs fs (ys.map fn)) ts := by
  induction ys generalizing ts with
  | nil => exact h
  | cons s ys ih =>
    cases h with
    | cons hd tl => exact .cons (he hd) (ih tl)

theorem sim_delay {w : World} {ts : List Spec.Term} {k : Args → Action} {j : Job}
    (args : ArgsRel w (build xs fs ys) ts)
    (hk : ∀ u ds, Ext w u → ArgsRel u ds ts → Sim ctx u (k ds) j) :
    Sim ctx w (delay xs fs ys k) j := by
  induction ys generalizing w ts k with
  | nil =>
    cases args
    exact hk _ _ (.refl _) .nil
  | cons s ys ih =>
    cases args with
    | cons hd tl =>
      rw [delay]
      apply Sim.bindArg hd
      intro u x g hx
      apply ih (tl.ext g)
      intro z ds g' hds
      exact hk _ _ (g.trans g') (.cons (hx.ext g') hds)

theorem slots_lower (h : ArgsRel w (build xs fs ys) ts) :
    ArgsRel w (build xs fs (ys.map lower)) ts := args_of_map h lower lower_slot

theorem related_mapHead {fn arg : Closure} {f xs : Spec.Term} (hf : Related w fn f) (hx : Related w arg xs) :
    Related w (.mk mapHead #[fn,arg]) (.app f xs) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have l := (empty.push hf).push hx
  exact Related.expr (e := mapHead) l.closed l.bound

theorem sim_applyLeaf {fn : Closure} {args : Args}
    (hf : Related w fn t) (ha : ArgsRel w args ts) :
    Sim ctx w (applyLeaf fn args) (call ctx t ts) := by
  unfold applyLeaf
  split <;> try exact .applyClosure hf ha
  split <;> try exact .applyClosure hf ha
  cases ha with
  | cons hx hs =>
    cases hs
    exact .eval (related_mapHead hf hx) .nil fun _ h => h.unapp

theorem sim_leaf_call (hf : Related w (f.build xs fs) t)
    (hy : ArgsRel w (build xs fs ys) ts) (hx : ArgsRel w extra us) :
    Sim ctx w ((Leaf.call f ys).lower.run xs fs extra) (call ctx t (ts ++ us)) := by
  apply sim_delay (slots_lower hy)
  exact fun _ _ g h => sim_applyLeaf ((lower_slot hf).ext g) (h.append (hx.ext g))

theorem spec_prim_none {name : Name} {k : Nat}
    (h : primitive? ctx name k = none) : Spec.primitive? ctx.env ctx.maxBytes name k = none := by
  have hp := primitives ctx name k
  rw [h] at hp
  cases he : Spec.primitive? ctx.env ctx.maxBytes name k <;> rw [he] at hp <;> first | rfl | contradiction

theorem sim_finish_const (name : Name) (levels : List Level)
    (hy : ArgsRel w (build xs fs ys) ts) (hx : ArgsRel w extra us)
    (hl : Locals w (bindings xs fs ls) σ) :
    Sim ctx w ((finish ctx 1 (.node (.const name levels) ls) ys).lower.run xs fs extra)
      (call ctx (.const name levels.length) (ts ++ us)) := by
  have fb : Sim ctx w ((Leaf.call (.node (.const name levels) ls) ys).lower.run xs fs extra)
      (call ctx (.const name levels.length) (ts ++ us)) :=
    sim_leaf_call (node_iff.mpr ⟨_, hl, rfl⟩) hy hx
  rw [finish]
  cases hp : primitive? ctx name levels.length with
  | some op =>
    have h := primitives ctx name levels.length
    rw [hp] at h
    apply Sim.step
    simp only [Spec.step, Spec.constant]
    cases he : Spec.primitive? ctx.env ctx.maxBytes name levels.length <;>
      rw [he] at h <;> try contradiction
    exact h ((slots_lower hy).append hx)
  | none =>
    simp only
    split <;> try exact fb
    rename_i c he
    split <;> try exact fb
    rename_i h
    apply Sim.step
    simp only [Leaf.lower, Leaf.run]
    split <;> try exact .stuck
    rename_i hempty
    simp at hempty
    subst extra
    cases hx
    rw [List.append_nil]
    have hlen := hy.length
    simp [build] at hlen
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hc' : (ConstantInfo.ctorInfo c).levelParams.length = levels.length := h.1
    have ht := h.2.trans hlen
    simp only [Spec.step, Spec.constant, spec_prim_none hp, he, bind, Option.bind, guard,
      hc', ht, beq_self_eq_true, ↓reduceIte]
    have hs : ArgsRel w (build xs fs (ys.drop c.numParams)) (ts.drop c.numParams) := by
      simpa only [build, List.map_drop] using hy.drop c.numParams
    apply sim_delay (slots_lower hs)
    exact fun _ _ _ a => .pure (.ctor a)

theorem sim_finish (n : Nat) (hf : Related w (f.build xs fs) t)
    (hy : ArgsRel w (build xs fs ys) ts) (hx : ArgsRel w extra us) :
    Sim ctx w ((finish ctx n f ys).lower.run xs fs extra) (call ctx t (ts ++ us)) := by
  induction n generalizing f ys t ts with
  | zero => simp only [finish]; exact sim_leaf_call hf hy hx
  | succ n ih =>
    cases f <;> try (simp only [finish]; exact sim_leaf_call hf hy hx)
    case node e ls =>
      obtain ⟨σ, hl, rfl⟩ := node_iff.mp hf
      cases e <;> try (simp only [finish]; exact sim_leaf_call hf hy hx)
      case app f a =>
        apply Sim.step
        rw [finish]
        exact ih (ys := capture a ls :: ys) (ts := Spec.read a 0 σ :: ts) (hl.captureHead f) (.cons (hl.captureSlot a) hy)
      case lam _ _ b _ =>
        cases ys with
        | nil => simp only [finish]; exact sim_leaf_call hf hy hx
        | cons y ys =>
          cases hy with
          | cons h ht =>
            apply Sim.step
            simp only [finish, Spec.read, Spec.step, List.cons_append, read_push _ _ hl.closed]
            have h' : Locals w (bindings xs fs (y::ls)) _ := hl.push h
            exact ih (h'.captureHead b) ht
      case letE _ _ x b _ =>
        apply Sim.step
        simp only [finish, Spec.read, Spec.step, read_push _ _ hl.closed]
        have h' : Locals w (bindings xs fs (capture x ls::ls)) _ := hl.push (hl.captureSlot x)
        exact ih (h'.captureSlot b) hy
      case const name levels =>
        rw [finish]
        have h := sim_finish_const (ctx := ctx) name levels hy hx hl
        rw [finish] at h
        exact h

theorem build_fields (xs : Array Closure) (prior fs suffix : Args) :
    build xs (prior ++ fs ++ suffix)
      ((List.range fs.length).map fun i => Slot.field (prior.length+i)) = fs := by
  apply List.ext_getElem (by simp [build])
  intro i _ hi
  simp [build, Slot.build, hi, List.getElem?_append_left, List.getElem?_append_right]

theorem build_inputs (cs fs : Args) :
    build cs.reverse.toArray fs ((List.range cs.length).map Slot.input) = cs := by
  apply List.ext_getElem (by simp [build])
  intro i _ hi
  simp [build, Slot.build, input, local?_eq, hi]
  rw [List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_reverse]
  congr 1
  omega

variable {prior : Args} {budget : Nat} {more : Next}

def Stable (w : World) (xs : Array Closure) (prior : Args) (ys : Slots) (ts : List Spec.Term) :=
  ∀ fs, ArgsRel w (build xs (prior ++ fs) ys) ts

theorem Stable.length (h : Stable w xs prior ys ts) : ys.length = ts.length := by
  simpa [build] using (h []).length

theorem Stable.ext (h : Stable w xs prior ys ts) (g : Ext w u) : Stable u xs prior ys ts :=
  fun fs => (h fs).ext g

theorem index_eq {α : Type} (key : α → Name) (xs : List α) :
    (Builtin.index key xs).get? key = fun name => xs.find? (key · == name) := by
  funext name
  unfold Builtin.index
  split
  · rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · rfl
    · simp only [Index.get?, List.find?_cons]; cases key x == name <;> rfl
    · simp only [Index.get?, List.find?_cons]; cases key x == name <;> cases key y == name <;> rfl
  · rename_i hsize
    clear hsize
    rw [Index.get?]
    generalize xs.length = n
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons]
      cases (key x == name) <;> simp [ih]

def ValidNext (ctx : Context) (more : Next) :=
  ∀ {w xs prior budget f ys code t ts extra us},
    more (List.length prior) budget f ys = some code →
    (∀ fs, Related w (f.build xs (prior ++ fs)) t) → Stable w xs prior ys ts →
    ArgsRel w extra us → Sim ctx w (code xs prior extra) (call ctx t (ts ++ us))

theorem sim_prefix {body : Expr} {a : Action}
    (h : Stable w xs prior ys ts)
    (hl : ∀ suffix, Locals w (bindings xs (prior ++ suffix) ls) σ)
    (hp : skipBinders e ys.length = some body)
    (next : ∀ σ', (∀ suffix, Locals w (bindings xs (prior ++ suffix) (ys.reverse ++ ls)) σ') →
      Sim ctx w a (call ctx (Spec.read body 0 σ') us)) :
    Sim ctx w a (call ctx (Spec.read e 0 σ) (ts ++ us)) := by
  induction ys generalizing e ls ts σ with
  | nil =>
    simp [skipBinders] at hp
    subst body
    cases h []
    exact next σ hl
  | cons y ys ih =>
    cases ts with
    | nil => cases h []
    | cons t ts =>
      cases e <;> try contradiction
      case lam _ _ b _ =>
        apply Sim.step
        simp only [Spec.read, Spec.step, List.cons_append, read_push _ _ (hl []).closed]
        rw [List.reverse_cons, List.append_assoc, List.singleton_append] at next
        apply ih (ts := ts) (ls := y::ls) (e := b) _ _ hp next
        · intro suffix
          cases h suffix with
          | cons _ ht => exact ht
        · intro suffix
          cases h suffix with
          | cons hy _ => exact (hl suffix).push hy

theorem sim_fire (ok : ValidNext ctx more) (r : RecursorVal) (name : Name) (h : Stable w xs prior ys ts)
    (hi : r.getFirstIndexIdx ≤ ts.length) (hm : r.getMajorIdx < ts.length)
    (hx : ArgsRel w extra us) {gs} (hf : ArgsRel w fs gs) :
    Sim ctx w (fire prior (Builtin.index Branch.name (r.rules.map (Builtin.branch more prior.length budget ctx r ys))) xs extra name fs)
      (fun n => Spec.branch (Spec.eval ctx.env ctx.maxBytes n) r (ts ++ us) name gs) := by
  unfold fire
  simp only [index_eq, List.find?_map]
  change Sim ctx w (match (r.rules.find? (·.ctor == name)).map (Builtin.branch more prior.length budget ctx r ys) with
    | some ⟨_, n, code, _⟩ =>
      match code.get with
      | some leaf => if n == fs.length then leaf.run xs (prior ++ fs) extra else .stuck
      | none => .stuck
    | _ => .stuck) _
  cases he : r.rules.find? (·.ctor == name) with
  | none => exact .stuck
  | some rule =>
    simp only [Option.map_some]
    split <;> try exact .stuck
    rename_i heq
    simp only [Builtin.branch, branchWith, ← skip_eq_aux, Thunk.get] at heq ⊢
    by_cases hsize : (rule.nfields == fs.length) = true
    case neg => simp only [hsize]; exact .stuck
    simp only [hsize, ↓reduceIte]
    have e := beq_iff_eq.mp hsize
    have es := e.trans hf.length
    split at heq <;> try contradiction
    rename_i body hp
    rw [e, ← List.length_append] at heq
    have hs : Stable w xs (prior ++ fs) (ys.take r.getFirstIndexIdx) (ts.take r.getFirstIndexIdx) := by
      intro suffix
      have ha := h (fs ++ suffix)
      rw [← List.append_assoc] at ha
      simp only [build, List.map_take]
      exact ha.take _
    have args : Stable w xs (prior ++ fs)
        ((List.range fs.length).map (fun i => Slot.field (prior.length+i)) ++ ys.drop (r.getMajorIdx + 1))
        (gs ++ ts.drop (r.getMajorIdx + 1)) := by
      intro suffix
      have hfs := build_fields xs prior fs suffix
      have ha := h (fs ++ suffix)
      rw [← List.append_assoc] at ha
      simp only [build] at hfs
      simp only [build, List.map_append, hfs, List.map_drop]
      exact hf.append (ha.drop _)
    have hlen : (ys.take r.getFirstIndexIdx).length = r.getFirstIndexIdx := by
      rw [List.length_take, h.length, Nat.min_eq_left hi]
    simp only [Spec.branch, he, bind, Option.bind, es, guard, beq_self_eq_true, ↓reduceIte,
      List.take_append_of_le_length hi, List.drop_append_of_le_length hm, List.append_assoc]
    refine sim_prefix (body := body) (e := rule.rhs) (ls := []) (σ := fun _ => .stuck)
      (us := gs ++ (ts.drop (r.getMajorIdx + 1) ++ us)) hs
      (fun _ => ⟨fun _ _ _ => rfl, by simp [binding_eq]⟩) (by rwa [hlen]) ?_
    intro σ hl
    simp only [List.append_nil] at hl
    split at heq
    · rename_i k hm'
      cases heq
      simpa only [BranchBody.run, List.append_assoc] using ok hm' (fun s => (hl s).captureHead body) args hx
    · split at heq <;> cases heq
      · simpa only [BranchBody.run, List.append_nil, List.append_assoc] using
          sim_finish (ctx := ctx) 512 ((hl []).captureHead body) (args []) hx
      · simpa only [BranchBody.run, List.append_nil, List.append_assoc] using
          sim_leaf_call (ctx := ctx) ((hl []).captureHead body) (args []) hx

theorem sim_resume (ok : ValidNext ctx more) (r : RecursorVal) (ind : InductiveVal) (i : Slot)
    (h : Stable w xs prior ys ts) (hi : r.getFirstIndexIdx ≤ ts.length)
    (hm : r.getMajorIdx < ts.length) (hx : ArgsRel w extra us) (hv : ValRel w v b) :
    Sim ctx w (Builtin.resume prior ⟨ind, i, Builtin.index Branch.name (r.rules.map (Builtin.branch more prior.length budget ctx r ys))⟩ xs extra v)
      (fun n => (Spec.unpack ind b).bind fun (ctor, fields) =>
        Spec.branch (Spec.eval ctx.env ctx.maxBytes n) r (ts ++ us) ctor fields) := by
  cases hv with
  | ctor hf => exact sim_fire ok r _ h hi hm hx hf
  | quot | type => exact .stuck
  | nat =>
    rename_i m
    cases he : m.val with
    | zero =>
      simp only [Builtin.resume, Number.leFrom_eq, he]
      exact sim_fire ok r _ h hi hm hx .nil
    | succ n =>
      have hp : Related w (.nat m.pred) (.lit (.natVal n)) := by
        simpa only [Number.val_pred, he, Nat.add_sub_cancel] using
          (Related.nat (w := w) (n := m.pred))
      simp only [Builtin.resume, Number.leFrom_eq, he, Nat.succ_le_succ_iff,
        Nat.zero_le, decide_true, ↓reduceIte]
      exact sim_fire ok r _ h hi hm hx (.cons hp .nil)
  | str =>
    rename_i s
    simp only [Builtin.resume, Spec.unpack]
    split
    · exact sim_fire ok r _ h hi hm hx (.cons (.term _ (.lit (.byteArrayVal s.toUTF8)))
        (.cons (.term _ (.proj ``String 1 (.lit (.strVal s)))) .nil))
    · exact .stuck
  | bytes =>
    rename_i a
    simp only [Builtin.resume, Spec.unpack]
    split
    · exact sim_fire ok r _ h hi hm hx
        (.cons (.term _ (.proj ``ByteArray 0 (.lit (.byteArrayVal a)))) .nil)
    · exact .stuck

namespace Literal

def terms (σ : Nat → Spec.Term) : Expr → List Spec.Term
  | .app f x => terms σ f ++ [Spec.read x 0 σ]
  | _ => []

theorem length (e : Expr) (σ : Nat → Spec.Term) : (terms σ e).length = e.getAppNumArgs := by
  suffices ∀ i, e.getAppNumArgsAux i = (terms σ e).length + i from (this 0).symm
  induction e <;> intro i <;> simp only [Expr.getAppNumArgsAux, terms, List.length_append,
    List.length_cons, List.length_nil, Nat.zero_add]
  rename_i ih _
  rw [ih]
  omega

theorem call_spine {e : Expr} {n : Name} {us : List Level} (h : e.getAppFn = .const n us)
    (g : Gives (call ctx (.const n us.length) (terms σ e ++ ts)) b) :
    Gives (call ctx (Spec.read e 0 σ) ts) b := by
  induction e generalizing ts <;> simp only [Expr.getAppFn] at h <;> try contradiction
  case app f a ih _ =>
    rw [terms, List.append_assoc, List.singleton_append] at g
    exact .step (ih h g)
  cases h
  exact g

theorem take {ls : Array Closure} {e : Expr} (hl : Locals w ls σ) (args : ArgsRel w cs ts)
    {params fields : Nat} (h : (terms σ e).length = params + fields) :
    ArgsRel w (takeFields ls fields e cs) ((terms σ e).drop params ++ ts) := by
  induction fields generalizing e cs ts with
  | zero =>
    rw [Nat.add_zero] at h
    rw [takeFields, ← h, List.drop_length, List.nil_append]
    exact args
  | succ n ih =>
    cases e <;> simp only [terms, List.length_append, List.length_cons, List.length_nil] at h <;>
      try omega
    rename_i f x
    simp only [terms, takeFields, List.drop_append_of_le_length (show params ≤ (terms σ f).length by omega),
      List.append_assoc, List.singleton_append]
    exact ih (.cons (hl.close x) args) (by omega)

theorem constructor {ls : Array Closure} (hl : Locals w ls σ) {e : Expr} {n : Name} {us : List Level}
    {fields : Nat} (h : e.getAppFn = .const n us)
    (he : layout? ctx n fields = some (us.length, e.getAppNumArgs)) :
    ∃ fs, ArgsRel w (takeFields ls fields e []) fs ∧ fields = (takeFields ls fields e []).length ∧
      Gives (call ctx (Spec.read e 0 σ) []) (.ctor n fs) := by
  unfold layout? at he
  split at he <;> try contradiction
  rename_i info hi
  simp only [guarded, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, pure,
    Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨rfl,hp⟩,ha,hf⟩ := he
  have hn := (length e σ).trans hf.symm
  have hs := take hl .nil hn
  rw [List.append_nil] at hs
  refine ⟨_,hs,?_,call_spine h ?_⟩
  · rw [hs.length, List.length_drop, hn, Nat.add_sub_cancel_left]
  · apply Gives.step
    refine ⟨0,fun _ _ => ?_⟩
    simp only [List.append_nil, Spec.step, Spec.constant, ← ha, hp, hi, bind, Option.bind, guard,
      beq_self_eq_true, ↓reduceIte, hn, pure, ConstantInfo.levelParams, ConstantInfo.toConstantVal]

def Valid (ctx : Context) (s : Switch) :=
  ∀ n r, s.rules.get? Branch.name n = some r → r.layout = layout? ctx n r.fields

theorem valid (more : Next) (prior budget : Nat) (r : RecursorVal) (ind : InductiveVal) (i : Slot) (ys : Slots) :
    Valid ctx ⟨ind, i, Builtin.index Branch.name (r.rules.map (Builtin.branch more prior budget ctx r ys))⟩ := by
  intro n b h
  simp only [index_eq, List.find?_map, Option.map_eq_some_iff] at h
  obtain ⟨rule,hr,rfl⟩ := h
  have hh := List.find?_some hr
  change (rule.ctor == n) = true at hh
  have he := beq_iff_eq.mp hh
  subst n
  rfl

theorem sim_literal {s : Switch} {e : Expr} {ls : Array Closure} {j : Job}
    (valid : Valid ctx s) (hl : Locals w ls σ) (hc : Related w c (Spec.read e 0 σ))
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx (Spec.read e 0 σ) []) b →
      Sim ctx u (Builtin.resume prior s xs extra v) j) :
    Sim ctx w (literal s prior xs extra e ls c) j := by
  simp only [literal]
  split <;> try exact .force hc next
  split <;> try exact .force hc next
  rename_i n us h
  split <;> try exact .force hc next
  rename_i rname fields code arity total hr
  split <;> try exact .force hc next
  rename_i he
  simp at he
  obtain ⟨rfl,rfl⟩ := he
  have ho := (valid n _ hr).symm
  obtain ⟨fs,hfs,hlen,hg⟩ := constructor hl h ho
  have g := next w _ _ (.refl _) (.ctor hfs) hg
  cases hc : code.get <;> simpa only [Builtin.resume, fire, hr, hc, beq_iff_eq.mpr hlen, beq_self_eq_true, ↓reduceIte] using g

theorem sim_dispatch {s : Switch} {j : Job} (valid : Valid ctx s) (hc : Related w c t)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx t []) b →
      Sim ctx u (Builtin.resume prior s xs extra v) j) :
    Sim ctx w (Builtin.dispatch s prior xs extra c) j := by
  unfold Builtin.dispatch
  split <;> try exact .force hc next
  · cases hc with | expr hs hb => exact sim_literal valid ⟨hs,hb⟩ (.expr hs hb) next
  · cases hc with | shared key nested body =>
    cases body with | expr hs hb =>
    exact sim_literal valid ⟨hs,hb⟩ (.shared key nested (.expr hs hb)) next

theorem sim_choose {s : Switch} {j : Job} (valid : Valid ctx s) (hc : Related w c t)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx t []) b →
      Sim ctx u (Builtin.resume prior s xs extra v) j) :
    Sim ctx w (choose s prior xs extra c) j := by
  rw [choose]
  split
  · refine .bindArg hc fun _ _ g h => sim_dispatch valid h ?_
    exact fun _ _ _ e => next _ _ _ (g.trans e)
  · exact sim_dispatch valid hc next

end Literal

theorem sim_switch (ok : ValidNext ctx more) {r : RecursorVal} {s : Switch}
    (hs : switch? more prior.length budget ctx r ys = some s)
    (h : Stable w xs prior ys ts) (hx : ArgsRel w extra us) :
    Sim ctx w (Builtin.choose s prior xs extra (s.major.build xs prior)) (fun n =>
      Spec.recursor ctx.env (Spec.eval ctx.env ctx.maxBytes n) r (ts ++ us)) := by
  unfold switch? at hs
  split at hs <;> try contradiction
  rename_i ind i hi he
  split at hs <;> try contradiction
  rename_i hsize
  simp only at hs
  cases hs
  have ha : (build xs (prior ++ []) ys)[r.getMajorIdx]? = some (i.build xs prior) := by
    simp [build, he]
  obtain ⟨t, ht, rel⟩ := (h []).get ha
  have hm := (List.getElem?_eq_some_iff.mp ht).choose
  have hn := Nat.le_trans hsize.1 (Nat.le_of_eq h.length)
  unfold recInduct? at hi
  split at hi <;> try contradiction
  rename_i ind' hi'
  split at hi <;> try contradiction
  rename_i level hu
  split at hi <;> try contradiction
  rename_i hp
  cases hi
  refine Literal.sim_choose (Literal.valid _ _ _ _ _ _ _) (lower_slot rel) ?_
  rintro z v b g hv ⟨k, hk⟩
  apply (sim_resume ok r ind (lower i) (h.ext g) hn hm (hx.ext g) hv).same
  refine ⟨k, fun n hn => ?_⟩
  simp only [call] at hk
  simp [Spec.recursor, List.getElem?_append_left hm, ht, hi', hu, hp, guard,
    hk n hn, bind, Option.bind]

theorem root_related (w : World) (xs : Array Closure) (fs : Args) (e : Expr) :
    Related w ((Slot.node e []).build xs fs) (Spec.term e) := by
  simpa only [Slot.build, List.foldr_nil, Array.emptyWithCapacity_eq] using Related.term w e

theorem sim_derive (ok : ValidNext ctx more) (n : Nat) {s : Switch}
    (hd : derive more prior.length budget ctx n f ys = some s)
    (hf : ∀ fs, Related w (f.build xs (prior ++ fs)) t) (h : Stable w xs prior ys ts)
    (hx : ArgsRel w extra us) :
    Sim ctx w (Builtin.choose s prior xs extra (s.major.build xs prior)) (call ctx t (ts ++ us)) := by
  induction n generalizing f ys t ts with
  | zero => simp [derive] at hd
  | succ n ih =>
    cases f <;> try (simp [derive] at hd; done)
    case node e ls =>
      obtain ⟨σ, hl, rfl⟩ := node_iff.mp (hf [])
      cases e <;> try (simp [derive] at hd; done)
      case app fn a =>
        apply Sim.step
        rw [derive] at hd
        refine ih (t := Spec.read fn 0 σ) (ts := Spec.read a 0 σ :: ts) hd ?_ ?_
        · intro fs
          obtain ⟨τ, hτ, he⟩ := node_iff.mp (hf fs)
          simp only [Spec.read, Spec.Term.app.injEq] at he
          rw [he.1]
          exact hτ.captureHead fn
        · intro fs
          obtain ⟨τ, hτ, he⟩ := node_iff.mp (hf fs)
          simp only [Spec.read, Spec.Term.app.injEq] at he
          rw [he.2]
          exact .cons (hτ.captureSlot a) (h fs)
      case lam _ _ body _ =>
        cases ys with
        | nil => simp [derive] at hd
        | cons y ys =>
          rw [derive] at hd
          cases ts with
          | nil => have := h.length; simp at this
          | cons z zs =>
            apply Sim.step
            simp only [Spec.read, Spec.step, List.cons_append]
            refine ih (ts := zs) hd ?_ ?_
            · intro fs
              obtain ⟨τ, hτ, eq⟩ := node_iff.mp (hf fs)
              simp only [Spec.read, Spec.Term.lam.injEq] at eq
              rw [eq, read_push _ _ hτ.closed]
              cases h fs with
              | cons hy _ =>
                have hp : Locals w (bindings xs (prior ++ fs) (y::ls)) _ := hτ.push hy
                exact hp.captureHead body
            · intro fs
              cases h fs with
              | cons _ tl => exact tl
      case const name levels =>
        rw [derive] at hd
        split at hd <;> try contradiction
        rename_i info hp he
        split at hd <;> try contradiction
        rename_i ha
        simp at ha
        apply Sim.step
        simp only [Spec.read, Spec.step, Spec.constant, hp, he, bind,
          Option.bind, guard, ha, beq_self_eq_true, ↓reduceIte]
        cases info <;> try contradiction
        case recInfo r => exact sim_switch ok hd h hx
        case defnInfo d =>
          simp only at hd
          split at hd <;> try contradiction
          rename_i hs
          simp only [hs, ↓reduceIte]
          exact ih hd (fun fs => root_related w xs (prior ++ fs) d.value) h

theorem subplan_ok (ctx : Context) (depth : Nat) : ValidNext ctx (subplan ctx depth) := by
  induction depth with
  | zero =>
    intro w xs prior budget f ys code t ts extra us he
    contradiction
  | succ depth ih =>
    intro w xs prior budget f ys code t ts extra us he hf h hx
    rw [subplan, guarded] at he
    rw [obind] at he
    obtain ⟨_,s,hs,he⟩ := he
    cases he
    exact sim_derive ih 192 hs hf h hx

theorem sim_builtin {plan : Plan} (hp : compile? ctx e = some plan) (h : ArgsRel w cs ts) :
    Sim ctx w (plan.run e cs) (call ctx (Spec.term e) ts) := by
  unfold compile? at hp
  simp only at hp
  split at hp <;> try contradiction
  split at hp <;> try contradiction
  rename_i s hs
  cases hp
  simp only [Plan.run]
  split
  · rename_i hsize
    have ha : Stable w (cs.take (arity e)).reverse.toArray [] ((List.range (arity e)).map Slot.input)
        (ts.take (arity e)) := by
      intro fs
      have hh := build_inputs (cs.take (arity e)) fs
      rw [List.length_take, Nat.min_eq_left hsize] at hh
      rw [List.nil_append, hh]
      exact h.take _
    simpa only [List.take_append_drop, Switch.run] using sim_derive (prior := []) (subplan_ok ctx 6) 1024 hs
      (fun fs => root_related _ _ fs _) ha (h.drop (arity e))
  · exact .call (.term _ _) h

end Lean.Kernel.Nbe.Soundness
