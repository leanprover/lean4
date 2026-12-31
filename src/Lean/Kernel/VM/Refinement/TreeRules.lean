/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Check the equations of a binary recursive function at the root and both child projections. -/

namespace Lean.Kernel.VM.Refinement.BRec.Tree
open Lean Derive Accumulator
open Soundness (Closed Gives fill run_ok slots slots_closed)

structure Shape where
  recursor : Name
  arity : Nat
  ind : Name
  node : Name
  tip : Name
  levels : Nat
  fields : Nat
  args : Nat
  params : Nat
  left : Nat
  right : Nat

inductive Visit where
  | root
  | left
  | right

-- Slots 0–3 are the parameters, motive and minor. Slot 4 is the
-- discriminant, 5 and 6 are children, and 7 is the sibling in a recursive call.
def select (l r : Nat) : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 2
  | 3 => .hole 3
  | 5 => .hole l
  | 6 => .hole r
  | _ => .stuck

def head (s : Shape) (n : Name) (k : Nat) : Pattern :=
  match s.params with
  | 0 => .const n k
  | 1 => .app (.const n k) (.hole 0)
  | _+2 => .app (.app (.const n k) (.hole 0)) (.hole 1)

def call (s : Shape) (h : Pattern) : Visit → Pattern
  | .root => .app (.app (.app (head s s.recursor s.arity) (.hole 2)) (.hole 4)) (.hole 3)
  | .left => .proj ``PProd 0 (.proj ``PProd 0 (h.replace (select 4 7)))
  | .right => .proj ``PProd 0 (.proj ``PProd 1 (h.replace (select 7 4)))

def fields (s : Shape) (full : Bool) : List Pattern :=
  if full then
    let row := (extra (s.args+(s.fields+2))).drop s.args
    (row.set s.left (.hole 5)).set s.right (.hole 6)
  else []

def tag (s : Shape) (full : Bool) := if full then s.node else s.tip

def reconstructed (s : Shape) (full : Bool) :=
  (fields s full).foldl Pattern.app (head s (tag s full) s.levels)

def history (h : Pattern) (full : Bool) :=
  if full then h.replace (select 5 6) else Pattern.const ``PUnit.unit 1

def branch (s : Shape) (full : Bool) : Case :=
  [⟨.call 4 [],tag s full,fields s full⟩]

abbrev step (c : Context) (s : Shape) (h : Pattern) (v : Visit) (full : Bool) :=
  Derive.run c.env c.limit (branch s full) (applied (call s h v) s.args) =
    some (.call 3 (reconstructed s full :: history h full :: extra s.args))

abbrev literal (c : Context) (s : Shape) (full : Bool) :=
  Derive.run c.env c.limit [] (reconstructed s full) = some (.ctor (tag s full) (fields s full))

structure Rule (c : Context) (s : Shape) (h : Pattern) (v : Visit) (full : Bool) : Prop where
  built : literal c s full
  closed : (reconstructed s full).bounded 0
  historyClosed : h.bounded 0
  equation : step c s h v full

abbrev Laws (c : Context) (s : Shape) (h : Pattern) := ∀ v full, Rule c s h v full

def check (c : Context) (s : Shape) : Option {h : Pattern // Laws c s h} := do
  let .call 3 (_ :: h :: _) ← Derive.run c.env c.limit (branch s true)
    (applied (call s .stuck .root) s.args) | none
  let valid : ∀ b, Option (PLift (literal c s b ∧ (reconstructed s b).bounded 0 ∧
      ∀ v, step c s h v b)) := fun b => do
    if ok : literal c s b ∧ (reconstructed s b).bounded 0 ∧
        step c s h .root b ∧ step c s h .left b ∧ step c s h .right b then
      return ⟨ok.1,ok.2.1,fun v => by
        cases v
        · exact ok.2.2.1
        · exact ok.2.2.2.1
        · exact ok.2.2.2.2⟩
    else none
  if closed : h.bounded 0 then
    let ⟨start⟩ ← valid false
    let ⟨next⟩ ← valid true
    return ⟨h,fun v b => by
      cases b
      · exact ⟨start.1,start.2.1,closed,start.2.2 v⟩
      · exact ⟨next.1,next.2.1,closed,next.2.2 v⟩⟩
  else none

-- A known nullary constructor reaches only the root equation, even for
-- a type whose other constructors have arbitrary recursive fields.
def tipRule (c : Context) (s : Shape) : Option (PLift (Rule c s .stuck .root false)) :=
  if ok : literal c s false ∧ (reconstructed s false).bounded 0 ∧ step c s .stuck .root false then
    some ⟨ok.1,ok.2.1,rfl,ok.2.2⟩
  else none

structure Fixed (c : Context) (s : Shape) (h : Pattern) where
  a : Spec.Term
  b : Spec.Term
  motive : Spec.Term
  minor : Spec.Term
  ca : Closed a
  cb : Closed b
  cm : Closed motive
  cf : Closed minor

variable {c : Context} {s : Shape} {h : Pattern}

def Fixed.pair (z : Fixed c s h) (l r : Spec.Term) :=
  fill (slots z.a z.b z.motive z.minor .stuck l r) h

def prefixArgs (n : Name) (k params : Nat) (a b : Spec.Term) : Spec.Term :=
  match params with
  | 0 => .const n k
  | 1 => .app (.const n k) a
  | _+2 => .app (.app (.const n k) a) b

def Fixed.invoke (z : Fixed c s h) (t prev : Spec.Term) : Visit → Spec.Term
  | .root => .app (.app (.app (prefixArgs s.recursor s.arity s.params z.a z.b) z.motive) t) z.minor
  | .left => .proj ``PProd 0 (.proj ``PProd 0 (z.pair t prev))
  | .right => .proj ``PProd 0 (.proj ``PProd 1 (z.pair prev t))

theorem selected {a b m f t l r prev : Spec.Term} {us : List Spec.Term}
    (i j : Nat) (lt : i < 8) (rt : j < 8) :
    let τ := slots a b m f t l r prev
    fill (assign τ us) (h.replace (select i j)) = fill (slots a b m f .stuck (τ i) (τ j)) h := by
  intro τ
  rw [Soundness.fill_replace]
  congr 1
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 7 | _+8 => rfl
  | 5 => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | i+8 => omega
  | 6 => match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | j+8 => omega

theorem invocation (z : Fixed c s h) {t l r prev : Spec.Term} {us ds : List Spec.Term}
    (v : Visit) (len : us.length = s.args) :
    let σ := assign (slots z.a z.b z.motive z.minor t l r prev) (us ++ ds)
    fill σ (applied (call s h v) s.args) = apps (z.invoke t prev v) us := by
  intro σ
  have args : (extra s.args).map (fill σ) = us := by
    apply List.ext_getElem (by simp [extra,len])
    intro i _ hi
    simp [extra,fill,σ,assign,List.getElem?_append_left hi,hi]
  have app (p : Pattern) : fill σ (applied p s.args) = apps (fill σ p) us := by
    conv => rhs; arg 2; rw [← args]
    unfold applied
    induction extra s.args generalizing p with
    | nil => rfl
    | cons a xs ih => exact ih (.app p a)
  rw [app]
  cases v
  · match kind : s.params with
    | 0 | 1 | _+2 => simp only [call,head,kind,fill,Fixed.invoke,prefixArgs] <;> rfl
  · simp only [call,fill,σ,selected 4 7 (by decide) (by decide)]; rfl
  · simp only [call,fill,σ,selected 7 4 (by decide) (by decide)]; rfl

theorem sameSlot {ds : List Spec.Term} {i : Nat} {t : Spec.Term}
    (h : ds[i]? = some t) : ds.set i t = ds := by
  obtain ⟨small,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self small

theorem Fixed.observe (z : Fixed c s h) (v : Visit) (full : Bool)
    (rule : Rule c s h v full) {t l r prev : Spec.Term}
    {us ds : List Spec.Term}
    (ct : Closed t) (cl : Closed l) (cr : Closed r) (cp : Closed prev)
    (hu : ∀ u ∈ us, Closed u) (len : us.length = s.args)
    (hd : ∀ u ∈ ds, Closed u)
    (layout : if full then ds.length = s.fields + 2 ∧ ds[s.left]? = some l ∧ ds[s.right]? = some r
      else ds = [])
    (ret : Returns c t [] (.ctor (tag s full) ds)) :
    let hist := if full then z.pair l r else Spec.Term.const ``PUnit.unit 1
    ∃ major, Closed major ∧ Closed hist ∧
      Returns c major [] (.ctor (tag s full) ds) ∧
      Observes c (apps (z.invoke t prev v) us) (apps (.app (.app z.minor major) hist) us) := by
  intro hist
  let τ := slots z.a z.b z.motive z.minor t l r prev
  let σ := assign τ (us ++ ds)
  have hc : ∀ i, Closed (σ i) := assignClosed
    (slots_closed z.ca z.cb z.cm z.cf ct cl cr prev cp)
    (fun u mu => (List.mem_append.mp mu).elim (hu u) (hd u))
  have hs : (fields s full).map (fill σ) = ds := by
    unfold fields
    split at layout
    · rename_i hf
      rw [ite_eq_left hf]
      have eq := assigned τ (show (us ++ ds).length = s.args + (s.fields + 2) by
        rw [List.length_append,len,layout.1])
      rw [List.map_set,List.map_set,List.map_drop,eq,← len,List.drop_left]
      change (ds.set s.left l).set s.right r = ds
      rw [sameSlot layout.2.1,sameSlot layout.2.2]
    · rename_i hf
      rw [ite_eq_right hf,layout]
      rfl
  have hhist : fill σ (history h full) = hist := by
    cases full
    · rfl
    · exact selected 5 6 (by decide) (by decide)
  have args : (extra s.args).map (fill σ) = us := by
    apply List.ext_getElem (by simp [extra,len])
    intro i _ hi
    simp [extra,fill,σ,assign,List.getElem?_append_left hi,hi]
  refine ⟨fill σ (reconstructed s full),Soundness.fill_closed hc rule.closed,?_,?_,?_⟩
  · cases full
    · intro _ _; rfl
    · exact Soundness.fill_closed (slots_closed z.ca z.cb z.cm z.cf (by intro _ _; rfl) cl cr)
        rule.historyClosed
  · rw [← hs]
    exact .of_gives (run_ok (ctx := c.model) hc (by simp [Soundness.holds])
      rule.built ⟨0,fun _ _ => rfl⟩)
  · intro w hw
    rw [← invocation (l := l) (r := r) (ds := ds) z v len]
    refine Returns.of_gives (run_ok hc ?_ rule.equation ?_)
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      refine ⟨_,ret.gives,?_⟩
      intro i
      change some (tag s full,_) = some (tag s full,(fields s full).map (fill σ))
      rw [hs]
    · have answer := (Returns.apps_iff us).mp hw
      rw [List.append_nil] at answer
      change Gives (Soundness.call c.model z.minor
        (fill σ (reconstructed s full) :: fill σ (history h full) :: (extra s.args).map (fill σ))) w
      rw [hhist,args]
      exact answer.unapp.unapp.gives

end Lean.Kernel.VM.Refinement.BRec.Tree
