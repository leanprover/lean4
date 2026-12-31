/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Number

import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ListBang
import all Lean.Kernel.VM.Refinement.ListSlice
import all Lean.Kernel.VM.Symbolic

/-! List lookup on a finite spine. The active equations determine both Option constructors. -/

namespace Lean.Kernel.VM.Refinement.ListGet
open Lean Derive
open Soundness (fill run_ok slots slots_closed Closed fill_closed holds fill_replace)
open ArrayOps (Spine)

def start : Pattern := .app (.app (.app (.const ``List.get?Internal 1) (.hole 0)) (.hole 4)) (.hole 2)

def rename : Nat → Pattern
  | 1 => .hole 1
  | 3 => .hole 3
  | 6 => .hole 4
  | 7 => .hole 2
  | _ => .hole 0

def update := Loop.drop.update

-- A lookup either wraps the head in some, or returns an optional head unchanged.
inductive Hit where
  | wrap
  | direct

def Hit.input : Hit → ScalarType → ScalarType
  | .wrap, ty => ty
  | .direct, ty => .option ty

def Hit.result : Hit → Value → Value
  | .wrap, x => .ctor ``Option.some 1 #[x]
  | .direct, x => x

def Hit.rule : Hit → Head
  | .wrap => .ctor ``Option.some [.hole 5]
  | .direct => .call 5 []

def equations (hit : Hit) (c : Context) (p q : Pattern) : Bool :=
  let run := Derive.run c.env c.limit
  decide (run [Loop.nilInput] p = some (.ctor ``Option.none [])) &&
  decide (run (Loop.consInput :: Loop.zeroCase) p = some hit.rule) &&
  decide (run (Loop.consInput :: Loop.succCase) p = some (.jump q))

def checkAt (hit : Hit) (c : Context) (start : Pattern) : Bool :=
  match Derive.run c.env c.limit (Loop.consInput :: Loop.succCase) start with
  | some (.jump p) =>
    let body := p.replace rename
    equations hit c start (body.replace update) && equations hit c body (body.replace update)
  | _ => false

def check (c : Context) := ListIndex.check c .optional

def Hit.select (hit : Hit) : List Value → Value
  | [] => .ctor ``Option.none 0 #[]
  | x :: _ => hit.result x

def value := Hit.wrap.select

variable {c : Context} {ty : ScalarType} {s : Store} {xs : List Value} {rest : Option Value}
  {hit : Hit} {a t b m u : Spec.Term} {p q : Pattern} {n : Nat}

theorem freshAt (p : Pattern) (a t b m u x y k : Spec.Term) :
    fill (slots a m b u t x y k) (p.replace rename) = fill (slots a m b u t) (p.replace rename) := by
  simp only [fill_replace]
  congr 1
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem fresh (p : Pattern) (a t b x y k : Spec.Term) :
    fill (slots a a b a t x y k) (p.replace rename) = fill (slots a a b a t) (p.replace rename) :=
  freshAt p a t b a a x y k

theorem next (p : Pattern) (a t b x y k : Spec.Term) :
    fill (slots a m b u t x y k) ((p.replace rename).replace update) =
      fill (slots a m k u y) (p.replace rename) := by
  simp only [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem loop
    (inv : equations hit c (p.replace rename) ((p.replace rename).replace update))
    (ca : Closed a) (cm : Closed m) (cu : Closed u) (ct : Closed t) (cb : Closed b)
    (src : Spine c.model (fun x u => ((hit.input ty).rep c).holds (x,s) u) xs rest t)
    (available : xs.drop n = [] → rest = none)
    (hn : Returns c b [] (.nat n)) (small : numBytes n ≤ c.limit)
    (ok : equations hit c q ((p.replace rename).replace update))
    (same : ∀ x y k, fill (slots a m b u t x y k) q = fill (slots a m b u t) q) :
    (OptionRep (ty.rep c)).holds (hit.select (xs.drop n),s) (fill (slots a m b u t) q) := by
  induction xs generalizing n t b q with
  | nil =>
    have hr := available List.drop_nil
    subst rest
    cases src with
    | nil hg =>
      simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at ok
      rw [List.drop_nil]
      refine .inl ⟨_,_,_,rfl,_,.of_gives ?_,.none⟩
      have cl := slots_closed (x := .stuck) (t := .stuck) ca cm cb cu ct (fun _ _ => rfl) (fun _ _ => rfl)
      apply run_ok (ctx := c.model) cl _ ok.1.1 ⟨0,fun _ _ => rfl⟩
      intro k hk
      simp only [List.mem_singleton] at hk
      subst k
      exact ⟨_,hg,fun _ => rfl⟩
  | cons x xs ih =>
    cases src with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at ok
      cases n with
      | zero =>
        have cl := slots_closed ca cm cb cu ct cv cw
        rw [← same v w .stuck]
        have hc : holds c.model (slots a m b u t v w) (Loop.consInput :: Loop.zeroCase) := by
          intro k hk
          simp [Loop.zeroCase] at hk
          rcases hk with rfl|rfl|rfl
          · exact ⟨_,hg,fun _ => rfl⟩
          · exact ⟨_,hn.gives,fun _ => rfl⟩
          · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
        cases hit with
        | wrap =>
          refine .inl ⟨_,_,_,rfl,_,.of_gives ?_,.some cv (ScalarType.restate hv)⟩
          exact run_ok cl hc ok.1.2 ⟨0,fun _ _ => rfl⟩
        | direct =>
          apply ArrayGet.AtHead.scalar (.option ty) _ hv
          intro _ hm
          exact run_ok cl hc ok.1.2 hm
      | succ n =>
        let k := Spec.Term.lit (.natVal n)
        have ck : Closed k := fun _ _ => rfl
        have cl := slots_closed ca cm cb cu ct cv cw k ck
        have hc : holds c.model (slots a m b u t v w k) (Loop.consInput :: Loop.succCase) := by
          intro d hd
          rw [List.mem_cons] at hd
          rcases hd with rfl|hd
          · exact ⟨_,hg,fun _ => rfl⟩
          · exact Spine.succ hn.gives small rfl d hd
        have tail := ih cw ck hr (fun e => available e) (.of_gives (.step ⟨0,fun _ _ => rfl⟩))
          (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) small)
          inv (freshAt p a w k m u)
        rw [← same v w k,List.drop_succ_cons]
        apply ArrayGet.AtHead.scalar (.option ty) _ tail
        intro m hm
        apply run_ok cl hc ok.2
        change Soundness.Gives (Soundness.call c.model (fill _ _) []) _
        rw [next]
        exact hm

theorem lookupAt (ok : checkAt hit c q)
    (same : ∀ x y k, fill (slots a m b u t x y k) q = fill (slots a m b u t) q)
    (ca : Closed a) (cm : Closed m) (cu : Closed u) (ct : Closed t) (cb : Closed b)
    (src : Spine c.model (fun x z => ((hit.input ty).rep c).holds (x,s) z) xs rest t)
    (available : xs.drop n = [] → rest = none)
    (hn : Returns c b [] (.nat n)) (small : numBytes n ≤ c.limit) :
    (OptionRep (ty.rep c)).holds (hit.select (xs.drop n),s) (fill (slots a m b u t) q) := by
  unfold checkAt at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    exact loop ok.2 ca cm cu ct cb src available hn small ok.1 same
  · contradiction

theorem lookup (ok : check c) (ca : Closed a) (ct : Closed t) (cb : Closed b)
    (src : Spine c.model (fun x u => (ty.rep c).holds (x,s) u) xs rest t)
    (available : xs.drop n = [] → rest = none)
    (hn : Returns c b [] (.nat n)) (small : numBytes n ≤ c.limit) :
    (OptionRep (ty.rep c)).holds (value (xs.drop n),s) (apps (.const ``List.get?Internal 1) [a,t,b]) := by
  rw [show value (xs.drop n) = ListIndex.optional (xs.drop n) by
    cases xs.drop n <;> rfl]
  exact ListIndex.lookup (op := .optional) (deflt := .erased) ok ca ct cb ca src available
    (by intro h; contradiction) (by intro h; contradiction) hn small

end Lean.Kernel.VM.Refinement.ListGet
