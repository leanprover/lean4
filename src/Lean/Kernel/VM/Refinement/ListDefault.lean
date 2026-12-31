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
import all Lean.Kernel.VM.Refinement.ListSlice
import all Lean.Kernel.VM.Symbolic

import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.ListGet

/-! Resolve the active list indexing instance and check both branches of the default operation. -/

namespace Lean.Kernel.VM.Refinement.ListGet
open Lean Derive
open Soundness (fill run_ok slots slots_closed Closed fill_closed holds)
open ArrayOps (Spine)

def field : Pattern :=
  .lam (.lam (.app (.app (.app (.const ``List.get?Internal 1) (.hole 0)) (.var 1)) (.var 0)))

def checker (c : Context) : Bool :=
  ArrayAccess.checkGetter c ``GetElem?.getElem? ``GetElem?.mk ``GetElem? 1 &&
  match Derive.run c.env c.limit [] (.app (.const ``List.instGetElem?NatLtLength 1) (.hole 0)) with
  | some (.ctor ``GetElem?.mk [_,f,_]) => decide (f = field)
  | _ => false

variable {c : Context} {ty : ScalarType} {s : Store} {xs : List Value} {rest : Option Value}
  {a t b z coll idx elem valid : Spec.Term} {n : Nat}

theorem dispatch
    (ok : checker c) (ca : Closed a) (ct : Closed t) :
    Reduces c (apps (.const ``GetElem?.getElem? 3) [coll,idx,elem,valid,
      .app (.const ``List.instGetElem?NatLtLength 1) a,t,b])
      (apps (.const ``List.get?Internal 1) [a,t,b]) := by
  simp only [checker,Bool.and_eq_true] at ok
  obtain ⟨check,inst⟩ := ok
  split at inst <;> try contradiction
  rename_i g f k eq
  cases of_decide_eq_true inst
  let σ : Nat → Spec.Term := fun _ => a
  have head : Returns c (.app (.const ``List.instGetElem?NatLtLength 1) a) []
      (.ctor ``GetElem?.mk [fill σ g,fill σ field,fill σ k]) :=
    .of_gives (run_ok (ctx := c.model) (c := []) (σ := σ) (fun _ => ca) (by simp [holds]) eq
      ⟨0,fun _ _ => rfl⟩)
  apply ((ArrayAccess.dispatchAt (coll := coll) (idx := idx) (elem := elem) (valid := valid)
    check rfl head (f := fill σ field) rfl).applyMany [t,b]).trans
  have beta : Reduces c (apps (fill σ field) [t,b])
      (Spec.subst (Spec.subst (apps (.const ``List.get?Internal 1) [a,.var 1,.var 0]) t 1) b) :=
    (Reduces.raw.app b).trans Reduces.raw
  simpa [apps, Spec.subst, ca _ _, ct _ _] using beta

def getter (valid : Pattern) : Pattern :=
  .app (.app (.app (.app (.app (.app (.app (.const ``GetElem?.getElem? 3)
    (.app (.const ``List 1) (.hole 0))) (.const ``Nat 0)) (.hole 0)) valid)
    (.app (.const ``List.instGetElem?NatLtLength 1) (.hole 0))) (.hole 4)) (.hole 2)

def wrap (x : Pattern) : Pattern :=
  .app (.app (.app (.const ``Option.getD 1) (.hole 0)) x) (.hole 3)

def args : List Pattern := [.hole 0,.hole 4,.hole 2,.hole 3]

def checkDefault (c : Context) : Bool :=
  let run := Derive.run c.env c.limit
  check c && checker c &&
    decide (run [⟨.call 4 [],``Option.some,[.hole 5]⟩] (wrap (.hole 4)) = some (.call 5 [])) &&
    decide (run [⟨.call 4 [],``Option.none,[]⟩] (wrap (.hole 4)) = some (.call 3 [])) &&
    match c.env.find? ``List.getD with
    | some (.defnInfo d) =>
      match (batch [] d.value args).1 with
      | .app (.app _ (.app (.app (.app (.app _ valid) _) _) _)) _ =>
        valid.bounded 0 && ArrayDefault.matchesDef c ``List.getD args (wrap (getter valid))
      | _ => false
    | _ => false

def fallback (xs : List Value) (x : Value) :=
  match xs with
  | [] => x
  | y::_ => y

theorem getD {x : Value} (ok : checkDefault c)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (src : Spine c.model (fun x u => (ty.rep c).holds (x,s) u) xs rest t)
    (available : xs.drop n = [] → rest = none)
    (hn : Returns c b [] (.nat n)) (small : numBytes n ≤ c.limit)
    (other : xs.drop n = [] → (ty.rep c).holds (x,s) z) :
    (ty.rep c).holds (fallback (xs.drop n) x,s) (apps (.const ``List.getD 1) [a,t,b,z]) := by
  simp only [checkDefault,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨check,inst⟩,someOk⟩,noneOk⟩,body⟩ := ok
  split at body <;> try contradiction
  split at body <;> try contradiction
  rename_i valid _ _ _ _ _
  rw [Bool.and_eq_true] at body
  have cl := ArrayOps.slots_default ca cb cz ct
  have red := ArrayDefault.matchesDef.sound body.2 rfl cl
  apply ArrayGet.AtHead.scalar ty red
  let read := fill (slots a a b z t) (getter valid)
  have readClosed : Closed read :=
    fill_closed cl (p := getter valid) (by simp [getter,Pattern.bounded,body.1])
  have opt : (OptionRep (ty.rep c)).holds (value (xs.drop n),s) read := by
    apply ArrayGet.AtHead.scalar (.option ty) _ (lookup check ca ct cb src available hn small)
    intro m hm
    exact ((dispatch inst ca ct) (Returns.of_gives hm)).gives
  rcases opt with ⟨ctor,k,vs,eq,us,ret,shape⟩ | ⟨_,eq⟩
  · cases shape with
    | none =>
      cases h : xs.drop n <;> rw [h] at eq
      · apply ArrayGet.AtHead.scalar ty _ (other h)
        intro m hm
        apply run_ok (ctx := c.model) (ArrayOps.slots_default ca cb cz readClosed) _ noneOk hm
        intro j hj
        simp only [List.mem_singleton] at hj
        subst j
        exact ⟨_,ret.gives,fun _ => rfl⟩
      · simp [value, Hit.select, Hit.result] at eq
    | @some v field hfield item =>
      cases h : xs.drop n <;> rw [h] at eq
      · simp [value, Hit.select] at eq
      · simp [value, Hit.select, Hit.result] at eq
        subst v
        apply ArrayGet.AtHead.scalar ty _ (item s)
        intro m hm
        apply run_ok (ctx := c.model) (slots_closed ca ca cb cz readClosed hfield ca) _ someOk hm
        intro j hj
        simp only [List.mem_singleton] at hj
        subst j
        exact ⟨_,ret.gives,fun _ => rfl⟩
  · cases h : xs.drop n <;> rw [h] at eq <;> contradiction

end Lean.Kernel.VM.Refinement.ListGet
