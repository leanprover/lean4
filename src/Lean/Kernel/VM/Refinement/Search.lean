/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.SearchRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Prove the first-match loops correct on linked lists and packed list prefixes. -/

namespace Lean.Kernel.VM.Refinement.SearchRule
open Lean Derive Soundness
open ArrayOps (Spine)

def Projection (c : Context) (name : Option Name) (α : ScalarType) (f : Value → Value) : Prop :=
  ∀ {s x t}, EnoughBytes c → Closed t → (α.rep c).holds (x,s) t →
    (NatRep c).holds (f x,s) (project name t)

def source (m : Mode) (α β : ScalarType) : ScalarType :=
  match m with
  | .payload => .record ``Prod.mk 0 (.cons α (.cons β .nil))
  | _ => α

def target (m : Mode) (α β : ScalarType) : ScalarType :=
  match m with
  | .item => α
  | .payload => β
  | .index => .nat

def seek (m : Mode) (select : Value → Value) (needle acc : Value) (n : Nat) (v : Value) :=
  match m with
  | .item => Find.scan select needle n v
  | .payload => Find.scanPairs select needle n v
  | .index => Find.scanIndex select needle n v acc

def key (m : Mode) (select : Value → Value) (x : Value) :=
  match m with
  | .payload => Find.pairKey select x
  | _ => select x

def finish (m : Mode) (x acc : Value) :=
  match m with
  | .item => Find.answer (some x)
  | .payload => match x with
    | .ctor ``Prod.mk 0 fields => Find.answer (some fields[1]!)
    | _ => .stuck ``Prod.mk
  | .index => Find.answer (some acc)

variable {c : Context} {s : Store} {m : Mode} {α β : ScalarType} {keys : Keys} {select : Value → Value}
  {acc cap x v tl : Value} {a b k z hd t w : Spec.Term}

theorem read {n : Nat} (view : v.consView = .ctor ``List.cons 1 #[x,tl]) :
    seek m select cap acc (n+1) v =
      match key m select x, cap with
      | .nat i, .nat j =>
        if i == j then finish m x acc else seek m select cap (Find.advance acc) n tl
      | .stuck why, _ | _, .stuck why => .stuck why
      | _, _ => .stuck ``Nat.beq := by
  cases m with
  | item =>
    rw [seek, Find.scan, view]
    simp only [key, finish, seek, show #[x,tl][0]! = x by rfl, show #[x,tl][1]! = tl by rfl]
    cases select x <;> cases cap <;> rfl
  | index =>
    rw [seek, Find.scanIndex, view]
    simp only [key, finish, seek, show #[x,tl][0]! = x by rfl, show #[x,tl][1]! = tl by rfl]
    cases select x <;> cases cap <;> rfl
  | payload =>
    rw [seek, Find.scanPairs, Find.scan, view]
    simp only [key, show #[x,tl][0]! = x by rfl, show #[x,tl][1]! = tl by rfl]
    cases Find.pairKey select x <;> cases cap <;> try rfl
    rename_i i j
    cases cmp : (i == j) <;> simp only [cmp, Bool.false_eq_true, ite_false, ite_true] <;> rfl

structure Cell (c : Context) (s : Store) (m : Mode) (α β : ScalarType)
    (name : Option Name) (select : Value → Value)
    (x acc : Value) (hd z : Spec.Term) where
  left : Spec.Term
  right : Spec.Term
  n : Nat
  out : Value
  cl : Closed left
  cr : Closed right
  prod : m = .payload → Returns c hd [] (.ctor ``Prod.mk [left,right])
  code : key m select x = .nat n
  get : Returns c (project name (match m with | .payload => left | _ => hd)) [] (.nat n)
  done : finish m x acc = Find.answer (some out)
  rep : ∀ s, ((target m α β).rep c).holds (out,s)
    (match m with | .item => hd | .payload => right | .index => z)

theorem cell (proj : Projection c keys.read α select) (limit : EnoughBytes c)
    (hh : Closed hd) (hz : Closed z)
    (count : m = .index → (NatRep c).holds (acc,s) z)
    (data : ((source m α β).rep c).holds (x,s) hd) :
    Nonempty (Cell c s m α β keys.read select x acc hd z) ∨ ∃ why, key m select x = .stuck why := by
  cases m with
  | item =>
    rcases proj limit hh data with ⟨i,eq,_,ret⟩|⟨why,eq⟩
    · exact .inl ⟨⟨hd,hd,i,x,hh,hh,nofun,eq,ret,rfl,ScalarType.restate data⟩⟩
    · exact .inr ⟨why,eq⟩
  | index =>
    rcases proj limit hh data with ⟨i,eq,_,ret⟩|⟨why,eq⟩
    · exact .inl ⟨⟨hd,z,i,acc,hh,hz,nofun,eq,ret,rfl,fun _ => count rfl⟩⟩
    · exact .inr ⟨why,eq⟩
  | payload =>
    change (RecordRep c ``Prod.mk 0 [α.rep c,β.rep c]).holds (x,s) hd at data
    rcases data with ⟨⟨vs⟩,eq,us,ret,fields⟩|⟨why,eq⟩
    · change x = .ctor ``Prod.mk 0 _ at eq
      subst x
      change RecordFields _ _ vs _ at fields
      cases fields with
      | @cons _ xv _ left _ _ cl a rest =>
        cases rest with
        | @cons _ yv _ right _ _ cr b rest =>
          cases rest
          rcases proj limit cl (a s) with ⟨i,eq,_,read⟩|⟨why,eq⟩
          · exact .inl ⟨⟨left,right,i,yv,cl,cr,fun _ => ret,eq,read,rfl,b⟩⟩
          · exact .inr ⟨why,eq⟩
    · change x = .stuck why at eq
      subst x
      exact .inr ⟨why,rfl⟩


variable {ρ : Locals}

theorem loop {p q : Pattern} {xs : List Value} {r : Option Value}
    (rules : Rules c m keys p) (step : Step c m keys rules.flip (tail m rules.hist rules.inc) q)
    (fresh : Fresh ρ m q) (limit : EnoughBytes c)
    (ca : Closed a) (cb : Closed b) (ck : Closed k) (cz : Closed z) (ct : Closed t)
    (proj : Projection c keys.read α select)
    (needle : (NatRep c).holds (cap,s) (project keys.needle k))
    (count : m = .index → (NatRep c).holds (acc,s) z)
    (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x u => ((source m α β).rep c).holds (x,s) u) xs r t)
    (fuel : Nat) :
    (OptionRep ((target m α β).rep c)).holds (seek m select cap acc fuel v,s)
      (fill (inputs ρ a b k z t) q) := by
  induction fuel generalizing q z t v xs r acc with
  | zero => cases m <;> exact .inr ⟨_,rfl⟩
  | succ n ih =>
    cases layout with
    | blocked why => cases m <;> exact .inr ⟨_,rfl⟩
    | nil =>
      cases sp with
      | nil g =>
        have empty : seek m select cap acc (n+1) (.ctor ``List.nil 0 #[]) = Find.answer none := by cases m <;> rfl
        have use := inputs_closed ρ ca cb ck cz ct (show Closed .stuck from fun _ _ => rfl)
          (show Closed .stuck from fun _ _ => rfl)
        have fact : holds c.model (inputs ρ a b k z t) [Loop.nilInput] := by
          intro r hr
          obtain rfl := List.mem_singleton.mp hr
          exact ⟨_,g,fun _ => rfl⟩
        rw [empty]
        exact .inl ⟨_,_,_,rfl,_,Returns.of_gives (run_ok use fact step.1 ⟨0,fun _ _ => rfl⟩),.none⟩
    | @cons hd xs v tl r view suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        rw [read view]
        obtain row|⟨why,no⟩ := cell (keys := keys) proj limit hu cz count hv
        case inr =>
          rw [no]
          cases cap <;> exact .inr ⟨_,rfl⟩
        obtain ⟨row⟩ := row
        rw [row.code]
        obtain ⟨i,eq,bound,ret⟩|⟨why,eq⟩ := needle
        case inr =>
          change cap = .stuck why at eq
          rw [eq]
          exact .inr ⟨_,rfl⟩
        change cap = .nat i at eq
        subst cap
        let σ := inputs ρ a b k (indexArg m z row.left) t u w row.right
        have closed : ∀ i, Closed (σ i) := inputs_closed ρ ca cb ck
          (by unfold indexArg; split; exact row.cl; exact cz) ct hu hw row.right row.cr
        have pair : m = .payload → Returns c (σ 5) [] (.ctor ``Prod.mk [σ 3,σ 7]) := by
          intro e; subst m; exact row.prod rfl
        have key : Returns c (project keys.read (σ (field m))) [] (.nat row.n) := by cases m <;> exact row.get
        have known := facts (keys := keys) (flip := rules.flip) (σ := σ) (m := m) ret key hg pair
        rw [← fresh a b k z t u w row.right row.left]
        change (OptionRep _).holds _ (fill σ q)
        cases cmp : (row.n == i) with
        | true =>
          rw [cmp] at known
          simp only [cmp, ite_true, row.done]
          have out : Closed (σ (pick m)) := closed _
          have ok : ∀ s, ((target m α β).rep c).holds (row.out,s) (σ (pick m)) := by
            cases m <;> exact row.rep
          exact .inl ⟨_,_,_,rfl,_,Returns.of_gives
            (run_ok closed known step.2.1 ⟨0,fun _ _ => rfl⟩),.some out ok⟩
        | false =>
          rw [cmp] at known
          simp only [cmp, Bool.false_eq_true, ite_false]
          have nextCount : m = .index → (NatRep c).holds (Find.advance acc,s) (fill σ rules.inc) := by
            intro idx
            subst m
            exact advance limit closed (by simp [holds]) (rules.succ rfl) (count rfl)
          have recOK := ih rules.rest (body_fresh m _) (fill_closed closed rules.bounded) hw nextCount suffix rest
          refine recOK.imp_left ?_
          rintro ⟨nm,tag,fields,eq,args,ret,shape⟩
          refine ⟨nm,tag,fields,eq,args,Returns.of_gives ?_,shape⟩
          apply run_ok closed known step.2.2
          simp only [job,σ,next]
          exact ret.gives

theorem correct {f : Expr} {after : Bool} (rules : Rules c m keys (start m f after))
    (limit : EnoughBytes c) (ca : Closed a) (cb : Closed b) (ck : Closed k) (cz : Closed z) (ct : Closed t)
    (proj : Projection c keys.read α select)
    (needle : (NatRep c).holds (cap,s) (project keys.needle k))
    (count : m = .index → (NatRep c).holds (acc,s) z)
    (input : (ChunkRep ((source m α β).rep c)).holds (v,s) t) (fuel : Nat) :
    (OptionRep ((target m α β).rep c)).holds (seek m select cap acc fuel v,s)
      (fill (inputs ρ a b k z t) (start m f after)) := by
  obtain ⟨xs,r,layout,sp⟩|⟨why,h⟩ := input
  · exact loop rules rules.first (start_fresh m f after) limit ca cb ck cz ct proj needle count layout (sp s) fuel
  · change v = .stuck why at h
    subst v
    cases m <;> cases fuel <;> exact .inr ⟨_,rfl⟩

end Lean.Kernel.VM.Refinement.SearchRule
