/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ListItem
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Spec

/-!
The major premise occupies one slot. Once the VM selects an arm, this
slot is inaccessible to the arm and corresponds to its erased history.
The recursive call returns the first projection of this history.
-/

namespace Lean.Kernel.VM.Core.History
open Lean Refinement Derive
open Soundness (Closed)

inductive Kind where
  | nat
  | list (α : Expr) (elem : MethodResult) (packed : Bool)

def listType (elem : MethodResult) (packed : Bool) : ScalarType :=
  match elem with
  | .data ty => if packed then .chunk ty else .list ty
  | .more args out => .methods args out

def asList (src : ScalarType) : Option {shape : MethodResult × Bool // src = listType shape.1 shape.2} :=
  match src with
  | .list ty => some ⟨(.data ty,false),rfl⟩
  | .chunk ty => some ⟨(.data ty,true),rfl⟩
  | .methods args out => some ⟨(.more args out,true),rfl⟩
  | _ => none

def chunked : MethodResult → Bool → Bool
  | .data _, packed => packed
  | .more .., _ => true

/-- Preserve the exact constructor representation of the tail on a plain list. -/
def Plain (packed : Bool) (v : Value) (vs : List Value) (r : Option Value) :=
  packed = false → v = packList vs ∧ r = none

theorem Plain.tail {packed : Bool} {v head tail : Value} {vs : List Value} {r : Option Value}
    (plain : Plain packed v (head::vs) r) (hit : v.consView = .ctor ``List.cons 1 #[head,tail]) :
    Plain packed tail vs r := by
  intro h
  obtain ⟨eq,stop⟩ := plain h
  rw [eq,show (packList (head::vs)).consView = .ctor ``List.cons 1 #[head,packList vs] from rfl] at hit
  simp at hit
  exact ⟨hit.symm,stop⟩

theorem listView {c : Refinement.Context} {elem : MethodResult} {packed : Bool}
    {v : Value} {s : Store} {t : Spec.Term}
    (rep : ((listType elem packed).rep c).holds (v,s) t) :
    (∃ vs r, Chunk.Layout v vs r ∧ Plain (chunked elem packed) v vs r ∧ ∀ s,
      ArrayOps.Spine c.model (fun x u => (BRec.itemRep c elem).holds (x,s) u) vs r t) ∨ ∃ e, v = .stuck e := by
  cases elem <;> cases packed
  · rcases rep with ⟨vs,eq,sp⟩ | why
    · exact .inl ⟨vs,none,(show v = packList vs from eq).symm ▸ Chunk.Layout.plain vs,fun _ => ⟨eq,rfl⟩,sp⟩
    · exact .inr why
  all_goals
    rcases rep with ⟨vs,r,shape,sp⟩ | why
    · exact .inl ⟨vs,r,shape,(fun h => nomatch h),sp⟩
    · exact .inr why

theorem Plain.rep {c : Refinement.Context} {elem : MethodResult} {packed : Bool}
    {v : Value} {s : Store} {t : Spec.Term} {vs : List Value} {r : Option Value}
    (plain : Plain (chunked elem packed) v vs r) (shape : Chunk.Layout v vs r)
    (sp : ∀ s, ArrayOps.Spine c.model (fun x u => (BRec.itemRep c elem).holds (x,s) u) vs r t) :
    ((listType elem packed).rep c).holds (v,s) t := by
  cases elem <;> cases packed
  · obtain ⟨eq,rfl⟩ := plain rfl
    exact .inl ⟨vs,eq,sp⟩
  all_goals exact .inl ⟨vs,r,shape,sp⟩

theorem pushItem {env : Decls} {p : Program} {Γ : List Slot}
    {xs : Array Value} {ρ : Locals} {t : Spec.Term} {elem : MethodResult} {v : Value} {s : Store}
    (slots : Slots (contextAt env p) p Γ xs ρ) (cl : Closed t)
    (item : (BRec.itemRep (contextAt env p) elem).holds (v,s) t) :
    Slots (contextAt env p) p (elem.slot :: Γ) (xs.push v) (ρ.push t cl) :=
  slots.pushParameter cl (BRec.plainItem _) (BRec.toSlot (fun _ _ _ => rfl) item)

def Kind.type : Kind → ScalarType
  | .nat => .nat
  | .list _ elem packed => listType elem packed

def Kind.index : Kind → Nat
  | .nat => 1
  | .list .. => 2

def Kind.scheme : Kind → BRec.Scheme
  | .nat => BRec.natural
  | .list .. => BRec.list

def Kind.param (ρ : Locals) : Kind → Spec.Term
  | .nat => .stuck
  | .list α _ _ => ρ.read α

def Kind.names : Kind → Array Name
  | .nat => #[``Nat.zero,``Nat.succ]
  | .list .. => #[``List.nil,``List.cons]

def Kind.ind : Kind → Name
  | .nat => ``Nat
  | .list .. => ``List

def Kind.args (Γ : List Slot) : Kind → List Slot
  | .nat => .value .nat :: .ignored :: Γ
  | .list _ elem packed => .value (listType elem packed) :: elem.slot :: .ignored :: Γ

def moves (k : Kind) (Γ : List Slot) := #[(Γ.length,(k.args Γ).length-1)]

variable {env : Decls} {p : Program} {Γ : List Slot} {xs : Array Value}
  {ρ : Locals} {k : Kind} {go : Pattern} {m f a b step : Expr} {out : ScalarType}
  {id d : Nat} {s : Store} {x y : Code} {t u : Spec.Term}

def task (k : Kind) (go : Pattern) (m f : Expr) (ρ : Locals) (root : Bool) (t : Spec.Term) :=
  BRec.task (if root then k.scheme.root else BRec.child go)
    (ρ.read m) (ρ.read f) t (k.param ρ)

theorem observe {c : Refinement.Context} {op : EvalM Value}
    (h : Observes c t u) (run : Realizes (Remember p (out.rep c)) s op u) :
    Realizes (Remember p (out.rep c)) s op t := by
  intro live
  have result := run live
  exact ⟨ScalarType.observes result.1 h,result.2⟩

theorem ignoreMajor (slots : Slots (contextAt env p) p Γ xs ρ) (v : Value) {h : Spec.Term}
    (closed : Closed h) (s : Store) :
    Slots (contextAt env p) p (.ignored :: Γ) (xs.push v) (ρ.push h closed) :=
  slots.pushParameter (slot := .ignored) (s := s) closed rfl True.intro

theorem baseArm {v : Value} {h : Spec.Term}
    (limit : EnoughBytes (contextAt env p)) (slots : Slots (contextAt env p) p Γ xs ρ)
    (base : NatCode (contextAt env p) p (.ignored :: Γ) x a out)
    (cl : Closed h) (obs : Observes (context env) t ((ρ.push h cl).read a))
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (out.rep (contextAt env p))) s (eval p d (xs.push v) x) t :=
  observe (c := contextAt env p) obs (base.sound limit (ignoreMajor slots v cl s) d s valid)

end Lean.Kernel.VM.Core.History
