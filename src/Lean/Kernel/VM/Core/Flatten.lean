/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ListCopy
import all Lean.Kernel.VM.Refinement.ListSlice
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Compile List.flatten using one reversed accumulator. List.flatMap unfolds to List.map and List.flatten. -/

namespace Lean.Kernel.VM.Core.Flatten
open Lean Derive Refinement
open Soundness (Closed slots slots_closed fill fill_closed run_ok LoopSpec tailPattern tailPattern_eq)
open ArrayOps (Spine)

-- Charge both the outer list and the total output. Repeated rows may share their storage.
def row : Nat → Value → List Value → Option (Nat × List Value)
  | 0, _, _ => none
  | k+1, v, acc =>
    match v.consView with
    | .ctor ``List.nil _ _ => some (k+1, acc)
    | .ctor ``List.cons _ xs => row k xs[1]! (xs[0]!::acc)
    | _ => none

def rows : Nat → Nat → Value → List Value → Value
  | 0, _, _, _ => .stuck ``List.flatten
  | k+1, left, vs, acc =>
    match vs.consView with
    | .ctor ``List.nil _ _ => Selector.finish acc (.ctor ``List.nil 0 #[])
    | .ctor ``List.cons _ xs =>
      match row left xs[0]! acc with
      | some (remaining,more) => rows k remaining xs[1]! more
      | none => .stuck ``List.flatten
    | _ => .stuck ``List.flatten

def flatten (v : Value) := rows (maxItems+1) (maxItems+1) v []

variable {c : Refinement.Context} {a t : Spec.Term} {v : Value}
  {xs : List Value} {r : Option Value} {ty item : ScalarType} {p q : Pattern}

theorem row_eq (shape : Chunk.Layout v xs r) (acc : List Value) (n : Nat)
    {k : Nat} {more : List Value} (h : row n v acc = some (k,more)) :
    r = none ∧ more = xs.reverse ++ acc := by
  induction n generalizing v xs r acc with
  | zero => contradiction
  | succ n ih =>
    cases shape with
    | blocked why => contradiction
    | nil =>
      change some (_,acc) = some (k,more) at h
      cases h
      exact ⟨rfl,rfl⟩
    | cons hd tl =>
      rw [row,hd] at h
      obtain ⟨eq,rfl⟩ := ih tl _ h
      exact ⟨eq,by simp⟩

theorem correct {store : Store} (spec : LoopSpec c.model .flatten p)
    (append : Loop.detect? c.env c.limit ``List.append 1 = some .append)
    (input : ∀ {w s u}, (item.rep c).holds (w,s) u → (ChunkRep (ty.rep c)).holds (w,s) u)
    (ca : Closed a) (ct : Closed t) (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (item.rep c).holds (x,store) z) xs r t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.ctor ``List.nil []))
    (cons : Derive.run c.env c.limit [Loop.consInput] q =
      some (.apply ``List.append 1 [.hole 2, .hole 5, tailPattern .flatten p]))
    (fresh : ∀ x y, fill (slots a a a a t x y) q = fill (slots a a a a t) q)
    (fuel left : Nat) (acc : List Value) :
    (∃ zs, rows fuel left v acc = packList (acc.reverse ++ zs) ∧ ∀ s,
      Spine c.model (fun x z => (ty.rep c).holds (x,s) z) zs none (fill (slots a a a a t) q)) ∨
    ∃ reason, rows fuel left v acc = .stuck reason := by
  have cs : Closed .stuck := fun _ _ => rfl
  induction fuel generalizing t v xs r q left acc with
  | zero => exact .inr ⟨_,rfl⟩
  | succ n ih =>
    cases layout with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      refine .inl ⟨[],?_,fun s => ?_⟩
      · change Selector.finish acc _ = _
        simp [Selector.finish,packList,List.foldr_reverse]
      cases sp with
      | nil g =>
        refine .nil (run_ok (slots_closed ca ca ca ca ct cs cs) ?_ nil ⟨0,fun _ _ => rfl⟩)
        intro i hi
        obtain rfl := List.mem_singleton.mp hi
        exact ⟨_,g,fun _ => rfl⟩
    | @cons x xs v tail r hd suffix =>
      have step : rows (n+1) left v acc = (match row left x acc with
        | some (remaining,more) => rows n remaining tail more
        | none => Value.stuck ``List.flatten) := by rw [rows,hd]; rfl
      rw [step]
      cases h : row left x acc with
      | none => exact .inr ⟨_,rfl⟩
      | some pair =>
        obtain ⟨k,more⟩ := pair
        cases sp with
        | @cons _ _ _ _ u w hv hu hw hg rest =>
          obtain ⟨ys,rest',shape,items⟩ := Chunk.expose (input hv)
          obtain ⟨rfl,rfl⟩ := row_eq shape acc left h
          rcases ih hw suffix rest spec.nil spec.cons (fun _ _ => spec.fresh ..) k
              (ys.reverse ++ acc) with ⟨zs,eq,out⟩|stuck
          · refine .inl ⟨ys ++ zs,by simpa using eq,fun s => ?_⟩
            rw [← fresh u w]
            have ending := fill_closed (slots_closed ca ca ca ca hw cs cs) spec.closed
            obtain ⟨_,_,spec',nil',cons',_⟩ := Soundness.detect_ok (ctx := c.model) append
            have combined := Spine.append spec' ca hu ending (items s) (out s)
              (by intro _ h; contradiction) nil' cons' (fun _ _ => rfl)
            refine combined.lift ?_
            intro result hr
            refine run_ok (slots_closed ca ca ca ca ct hu hw) ?_ cons ?_
            · intro i hi
              obtain rfl := List.mem_singleton.mp hi
              exact ⟨_,hg,fun _ => rfl⟩
            · rw [Soundness.job]
              simp only [List.map_cons,List.map_nil,tailPattern_eq spec]
              exact (Returns.of_gives (c := c) (t := .app (.app (.app (.const ``List.append 1) a)
                u) (fill (slots a a a a w) p)) hr).unapp.unapp.unapp.gives
          · exact .inr stuck


theorem code {prog : Program} {Γ : List Slot} {i : Nat} {x : Code} {e α : Expr} {u : Level}
    (law : Loop.detect? c.env c.limit ``List.flatten 1 = some .flatten)
    (append : Loop.detect? c.env c.limit ``List.append 1 = some .append)
    (bound : i < prog.decls.size) (impl : Implements prog.decls[i]!.op (.unary flatten))
    (input : ∀ {w s u}, (item.rep c).holds (w,s) u → (ChunkRep (ty.rep c)).holds (w,s) u)
    (src : NatCode c prog Γ x e (.chunk item)) :
    NatCode c prog Γ (.call i #[x]) (.app (.app (.const ``List.flatten [u]) α) e) (.list ty) := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d st valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .chunk item) h (src.ready limit bindings)) ?_
  intro v store hv
  obtain ⟨xs,r,layout,sp⟩ := Chunk.expose hv
  obtain ⟨_,_,spec,nil,cons,_⟩ := Soundness.detect_ok (ctx := c.model) law
  have result := correct spec append input (ρ.read_closed α) (ρ.read_closed e) layout (sp store)
    nil cons (fun _ _ => rfl) (maxItems+1) (maxItems+1) []
  unfold unaryResult
  split
  · exact .inr ⟨_,rfl⟩
  · exact result

def lower {env : Decls} (checks : ListChecks env) (next fallback : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.const ``List.flatMap us) α) β) f) xs => do
    -- Give the callback the element layout obtained from the input list.
    let some ⟨d,h⟩ := definition? env ``List.flatMap us.length | fallback Γ _ ds
    let some x := instantiate d.value [α,β,f,xs] | fallback Γ _ ds
    let out ← next Γ x.expr ds
    return out.expand fun ρ =>
      (h.unfold.applyMany ([α,β,f,xs].map ρ.read)).trans (x.valid ρ)
  | .app (.app (.const ``List.flatten [u]) α) xs => do
    let x ← next Γ xs ds
    let general := fun _ : Unit => x.bindLast fallback (.app (.const ``List.flatten [u]) α)
    let some ⟨item,input⟩ := x.list? | general ()
    let some ⟨ty,view⟩ := listView item | general ()
    let .isTrue hf := checks.flatten.get | general ()
    if let .isTrue ha := checks.append.get then
      let decl : Decl := ⟨``List.flatten,1,1,0,.prim (.unary flatten),false⟩
      return .scalar (x.decls.push decl) (.call x.decls.size #[x.code]) (.list ty)
        (x.grows.trans (.push decl)) fun p fields keep => by
          obtain ⟨lt,atIndex⟩ := keep.last
          exact code (c := contextAt env p) hf ha lt ⟨_,_,by rw [atIndex]⟩ view
            (input p fields ((Extends.push decl).trans keep))
    else general ()
  | _ => fallback Γ _ ds

end Lean.Kernel.VM.Core.Flatten
