/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.FamilySource
import all Lean.Kernel.VM.Core.FamilyPath
import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.TreeRun
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.TreeRules
import all Lean.Kernel.VM.Refinement.Family
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Enter a recursive minor only when its result is requested. The second
entry follows a path through earlier histories with no intermediate calls. -/

namespace Lean.Kernel.VM.Core.Tree.Wide
open Lean Refinement Derive
open Soundness (Closed fill)

def body (q : Plan) (Γ : List Slot) (rows : FamilyRows) (arms : List Code) :=
  Code.cases q.ind (.var Γ.length) (rows.map Prod.fst).toArray arms.toArray

def history (out : MethodResult) (row : List (Option Nat)) (uniform : Bool) : Slot :=
  if row.contains none then
    let shape := BelowShape.children (row.count none)
    .treeBelow out shape (if uniform then shape else .unknown) []
  else .ignored

-- Checking a child's history needs the constructor but not the recursive result.
@[inline] def probe (q : Plan) (rows : FamilyRows) : Nat → Code :=
  let names := (rows.map Prod.fst).toArray
  let arms := Array.replicate rows.length (Code.lit (.natVal 0))
  fun i => .cases q.ind (.var i) names arms

def init (test : Nat → Code) (Γ : List Slot) (id : Nat) (stop : Code) (row : List (Option Nat)) :=
  if row.contains none then
    let pos := Γ.length+1+row.length
    Code.lam 1 (follow test Γ.length id (id+1) stop (Γ.length+1) (children row) pos (pos+1))
  else Code.erased

def search (q : Plan) (Γ : List Slot) (rows : FamilyRows) (id : Nat) (stop : Code) :=
  let test := probe q rows
  body q Γ rows (rows.map fun (_,row) =>
    follow test Γ.length id (id+1) stop (Γ.length+2) (children row) (Γ.length+1)
      (Γ.length+2+row.length))

structure Compiled (env : Decls) (p : Program) (Γ : List Slot) (f : Expr)
    (q : Plan) (go : Pattern) (rows : FamilyRows) (ps : FieldTypes)
    (out : MethodResult) (stop : Code) (id tag : Nat) (name : Name)
    (row : List (Option Nat)) (code : Code) : Prop where
  valid : ∃ ts hist index,
    Family.fields (.family rows ps) ps row = some ts ∧ Cases.count ts = row.length ∧
    Rule (context env) q go name row (Cases.count ts) hist index ∧
    (code = stop ∨ ∃ b uniform, code = .letE (init (probe q rows) Γ id stop row) b ∧
      Branch env p Γ f name tag ts (history out row uniform) b out (q.branch index))

variable {env : Decls} {p : Program} {Γ : List Slot} {xs : Array Value}
  {out : MethodResult} {f : Expr} {id : Nat} {ρ : Locals} {t : Spec.Term}
  {q : Plan} {go : Pattern} {rows : FamilyRows} {ps : FieldTypes}
  {arms : List Code} {stop : Code}

theorem run {x : Value} {idx : List Spec.Term}
    (view : HasFields p) (limit : EnoughBytes (contextAt env p))
    (slots : Slots (contextAt env p) p Γ xs ρ)
    (link : Link env p Γ id (id+1) (body q Γ rows arms) (search q Γ rows id stop) stop)
    (z : Inputs q) (args : z.args = q.parameters.map ρ.read) (minor : z.minor = ρ.read f)
    (root : Root (context env) q go)
    (table : ∀ {i name row}, rows[i]? = some (name,row) →
      ∃ b, arms[i]? = some b ∧ Compiled env p Γ f q go rows ps out stop id i name row b)
    (ci : q.ValidIndices idx) (ct : Closed t)
    (item : FamilyValue (contextAt env p) rows (ps.reps (contextAt env p)) x t) :
    Ready env p xs x out (body q Γ rows arms) (z.invoke idx t) := by
  let code := body q Γ rows arms
  let seek := search q Γ rows id stop
  let Result := fun v u => Closed u → ∀ i, q.ValidIndices i →
    Complete env p xs out code seek (probe q rows) v (previous go z i u)
  suffices Result x t from fun d s ok => ((this ct idx ci).first d s ok).expand (root.start z idx t ci ct)
  refine Family.fold (P := Result) item ?_ ?_
  · intro why t _ _ _
    constructor
    · intro d s valid
      apply slot (v := .stuck why) view _ (by simp) valid
        (fun _ _ _ => .inr ⟨_,rfl⟩)
      simp [← slots.size]
    · intro ys pos idx d s valid
      exact slot (out := .data .nat) view idx (by simp) valid (fun _ _ _ => .inr ⟨_,rfl⟩)
    · intro mode bs d s valid
      apply slot (v := .stuck why) view _ (by simp) valid
        (fun _ _ _ => .inr ⟨_,rfl⟩)
      rw [← slots.size,getElem!_def,Array.getElem?_push_lt (by simp),Array.getElem_push_eq]
  intro i name row vs ds t get ret fields ih ct ix cix
  obtain ⟨a,atArm,⟨ts,hist,index,shape,count,rule,result⟩⟩ := table get
  have cells := (Family.fields_iff {state := p.state,left := 0}
    (self := .family rows ps) rfl shape).mp fields
  obtain ⟨nv,nd,cl⟩ := Accumulator.sizes cells
  have len := nd.trans (reps_length ..)
  have size := (nv.trans (reps_length ..)).trans count
  let σ := z.assign ix t ds
  have hc := closed z cix ct cl
  obtain ⟨ca,ch,ctor,cm,pair⟩ := observe z args root rule cix ct cl len ret
  obtain ⟨_,lookup,parent⟩ := link.pair
  let v := Value.ctor name i vs.toArray
  have avail (ys : Array Value) (base : Nat) (eq : ys.size = base) :
      Available env p xs out code seek (probe q rows) q go σ (ys ++ vs.toArray) base q.first (children row) := by
    intro j hj
    obtain ⟨lt,atRow⟩ := rule.valid j hj
    have jv : j < vs.length := by omega
    have jd : j < ds.length := by omega
    have child := ih j atRow (List.getElem?_eq_getElem jv) (List.getElem?_eq_getElem jd)
      (cl ds[j] (List.getElem_mem jd))
    refine ⟨vs[j],?_,?_⟩
    · rw [Array.getElem?_append_right (by omega),eq,Nat.add_sub_cancel_left]
      simp [jv]
    · rw [fixed_fill z root.fresh ix t ds,show σ (q.first+j) = ds[j] from z.field ix t jd]
      exact child
  constructor
  · intro d s valid
    refine slot (v := v) view (by simp [← slots.size,v]) (by simp [v]) valid ?_
    intro k w ok
    refine .inl ⟨⟨name,i,ts⟩,vs.toArray,.direct rfl,by simp [get],?_⟩
    have atCode : arms.toArray[i]! = a := by simp [getElem!_def,atArm]
    simp only [slotRep,atCode]
    rcases result with blocked | ⟨b,uniform,eq,rhs⟩
    · rw [blocked]; exact unavailable link.blocked ok
    rw [eq]
    refine branch (hist := fill σ hist) limit slots rhs ok cells ?_ (by unfold history; split <;> rfl) ?_
    · intro us _ _
      rw [← minor]
      refine ⟨_,ca,ch,ctor,?_⟩
      have red := Reduces.proj (c := context env) (i := 0) pair lookup parent
        (List.getElem?_eq_getElem (by simp))
      exact fun _ ret => red.applyMany us ret
    intro l u after
    cases l with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ l =>
      unfold history init
      split
      case isFalse =>
        rw [eval.eq_def]
        apply Realizes.tick
        exact fun _ => ⟨True.intro,after⟩
      rw [eval.eq_def]
      apply Realizes.tick
      intro _
      refine ⟨?_,after⟩
      intro mode path d s valid
      refine Realizes.applySaturated (xs := #[treePath mode path]) (by simp) ?_
      intro d
      have all := (avail (xs.push v) (Γ.length+1) (by simp [slots.size])).more
        (List.Subset.refl _) #[treePath mode path]
      refine following (bs := path) (pos := Γ.length+1+row.length) (next := Γ.length+1+row.length+1)
        view slots.size link ⟨v,_,Array.append_assoc⟩
        (by simp [-List.push_append_toArray,slots.size,size,Nat.add_assoc]) ?_ hc rule.packed all (d+1) s valid
      rw [getElem!_def,Array.getElem?_append_right (by simp [-List.push_append_toArray,slots.size,size])]
      simp [-List.push_append_toArray,slots.size,size]
  · intro ys pos idx d s valid
    refine slot (out := .data .nat) view idx (by simp) valid ?_
    intro k w after
    refine .inl ⟨⟨name,i,ts⟩,vs.toArray,.direct rfl,by simp [get],?_⟩
    have present : HistoryPair (contextAt env p) (previous go z ix t) := by
      exact ⟨_,_,fun x n => by simp only [Spec.subst,cm x n,ca x n,ch x n],ch,pair⟩
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    simp only [slotRep,getElem!_def,Array.getElem?_replicate,ite_eq_left lt]
    exact checked present k w after
  · intro mode path d s valid
    refine slot (v := v) view
      (by rw [← slots.size,getElem!_def,Array.getElem?_push_lt (by simp),Array.getElem_push_eq])
      (by simp [v]) valid ?_
    intro k w after
    refine .inl ⟨⟨name,i,ts⟩,vs.toArray,.direct rfl,by simp [get],?_⟩
    simp only [slotRep]
    simp [-List.push_append_toArray,getElem!_def,get]
    have red : Reduces (contextAt env p) (.proj ``PProd 1 (previous go z ix t)) (fill σ hist) :=
      .proj pair lookup parent rfl
    refine Realizes.expand ?_ (red.treeQuery mode path)
    refine following (bs := path) (ys := (xs.push v).push (treePath mode path) ++ vs.toArray)
      (pos := Γ.length+1) (next := Γ.length+2+row.length) view slots.size link
      ⟨v,#[treePath mode path] ++ vs.toArray,?_⟩ (by simp [-List.push_append_toArray,slots.size,size])
      ?_ hc rule.packed
      (avail ((xs.push v).push (treePath mode path)) (Γ.length+2) (by simp [slots.size])) k w after
    · rw [Array.push_eq_append (as := xs.push v),Array.append_assoc]
    · simp [← slots.size]

end Lean.Kernel.VM.Core.Tree.Wide
