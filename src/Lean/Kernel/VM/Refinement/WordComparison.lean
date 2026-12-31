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
import all Lean.Kernel.VM.Refinement.ArrayRead
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.WrapperCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Natural
import all Lean.Kernel.VM.Refinement.Partial
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Word

/-! Validate the projection of both operands before a word comparison. -/

namespace Lean.Kernel.VM.Refinement.Unsigned
open Lean Derive Natural
open Soundness (Closed Gives fill run_ok holds slots)

def compareHead (a b : Pattern) : Relation → Head
  | .eq | .aliasEq => .op ``Nat.beq [a,b]
  | .lt => .op ``Nat.ble [.app (.const ``Nat.succ 0) a,b]
  | .le => .op ``Nat.ble [a,b]

structure Condition (c : Context) (layers : List Wrapper.Layer) (r : Relation) (field : Pattern) where
  a : Pattern
  b : Pattern
  head : Derive.run c.env c.limit [] field = some (compareHead a b r)
  left : readLayers c layers 0 a
  right : readLayers c layers 1 b

def condition (c : Context) (layers : List Wrapper.Layer) (r : Relation) (field : Pattern) :
    Option (Condition c layers r field) := do
  let some (.op _ [x,b]) := Derive.run c.env c.limit [] field | none
  let a ← match r, x with
    | .lt, .app (.const ``Nat.succ 0) a => some a
    | .lt, _ => none
    | _, x => some x
  if ok : Derive.run c.env c.limit [] field = some (compareHead a b r) ∧
      readLayers c layers 0 a ∧ readLayers c layers 1 b then
    return ⟨a,b,ok.1,ok.2.1,ok.2.2⟩
  else none

structure Comparison (c : Context) (layers : List Wrapper.Layer) (r : Relation) (pat : Pattern) where
  field : Pattern
  proof : Pattern
  view : Derive.run c.env c.limit [] pat = some (.ctor ``Decidable.intro [field,proof])
  closed : field.bounded 0 ∧ proof.bounded 0
  test : Condition c layers r field

def comparison (c : Context) (layers : List Wrapper.Layer) (r : Relation) (pat : Pattern) :
    Option (Comparison c layers r pat) := do
  match view : Derive.run c.env c.limit [] pat with
  | some (.ctor ``Decidable.intro [field,proof]) =>
    if ok : field.bounded 0 ∧ proof.bounded 0 then
      return ⟨_,_,view,ok,← condition c layers r field⟩
    else none
  | _ => none

variable {c : Context} {σ : Nat → Spec.Term} {w : Width} {pat : Pattern} {r : Relation}

theorem cmpRet {a b : Pattern} {x y : Nat} (op : Derive.run c.env c.limit [] pat = some (compareHead a b r))
    (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i)) (small : Scalar.bounded x)
    (hx : Returns c (fill σ a) [] (.nat x)) (hy : Returns c (fill σ b) [] (.nat y)) :
    Returns c (fill σ pat) [] (boolHead (r.answer x y)) := by
  apply Returns.of_gives
  refine run_ok cl (by simp [holds]) op ?_
  have ret := r.ret limit small hx hy
  cases r <;> exact ret.unapp.unapp.gives

theorem compareSound {layers : List Wrapper.Layer} {s₁ s₂ : Store} {v u : Value}
    (ok : Comparison c layers r pat) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (hv : (Wrapper.stack layers (NatRep c)).holds (v,s₁) (σ 0))
    (hu : (Wrapper.stack layers (NatRep c)).holds (u,s₂) (σ 1)) :
    (Integer.decision.rep c).holds (binaryResult r.compare v u, s₂) (fill σ pat) := by
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨r,rfl⟩ := dead
    exact Integer.decision.stuck _ _ _ _
  by_cases dead' : ∃ r, u = .stuck r
  · obtain ⟨r,rfl⟩ := dead'
    cases v <;> exact Integer.decision.stuck _ _ _ _
  obtain ⟨x, rfl, fx, hx⟩ := projectLayers ok.test.left cl hv (fun r hr => dead ⟨r, hr⟩)
  obtain ⟨y, rfl, _, hy⟩ := projectLayers ok.test.right cl hu (fun r hr => dead' ⟨r, hr⟩)
  have obj : Returns c (fill σ pat) [] (.ctor ``Decidable.intro [fill σ ok.field,fill σ ok.proof]) :=
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) ok.view ⟨0,fun _ _ => rfl⟩)
  refine .inl ⟨#[.bool (r.answer x y),.erased], ?_, _, obj, ?_⟩
  · change Value.dec (r.answer x y) = _
    cases r.answer x y <;> rfl
  · exact .cons (Soundness.fill_closed cl ok.closed.1)
      (fun _ => .inl ⟨_,rfl,cmpRet ok.test.head limit cl fx hx hy⟩)
      (.cons (Soundness.fill_closed cl ok.closed.2) (fun _ => .inl rfl) .nil)

open Wrapper

def fields (l : Layer) : Case :=
  [⟨.call 0 [],l.ctor,[.hole 2]⟩, ⟨.call 1 [],l.ctor,[.hole 3]⟩]

def branch (l : Layer) (a b : Pattern) (eq : Bool) : Case :=
  ⟨.op ``Nat.beq [a,b],boolName eq,[]⟩ :: fields l

def operands : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | _ => .stuck

def checkBranch (c : Context) (l : Layer) (a b pat : Pattern) (eq : Bool) :=
  let cs := branch l a b eq
  match Derive.run c.env c.limit cs pat with
  | some (.ctor ``Decidable.intro [v,pf]) =>
    v.bounded 0 && pf.bounded 0 && decide (Derive.run c.env c.limit cs v =
      some (Head.ctor (boolName eq) []))
  | _ => false

theorem eqSound {l : Layer} {ls : List Layer} {a b : Pattern} {s₁ s₂ : Store} {v u : Value}
    (unary : l.single) (free : pat.replace operands = pat)
    (left : readLayers c ls 2 a) (right : readLayers c ls 3 b)
    (checked : ∀ eq, checkBranch c l a b pat eq) (cl : ∀ i, Closed (σ i))
    (hv : (stack (l :: ls) (NatRep c)).holds (v,s₁) (σ 0))
    (hu : (stack (l :: ls) (NatRep c)).holds (u,s₂) (σ 1)) :
    (Integer.decision.rep c).holds (binaryResult Relation.eq.compare v u, s₂) (fill σ pat) := by
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨r,rfl⟩ := dead
    exact Integer.decision.stuck _ _ _ _
  by_cases dead' : ∃ r, u = .stuck r
  · obtain ⟨r,rfl⟩ := dead'
    cases v <;> exact Integer.decision.stuck _ _ _ _
  obtain ⟨x,fs,hx,fx,vx⟩ := hv.resolve_right dead
  obtain ⟨y,gs,hy,fy,uy⟩ := hu.resolve_right dead'
  obtain ⟨cx,rfl⟩ := fx.single unary
  obtain ⟨cy,rfl⟩ := fy.single unary
  let τ := slots (σ 0) (σ 1) x y (σ 0) (σ 0) (σ 0)
  have hc : ∀ i, Closed (τ i) := Soundness.slots_closed (cl _) (cl _) cx cy (cl _) (cl _) (cl _)
  have changeσ : fill σ pat = fill τ pat := by
    rw [← free, Soundness.fill_replace, Soundness.fill_replace]
    congr 1
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [changeσ]
  obtain ⟨m,rfl,_,fm⟩ := projectLayers left hc vx (fun e he => dead ⟨e,he⟩)
  obtain ⟨n,rfl,_,fn⟩ := projectLayers right hc uy (fun e he => dead' ⟨e,he⟩)
  have facts : holds c.model τ (branch l a b (m == n)) := by
    intro z hz
    simp only [branch, fields, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · have h : Returns c (bin ``Nat.beq (fill τ a) (fill τ b)) [] (boolHead (m == n)) :=
        .binary (op := fun x y => Spec.bool (x == y)) rfl fm fn rfl
      exact ⟨_,h.unapp.unapp.gives,fun _ => rfl⟩
    · exact ⟨_,hx.gives,fun _ => rfl⟩
    · exact ⟨_,hy.gives,fun _ => rfl⟩
  specialize checked (m == n)
  simp only [checkBranch] at checked
  split at checked <;> try contradiction
  rename_i field pf view
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  have obj : Returns c (fill τ pat) [] (.ctor ``Decidable.intro [fill τ field,fill τ pf]) :=
    .of_gives (run_ok hc facts view ⟨0,fun _ _ => rfl⟩)
  have val : Returns c (fill τ field) [] (boolHead (m == n)) :=
    .of_gives (run_ok hc facts checked.2 ⟨0,fun _ _ => rfl⟩)
  refine .inl ⟨#[.bool (m == n),.erased], ?_, _, obj, ?_⟩
  · change Value.dec (m == n) = _
    cases (m == n) <;> rfl
  · exact .cons (Soundness.fill_closed hc checked.1.1) (fun _ => .inl ⟨_,rfl,val⟩)
      (.cons (Soundness.fill_closed hc checked.1.2) (fun _ => .inl rfl) .nil)

def ValidComparison (c : Context) (ls : List Layer) (r : Relation) (pat : Pattern) : Prop :=
  ∀ {σ : Nat → Spec.Term} {s₁ s₂ : Store} {v u : Value}, EnoughBytes c → (∀ i, Closed (σ i)) →
    (stack ls (NatRep c)).holds (v,s₁) (σ 0) → (stack ls (NatRep c)).holds (u,s₂) (σ 1) →
    (Integer.decision.rep c).holds (binaryResult r.compare v u, s₂) (fill σ pat)

def wordComparisonAt (c : Context) (ls : List Layer) (r : Relation) (pat : Pattern) :
    Option (PLift (∀ program, ValidComparison { c with program := program } ls r pat)) :=
  if let some ok := comparison c ls r pat then
    some ⟨fun _ {_ _ _ _ _} limit cl vx uy => compareSound (layers := ls) (r := r)
      ⟨_,_,ok.view,ok.closed,⟨_,_,ok.test.head,ok.test.left,ok.test.right⟩⟩ limit cl vx uy⟩
  else match ls, r with
  | l :: rest, .eq => do
    let some (.test _ [a,b]) := Derive.run c.env c.limit (fields l) pat | none
    if ok : l.single ∧ pat.replace operands = pat ∧ readLayers c rest 2 a ∧
        readLayers c rest 3 b ∧ checkBranch c l a b pat true ∧ checkBranch c l a b pat false then
      return ⟨fun _ {_ _ _ _ _} _ cl vx uy => eqSound ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
        (by intro eq; cases eq; exact ok.2.2.2.2.2; exact ok.2.2.2.2.1) cl vx uy⟩
    else none
  | _, _ => none

def wordComparison (c : Context) (ls : List Layer) (r : Relation) (pat : Pattern) :
    Option (PLift (ValidComparison c ls r pat)) := do
  let ⟨h⟩ ← wordComparisonAt c ls r pat
  return ⟨h c.program⟩

theorem codeRelation {p : Program} {Γ : List Slot} {i : Nat}
    {x y : Code} {e a b : Expr} (shape : InstanceOf e a b pat) (ok : ValidComparison c w.layers r pat)
    (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (.binary r.compare))
    (lhs : NatCode c p Γ x a w.ty) (rhs : NatCode c p Γ y b w.ty) :
    NatCode c p Γ (.call i #[x,y]) e Integer.decision := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := w.ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := w.ty) h (rhs.ready limit bindings)) ?_
  intro v u s₁ s₂ hv hu
  obtain ⟨σ, cl, hx, hy, he⟩ := shape ρ
  rw [← hx] at hv
  rw [← hy] at hu
  rw [he]
  rw [Width.rep] at hv hu
  exact ok limit cl hv hu

theorem codeWrapped {layers : List Wrapper.Layer} {p : Program} {Γ : List Slot} {i : Nat}
    {x y : Code} {args : Array Code} {e a b : Expr} (shape : InstanceOf e a b pat) (ok : Comparison c layers r pat)
    (link : PairLink p i r.compare x y args)
    (lhs : NatCode c p Γ x a (Wrapper.scalarStack layers .nat)) (rhs : NatCode c p Γ y b (Wrapper.scalarStack layers .nat)) :
    NatCode c p Γ (.call i args) e Integer.decision := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.pair valid link
    (fun _ h => Realizes.demandOfEval (ty := (Wrapper.scalarStack layers .nat)) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := (Wrapper.scalarStack layers .nat)) h (rhs.ready limit bindings)) ?_
  intro v u s₁ s₂ hv hu
  obtain ⟨σ, cl, hx, hy, he⟩ := shape ρ
  rw [← hx] at hv
  rw [← hy] at hu
  rw [he]
  rw [Wrapper.stack_rep] at hv hu
  exact compareSound ok limit cl hv hu

def predicate (r : Relation) (x y : Value) : Value :=
  match x, y with
  | .nat x, .nat y => .bool (r.answer x y)
  | _, _ => .stuck `expectedNat

def predicate? (n : Name) : Option {r : Relation //
    builtin? n = some (.ternary 6 (fun _ => predicate r))} :=
  match n with
  | ``BitVec.ult => some ⟨.lt,rfl⟩
  | ``BitVec.ule => some ⟨.le,rfl⟩
  | _ => none

theorem codePredicate {p : Program} {Γ : List Slot} {i : Nat}
    {x y : Code} {args : Array Code} {e a b : Expr} (shape : InstanceOf e a b pat)
    (ok : Condition c [Wrapper.bv, Wrapper.fin] r pat)
    (link : PairLink p i (predicate r) x y args)
    (lhs : NatCode c p Γ x a Word.ty) (rhs : NatCode c p Γ y b Word.ty) :
    NatCode c p Γ (.call i args) e .bool := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.pair valid link
    (fun _ h => Realizes.demandOfEval (ty := Word.ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := Word.ty) h (rhs.ready limit bindings)) ?_
  intro v u s₁ s₂ hv hu
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨r,rfl⟩ := dead
    exact ScalarType.bool.stuck _ _ _ _
  by_cases dead' : ∃ r, u = .stuck r
  · obtain ⟨r,rfl⟩ := dead'
    cases v <;> exact ScalarType.bool.stuck _ _ _ _
  obtain ⟨σ, cl, hx, hy, he⟩ := shape ρ
  rw [← hx] at hv
  rw [← hy] at hu
  obtain ⟨i,rfl,small,left⟩ := projectLayers ok.left cl hv (fun r hr => dead ⟨r, hr⟩)
  obtain ⟨j,rfl,_,right⟩ := projectLayers ok.right cl hu (fun r hr => dead' ⟨r, hr⟩)
  rw [he]
  exact .inl ⟨_,rfl,cmpRet ok.head limit cl small left right⟩

def ternaryCompare? (name : Name) : Option {x : List Wrapper.Layer × Natural.Relation //
    builtin? name = some (.ternary 6 (fun _ => x.2.compare))} :=
  match name with
  | ``instDecidableEqBitVec => some ⟨([Wrapper.bv, Wrapper.fin],.eq),rfl⟩
  | ``BitVec.decEq => some ⟨([Wrapper.bv, Wrapper.fin],.eq),rfl⟩
  | ``instDecidableEqFin => some ⟨([Wrapper.fin],.eq),rfl⟩
  | ``Fin.decLt => some ⟨([Wrapper.fin],.lt),rfl⟩
  | ``Fin.decLe => some ⟨([Wrapper.fin],.le),rfl⟩
  | _ => none

def comparisonPrefix (n : Name) : Pattern :=
  .app (.app (.app (.const n 0) (.hole 2)) (.hole 0)) (.hole 1)

theorem partialComparison {p : Program} {Γ : List Slot} {i : Nat} {n : Name} {a : Expr}
    {layers : List Wrapper.Layer} (link : TernaryLink p i r.compare)
    (arity : p.decls[i]!.arity = 3) (test : Comparison c layers r (comparisonPrefix n)) :
    Callback c p Γ (.call i #[.erased]) (.app (.const n []) a)
      (.cons (Wrapper.scalarStack layers .nat) (.cons (Wrapper.scalarStack layers .nat) .nil))
      Integer.decision := by
  constructor
  intro env ρ limit slots d s valid
  refine Callback.capture (ret := Integer.decision) link.1 (by rw [arity]; simp)
    (by obtain ⟨_,_,h⟩ := link.2; rw [h]; rfl) (Nat.succ_ne_zero 1) ?_
  apply Arguments.erased (s := debit s) c valid .empty
  intro _ valid strict
  refine .nil ⟨rfl,valid,?_⟩
  rintro ⟨ws⟩ us fields s' good k
  change RecordFields c [_,_] ws us at fields
  cases fields with
  | @cons _ x _ t _ _ ct lhs rest =>
    cases rest with
    | @cons _ y _ u _ _ cu rhs rest =>
      cases rest
      refine Realizes.callSaturated (xs := #[.erased,x,y]) link.1 arity (by simp) ?_
      intro _
      have hx := lhs s'
      have hy := rhs s'
      have strict := (strict.push (ScalarType.notThunk hx)).push (ScalarType.notThunk hy)
      refine Realizes.invokePrim (ty := Integer.decision) link.1 link.2 strict ?_ good
      rw [Wrapper.stack_rep] at hx hy
      have closed := Soundness.slots_closed ct cu (ρ.read_closed a) ct cu ct cu
      have answer := compareSound test limit closed hx hy
      change (Integer.decision.rep c).holds (r.compare x y,s') (fill (Soundness.slots t u (ρ.read a) t u t u) (comparisonPrefix n))
      unfold binaryResult at answer
      split at answer
      · exact Integer.decision.stuck _ _ _ _
      split at answer
      · cases x <;> exact Integer.decision.stuck _ _ _ _
      exact answer

def compare? (n : Name) :
    Option {arg : Width × Relation // builtin? n = some (.binary arg.2.compare)} :=
  match n with
  | ``UInt8.decEq => some ⟨(⟨[⟨``UInt8,``UInt8.ofBitVec⟩],8⟩,.eq),rfl⟩
  | ``Int8.decEq => some ⟨(⟨[⟨``Int8,``Int8.ofUInt8⟩,⟨``UInt8,``UInt8.ofBitVec⟩],8⟩,.eq),rfl⟩
  | ``UInt16.decEq => some ⟨(⟨[⟨``UInt16,``UInt16.ofBitVec⟩],16⟩,.eq),rfl⟩
  | ``Int16.decEq => some ⟨(⟨[⟨``Int16,``Int16.ofUInt16⟩,⟨``UInt16,``UInt16.ofBitVec⟩],16⟩,.eq),rfl⟩
  | ``UInt32.decEq => some ⟨(⟨[⟨``UInt32,``UInt32.ofBitVec⟩],32⟩,.eq),rfl⟩
  | ``Int32.decEq => some ⟨(⟨[⟨``Int32,``Int32.ofUInt32⟩,⟨``UInt32,``UInt32.ofBitVec⟩],32⟩,.eq),rfl⟩
  | ``UInt64.decEq => some ⟨(⟨[⟨``UInt64,``UInt64.ofBitVec⟩],64⟩,.eq),rfl⟩
  | ``Int64.decEq => some ⟨(⟨[⟨``Int64,``Int64.ofUInt64⟩,⟨``UInt64,``UInt64.ofBitVec⟩],64⟩,.eq),rfl⟩
  | ``UInt8.decLe => some ⟨(⟨[⟨``UInt8,``UInt8.ofBitVec⟩],8⟩,.le),rfl⟩
  | ``UInt16.decLe => some ⟨(⟨[⟨``UInt16,``UInt16.ofBitVec⟩],16⟩,.le),rfl⟩
  | ``UInt32.decLe => some ⟨(⟨[⟨``UInt32,``UInt32.ofBitVec⟩],32⟩,.le),rfl⟩
  | ``UInt64.decLe => some ⟨(⟨[⟨``UInt64,``UInt64.ofBitVec⟩],64⟩,.le),rfl⟩
  | ``UInt8.decLt => some ⟨(⟨[⟨``UInt8,``UInt8.ofBitVec⟩],8⟩,.lt),rfl⟩
  | ``UInt16.decLt => some ⟨(⟨[⟨``UInt16,``UInt16.ofBitVec⟩],16⟩,.lt),rfl⟩
  | ``UInt32.decLt => some ⟨(⟨[⟨``UInt32,``UInt32.ofBitVec⟩],32⟩,.lt),rfl⟩
  | ``UInt64.decLt => some ⟨(⟨[⟨``UInt64,``UInt64.ofBitVec⟩],64⟩,.lt),rfl⟩
  | _ => none

end Lean.Kernel.VM.Refinement.Unsigned
