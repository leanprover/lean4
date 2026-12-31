/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs

/-!
The compiler either packs an array literal into a constant or emits code
for its elements. In both cases each cell corresponds to one source element.
-/

namespace Lean.Kernel.VM.Refinement.Packed
open Lean Derive
open Soundness (Closed slots slots_closed holds run_ok)

variable {c : Context} {p : Program} {ty : ScalarType} {t e x a : Expr}
  {ρ : Locals} {v : Value} {vs : List Value} {n : Name} {u : Level}

def Cell (c : Context) (ty : ScalarType) (v : Value) (x : Expr) :=
  ∀ (ρ : Locals) (s : Store), (ty.rep c).holds (v, s) (ρ.read x)

def Spine (c : Context) (P : ValueRep c) (vs : List Value) (e : Expr) (ρ : Locals) :=
  ∀ (s : Store), ArrayOps.Spine c.model (fun x u => P.holds (x, s) u) vs none (ρ.read e)

abbrev Cells (c : Context) (ty : ScalarType) := Spine c (ty.rep c)

def checkList (c : Context) :=
  decide (Derive.run c.env c.limit [] (.app (.const ``List.nil 1) (.hole 0)) =
    some (.ctor ``List.nil [])) &&
  decide (Derive.run c.env c.limit []
    (.app (.app (.app (.const ``List.cons 1) (.hole 0)) (.hole 1)) (.hole 2)) =
    some (.ctor ``List.cons [.hole 1, .hole 2]))

def checkArray (c : Context) (n : Name) :=
  decide (Derive.run c.env c.limit [] (.app (.app (.const n 1) (.hole 0)) (.hole 1)) =
    some (.ctor ``Array.mk [.hole 1]))

theorem nil {P : ValueRep c} (ok : checkList c) :
    Spine c P [] (.app (.const ``List.nil [u]) a) ρ := by
  simp only [checkList, Bool.and_eq_true, decide_eq_true_eq] at ok
  intro s
  apply ArrayOps.Spine.nil
  exact run_ok (ctx := c.model) (c := []) (σ := fun _ => ρ.read a) (fun _ => ρ.read_closed _) (by simp [holds])
    ok.1 ⟨0,fun _ _ => rfl⟩

theorem closed (ρ : Locals) (a x t : Expr) :
    ∀ i, Closed (slots (ρ.read a) (ρ.read x) (ρ.read t) .stuck .stuck .stuck .stuck .stuck i) :=
  slots_closed (ρ.read_closed _) (ρ.read_closed _) (ρ.read_closed _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem cons {P : ValueRep c} (ok : checkList c) (head : ∀ s, P.holds (v, s) (ρ.read x))
    (rest : Spine c P vs t ρ) :
    Spine c P (v::vs) (.app (.app (.app (.const ``List.cons [u]) a) x) t) ρ := by
  simp only [checkList, Bool.and_eq_true, decide_eq_true_eq] at ok
  intro s
  refine ArrayOps.Spine.cons (head s) (ρ.read_closed _) (ρ.read_closed _) ?_ (rest s)
  exact run_ok (ctx := c.model) (c := []) (closed ρ a x t) (by simp [holds]) ok.2 ⟨0,fun _ _ => rfl⟩

theorem array {xs : Array Value} (ok : checkArray c n) (cells : Cells c ty xs.toList t ρ)
    (bound : xs.size ≤ maxItems) :
    ∀ s, ((ScalarType.array ty).rep c).holds (.array xs, s)
      (ρ.read (.app (.app (.const n [u]) a) t)) := by
  simp only [checkArray, decide_eq_true_eq] at ok
  intro s
  refine .inl ⟨xs, rfl, bound, [ρ.read t], .of_gives ?_, xs, ρ.read t, rfl, rfl, ρ.read_closed _, cells s⟩
  exact run_ok (ctx := c.model) (c := []) (closed ρ a t t) (by simp [holds]) ok ⟨0,fun _ _ => rfl⟩

theorem load {Γ i} {v : Value} {f : Array Value → Value}
    (decl : ZeroArity p i) (entry : Implements p.decls[i]!.op (.general 0 0 f))
    (result : f #[] = v) (item : Cell c ty v e) :
    NatCode c p Γ (.call i #[]) e ty := by
  refine .call fun {_ ρ} _ _ _ _ valid => Realizes.constant valid decl ?_ ty.independent
  intro k s prev
  apply Realizes.invokeGeneral decl.1 entry Strict.empty _ prev
  rw [result]
  exact item ρ s

inductive Elements {α ι : Type} (R : ι → α → Expr → Prop) (ty : ι) :
    List α → Expr → Prop where
  | nil {u : Level} {a : Expr} : Elements R ty [] (.app (.const ``List.nil [u]) a)
  | cons {u : Level} {a x t : Expr} {v : α} {vs : List α} (head : R ty v x) (rest : Elements R ty vs t) :
      Elements R ty (v::vs) (.app (.app (.app (.const ``List.cons [u]) a) x) t)

theorem Elements.values (ok : checkList c) (items : Elements (Cell c) ty vs t) :
    Cells c ty vs t ρ := by
  induction items with
  | nil => exact Packed.nil ok
  | cons head _ ih => exact Packed.cons ok (head ρ) ih

variable {Γ : List Slot} {env : Array Value} {args : Array Code} {s : Store} {xs : Array Value}

abbrev Compiled (c : Context) (p : Program) (Γ : List Slot)
    (ty : ScalarType) (x : Code) (a : Expr) := NatCode c p Γ x a ty

theorem Elements.collect {ι : Type} {ty : ι} {R : ι → Code → Expr → Prop} {slot : Slot}
    {P : ValueRep c} {inputs : List Code} {post : Array Value → Store → Prop}
    (items : Elements R ty inputs t)
    (read : ∀ {x e}, R ty x e → Parameter c p Γ x e slot)
    (capture : ∀ {v : Value} {s : Store} {u : Spec.Term}, (slot.rep c p).holds (v,s) u →
      (∀ i, v ≠ .thunk i) ∧ ∀ s, P.holds (v,s) u)
    (ok : checkList c) (limit : EnoughBytes c) (slots : Slots c p Γ env ρ)
    (valid : Produced p s.constants s.memo) (strict : Strict xs)
    (next : ∀ (vs : List Value) (u : Store), Produced p u.constants u.memo → vs.length = inputs.length →
      Spine c P vs t ρ → post ⟨xs.toList ++ vs⟩ u) :
    Arguments p env post s xs inputs := by
  induction items generalizing xs s with
  | nil =>
    apply Arguments.nil
    simpa using next [] s valid rfl (Packed.nil ok)
  | @cons _ _ x _ _ _ head _ ih =>
    refine Arguments.cons (R := Remember p (slot.rep c p)) (term := ρ.read x) ?_ ?_
    · intro s' d eq
      apply (read head).sound limit slots
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rwa [eq]
    intro v u hv
    apply ih hv.2 (strict.push (capture hv.1).1)
    intro vs w valid len cells
    simpa using next (v :: vs) w valid (by simpa) (Packed.cons ok (capture hv.1).2 cells)

theorem Elements.arguments {inputs : List Code} {post : Array Value → Store → Prop}
    (items : Elements (Compiled c p Γ) ty inputs t)
    (ok : checkList c) (limit : EnoughBytes c) (slots : Slots c p Γ env ρ)
    (valid : Produced p s.constants s.memo) (strict : Strict xs)
    (next : ∀ (vs : List Value) (u : Store), Produced p u.constants u.memo → vs.length = inputs.length →
      Cells c ty vs t ρ → post ⟨xs.toList ++ vs⟩ u) :
    Arguments p env post s xs inputs :=
  items.collect (slot := .value ty) (fun arg => ⟨rfl,arg.sound⟩)
    (fun h => ⟨ScalarType.notThunk h,ScalarType.restate h⟩) ok limit slots valid strict next

abbrev Operand (c : Context) (p : Program) (Γ : List Slot) (slot : Slot) (x : Code) (e : Expr) :=
  Parameter c p Γ x e slot

theorem methods {as : FieldTypes} {out : MethodResult} (program : c.program = some p)
    (ok : checkList c)
    (items : Elements (Operand c p Γ) (.method as out) args.toList t) :
    NatCode c p Γ (.list args) t (.methods as out) := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [bind_eq] at live ⊢
  let post (xs : Array Value) (w : Store) :=
    (Remember p ((ScalarType.methods as out).rep c)).holds (packList xs.toList, w) (ρ.read t)
  have h : Arguments p env post (debit s) #[] args.toList := by
    refine items.collect (slot := .method as out) (P := FunctionRep c (as.reps c) (out.rep c))
      (fun x => x) (fun h => ⟨h.1.1, FunctionRep.ofMethod program h⟩) ok limit slots valid Strict.empty ?_
    intro vs w prev _ cells
    exact ⟨.inl ⟨vs,none,Chunk.Layout.plain vs,cells⟩,prev⟩
  have result := Realizes.evalArgs (d := d) h live
  simp only [post, packList, Array.foldr_toList] at result
  exact result

theorem build (link : checkArray c n) (ok : checkList c)
    (items : Elements (Compiled c p Γ) ty args.toList t) (bound : args.size ≤ maxItems) :
    NatCode c p Γ (.array args) (.app (.app (.const n [u]) a) t) (.array ty) := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [bind_eq] at live ⊢
  let post (xs : Array Value) (w : Store) :=
    (Remember p ((ScalarType.array ty).rep c)).holds (.array xs, w)
      (ρ.read (.app (.app (.const n [u]) a) t))
  suffices h : Arguments p env post (debit s) #[] args.toList from Realizes.evalArgs (d := d) h live
  refine items.arguments ok limit slots valid Strict.empty ?_
  intro vs w prev len cells
  simp only [List.nil_append]
  exact ⟨Packed.array link cells (by simpa [len] using bound) _, prev⟩

theorem list (ok : checkList c) (items : Elements (Compiled c p Γ) ty args.toList t) :
    NatCode c p Γ (.list args) t (.list ty) := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [bind_eq] at live ⊢
  let post (xs : Array Value) (w : Store) :=
    (Remember p ((ScalarType.list ty).rep c)).holds (packList xs.toList, w) (ρ.read t)
  have h : Arguments p env post (debit s) #[] args.toList := by
    refine items.arguments ok limit slots valid Strict.empty ?_
    intro vs w prev _ cells
    exact ⟨.inl ⟨vs,rfl,cells⟩,prev⟩
  have result := Realizes.evalArgs (d := d) h live
  simp only [post, packList, Array.foldr_toList] at result
  exact result

theorem knownNil (ok : checkList c) :
    NatCode c p Γ (.list #[]) (.app (.const ``List.nil [u]) a) (.emptyList ty) := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [bind_eq] at live ⊢
  let post (xs : Array Value) (w : Store) :=
    (Remember p ((ScalarType.emptyList ty).rep c)).holds (packList xs.toList, w)
      (ρ.read (.app (.const ``List.nil [u]) a))
  have h : Arguments p env post (debit s) #[] [] := by
    apply Arguments.nil
    cases Packed.nil (P := ty.rep c) (u := u) (a := a) (ρ := ρ) ok s with
    | nil ret => exact ⟨.inl ⟨#[],rfl,[],.of_gives ret,.nil⟩,valid⟩
  have result := Realizes.evalArgs (args := #[]) (d := d) h live
  simp only [post, packList, Array.foldr_toList] at result
  exact result

theorem emptyList {x : Code} (h : NatCode c p Γ x t (.record ``List.nil 0 .nil)) :
    NatCode c p Γ x t (.list ty) := by
  refine NatCode.retype ?_ h
  intro ρ v value
  rcases value with ⟨vs, hv, us, ret, as⟩ | stuck
  · have eq : vs = #[] ∧ us = [] := by
      cases as with
      | nil => simp_all
    obtain ⟨rfl,rfl⟩ := eq
    exact .inl ⟨[], hv, fun _ => .nil ret.gives⟩
  · exact .inr stuck

end Lean.Kernel.VM.Refinement.Packed
