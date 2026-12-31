/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Refinement.ListRules
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Boolean
import all Lean.Kernel.VM.Refinement.CharacterCode
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.WordComparison
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs

/-! Resolve equality dictionaries at compile time. Check the method body before using a scalar comparison. -/

namespace Lean.Kernel.VM.Core.ListRule
open Lean Derive Refinement ListComparison
open Soundness (Closed slots slots_closed fill run_ok)

variable {c : Refinement.Context} {env : Decls} {ty : ScalarType}
  {α inst : Expr} {cmp : Binary}

def test (i : Expr) : Pattern :=
  .app (.app (.app (.app (.const ``BEq.beq 1) (.hole 2)) (raw [] 0 i)) (.hole 0)) (.hole 1)

theorem test_eq (closed : Inline.closedAt 0 inst) (ρ : Locals) (l r : Spec.Term) :
    fill (slots l r (ρ.read α) .stuck .stuck) (test inst) =
      applied ``BEq.beq (ρ.read α) (ρ.read inst) l r := by
  simp only [test,fill,Soundness.fill_raw]
  rw [Inline.readAt closed _ ρ.subst 0]
  rfl

theorem test_closed (ρ : Locals) (α : Expr) {l r : Spec.Term} (cl : Closed l) (cr : Closed r) :
    ∀ i, Closed (slots l r (ρ.read α) .stuck .stuck .stuck .stuck .stuck i) := by
  have cs : Closed .stuck := fun _ _ => rfl
  exact slots_closed cl cr (ρ.read_closed α) cs cs cs cs

def eqBool : Binary
  | .ctor _ i _, .ctor _ j _ => .bool (i == j)
  | _, _ => .stuck ``BEq.beq

theorem bool_ok (closed : Inline.closedAt 0 inst)
    (ok : validateBinary c (test inst) eqBool) (ρ : Locals) :
    Compares c .bool eqBool (ρ.read α) (ρ.read inst) := by
  intro x y l r s cl cr hx hy
  rw [← test_eq closed]
  rcases hx with ⟨a, ex, ha⟩ | ⟨e, ex⟩
  · change x = .bool a at ex
    subst x
    rcases hy with ⟨b, ey, hb⟩ | ⟨e, ey⟩
    · change y = .bool b at ey
      subst y
      have h := List.all_eq_true.mp ok a (by cases a <;> simp)
      exact validateResult_sound (List.all_eq_true.mp h b (by cases b <;> simp))
        (test_closed ρ α cl cr) (satisfies_two ha hb) s
    · change y = .stuck e at ey
      subst y
      cases a <;> exact .inr ⟨_,rfl⟩
  · change x = .stuck e at ex
    subst x
    exact .inr ⟨_,rfl⟩

def eqNat : Binary
  | .nat x,.nat y => .bool (x == y)
  | _,_ => .stuck ``BEq.beq

theorem nat_ok (closed : Inline.closedAt 0 inst)
    (ok : Derive.run c.env c.limit [] (test inst) = some (.op ``Nat.beq [.hole 0,.hole 1]))
    (ρ : Locals) (limit : EnoughBytes c) :
    Compares c .nat eqNat (ρ.read α) (ρ.read inst) := by
  intro x y l r s cl cr hx hy
  rw [← test_eq closed]
  rcases hx with ⟨a, ex, small, ha⟩ | ⟨e, ex⟩
  · change x = .nat a at ex
    subst x
    rcases hy with ⟨b, ey, _, hb⟩ | ⟨e, ey⟩
    · change y = .nat b at ey
      subst y
      exact .inl ⟨_,rfl,Unsigned.cmpRet (a := .hole 0) (b := .hole 1) (r := .eq)
        ok limit (test_closed ρ α cl cr) small ha hb⟩
    · change y = .stuck e at ey
      subst y
      exact .inr ⟨_,rfl⟩
  · change x = .stuck e at ex
    subst x
    exact .inr ⟨_,rfl⟩

def char : Value → Value
  | .ctor ``Char.mk 0 xs => xs[0]!
  | _ => .stuck ``Char

def charLayers : List Wrapper.Layer :=
  [⟨``Char,``Char.mk⟩,⟨``UInt32,``UInt32.ofBitVec⟩,Wrapper.bv,Wrapper.fin]

theorem char_ok {v : Value} {s : Store} {t : Spec.Term} (h : (Character.ty.rep c).holds (v,s) t) :
    (Wrapper.stack charLayers (NatRep c)).holds (char v,s) t := by
  rcases h with ⟨vs,eq,us,ret,fields⟩ | ⟨why,eq⟩
  · change v = .ctor ``Char.mk 0 vs at eq
    subst v
    generalize hvs : vs.toList = xs at fields
    have ve : vs = xs.toArray := by simp [← hvs]
    subst vs
    cases fields with
    | @cons _ x xs _ _ _ cu word rest =>
      refine .inl ⟨_,_,ret,⟨by nofun, by simp [Wrapper.Layer.single, scalarFields?]⟩,?_⟩
      rw [show char (.ctor ``Char.mk 0 (x::xs).toArray) = x by simp [char]]
      exact word s
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,rfl⟩

theorem word_ok {view : Value → Value} {ls : List Wrapper.Layer}
    (project : ∀ {x s l}, (ty.rep c).holds (x,s) l →
      (Wrapper.stack ls (NatRep c)).holds (view x,s) l)
    (closed : Inline.closedAt 0 inst) (ok : Unsigned.Condition c ls .eq (test inst))
    (ρ : Locals) (limit : EnoughBytes c) :
    Compares c ty (fun x y => eqNat (view x) (view y)) (ρ.read α) (ρ.read inst) := by
  intro x y l r s cl cr hx hy
  rw [← test_eq closed]
  dsimp only
  by_cases dead : ∃ e, view x = .stuck e
  · obtain ⟨e,h⟩ := dead
    rw [h]
    exact .inr ⟨_,rfl⟩
  by_cases dead' : ∃ e, view y = .stuck e
  · obtain ⟨e,h⟩ := dead'
    rw [h]
    cases view x <;> exact .inr ⟨_,rfl⟩
  have h := test_closed ρ α cl cr
  obtain ⟨a,ex,small,rx⟩ := Unsigned.projectLayers ok.left h (project hx) fun e eq => dead ⟨e,eq⟩
  obtain ⟨b,ey,_,ry⟩ := Unsigned.projectLayers ok.right h (project hy) fun e eq => dead' ⟨e,eq⟩
  rw [ex,ey]
  exact .inl ⟨_,rfl,Unsigned.cmpRet ok.head limit h small rx ry⟩

def layers : (ty : ScalarType) →
    Option {ls : List Wrapper.Layer // ∀ c, ty.rep c = Wrapper.stack ls (NatRep c)}
  | .nat => some ⟨[], fun _ => rfl⟩
  | .wrap w ty => do
    let ⟨ls,h⟩ ← layers ty
    return ⟨w::ls,fun c => congrArg (Wrapper.Wrapped w) (h c)⟩
  | _ => none

-- The symbolic reducer stops at List.beq when its first argument is hole 10.
def nested : Pattern :=
  .app (.app (.app (.app (.const ``BEq.beq 1) (.hole 4))
    (.app (.app (.const ``List.instBEq 1) (.hole 0)) (.hole 1))) (.hole 10)) (.hole 3)

def nestedHead : Head :=
  .apply ``List.beq 1 [.hole 0,.hole 1,.hole 10,.hole 3]

theorem nested_ok {elem : ScalarType} {β : Expr} {u : Level}
    (list : ∀ {c x s l}, (ty.rep c).holds (x,s) l → (ChunkRep (elem.rep c)).holds (x,s) l)
    (bridge : Derive.run c.env c.limit [] nested = some nestedHead)
    (ok : compareCheck false c ``List.beq)
    (ρ : Locals) (elt : Compares c elem cmp (ρ.read β) (ρ.read inst)) :
    Compares c ty (equal cmp (maxItems+1)) (ρ.read α)
      (ρ.read (.app (.app (.const ``List.instBEq [u]) β) inst)) := by
  intro x y l r s cl cr hx hy
  have eq := equal_ok ok (ρ.read_closed β) (ρ.read_closed inst) elt cl cr (list hx) (list hy) (maxItems+1)
  rcases eq with ⟨b,hb,ret⟩|stuck
  · have cs : Closed .stuck := fun _ _ => rfl
    have hc := slots_closed (ρ.read_closed β) (ρ.read_closed inst) cl cr (ρ.read_closed α) cs cs
    let σ := fun n => if n = 10 then l else slots (ρ.read β) (ρ.read inst) l r (ρ.read α) .stuck .stuck .stuck n
    have use : ∀ i, Closed (σ i) := by
      intro i
      unfold σ
      split
      · exact cl
      · exact hc i
    refine .inl ⟨b,hb,.of_gives ?_⟩
    exact run_ok (ctx := c.model) use (by simp [Soundness.holds]) bridge
      ret.unapp.unapp.unapp.unapp.gives
  · exact .inr stuck

def Comparator (env : Decls) (α inst : Expr) (ty : ScalarType) :=
  {cmp : Binary // ∀ (p : Program) (ρ : Locals), EnoughBytes (contextAt env p) →
    Compares (contextAt env p) ty cmp (ρ.read α) (ρ.read inst)}

def scalar (env : Decls) (α i : Expr) (ty : ScalarType) :
    Option (Comparator env α i ty) := do
  let c := context env
  let ⟨closed⟩ ← Inline.smallClosed? i
  match hty : ty with
  | .bool =>
    if ok : validateBinary c (test i) eqBool then
      return ⟨eqBool,fun p ρ _ => by
        subst ty
        exact bool_ok (c := contextAt env p) (α := α) closed ok ρ⟩
    else none
  | .nat =>
    if ok : Derive.run c.env c.limit [] (test i) = some (.op ``Nat.beq [.hole 0,.hole 1]) then
      return ⟨eqNat,fun p ρ limit => by
        subst ty
        exact nat_ok (c := contextAt env p) (α := α) closed ok ρ limit⟩
    else none
  | _ =>
    if h : ty = Character.ty then
      let ok ← Unsigned.condition c charLayers .eq (test i)
      return ⟨fun x y => eqNat (char x) (char y),fun p ρ limit => by
        rw [h]
        exact word_ok (c := contextAt env p) (α := α) (view := char) char_ok closed
          ⟨ok.a,ok.b,ok.head,ok.left,ok.right⟩ ρ limit⟩
    else
      let ⟨ls,eq⟩ ← layers ty
      let ok ← Unsigned.condition c ls .eq (test i)
      return ⟨eqNat,fun p ρ limit =>
        word_ok (c := contextAt env p) (ty := ty) (α := α) (view := id) (ls := ls)
          (fun h => by rw [← eq]; exact h) closed
          ⟨ok.a,ok.b,ok.head,ok.left,ok.right⟩ ρ limit⟩

def comparator (env : Decls) (α i : Expr) (ty : ScalarType) :
    Option (Comparator env α i ty) := do
    match (dependent := true) i with
    | .app (.app (.const ``List.instBEq [u]) β) inst =>
      let ⟨elem,list⟩ ← listView ty
      let ⟨cmp,h⟩ ← comparator env β inst elem
      if ok : compareCheck false (context env) ``List.beq ∧
          Derive.run (context env).env (context env).limit [] nested = some nestedHead then
        return ⟨equal cmp (maxItems+1),fun p ρ limit =>
          nested_ok (c := contextAt env p) (α := α) (u := u) list ok.2 ok.1 ρ (h p ρ limit)⟩
      else none
    | i => scalar env α i ty

end Lean.Kernel.VM.Core.ListRule
