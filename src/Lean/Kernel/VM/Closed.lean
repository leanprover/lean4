/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Expr
import Init.Data.Nat.Lemmas
import Init.Omega
import Std.Data.HashMap.Basic

/-! Compare candidate entries in the compiler's table of closed expressions. -/

namespace Lean.Kernel.VM.Closed
open Lean

def literal : Literal → Literal → Bool
  | .natVal a, .natVal b => a == b
  | .strVal a, .strVal b => a == b
  | .byteArrayVal a, .byteArrayVal b => a == b
  | _, _ => false

def sameArity : List Level → List Level → Bool
  | [], [] => true
  | _::us, _::vs => sameArity us vs
  | _, _ => false

theorem sameArity_eq (us vs : List Level) : sameArity us vs = (us.length == vs.length) := by
  induction us generalizing vs <;> cases vs <;> simp [sameArity, *]
  rw [Bool.eq_iff_iff]
  simp

def raw : Expr → Expr → Bool
  | .app a b, .app c d => raw a c && raw b d
  | .lam _ _ b _, .lam _ _ d _ => raw b d
  | .letE _ _ a b _, .letE _ _ c d _ => raw a c && raw b d
  | .forallE _ a b _, .forallE _ c d _ =>
    b.hasLooseBVar 0 == d.hasLooseBVar 0 && raw a c && raw b d
  | .proj n i a, .proj m j b => n == m && i == j && raw a b
  | .mdata _ a, .mdata _ b => raw a b
  | .bvar i, .bvar j => i == j
  | .const n us, .const m vs => n == m && sameArity us vs
  | .lit a, .lit b => literal a b
  | .fvar _, .fvar _ | .mvar _, .mvar _ | .sort _, .sort _ => true
  | _, _ => false

theorem raw_refl (e : Expr) : raw e e := by
  induction e <;> simp_all [raw, sameArity_eq]
  rename_i l
  cases l <;> simp [literal]

@[inline] def withSharing (x y : @& Expr) (f : Unit → {v : Bool // raw x y = v}) : {v : Bool // raw x y = v} :=
  ⟨withPtrEq x y (fun _ => (f ()).val) (fun h => (f ()).property ▸ h ▸ raw_refl x), (f ()).property⟩

-- Shared subexpressions also occur below separately allocated application nodes.
def quickApp (x y : @& Expr) : {v : Bool // raw x y = v} :=
  match x, y with
  | .app a b, .app c d =>
    let l := withSharing a c (fun _ => quickApp a c)
    let r := fun _ : Unit => withSharing b d (fun _ => quickApp b d)
    ⟨l.val && (r ()).val, by rw [raw]; exact congr (congrArg and l.property) (r ()).property⟩
  | x, y => ⟨raw x y,rfl⟩

-- Retain every successful pair of branching nodes during one comparison.
-- The two addresses select a candidate. Both expressions are checked
-- with withPtrEq before the lookup can succeed.
structure Entry where
  left : Expr
  right : Expr
  ok : raw left right

abbrev Pairs := Std.HashMap (USize × USize) Entry

-- Pointer addresses may change the intermediate table. Squash prevents
-- it from escaping. The only observable result is the value of raw.
abbrev Checked (x y : Expr) := Squash {r : Option Pairs // raw x y = r.isSome}

@[inline] def result {x y : Expr} (seen : Pairs) (test : Bool) (eq : raw x y = test) : Checked x y :=
  if h : test then .mk ⟨some seen,eq.trans h⟩ else .mk ⟨none,by simp [eq,h]⟩

@[inline] def hit (x y : @& Expr) (seen : Pairs) (e : Entry) : Checked x y :=
  -- First establish raw x e.right, then raw x y.
  if h : withPtrEq x e.left (fun _ => raw x e.right) (fun eq => eq ▸ e.ok) then
    result seen (withPtrEq y e.right (fun _ => raw x y) (by intro eq; subst y; exact h)) rfl
  else result seen (raw x y) rfl

@[inline] def branch {a b c d : Expr} (x y : Expr)
    (first : Pairs → Checked a c) (next : Pairs → Checked b d)
    (eq : raw x y = (raw a c && raw b d)) (seen : Pairs) : Checked x y :=
  if x.approxDepth < 12 then
    let r := withSharing x y (fun _ => quickApp x y)
    result seen r.val r.property
  else withPtrAddr x (fun i => withPtrAddr y (fun j =>
    if i == j then
      result seen (withPtrEq x y (fun _ => raw x y) (by intro h; subst y; exact raw_refl x)) rfl
    else if let some e := seen[(i,j)]? then hit x y seen e
    else
      (first seen).lift fun
      | ⟨none,h⟩ => .mk ⟨none,by rw [eq,h]; rfl⟩
      | ⟨some m,h⟩ => (next m).lift fun
        | ⟨none,k⟩ => .mk ⟨none,by rw [eq,h,k]; rfl⟩
        | ⟨some t,k⟩ =>
          have ok : raw x y := by rw [eq,h,k]; rfl
          .mk ⟨some (t.insert (i,j) ⟨x,y,ok⟩),ok⟩)
    (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

noncomputable def exprNodes : Expr → Nat
  | .app a b | .letE _ _ a b _ | .forallE _ a b _ => exprNodes a + exprNodes b + 2
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => exprNodes b + 2
  | _ => 1

noncomputable def workNodes : List (Expr × Expr) → Nat
  | [] => 0
  | (x, _) :: rest => exprNodes x + workNodes rest

-- Tail-recursive explicit worklist fallback so arbitrarily deep left- or right-leaning
-- expression spines compare in constant C stack space.
def rawWork : List (Expr × Expr) → Bool
  | [] => true
  | (x, y) :: rest =>
    match x, y with
    | .app a b, .app c d | .letE _ _ a b _, .letE _ _ c d _ =>
      rawWork ((a, c) :: (b, d) :: rest)
    | .forallE _ a b _, .forallE _ c d _ =>
      if b.hasLooseBVar 0 == d.hasLooseBVar 0 then
        rawWork ((a, c) :: (b, d) :: rest)
      else false
    | .lam _ _ b _, .lam _ _ d _ | .mdata _ b, .mdata _ d =>
      rawWork ((b, d) :: rest)
    | .proj n i a, .proj m j b =>
      if n == m && i == j then rawWork ((a, b) :: rest) else false
    | .bvar i, .bvar j => (i == j) && rawWork rest
    | .const n us, .const m vs => (n == m && sameArity us vs) && rawWork rest
    | .lit a, .lit b => literal a b && rawWork rest
    | .fvar _, .fvar _ | .mvar _, .mvar _ | .sort _, .sort _ => rawWork rest
    | _, _ => false
termination_by todo => workNodes todo
decreasing_by all_goals simp_wf; simp +arith [workNodes, exprNodes]; try omega

theorem rawWork_eq_aux : (n : Nat) → (todo : List (Expr × Expr)) → workNodes todo ≤ n →
    rawWork todo = todo.all (fun p => raw p.1 p.2)
  | _, [], _ => by rw [rawWork.eq_def]; rfl
  | 0, (x, _) :: rest, hn => by
    cases x <;> simp [workNodes, exprNodes] at hn
  | n + 1, (x, y) :: rest, hn => by
    rw [rawWork.eq_def, List.all_cons]
    cases x <;> cases y <;> rw [raw.eq_def] <;> dsimp only <;> try rfl
    case bvar.bvar | const.const | lit.lit =>
      rw [rawWork_eq_aux n rest (by simp [workNodes, exprNodes] at hn; omega)]
    case fvar.fvar | mvar.mvar | sort.sort =>
      rw [Bool.true_and, rawWork_eq_aux n rest (by simp [workNodes, exprNodes] at hn; omega)]
    case app.app a b c d | letE.letE _ _ a b _ _ _ c d _ =>
      rw [rawWork_eq_aux n ((a, c) :: (b, d) :: rest) (by simp [workNodes, exprNodes] at hn ⊢; omega)]
      simp only [List.all_cons, Bool.and_assoc]
    case lam.lam _ _ b _ _ _ d _ | mdata.mdata _ b _ d =>
      rw [rawWork_eq_aux n ((b, d) :: rest) (by simp [workNodes, exprNodes] at hn ⊢; omega), List.all_cons]
    case forallE.forallE _ a b _ _ c d _ =>
      cases (b.hasLooseBVar 0 == d.hasLooseBVar 0)
      · rfl
      · rw [ite_eq_left rfl, rawWork_eq_aux n ((a, c) :: (b, d) :: rest) (by simp [workNodes, exprNodes] at hn ⊢; omega)]
        simp only [List.all_cons, Bool.true_and, Bool.and_assoc]
    case proj.proj m₁ i₁ a m₂ i₂ b =>
      cases (m₁ == m₂ && i₁ == i₂)
      · rfl
      · rw [ite_eq_left rfl, rawWork_eq_aux n ((a, b) :: rest) (by simp [workNodes, exprNodes] at hn ⊢; omega)]
        simp only [List.all_cons, Bool.true_and]

theorem rawWork_eq (todo : List (Expr × Expr)) :
    rawWork todo = todo.all (fun p => raw p.1 p.2) :=
  rawWork_eq_aux (workNodes todo) todo (Nat.le_refl _)

@[inline] def unary {a b x y : Expr} (c : Checked a b) (eq : raw x y = raw a b) : Checked x y :=
  c.lift fun r => .mk ⟨r.val,eq.trans r.property⟩

def compare (depth : Nat) (x y : Expr) (seen : Pairs) : Checked x y :=
  -- Keep the original nodes as keys. A dependent match can rebuild them.
  let ty := Checked x y
  show ty from match depth with
  | 0 =>
    result seen (rawWork [(x, y)]) (by simp [rawWork_eq])
  | depth + 1 =>
    match hx : x, hy : y with
    | .app a b, .app c d | .letE _ _ a b _, .letE _ _ c d _ =>
      branch x y (compare depth a c) (compare depth b d) (by rw [hx,hy,raw]) seen
    | .forallE _ a b _, .forallE _ c d _ =>
      if h : b.hasLooseBVar 0 == d.hasLooseBVar 0 then
        branch x y (compare depth a c) (compare depth b d) (by rw [hx,hy,raw,h,Bool.true_and]) seen
      else result seen false (by simp [hx,hy,raw,h])
    | .lam _ _ b _, .lam _ _ d _ | .mdata _ b, .mdata _ d =>
      unary (compare depth b d seen) (by rw [hx,hy,raw])
    | .proj n i a, .proj m j b =>
      if h : n == m && i == j then
        unary (compare depth a b seen) (by rw [hx,hy,raw,h,Bool.true_and])
      else result seen false (by rw [hx,hy,raw,Bool.eq_false_iff.mpr h,Bool.false_and])
    | _, _ => result seen (raw x y) rfl
termination_by structural depth

def checked (x y : @& Expr) : {v : Bool // raw x y = v} :=
  if x.approxDepth < 6 then ⟨raw x y,rfl⟩ else
  letI : Subsingleton {v : Bool // raw x y = v} :=
    ⟨fun a b => Subtype.ext (a.property.symm.trans b.property)⟩
  (compare 512 x y {}).lift fun r => ⟨r.val.isSome,r.property⟩

public def same (x y : @& Expr) : Bool :=
  (withSharing x y (fun _ => checked x y)).val

theorem same_eq (x y : Expr) : same x y = raw x y :=
  (withSharing x y (fun _ => checked x y)).property.symm

end Lean.Kernel.VM.Closed
