/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Generic.Scalar
public import Lean.Compiler.LCNF.Semantics.Generic.All
public import Lean.Compiler.LCNF.Types

/-!
Basic syntactic well-formedness criteria for impure LCNF and other basic invariants of interest.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- A `cases` has pairwise distinct constructor indices and at most one default. -/
def Head.CasesWF : Head → Prop
  | .cases _ _ _ ctors =>
    (ctors.filterMap (·.map (·.cidx))).Nodup ∧ (ctors.filter (·.isNone)).length ≤ 1
  | _ => True

/-- Given `v : LetValue`, the set of free variables in `v`. -/
def LetValue.fv : LetValue .impure → FVarId → Prop
  | .lit _, _
  | .erased, _ =>
    False
  | .fvar f as, x =>
    x = f ∨ .fvar x ∈ as
  | .ctor _ as _, x
  | .fap _ as _, x
  | .pap _ as _, x =>
    .fvar x ∈ as
  | .oproj _ y _, x
  | .uproj _ y _, x
  | .sproj _ _ y _, x
  | .reset _ y _, x
  | .box _ y _, x
  | .unbox y _, x
  | .isShared y _, x =>
    x = y
  | .reuse y _ _ as _, x =>
    x = y ∨ .fvar x ∈ as
  | .proj .., _
  | .const .., _ =>
    False

mutual

/--
Given `c : Code`, the set of free variables in `c` bound outside of `c`.
This does not track join-points, refer to `Code.jfv` for those.
-/
def Code.fv : Code .impure → FVarId → Prop
  | .let decl k, x => LetValue.fv decl.value x ∨ (x ≠ decl.fvarId ∧ Code.fv k x)
  | .letValues ps _ args k _, x => .fvar x ∈ args ∨ (x ∉ ps.toList.map (·.fvarId) ∧ Code.fv k x)
  | .jp ⟨_, _, ps, _, body⟩ k, x => (x ∉ ps.toList.map (·.fvarId) ∧ Code.fv body x) ∨ Code.fv k x
  | .jmp _ as, x => .fvar x ∈ as
  | .cases ⟨_, _, d, ⟨alts⟩⟩, x => x = d ∨ Alts.fv alts x
  | .return y, x => x = y
  | .returnValues args _, x => .fvar x ∈ args
  | .unreach _, _ => False
  | .oset y _ a k _, x => x = y ∨ a = .fvar x ∨ Code.fv k x
  | .uset y _ z k _, x
  | .sset y _ _ z _ k _, x =>
    x = y ∨ x = z ∨ Code.fv k x
  | .setTag y _ k _, x
  | .inc y _ _ _ k _, x
  | .dec y _ _ _ _ k _, x
  | .del y k _, x =>
    x = y ∨ Code.fv k x
  | .fun .., _ => False

def Alts.fv : List (Alt .impure) → FVarId → Prop
  | [], _ => False
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x =>
    Code.fv k x ∨ Alts.fv alts x

end

mutual

/-- Given `c : Code` the set of join points bound outside of `c` that `c` may jump to. -/
def Code.jfv : Code .impure → FVarId → Prop
  | .let _ k, x
  | .oset _ _ _ k _, x
  | .uset _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .setTag _ _ k _, x
  | .inc _ _ _ _ k _, x
  | .dec _ _ _ _ _ k _, x
  | .del _ k _, x
  | .letValues _ _ _ k _, x =>
    Code.jfv k x
  | .jp ⟨j, _, _, _, body⟩ k, x =>
    Code.jfv body x ∨ (x ≠ j ∧ Code.jfv k x) -- TODO: this blocks recjp
  | .jmp j _, x =>
    x = j
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x =>
    Alts.jfv alts x
  | .return .., _
  | .unreach .., _
  | .fun .., _
  | .returnValues .., _ =>
    False

def Alts.jfv : List (Alt .impure) → FVarId → Prop
  | [], _ => False
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x =>
    Code.jfv k x ∨ Alts.jfv alts x

end

mutual

/--
Given `c : Code` the variables bound in `c` including `let`, join points and their parameters.
-/
def Code.binders : Code .impure → List FVarId
  | .let decl k => decl.fvarId :: Code.binders k
  | .letValues results _ _ k _ => results.toList.map (·.fvarId) ++ Code.binders k
  | .jp ⟨j, _, ps, _, body⟩ k =>
    j :: ps.toList.map (·.fvarId) ++ Code.binders body ++ Code.binders k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.binders alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.binders k
  | .jmp .. | .return .. | .unreach .. | .fun .. | .returnValues .. => []

def Alts.binders : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.binders k ++ Alts.binders alts

end

def Decl.paramIds (decl : Decl .impure) : List FVarId := decl.params.toList.map (·.fvarId)

/-- Parameters and binders of the body are pairwise distinct. -/
def Decl.UniqueBinders (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => (Decl.paramIds decl ++ Code.binders c).Nodup
  | .extern .. => (Decl.paramIds decl).Nodup

/-- The body only reads parameters and only jumps to join points it binds itself. -/
def Decl.Closed (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => (∀ x, Code.fv c x → x ∈ Decl.paramIds decl) ∧ ∀ x, ¬ Code.jfv c x
  | .extern .. => True

/-- All `cases` occurring in a declaration are well-formed. -/
abbrev Decl.CasesWF : Decl .impure → Prop := Decl.AllH Head.CasesWF

/-- Syntactic well-formedness of a single declaration. -/
structure Decl.WF (decl : Decl .impure) : Prop where
  uniqueBinders : Decl.UniqueBinders decl
  closed : Decl.Closed decl
  casesWF : Decl.CasesWF decl

/-- Well-formedness of the declarations processed together by a pass. -/
structure Decls.WF (decls : Array (Decl .impure)) : Prop where
  namesNodup : (decls.toList.map (·.name)).Nodup
  decls : ∀ decl ∈ decls, Decl.WF decl

/-- The variables of `decl`: its parameters and the binders of its body. -/
def Decl.vars (decl : Decl .impure) : List FVarId :=
  Decl.paramIds decl ++ match decl.value with
    | .code c => Code.binders c
    | .extern .. => []

/-- `ngen` does not generate any variable of `decl`. -/
def NGenFresh (ngen : NameGenerator) (decl : Decl .impure) : Prop :=
  ∀ x ∈ Decl.vars decl, ∀ i, ngen.idx ≤ i → x ≠ ⟨.num ngen.namePrefix i⟩

/-! ### `explicitBoxing` -/

mutual

/-- `c` contains a reference to a function `f`. -/
def Code.Refs : Code .impure → Name → Prop
  | .let decl k, f => (∃ args, decl.value = .fap f args ∨ decl.value = .pap f args) ∨ Code.Refs k f
  | .letValues _ f' _ k _, f => f = f' ∨ Code.Refs k f
  | .jp ⟨_, _, _, _, body⟩ k, f => Code.Refs body f ∨ Code.Refs k f
  | .cases ⟨_, _, _, ⟨alts⟩⟩, f => Alts.Refs alts f
  | .oset _ _ _ k _, f
  | .uset _ _ _ k _, f
  | .sset _ _ _ _ _ k _, f
  | .setTag _ _ k _, f
  | .inc _ _ _ _ k _, f
  | .dec _ _ _ _ _ k _, f
  | .del _ k _, f =>
    Code.Refs k f
  | .jmp .., _
  | .return .., _
  | .unreach .., _
  | .fun .., _
  | .returnValues .., _ =>
    False

def Alts.Refs : List (Alt .impure) → Name → Prop
  | [], _ => False
  | .ctorAlt _ k _ :: alts, f
  | .default k :: alts, f
  | .alt _ _ k _ :: alts, f =>
    Code.Refs k f ∨ Alts.Refs alts f

end

/-- `n` has the form of the name of a declaration that `explicitBoxing` creates. -/
def BoxingNameForm (n : Name) : Prop :=
  (∃ m, n = mkBoxedName m) ∨ ∃ m i, n = m ++ (`_boxed_const).appendIndexAfter i

/-- No declaration in `decls` is or references a _boxed or _boxed_const declaration. -/
def BoxingNamesFree (decls : Array (Decl .impure)) : Prop :=
  ∀ decl ∈ decls,
    decl.name.hasMacroScopes = false ∧ ¬ BoxingNameForm decl.name
      ∧ ∀ c, decl.value = .code c → ∀ f, Code.Refs c f → ¬ BoxingNameForm f

open ImpureType in
/--
The sets on `r` that directly follow in `c` computed as:
- the indices of the `oset`s and `uset`s
- the byte ranges `(offset, size)` of the `sset`s
-/
def Code.setsAfter (r : FVarId) : Code .impure → List Nat × List (Nat × Nat)
  | .oset x i _ k _ | .uset x i _ k _ =>
    if x = r then ((Code.setsAfter r k).1.cons i, (Code.setsAfter r k).2) else ([], [])
  | .sset x _ off _ ty k _ =>
    if x = r then (
      (Code.setsAfter r k).1,
      (Code.setsAfter r k).2.cons (off, (ScalarTy.ofExpr? ty).elim 0 (·.bytes))
    )
    else
      ([], [])
  | _ => ([], [])

/--
The sets directly following an object allocation:
- write pairwise disjoint parts of the object
- fully initialize the object

This condition allows us to conclude that an allocated or reused object has been correctly and fully
initialized.
-/
def ObjSetsCover (r : FVarId) (info : CtorInfo) (k : Code .impure) : Prop :=
  (Code.setsAfter r k).1.Nodup ∧ (∀ s < info.usize, info.size + s ∈ (Code.setsAfter r k).1)
    ∧ (Code.setsAfter r k).2.Pairwise (fun b₁ b₂ => b₁.1 + b₁.2 ≤ b₂.1 ∨ b₂.1 + b₂.2 ≤ b₁.1)
    ∧ ∀ b < info.ssize, ∃ o ∈ (Code.setsAfter r k).2, o.1 ≤ b ∧ b < o.1 + o.2

mutual

/-- Every `ctor` in `c` is properly initialized before being accessed. -/
def Code.CtorsCovered : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
        | .ctor info _ _ => ObjSetsCover decl.fvarId info k
        | _ => True)
      ∧ Code.CtorsCovered k
  | .letValues _ _ _ k _ =>
    Code.CtorsCovered k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.CtorsCovered b ∧ Code.CtorsCovered k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.CtorsCovered alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.CtorsCovered k
  | .jmp .. | .return .. | .unreach .. | .fun .. | .returnValues .. => True

def Alts.CtorsCovered : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.CtorsCovered k ∧ Alts.CtorsCovered alts

end

def Decl.CtorsCovered (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.CtorsCovered c
  | .extern .. => True

theorem ScalarTy.ofExpr?_eq_some {e : Expr} {t : ScalarTy} (h : ScalarTy.ofExpr? e = some t)
    : ∃ n, e = .const n [] := by
  unfold ScalarTy.ofExpr? at h
  split at h <;> first | exact ⟨_, rfl⟩ | simp at h

mutual

/-- Some `let` in `c` binds a value that satisfies `p`. -/
def Code.HasLet (p : LetValue .impure → Prop) : Code .impure → Prop
  | .let decl k => p decl.value ∨ Code.HasLet p k
  | .jp ⟨_, _, _, _, b⟩ k => Code.HasLet p b ∨ Code.HasLet p k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.HasLet p alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.HasLet p k
  | .jmp .. | .return .. | .unreach .. | .fun .. | .returnValues .. => False

def Alts.HasLet (p : LetValue .impure → Prop) : List (Alt .impure) → Prop
  | [] => False
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.HasLet p k ∨ Alts.HasLet p alts

end

end Lean.Compiler.LCNF.Sem
