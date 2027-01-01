/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Basic

/-!
This module contains basic infrastructure for mapping predicates over all locations in `Code`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

mutual

/-- `P` holds at `c` and at every code inside of `c`. -/
def Code.All (P : Code .impure → Prop) : Code .impure → Prop
  | .let d k => P (.let d k) ∧ Code.All P k
  | .jp ⟨j, bn, ps, t, b⟩ k => P (.jp ⟨j, bn, ps, t, b⟩ k) ∧ Code.All P b ∧ Code.All P k
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ => P (.cases ⟨tn, rt, d, ⟨alts⟩⟩) ∧ Alts.All P alts
  | .oset x i a k h => P (.oset x i a k h) ∧ Code.All P k
  | .uset x i y k h => P (.uset x i y k h) ∧ Code.All P k
  | .sset x i o y t k h => P (.sset x i o y t k h) ∧ Code.All P k
  | .setTag x i k h => P (.setTag x i k h) ∧ Code.All P k
  | .inc x n c p k h => P (.inc x n c p k h) ∧ Code.All P k
  | .dec x n c p o k h => P (.dec x n c p o k h) ∧ Code.All P k
  | .del x k h => P (.del x k h) ∧ Code.All P k
  | .letValues ps f as k h => P (.letValues ps f as k h) ∧ Code.All P k
  | .jmp j as => P (.jmp j as)
  | .return x => P (.return x)
  | .returnValues as h => P (.returnValues as h)
  | .unreach t => P (.unreach t)
  | .fun d k h => P (.fun d k h)

/-- `Code.All P` holds at the code of every alternative. -/
def Alts.All (P : Code .impure → Prop) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.All P k ∧ Alts.All P alts

end

/-- `Code.All P` holds at the body of `decl`, if it has one. -/
def Decl.All (P : Code .impure → Prop) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.All P c
  | .extern .. => True

section
variable {P Q : Code .impure → Prop}

@[simp, grind =]
theorem Code.all_let (d : LetDecl .impure) (k : Code .impure)
    : Code.All P (.let d k) ↔ P (.let d k) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.All P (.jp decl k) ↔ P (.jp decl k) ∧ Code.All P decl.value ∧ Code.All P k := by
  cases decl; simp [Code.All, FunDecl.value]

@[simp, grind =]
theorem Code.all_oset (x : FVarId) (i : Nat) (a : Arg .impure) (k : Code .impure) (h)
    : Code.All P (.oset x i a k h) ↔ P (.oset x i a k h) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_uset (x : FVarId) (i : Nat) (y : FVarId) (k : Code .impure) (h)
    : Code.All P (.uset x i y k h) ↔ P (.uset x i y k h) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_sset (x : FVarId) (i o : Nat) (y : FVarId) (t : Expr) (k : Code .impure) (h)
    : Code.All P (.sset x i o y t k h) ↔ P (.sset x i o y t k h) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_setTag (x : FVarId) (i : Nat) (k : Code .impure) (h)
    : Code.All P (.setTag x i k h) ↔ P (.setTag x i k h) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_inc (x : FVarId) (n : Nat) (c p : Bool) (k : Code .impure) (h)
    : Code.All P (.inc x n c p k h) ↔ P (.inc x n c p k h) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_dec (x : FVarId) (n : Nat) (c p : Bool) (o : Option Nat) (k : Code .impure) (h)
    : Code.All P (.dec x n c p o k h) ↔ P (.dec x n c p o k h) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_del (x : FVarId) (k : Code .impure) (h)
    : Code.All P (.del x k h) ↔ P (.del x k h) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_letValues
    (ps : Array (Param .impure)) (f : Name) (as : Array (Arg .impure)) (k : Code .impure) (h)
    : Code.All P (.letValues ps f as k h) ↔ P (.letValues ps f as k h) ∧ Code.All P k := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_jmp (j : FVarId) (as : Array (Arg .impure))
    : Code.All P (.jmp j as) ↔ P (.jmp j as) := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_return (x : FVarId) : Code.All P (.return x) ↔ P (.return x) := by simp [Code.All]

@[simp, grind =]
theorem Code.all_returnValues (as : Array (Arg .impure)) (h)
    : Code.All P (.returnValues as h) ↔ P (.returnValues as h) := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_unreach (t : Expr) : Code.All P (.unreach t) ↔ P (.unreach t) := by simp [Code.All]

@[simp, grind =]
theorem Alts.all_nil : Alts.All P [] ↔ True := by simp [Alts.All]

@[simp, grind =]
theorem Alts.all_cons (a : Alt .impure) (alts : List (Alt .impure))
    : Alts.All P (a :: alts) ↔ Code.All P a.getCode ∧ Alts.All P alts := by
  cases a <;> simp [Alts.All, Alt.getCode]

theorem Alts.all_iff {alts : List (Alt .impure)}
    : Alts.All P alts ↔ ∀ a ∈ alts, Code.All P a.getCode := by
  induction alts <;> simp_all

@[simp]
theorem Alts.all_append {as bs : List (Alt .impure)}
    : Alts.All P (as ++ bs) ↔ Alts.All P as ∧ Alts.All P bs := by
  simp only [Alts.all_iff, List.mem_append]
  exact ⟨
    fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)
  ⟩

theorem Code.all_cases_mk (tn : Name) (rt : Expr) (d : FVarId) (alts : List (Alt .impure))
    : Code.All P (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
      ↔ P (.cases ⟨tn, rt, d, ⟨alts⟩⟩) ∧ Alts.All P alts := by
  simp [Code.All]

@[simp, grind =]
theorem Code.all_cases (cs : Cases .impure)
    : Code.All P (.cases cs) ↔ P (.cases cs) ∧ ∀ a ∈ cs.alts, Code.All P a.getCode := by
  obtain ⟨tn, rt, d, ⟨alts⟩⟩ := cs
  simp [Code.all_cases_mk, Alts.all_iff, Cases.alts]

theorem Code.All.root {c : Code .impure} (h : Code.All P c) : P c := by
  cases c with
  | cases cs => exact ((Code.all_cases cs).1 h).1
  | jp decl k => exact ((Code.all_jp decl k).1 h).1
  | jmp | «return» | returnValues | unreach | «fun» => simpa [Code.All] using h
  | _ => exact (by simpa [Code.All] using h : _ ∧ _).1

theorem Decl.all_iff {decl : Decl .impure}
    : Decl.All P decl ↔ ∀ c, decl.value = .code c → Code.All P c := by
  unfold Decl.All
  split <;> simp_all

theorem Decl.All.code
    {decl : Decl .impure} (h : Decl.All P decl) {c : Code .impure} (hc : decl.value = .code c)
    : Code.All P c :=
  Decl.all_iff.1 h c hc

mutual

theorem Code.All.mp
    : ∀ {c : Code .impure}, Code.All (fun s => P s → Q s) c → Code.All P c → Code.All Q c
  | .let _ _, h, hp
  | .oset .., h, hp
  | .uset .., h, hp
  | .sset .., h, hp
  | .setTag .., h, hp
  | .inc .., h, hp
  | .dec .., h, hp
  | .del .., h, hp
  | .letValues .., h, hp =>
    ⟨h.1 hp.1, Code.All.mp h.2 hp.2⟩
  | .jp ⟨_, _, _, _, _⟩ _, h, hp =>
    ⟨h.1 hp.1, Code.All.mp h.2.1 hp.2.1, Code.All.mp h.2.2 hp.2.2⟩
  | .cases ⟨_, _, _, ⟨_⟩⟩, h, hp =>
    ⟨h.1 hp.1, Alts.All.mp h.2 hp.2⟩
  | .jmp .., h, hp
  | .return _, h, hp
  | .returnValues .., h, hp
  | .unreach _, h, hp
  | .fun .., h, hp =>
    h hp

theorem Alts.All.mp
    : ∀ {alts : List (Alt .impure)},
      Alts.All (fun s => P s → Q s) alts → Alts.All P alts → Alts.All Q alts
  | [], _, _ => trivial
  | .ctorAlt .. :: _, h, hp
  | .default _ :: _, h, hp
  | .alt .. :: _, h, hp =>
    ⟨Code.All.mp h.1 hp.1, Alts.All.mp h.2 hp.2⟩

end

mutual

theorem Code.all_of_forall (h : ∀ c, P c) : ∀ c : Code .impure, Code.All P c
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    ⟨h _, Code.all_of_forall h k⟩
  | .jp ⟨_, _, _, _, b⟩ k => ⟨h _, Code.all_of_forall h b, Code.all_of_forall h k⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => ⟨h _, Alts.all_of_forall h alts⟩
  | .jmp .. | .return _ | .returnValues .. | .unreach _ | .fun .. => h _

theorem Alts.all_of_forall (h : ∀ c, P c) : ∀ alts : List (Alt .impure), Alts.All P alts
  | [] => trivial
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    ⟨Code.all_of_forall h k, Alts.all_of_forall h alts⟩

end

theorem Code.All.mono (h : ∀ c, P c → Q c) {c : Code .impure} : Code.All P c → Code.All Q c :=
  Code.All.mp (Code.all_of_forall h c)

theorem Alts.All.mono (h : ∀ c, P c → Q c) {alts : List (Alt .impure)}
    : Alts.All P alts → Alts.All Q alts :=
  Alts.All.mp (Alts.all_of_forall h alts)

theorem Decl.All.mp
    {decl : Decl .impure} (h : Decl.All (fun s => P s → Q s) decl) (hp : Decl.All P decl)
    : Decl.All Q decl := by
  unfold Decl.All at *
  split <;> simp_all
  exact Code.All.mp h hp

theorem Decl.All.mono (h : ∀ c, P c → Q c) {decl : Decl .impure} (hp : Decl.All P decl)
    : Decl.All Q decl :=
  Decl.all_iff.2 fun _ hc => (hp.code hc).mono h

theorem Code.all_and {c : Code .impure}
    : Code.All (fun s => P s ∧ Q s) c ↔ Code.All P c ∧ Code.All Q c := ⟨
  fun h => ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩,
  fun h => Code.All.mp (h.1.mono fun _ hp hq => ⟨hp, hq⟩) h.2
⟩

theorem Alts.all_and {alts : List (Alt .impure)}
    : Alts.All (fun s => P s ∧ Q s) alts ↔ Alts.All P alts ∧ Alts.All Q alts := ⟨
  fun h => ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩,
  fun h => Alts.All.mp (h.1.mono fun _ hp hq => ⟨hp, hq⟩) h.2
⟩

theorem Decl.all_and {decl : Decl .impure}
    : Decl.All (fun s => P s ∧ Q s) decl ↔ Decl.All P decl ∧ Decl.All Q decl := ⟨
  fun h => ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩,
  fun h => Decl.All.mp (h.1.mono fun _ hp hq => ⟨hp, hq⟩) h.2
⟩

theorem Decl.All.mapCode
    {decl : Decl .impure} {f : Code .impure → Code .impure}
    (hf : ∀ c, decl.value = .code c → Code.All P c → Code.All Q (f c)) (h : Decl.All P decl)
    : Decl.All Q { decl with value := decl.value.mapCode f } := by
  unfold Decl.All at *
  cases hv : decl.value with
  | extern e => simp [DeclValue.mapCode]
  | code c => rw [hv] at h; simpa [DeclValue.mapCode] using hf c hv h

theorem Decl.All.of_value
    {decl decl' : Decl .impure}
    (hv : ∀ c', decl'.value = .code c' → ∃ c, decl.value = .code c ∧ (Code.All P c → Code.All Q c'))
    (h : Decl.All P decl)
    : Decl.All Q decl' :=
  Decl.all_iff.2 fun c' hc' =>
    have ⟨_, hc, himp⟩ := hv c' hc'
    himp (h.code hc)

theorem Decl.all_of_code {decl : Decl .impure} {c : Code .impure} (hc : decl.value = .code c)
    : Decl.All P decl ↔ Code.All P c := by
  simp [Decl.All, hc]

theorem Decl.all_of_extern {decl : Decl .impure} {e : ExternAttrData} (he : decl.value = .extern e)
    : Decl.All P decl := by
  simp [Decl.All, he]

end

def Alt.info? : Alt .impure → Option CtorInfo
  | .ctorAlt info _ _ => some info
  | _ => none

/-- The first instruction of code, without the code that follows it. -/
inductive Head where
  | let (decl : LetDecl .impure)
  | jp (fvarId : FVarId) (binderName : Name) (params : Array (Param .impure)) (type : Expr)
  | jmp (fvarId : FVarId) (args : Array (Arg .impure))
  | cases (typeName : Name) (resultType : Expr) (discr : FVarId) (ctors : List (Option CtorInfo))
  | return (fvarId : FVarId)
  | unreach (type : Expr)
  | oset (fvarId : FVarId) (i : Nat) (y : Arg .impure)
  | uset (fvarId : FVarId) (i : Nat) (y : FVarId)
  | sset (fvarId : FVarId) (i offset : Nat) (y : FVarId) (ty : Expr)
  | setTag (fvarId : FVarId) (cidx : Nat)
  | inc (fvarId : FVarId) (n : Nat) (check persistent : Bool)
  | dec (fvarId : FVarId) (n : Nat) (check persistent : Bool) (objs? : Option Nat)
  | del (fvarId : FVarId)
  | letValues (results : Array (Param .impure)) (fn : Name) (args : Array (Arg .impure))
  | returnValues (args : Array (Arg .impure))
  | fun

def Code.head : Code .impure → Head
  | .let d _ => .let d
  | .jp decl _ => .jp decl.fvarId decl.binderName decl.params decl.type
  | .jmp j as => .jmp j as
  | .cases cs => .cases cs.typeName cs.resultType cs.discr (cs.alts.toList.map Alt.info?)
  | .return x => .return x
  | .unreach t => .unreach t
  | .oset x i a _ _ => .oset x i a
  | .uset x i y _ _ => .uset x i y
  | .sset x i o y t _ _ => .sset x i o y t
  | .setTag x i _ _ => .setTag x i
  | .inc x n c p _ _ => .inc x n c p
  | .dec x n c p o _ _ => .dec x n c p o
  | .del x _ _ => .del x
  | .letValues ps f as _ _ => .letValues ps f as
  | .returnValues as _ => .returnValues as
  | .fun .. => .fun

/-- The condition `H` on the first instruction, as a condition on code. -/
def Head.lift (H : Head → Prop) (c : Code .impure) : Prop := H (Code.head c)

/-- `H` holds of the first instruction of `c` and of every code inside of `c`. -/
abbrev Code.AllH (H : Head → Prop) : Code .impure → Prop := Code.All (Head.lift H)

abbrev Decl.AllH (H : Head → Prop) : Decl .impure → Prop := Decl.All (Head.lift H)

section
variable {H : Head → Prop}

@[simp, grind =]
theorem Head.lift_let (d : LetDecl .impure) (k : Code .impure)
    : Head.lift H (.let d k) ↔ H (.let d) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_jp (decl : FunDecl .impure) (k : Code .impure)
    : Head.lift H (.jp decl k) ↔ H (.jp decl.fvarId decl.binderName decl.params decl.type) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_jmp (j : FVarId) (as : Array (Arg .impure))
    : Head.lift H (.jmp j as) ↔ H (.jmp j as) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_cases (cs : Cases .impure)
    : Head.lift H (.cases cs)
      ↔ H (.cases cs.typeName cs.resultType cs.discr (cs.alts.toList.map Alt.info?)) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_return (x : FVarId) : Head.lift H (.return x) ↔ H (.return x) := Iff.rfl

@[simp, grind =]
theorem Head.lift_unreach (t : Expr) : Head.lift H (.unreach t) ↔ H (.unreach t) := Iff.rfl

@[simp, grind =]
theorem Head.lift_oset (x : FVarId) (i : Nat) (a : Arg .impure) (k : Code .impure) (h)
    : Head.lift H (.oset x i a k h) ↔ H (.oset x i a) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_uset (x : FVarId) (i : Nat) (y : FVarId) (k : Code .impure) (h)
    : Head.lift H (.uset x i y k h) ↔ H (.uset x i y) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_sset (x : FVarId) (i o : Nat) (y : FVarId) (t : Expr) (k : Code .impure) (h)
    : Head.lift H (.sset x i o y t k h) ↔ H (.sset x i o y t) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_setTag (x : FVarId) (i : Nat) (k : Code .impure) (h)
    : Head.lift H (.setTag x i k h) ↔ H (.setTag x i) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_inc (x : FVarId) (n : Nat) (c p : Bool) (k : Code .impure) (h)
    : Head.lift H (.inc x n c p k h) ↔ H (.inc x n c p) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_dec (x : FVarId) (n : Nat) (c p : Bool) (o : Option Nat) (k : Code .impure) (h)
    : Head.lift H (.dec x n c p o k h) ↔ H (.dec x n c p o) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_del (x : FVarId) (k : Code .impure) (h) : Head.lift H (.del x k h) ↔ H (.del x) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_letValues
    (ps : Array (Param .impure)) (f : Name) (as : Array (Arg .impure)) (k : Code .impure) (h)
    : Head.lift H (.letValues ps f as k h) ↔ H (.letValues ps f as) :=
  Iff.rfl

@[simp, grind =]
theorem Head.lift_returnValues (as : Array (Arg .impure)) (h)
    : Head.lift H (.returnValues as h) ↔ H (.returnValues as) :=
  Iff.rfl

theorem Code.AllH.mono {H' : Head → Prop} (h : ∀ i, H i → H' i) {c : Code .impure}
    : Code.AllH H c → Code.AllH H' c :=
  Code.All.mono fun _ => h _

theorem Decl.AllH.mono {H' : Head → Prop} (h : ∀ i, H i → H' i) {decl : Decl .impure}
    : Decl.AllH H decl → Decl.AllH H' decl :=
  Decl.All.mono fun _ => h _

theorem Alt.info?_eq_some {a : Alt .impure} {info : CtorInfo}
    : Alt.info? a = some info ↔ ∃ k h, a = .ctorAlt info k h := by
  cases a <;> simp [Alt.info?]

end

end Lean.Compiler.LCNF.Sem
