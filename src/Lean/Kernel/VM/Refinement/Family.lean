/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Roll and unfold a finite value of a recursive inductive type. -/

namespace Lean.Kernel.VM.Refinement

namespace Family

variable {c : Context} {rows : FamilyRows} {ps fs : FieldTypes} {self : ScalarType}
  {row : List (Option Nat)} {vs : List Value} {us : List Spec.Term}

-- Copy a payload field without forgetting whether it is a value or a function.
def prepend (ts : FieldTypes) : (@& FieldTypes) → Nat → Option FieldTypes
  | .nil, _ => none
  | .cons ty _, 0 => some (.cons ty ts)
  | .method args ret _, 0 => some (.method args ret ts)
  | .saturated args ret _, 0 => some (.saturated args ret ts)
  | .cons _ ps, i+1 | .method _ _ ps, i+1 | .saturated _ _ ps, i+1 => prepend ts ps i

theorem prepend_get (ts : FieldTypes) {i : Nat} {ty : ScalarType}
    (h : ps.get? i = some ty) : prepend ts ps i = some (.cons ty ts) := by
  induction i generalizing ps with
  | zero => cases ps <;> cases h <;> rfl
  | succ i ih =>
    cases ps with
    | nil => contradiction
    | cons _ tl | method _ _ tl | saturated _ _ tl => exact ih (ps := tl) h

theorem prepend_reps (c : Context) {ts : FieldTypes} {i : Nat}
    (ok : prepend ts ps i = some fs) :
    ∃ ty, (ps.reps c)[i]? = some ty ∧ fs.reps c = ty :: ts.reps c := by
  induction i generalizing ps with
  | zero => cases ps <;> cases ok <;> exact ⟨_,rfl,rfl⟩
  | succ i ih =>
    cases ps with
    | nil => contradiction
    | cons _ tl | method _ _ tl | saturated _ _ tl => exact ih (ps := tl) ok

/-- Expand a constructor row for case analysis. -/
def fields (self : ScalarType) (ps : @& FieldTypes) : List (Option Nat) → Option FieldTypes
  | [] => some .nil
  | none :: rest => .cons self <$> fields self ps rest
  | some i :: rest => do prepend (← fields self ps rest) ps i

theorem fields_iff (s : Store) (eq : self.rep c = FamilyRep c rows (ps.reps c))
    (ok : fields self ps row = some fs) :
    FamilyFields c rows (ps.reps c) row vs us ↔ RecordFields c (fs.reps c) vs us := by
  induction row generalizing fs vs us with
  | nil =>
    cases ok
    constructor <;> intro h <;> cases h <;> exact .nil
  | cons key row ih =>
    cases key with
    | none =>
      match tail : fields self ps row with
      | none => simp [fields,tail] at ok
      | some ts =>
        obtain rfl : .cons self ts = fs := by simpa [fields,tail] using ok
        constructor
        · intro h
          cases h with
          | child cl head rest =>
            exact .cons cl (fun s => by rw [eq]; exact head) ((ih tail).mp rest)
        · intro h
          change RecordFields _ (_ :: _) _ _ at h
          cases h with
          | cons cl head rest =>
            have hz := head s
            rw [eq] at hz
            exact .child cl hz ((ih tail).mpr rest)
    | some i =>
      match tail : fields self ps row with
      | none => simp [fields,tail] at ok
      | some ts =>
        have good : prepend ts ps i = some fs := by simpa [fields,tail] using ok
        obtain ⟨_,atField,sig⟩ := prepend_reps c good
        rw [sig]
        constructor
        · intro h
          cases h with
          | field lookup cl head rest =>
            rw [atField] at lookup
            cases lookup
            exact .cons cl head ((ih tail).mp rest)
        · intro h
          change RecordFields _ (_ :: _) _ _ at h
          cases h with
          | cons cl head rest => exact .field atField cl head ((ih tail).mpr rest)

theorem roll {n : Name} {i : Nat} {s : Store} {x : Value} {t : Spec.Term}
    (eq : self.rep c = FamilyRep c rows (ps.reps c))
    (name : rows[i]? = some (n,row)) (ok : fields self ps row = some fs)
    (val : ((ScalarType.record n i fs).rep c).holds (x,s) t) :
    (self.rep c).holds (x,s) t := by
  rw [eq]
  rcases val with ⟨⟨xs⟩,rfl,terms,ret,items⟩|⟨why,rfl⟩
  · rw [List.toList_toArray] at items
    exact .ctor name ret ((fields_iff s eq ok).mpr items)
  · exact .stuck _

def Exposes (c : Context) (rows : FamilyRows) (ps : FieldTypes)
    (start : Nat) (rest : FamilyRows) (ty : ScalarType) : Prop :=
  ∀ {i n row t vs us}, rest[i]? = some (n,row) → Returns c t [] (.ctor n us) →
    FamilyFields c rows (ps.reps c) row vs us →
    ∀ s, (ty.rep c).holds (.ctor n (start+i) vs.toArray,s) t

def layer (c : Context) (rows : FamilyRows) (ps : FieldTypes) (self : ScalarType)
    (eq : self.rep c = FamilyRep c rows (ps.reps c)) :
    (start : Nat) → (rest : FamilyRows) → Option {ty : ScalarType // Exposes c rows ps start rest ty}
  | _, [] => none
  | start, (n,row) :: rest => do
    match ok : fields self ps row with
    | none => none
    | some fs =>
      let ty := ScalarType.record n start fs
      have head : Exposes c rows ps start [(n,row)] ty := by
        intro i name types t vs us get ret cells s
        cases i with
        | succ => simp at get
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at get
          obtain ⟨rfl,rfl⟩ := get
          exact .inl ⟨_,rfl,_,ret,by rw [List.toList_toArray]; exact (fields_iff s eq ok).mp cells⟩
      match (dependent := true) rest with
      | [] => return ⟨ty,head⟩
      | a :: as =>
        let ⟨other,tail⟩ ← layer c rows ps self eq (start+1) (a::as)
        return ⟨.choice ty other, by
          intro i name types t vs us get ret cells s
          cases i with
          | zero => exact .inl (head (i := 0) get ret cells s)
          | succ i =>
            have h := tail (i := i) get ret cells s
            rw [show (start+1)+i = start+(i+1) by omega] at h
            exact .inr h⟩

def expand (c : Context) (rows : FamilyRows) (ps : FieldTypes) (self : ScalarType)
    (eq : self.rep c = FamilyRep c rows (ps.reps c)) :
    Option {ty : ScalarType // ∀ {v t}, (self.rep c).holds v t → (ty.rep c).holds v t} := do
  let ⟨ty,h⟩ ← layer c rows ps self eq 0 rows
  return ⟨ty,by
    intro v t obj
    obtain ⟨v,s⟩ := v
    rw [eq] at obj
    change FamilyValue c rows _ v t at obj
    cases obj with
    | stuck => exact ty.stuck _ _ _ _
    | ctor get ret cells => simpa only [Nat.zero_add] using h get ret cells s⟩

def Children (P : Value → Spec.Term → Prop) (row : List (Option Nat)) (xs : List Value) (ds : List Spec.Term) : Prop :=
  ∀ i : Nat, row[i]? = some none → ∀ {x t}, xs[i]? = some x → ds[i]? = some t → P x t

theorem fold {x t} {P : Value → Spec.Term → Prop} (item : FamilyValue c rows (ps.reps c) x t)
    (stuck : ∀ why t, P (.stuck why) t)
    (ctor : ∀ {idx n row vs us t}, rows[idx]? = some (n,row) → Returns c t [] (.ctor n us) →
      FamilyFields c rows (ps.reps c) row vs us → Children P row vs us → P (.ctor n idx vs.toArray) t) :
    P x t := by
  induction item using FamilyValue.rec (motive_2 := fun row xs ds _ => Children P row xs ds) with
  | stuck => exact stuck _ _
  | ctor get ret cells ih => exact ctor get ret cells ih
  | nil => intro i hi; simp at hi
  | field _ _ _ _ ih =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ i => exact ih i hi
  | child _ _ _ head tail =>
    intro i hi
    cases i with
    | zero =>
      intro x t gx gt
      cases gx
      cases gt
      exact head
    | succ i => exact tail i hi

end Family
end Lean.Kernel.VM.Refinement
