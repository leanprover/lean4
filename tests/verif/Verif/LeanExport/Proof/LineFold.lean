module

public import Verif.LeanExport.Spec.Schema
import all Verif.LeanExport.Spec.Schema
import Verif.LeanExport.Proof.Fields

/-!
# The line as a fold over its members

The scanner reads a line's members one at a time, remembering the index key and the payload it
has seen. `foldLine` is that reading of `Verif.LeanExport.Spec.Schema`'s line format: each member
(`memberRead`) is an index key or a payload, at most one of each is allowed (`decodeLineMember`),
and at the end the two are matched (`closeLine`). `decodeLine_obj_eq_foldLine` shows that it is the
specification's `decodeLine`, whose line kinds are objects of one or two fields
(`decodeObject_one`, `decodeObject_two`, `Verif.LeanExport.Proof.Fields`) with pairwise different keys.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-- The index key a line may carry. -/
inductive IdxKey where
  | «in»
  | il
  | ie

/-- A line's payload, before it is matched with its index key. -/
inductive FoldPayload where
  | absent
  | name (r : NameRec)
  | level (r : LevelRec)
  | expr (r : ExprRec)
  | decl (d : DeclRec)
  | header

def FoldPayload.isAbsent : FoldPayload → Bool
  | .absent => true
  | _ => false

/-- What one member of a line is: an index key with its number, or a payload. -/
def memberRead (k : String) (v : Json) : Option ((IdxKey × Nat) ⊕ FoldPayload) :=
  match k with
  | "in" => (fun n => .inl (.in, n)) <$> v.nat?
  | "il" => (fun n => .inl (.il, n)) <$> v.nat?
  | "ie" => (fun n => .inl (.ie, n)) <$> v.nat?
  | "bvar" => (fun n => .inr (.expr (.bvar n))) <$> v.nat?
  | "sort" => (fun n => .inr (.expr (.sort n))) <$> v.nat?
  | "succ" => (fun n => .inr (.level (.succ n))) <$> v.nat?
  | "param" => (fun n => .inr (.level (.param n))) <$> v.nat?
  | "max" => (fun (a, d) => .inr (.level (.max a d))) <$> v.natPair?
  | "imax" => (fun (a, d) => .inr (.level (.imax a d))) <$> v.natPair?
  | "str" => (.inr ∘ .name) <$> decodeStrName v
  | "num" => (.inr ∘ .name) <$> decodeNumName v
  | "app" => (.inr ∘ .expr) <$> decodeApp v
  | "lam" => (.inr ∘ .expr) <$> decodeLam v
  | "forallE" => (.inr ∘ .expr) <$> decodeForall v
  | "letE" => (.inr ∘ .expr) <$> decodeLet v
  | "const" => (.inr ∘ .expr) <$> decodeConst v
  | "proj" => (.inr ∘ .expr) <$> decodeProj v
  | "mdata" => (.inr ∘ .expr) <$> decodeMdata v
  | "natVal" => (fun n => .inr (.expr (.natVal n))) <$> v.natVal?
  | "strVal" => (fun s => .inr (.expr (.strVal s))) <$> v.str?
  | "byteArrayVal" => (fun b => .inr (.expr (.byteArrayVal b))) <$> v.byteArrayVal?
  | "axiom" => (.inr ∘ .decl) <$> decodeAxiom v
  | "def" => (.inr ∘ .decl) <$> decodeDef v
  | "thm" => (.inr ∘ .decl) <$> decodeThm v
  | "opaque" => (.inr ∘ .decl) <$> decodeOpaque v
  | "quot" => (.inr ∘ .decl) <$> decodeQuot v
  | "inductive" => (.inr ∘ .decl) <$> decodeInductive v
  | "meta" => (fun _ => .inr .header) <$> v.object?
  | _ => none

/-- One member of a line, read into the index key and payload seen so far. -/
def decodeLineMember (k : String) (v : Json) (idx : Option (IdxKey × Nat)) (pl : FoldPayload) :
    Option (Option (IdxKey × Nat) × FoldPayload) :=
  (memberRead k v).bind fun
    | .inl p => if idx.isSome then none else some (some p, pl)
    | .inr q => if pl.isAbsent then some (idx, q) else none

/-- A line's members, in order. -/
def decodeLineMembers : List (String × Json) → Option (IdxKey × Nat) → FoldPayload →
    Option (Option (IdxKey × Nat) × FoldPayload)
  | [], idx, pl => some (idx, pl)
  | (k, v) :: kvs, idx, pl => do
    let (idx, pl) ← decodeLineMember k v idx pl
    decodeLineMembers kvs idx pl

/-- The payload and the index key, matched. -/
def closeLine : FoldPayload → Option (IdxKey × Nat) → Option LineRec
  | .name r, some (.in, i) => some (.name i r)
  | .level r, some (.il, i) => some (.level i r)
  | .expr r, some (.ie, i) => some (.expr i r)
  | .decl d, none => some (.decl d)
  | .header, none => some .header
  | _, _ => none

/-- The record of a line's members, by the fold. -/
def foldLine (kvs : List (String × Json)) : Option LineRec :=
  (decodeLineMembers kvs none .absent).bind fun (idx, pl) => closeLine pl idx

/-! ## The payload keys by kind -/

/-- The keys a line's member may have. -/
def lineKeys : List String :=
  ["in", "il", "ie", "bvar", "sort", "succ", "param", "max", "imax", "str", "num", "app", "lam",
   "forallE", "letE", "const", "proj", "mdata", "natVal", "strVal", "byteArrayVal", "axiom", "def", "thm",
   "opaque", "quot", "inductive", "meta"]

theorem memberRead_of_not_mem {k : String} (hk : k ∉ lineKeys) (v : Json) : memberRead k v = none := by
  unfold memberRead; split <;> simp_all [lineKeys]

/-! ## The line kinds -/

theorem indexedLine_obj [Inhabited α] {ik key : String} (h : ik ≠ key) (mk : Nat → α → LineRec)
    (payload : Json → Option α) (kvs : List (String × Json)) :
    indexedLine ik mk key payload (.obj kvs) =
      match kvs with
      | [(k₁, v₁), (k₂, v₂)] =>
        if k₁ = ik ∧ k₂ = key then (v₁.nat?).bind fun i => (payload v₂).map (mk i)
        else if k₁ = key ∧ k₂ = ik then (payload v₁).bind fun r => (v₂.nat?).map (mk · r)
        else none
      | _ => none := by
  rw [indexedLine, decodeObject_two h]
  match kvs with
  | [(k₁, v₁), (k₂, v₂)] =>
    simp only [Field.of]
    by_cases h₁ : k₁ = ik ∧ k₂ = key
    · simp only [h₁, and_self, ite_true]
      cases v₁.nat? <;> cases payload v₂ <;> rfl
    · by_cases h₂ : k₁ = key ∧ k₂ = ik
      · obtain ⟨rfl, rfl⟩ := h₂
        simp only [Ne.symm h, false_and, and_self, ite_true, ite_false]
        cases v₂.nat? <;> cases payload v₁ <;> rfl
      · simp only [h₁, h₂, ite_false]
  | [] | [_] | _ :: _ :: _ :: _ => rfl

theorem declLine_obj (key : String) (payload : Json → Option DeclRec) (kvs : List (String × Json)) :
    declLine key payload (.obj kvs) =
      match kvs with
      | [(k, v)] => if k = key then .decl <$> payload v else none
      | _ => none := by
  rw [declLine, decodeObject_one]
  match kvs with
  | [(k, v)] => by_cases hk : k = key <;> simp [hk, Field.of]
  | [] | _ :: _ :: _ => rfl

theorem headerLine_obj (kvs : List (String × Json)) :
    headerLine (.obj kvs) =
      match kvs with
      | [(k, v)] => if k = "meta" then (fun _ => .header) <$> v.object? else none
      | _ => none := by
  rw [headerLine, decodeObject_one]
  match kvs with
  | [(k, v)] =>
    by_cases hk : k = "meta"
    · simp only [hk, ↓reduceIte, Field.check, Field.of]
      cases v.object? <;> rfl
    · simp only [hk, ↓reduceIte, Field.check, Field.of]
  | [] | _ :: _ :: _ => rfl

theorem memberRead_ne_absent (k : String) (v : Json) : memberRead k v ≠ some (.inr .absent) := by
  by_cases hk : k ∈ lineKeys
  · revert k
    simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp [memberRead, Function.comp_def]
  · simp [memberRead_of_not_mem hk]

theorem isAbsent_of_memberRead {k : String} {v : Json} {q : FoldPayload}
    (h : memberRead k v = some (.inr q)) : q.isAbsent = false := by
  cases q <;> first | rfl | exact absurd h (memberRead_ne_absent k v)

theorem memberRead_inl {k : String} {v : Json} {p : IdxKey × Nat}
    (h : memberRead k v = some (.inl p)) : k = "in" ∨ k = "il" ∨ k = "ie" := by
  unfold memberRead at h
  split at h <;> simp_all

theorem decodeLine_one (k : String) (v : Json) : decodeLine (.obj [(k, v)]) = foldLine [(k, v)] := by
  simp (disch := decide) only [decodeLine, nameLines, levelLines, exprLines, declLines, nameLine,
    levelLine, exprLine, headerLine_obj, declLine_obj, indexedLine_obj]
  simp only [foldLine, decodeLineMembers, decodeLineMember]
  by_cases hk : k ∈ lineKeys
  · revert k
    simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp [memberRead, closeLine, FoldPayload.isAbsent, Function.comp_def,
      Option.bind_assoc, Option.map_eq_bind]
  · rw [memberRead_of_not_mem hk]
    simp [lineKeys] at hk
    simp [hk]

theorem decodeLine_idx_first {k₁ : String} (h₁ : k₁ = "in" ∨ k₁ = "il" ∨ k₁ = "ie") (v₁ : Json)
    (k₂ : String) (v₂ : Json) :
    decodeLine (.obj [(k₁, v₁), (k₂, v₂)]) = foldLine [(k₁, v₁), (k₂, v₂)] := by
  simp (disch := decide) only [decodeLine, nameLines, levelLines, exprLines, declLines, nameLine,
    levelLine, exprLine, headerLine_obj, declLine_obj, indexedLine_obj]
  simp only [foldLine, decodeLineMembers, decodeLineMember]
  rcases h₁ with rfl | rfl | rfl <;>
  · by_cases hk : k₂ ∈ lineKeys
    · revert k₂
      simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      and_intros
      all_goals simp [memberRead, closeLine, FoldPayload.isAbsent, Function.comp_def,
        Option.bind_assoc, Option.map_eq_bind]
    · rw [memberRead_of_not_mem hk]
      simp [lineKeys] at hk
      simp [hk, memberRead, Option.map_eq_bind, Option.bind_assoc]

theorem decodeLine_idx_second (k₁ : String) (v₁ : Json) {k₂ : String}
    (h₂ : k₂ = "in" ∨ k₂ = "il" ∨ k₂ = "ie") (v₂ : Json) :
    decodeLine (.obj [(k₁, v₁), (k₂, v₂)]) = foldLine [(k₁, v₁), (k₂, v₂)] := by
  simp (disch := decide) only [decodeLine, nameLines, levelLines, exprLines, declLines, nameLine,
    levelLine, exprLine, headerLine_obj, declLine_obj, indexedLine_obj]
  simp only [foldLine, decodeLineMembers, decodeLineMember]
  rcases h₂ with rfl | rfl | rfl <;>
  · by_cases hk : k₁ ∈ lineKeys
    · revert k₁
      simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      and_intros
      all_goals simp [memberRead, closeLine, FoldPayload.isAbsent, Function.comp_def,
        Option.bind_assoc, Option.map_eq_bind]
    · rw [memberRead_of_not_mem hk]
      simp [lineKeys] at hk
      simp [hk]

/-- **The fold is the specification's line decoder.** -/
theorem decodeLine_obj_eq_foldLine (kvs : List (String × Json)) :
    decodeLine (.obj kvs) = foldLine kvs := by
  match kvs with
  | [] => rfl
  | [(k, v)] => exact decodeLine_one k v
  | [(k₁, v₁), (k₂, v₂)] =>
    by_cases h₁ : k₁ = "in" ∨ k₁ = "il" ∨ k₁ = "ie"
    · exact decodeLine_idx_first h₁ v₁ k₂ v₂
    by_cases h₂ : k₂ = "in" ∨ k₂ = "il" ∨ k₂ = "ie"
    · exact decodeLine_idx_second k₁ v₁ h₂ v₂
    have i₁ : ∀ p, memberRead k₁ v₁ ≠ some (.inl p) := fun _ h => h₁ (memberRead_inl h)
    have i₂ : ∀ p, memberRead k₂ v₂ ≠ some (.inl p) := fun _ h => h₂ (memberRead_inl h)
    simp only [not_or] at h₁ h₂
    simp (disch := decide) only [decodeLine, nameLines, levelLines, exprLines, declLines, nameLine,
      levelLine, exprLine, headerLine_obj, declLine_obj, indexedLine_obj, h₁, h₂, false_and,
      ite_false]
    simp only [foldLine, decodeLineMembers, decodeLineMember]
    have a₁ := @isAbsent_of_memberRead k₁ v₁
    generalize memberRead k₁ v₁ = m₁ at i₁ a₁
    generalize memberRead k₂ v₂ = m₂ at i₂
    rcases m₁ with _ | p₁ | q₁ <;> rcases m₂ with _ | p₂ | q₂
    all_goals simp_all [FoldPayload.isAbsent]
  | (k₁, v₁) :: (k₂, v₂) :: (k₃, v₃) :: kvs =>
    simp (disch := decide) only [decodeLine, nameLines, levelLines, exprLines, declLines, nameLine,
      levelLine, exprLine, headerLine_obj, declLine_obj, indexedLine_obj]
    show none = _
    simp only [foldLine, decodeLineMembers, decodeLineMember]
    have h₁ := @isAbsent_of_memberRead k₁ v₁
    have h₂ := @isAbsent_of_memberRead k₂ v₂
    generalize memberRead k₁ v₁ = m₁ at h₁
    generalize memberRead k₂ v₂ = m₂ at h₂
    generalize memberRead k₃ v₃ = m₃
    rcases m₁ with _ | p₁ | q₁ <;> rcases m₂ with _ | p₂ | q₂ <;> rcases m₃ with _ | p₃ | q₃
    all_goals simp_all [FoldPayload.isAbsent]

end LeanExport.Scan
