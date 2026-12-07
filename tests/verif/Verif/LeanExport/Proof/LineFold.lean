module

public import Verif.LeanExport.Spec.Schema
import all Verif.LeanExport.Spec.Schema

/-!
# The line as a fold over its members

The scanner reads a line's members one at a time, remembering the index key and the payload it
has seen. `foldLine` is that reading of `Verif.LeanExport.Spec.Schema`'s line format: each member
(`memberRead`) is an index key or a payload, at most one of each is allowed (`decodeLineMember`),
and at the end the two are matched (`closeLine`). `decodeLine_obj_eq_foldLine` shows that it is the
specification's shape-based `decodeLine`.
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
   "forallE", "letE", "const", "proj", "mdata", "natVal", "strVal", "axiom", "def", "thm",
   "opaque", "quot", "inductive", "meta"]

theorem memberRead_of_not_mem {k : String} (hk : k ∉ lineKeys) (v : Json) : memberRead k v = none := by
  unfold memberRead; split <;> simp_all [lineKeys]

/-- The payload a member read, if it is one. -/
def payloadOf? (m : Option ((IdxKey × Nat) ⊕ FoldPayload)) : Option FoldPayload :=
  m.bind Sum.getRight?

theorem namePayload_eq (k : String) (v : Json) :
    namePayload k v = (payloadOf? (memberRead k v)).bind fun | .name r => some r | _ => none := by
  by_cases hk : k ∈ lineKeys
  · revert k
    simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp only [memberRead, namePayload]
    all_goals simp [payloadOf?, Function.comp_def, Option.bind_assoc, Option.map_eq_bind]
  · rw [memberRead_of_not_mem hk, namePayload.eq_def]; split <;> simp_all [lineKeys, payloadOf?]

theorem levelPayload_eq (k : String) (v : Json) :
    levelPayload k v = (payloadOf? (memberRead k v)).bind fun | .level r => some r | _ => none := by
  by_cases hk : k ∈ lineKeys
  · revert k
    simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp only [memberRead, levelPayload]
    all_goals simp [payloadOf?, Function.comp_def, Option.bind_assoc, Option.map_eq_bind]
  · rw [memberRead_of_not_mem hk, levelPayload.eq_def]; split <;> simp_all [lineKeys, payloadOf?]

theorem exprPayload_eq (k : String) (v : Json) :
    exprPayload k v = (payloadOf? (memberRead k v)).bind fun | .expr r => some r | _ => none := by
  by_cases hk : k ∈ lineKeys
  · revert k
    simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp only [memberRead, exprPayload]
    all_goals simp [payloadOf?, Function.comp_def, Option.bind_assoc, Option.map_eq_bind]
  · rw [memberRead_of_not_mem hk, exprPayload.eq_def]; split <;> simp_all [lineKeys, payloadOf?]

theorem declPayload_eq (k : String) (v : Json) :
    declPayload k v = (payloadOf? (memberRead k v)).bind fun | .decl r => some r | _ => none := by
  by_cases hk : k ∈ lineKeys
  · revert k
    simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp only [memberRead, declPayload]
    all_goals simp [payloadOf?, Function.comp_def, Option.bind_assoc, Option.map_eq_bind]
  · rw [memberRead_of_not_mem hk, declPayload.eq_def]; split <;> simp_all [lineKeys, payloadOf?]

theorem header_eq (k : String) (v : Json) :
    decodeLine.header k v =
      (payloadOf? (memberRead k v)).bind fun | .header => some .header | _ => none := by
  by_cases hk : k ∈ lineKeys
  · revert k
    simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp only [memberRead, decodeLine.header]
    all_goals simp [payloadOf?, Function.comp_def, Option.bind_assoc, Option.map_eq_bind]
  · rw [memberRead_of_not_mem hk, decodeLine.header]
    have : k ≠ "meta" := fun h => hk (by simp [h, lineKeys])
    simp [this, payloadOf?]

/-- The index key a member read, if it is one. -/
def idxOf? (m : Option ((IdxKey × Nat) ⊕ FoldPayload)) : Option (IdxKey × Nat) :=
  m.bind Sum.getLeft?

theorem indexed_eq (ik : String) (iv : Json) (k : String) (v : Json) :
    decodeLine.indexed ik iv k v =
      (idxOf? (memberRead ik iv)).bind fun p =>
        (payloadOf? (memberRead k v)).bind fun q => closeLine q (some p) := by
  unfold decodeLine.indexed
  simp only [namePayload_eq, levelPayload_eq, exprPayload_eq]
  generalize payloadOf? (memberRead k v) = q
  by_cases hk : ik ∈ lineKeys
  · revert ik
    simp only [lineKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals simp only [memberRead, idxOf?]
    all_goals rcases q with _ | (_ | _ | _ | _ | _ | _)
    all_goals simp [Function.comp_def, Option.bind_assoc, Option.map_eq_bind, closeLine]
  · rw [memberRead_of_not_mem hk]
    cases iv.nat? with
    | none => rfl
    | some i => simp only [Option.bind_eq_bind, Option.bind_some]; split <;> simp_all [lineKeys, idxOf?]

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

/-- **The fold is the specification's line decoder.** -/
theorem decodeLine_obj_eq_foldLine (kvs : List (String × Json)) :
    decodeLine (.obj kvs) = foldLine kvs := by
  match kvs with
  | [] => rfl
  | [(k, v)] =>
    simp only [decodeLine, foldLine, decodeLineMembers, decodeLineMember, header_eq, declPayload_eq]
    have := @isAbsent_of_memberRead k v
    generalize memberRead k v = m at this
    rcases m with _ | p | (_ | _ | _ | _ | _ | _)
    all_goals simp_all [payloadOf?, closeLine, FoldPayload.isAbsent]
  | [(k₁, v₁), (k₂, v₂)] =>
    simp only [decodeLine, foldLine, decodeLineMembers, decodeLineMember, indexed_eq]
    have h₁ := @isAbsent_of_memberRead k₁ v₁
    have h₂ := @isAbsent_of_memberRead k₂ v₂
    generalize memberRead k₁ v₁ = m₁ at h₁
    generalize memberRead k₂ v₂ = m₂ at h₂
    rcases m₁ with _ | ⟨⟨_ | _ | _⟩, i⟩ | (_ | _ | _ | _ | _ | _) <;>
      rcases m₂ with _ | ⟨⟨_ | _ | _⟩, i⟩ | (_ | _ | _ | _ | _ | _)
    all_goals simp_all [payloadOf?, idxOf?, closeLine, FoldPayload.isAbsent]
  | (k₁, v₁) :: (k₂, v₂) :: (k₃, v₃) :: kvs =>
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
