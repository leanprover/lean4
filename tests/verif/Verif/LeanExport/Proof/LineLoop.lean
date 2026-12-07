module

public import Verif.LeanExport.Proof.Objects
import all Verif.LeanExport.Proof.Objects
import all Verif.LeanExport.Proof.JsonParseCorrect

/-!
# The line loop is the line schema

`scanLineLoop` (`LeanExport.Scan.Scanner`) reads the
members of a line.  Its specification is `decodeLine`
(`Verif.LeanExport.Spec.Schema`), which folds `decodeLineMember`
over the members and matches the index key with the payload at the
end (`closeLine`).  That fold is the generic object decode of the slot
loops (`decodeBits`) over the table `lineFields`, whose seen-bits
are `1` for the index key and `2` for the payload (`lineMembers_eq`),
followed by `closeLine`; so the loop's specification at a point inside
the line is `lineSpec`, the slot loops' `objSpec` with `closeLine` after
it, and the loop agrees with it by the slot loops' case lemmas.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-! ## The line as an object kind -/

/-- A list of exactly two indices (`max`, `imax`). -/
def _root_.LeanExport.Spec.Json.pair? (j : Json) : Option (Nat × Nat) :=
  match j.natList? with
  | some [a, d] => some (a, d)
  | _ => none

/-- The state of a line's decode: its index key and its payload. -/
abbrev LineSt := Option (IdxKey × Nat) × Spec.LinePayload

/-- The scanner's payload as the specification's. -/
def LinePayload.toSpec : LinePayload → Spec.LinePayload
  | .absent => .absent
  | .name r => .name r
  | .level r => .level r
  | .expr r => .expr r
  | .decl d => .decl d
  | .header => .header

@[simp] theorem LinePayload.toSpec_isAbsent (pl : LinePayload) : pl.toSpec.isAbsent = pl.isAbsent := by
  cases pl <;> rfl

/-- The keys of a line: an index key has the seen-bit `1`, a payload
key `2`. -/
def lineFields : Key → Option (BitField LineSt)
  | .kIn => some (.of 1 Json.nat? fun n (_, pl) => (some (.in, n), pl))
  | .kIl => some (.of 1 Json.nat? fun n (_, pl) => (some (.il, n), pl))
  | .kIe => some (.of 1 Json.nat? fun n (_, pl) => (some (.ie, n), pl))
  | .kBvar => some (.of 2 Json.nat? fun n (ix, _) => (ix, .expr (.bvar n)))
  | .kSort => some (.of 2 Json.nat? fun n (ix, _) => (ix, .expr (.sort n)))
  | .kSucc => some (.of 2 Json.nat? fun n (ix, _) => (ix, .level (.succ n)))
  | .kParam => some (.of 2 Json.nat? fun n (ix, _) => (ix, .level (.param n)))
  | .kMax => some (.of 2 Json.pair? fun (a, d) (ix, _) => (ix, .level (.max a d)))
  | .kImax => some (.of 2 Json.pair? fun (a, d) (ix, _) => (ix, .level (.imax a d)))
  | .kStr => some (.of 2 (fun j => (decodeStrName j).toOption) fun r (ix, _) => (ix, .name r))
  | .kNum => some (.of 2 (fun j => (decodeNumName j).toOption) fun r (ix, _) => (ix, .name r))
  | .kApp => some (.of 2 (fun j => (decodeApp j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kLam => some (.of 2 (fun j => (decodeLam j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kForallE => some (.of 2 (fun j => (decodeForall j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kLetE => some (.of 2 (fun j => (decodeLet j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kConst => some (.of 2 (fun j => (decodeConst j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kProj => some (.of 2 (fun j => (decodeProj j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kMdata => some (.of 2 (fun j => (decodeMdata j).toOption) fun r (ix, _) => (ix, .expr r))
  | .kNatVal => some (.of 2 Json.natVal? fun n (ix, _) => (ix, .expr (.natVal n)))
  | .kStrVal => some (.of 2 Json.str? fun s (ix, _) => (ix, .expr (.strVal s)))
  | .kAxiom => some (.of 2 (fun j => (decodeAxiom j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kDef => some (.of 2 (fun j => (decodeDef j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kThm => some (.of 2 (fun j => (decodeThm j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kOpaque => some (.of 2 (fun j => (decodeOpaque j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kQuot => some (.of 2 (fun j => (decodeQuot j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kInductive => some (.of 2 (fun j => (decodeInductive j).toOption) fun d (ix, _) => (ix, .decl d))
  | .kMeta => some (.of 2 Json.object? fun _ (ix, _) => (ix, .header))
  | _ => none

/-- The record at the end of a line: its payload and index key matched. -/
def lineFin (st : LineSt) : Option LineRec := (closeLine st.2 st.1).toOption

/-- The seen-bits of a line's state. -/
def seenOf (st : LineSt) : UInt32 :=
  (if st.1.isSome then 1 else 0) ||| (if st.2.isAbsent then 0 else 2)

/-- The specification of the line loop standing at the line `l`. -/
def lineSpec (w : Bool) (seen : UInt32) (st : LineSt) (l : List UInt8) :
    Option (LineRec × List UInt8) :=
  (objSpec lineFields 0 lineFin w seen st l).bind fun (o, r) => o.map (·, r)

/-- The scanner's index key (`0` none, `1` `in`, `2` `il`, `3` `ie`). -/
def idxOf (k : UInt8) (idx : Nat) : Option (IdxKey × Nat) :=
  if k == 0 then none else if k == 1 then some (.in, idx) else if k == 2 then some (.il, idx)
  else some (.ie, idx)

/-! ## The fold is the generic decode -/

theorem seenOf_cases (st : LineSt) :
    seenOf st = 0 ∨ seenOf st = 1 ∨ seenOf st = 2 ∨ seenOf st = 3 := by
  unfold seenOf
  cases st.1.isSome <;> cases st.2.isAbsent <;> decide

theorem toOption_bind2 {ε α β γ : Type} (E : Except ε α) (g : α → β) (h : β → γ) :
    (do let p ← (do let x ← E; pure (g x)); pure (h p)).toOption = E.toOption.map (fun x => h (g x)) := by
  cases E <;> rfl

theorem lineMember_eq (k : String) (v : Json) (st : LineSt) :
    (decodeLineMember k v st.1 st.2).toOption =
      match lineFields (Key.ofString k) with
      | none => none
      | some f => if (seenOf st &&& f.mask) != 0 then none else f.read v st := by
  obtain ⟨ix, pl⟩ := st
  have hix : ∀ a p : Bool, (((if a then 1 else 0) ||| (if p then 0 else 2) : UInt32) &&& 1 != 0) = a := by
    decide
  have hpl : ∀ a p : Bool, (((if a then 1 else 0) ||| (if p then 0 else 2) : UInt32) &&& 2 != 0) = !p := by
    decide
  have known : ∀ e ∈ keyTable, (decodeLineMember e.1 v ix pl).toOption =
      match lineFields e.2 with
      | none => none
      | some f => if (seenOf (ix, pl) &&& f.mask) != 0 then none else f.read v (ix, pl) := by
    simp only [keyTable, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]
    and_intros
    all_goals simp only [decodeLineMember, lineFields, seenOf, BitField.of, hix, hpl]
    all_goals
      first
      | rfl
      | (split <;> rename_i hc <;> (try simp only [hc, ↓reduceIte, Bool.false_eq_true])
         · rfl
         · first
           | (cases v.nat? <;> rfl)
           | (cases v.str? <;> rfl)
           | (cases v.natVal? <;> rfl)
           | (simp only [Json.object?]; cases v <;> rfl)
           | (simp only [Json.pair?]
              cases v.natList? with
              | none => rfl
              | some l =>
                match l with
                | [] => rfl
                | [_] => rfl
                | [_, _] => rfl
                | _ :: _ :: _ :: _ => rfl)
           | exact toOption_bind2 _ _ _)
  by_cases hu : Key.ofString k = .kUnknown
  · rw [hu]
    simp only [decodeLineMember]
    split <;> first | rfl | exact absurd hu (by decide)
  · exact known _ (Key.ofString_mem hu)

theorem seen_idx (ix : Option (IdxKey × Nat)) (pl : Spec.LinePayload) :
    (seenOf (ix, pl) &&& 1 != 0) = ix.isSome := by
  unfold seenOf; generalize ix.isSome = a; generalize pl.isAbsent = p; revert a p; decide

theorem seen_pl (ix : Option (IdxKey × Nat)) (pl : Spec.LinePayload) :
    (seenOf (ix, pl) &&& 2 != 0) = !pl.isAbsent := by
  unfold seenOf; generalize ix.isSome = a; generalize pl.isAbsent = p; revert a p; decide

theorem seen_or1 {ix : Option (IdxKey × Nat)} (h : ix.isSome = false) (pl : Spec.LinePayload)
    (p : IdxKey × Nat) : seenOf (ix, pl) ||| 1 = seenOf (some p, pl) := by
  unfold seenOf; simp only [h, Option.isSome_some]; generalize pl.isAbsent = q; revert q; decide

theorem seen_or2 (ix : Option (IdxKey × Nat)) {pl pl' : Spec.LinePayload} (h : pl.isAbsent = true)
    (h' : pl'.isAbsent = false) : seenOf (ix, pl) ||| 2 = seenOf (ix, pl') := by
  unfold seenOf; simp only [h, h']; generalize ix.isSome = a; revert a; decide

theorem lineFields_seen {K : Key} {f : BitField LineSt} (hf : lineFields K = some f) {v : Json}
    {st st' : LineSt} (hr : f.read v st = some st') (hd : ¬ (seenOf st &&& f.mask != 0) = true) :
    seenOf st ||| f.mask = seenOf st' := by
  obtain ⟨ix, pl⟩ := st
  cases K <;> simp only [lineFields, reduceCtorEq, Option.some.injEq] at hf <;> subst hf <;>
    simp only [BitField.of, Option.map_eq_some_iff] at hr <;> obtain ⟨x, -, rfl⟩ := hr <;>
    simp only [BitField.of] at hd ⊢
  all_goals first
    | exact seen_or1 (by simpa [seen_idx] using hd) _ _
    | exact seen_or2 _ (by simpa [seen_pl] using hd) rfl

/-- **The line fold is the generic decode** over `lineFields`, with the
seen-bits of the state. -/
theorem lineMembers_eq (kvs : List (String × Json)) (st : LineSt) :
    ((decodeLineMembers kvs st.1 st.2) >>= fun (idx, pl) => closeLine pl idx).toOption =
      (decodeRest lineFields 0 lineFin kvs (seenOf st) st).bind id := by
  induction kvs generalizing st with
  | nil =>
    simp only [decodeLineMembers, decodeRest, decodeBits, UInt32.and_zero, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, Option.bind_some, id]
    rfl
  | cons kv kvs ih =>
    obtain ⟨k, v⟩ := kv
    rw [decodeRest_cons]
    have hm := lineMember_eq k v st
    simp only [decodeLineMembers]
    cases hd : decodeLineMember k v st.1 st.2 with
    | error e =>
      rw [hd] at hm
      simp only [Except.toOption] at hm
      show none = _
      split
      · rfl
      · rename_i f hf
        rw [hf] at hm
        simp only at hm
        split
        · rfl
        · rename_i hdup
          simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hm
          rw [← hm]; rfl
    | ok st' =>
      rw [hd] at hm
      simp only [Except.toOption] at hm
      obtain ⟨ix', pl'⟩ := st'
      show ((decodeLineMembers kvs ix' pl') >>= fun (idx, pl) => closeLine pl idx).toOption = _
      rw [ih (ix', pl')]
      split
      · rename_i hf; rw [hf] at hm; cases hm
      · rename_i f hf
        rw [hf] at hm
        simp only at hm
        split
        · rename_i hdup; simp only [hdup, ↓reduceIte] at hm; cases hm
        · rename_i hdup
          simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hm
          rw [← hm, Option.bind_some, lineFields_seen hf hm.symm hdup]

theorem decodeLine_obj (kvs : List (String × Json)) :
    (decodeLine (.obj kvs)).toOption =
      (decodeRest lineFields 0 lineFin kvs 0 (none, .absent)).bind id := by
  have := lineMembers_eq kvs (none, .absent)
  have h0 : seenOf (none, .absent) = 0 := by decide
  rw [h0] at this
  rw [← this]
  rfl

/-! ## The payload readers -/

theorem scanStrName_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanStrName b v) (valueSpec (fun j => (decodeStrName j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanStrNameLoop_agrees b (v + 1) true 0 0 "" (fun h => absurd h (by decide))) (by decide) _

theorem scanNumName_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanNumName b v) (valueSpec (fun j => (decodeNumName j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanNumNameLoop_agrees b (v + 1) true 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanAppExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanAppExpr b v) (valueSpec (fun j => (decodeApp j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanAppExprLoop_agrees b (v + 1) true 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanLamExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanLamExpr b v) (valueSpec (fun j => (decodeLam j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanLamExprLoop_agrees b (v + 1) true 0 .default 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanForallExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanForallExpr b v) (valueSpec (fun j => (decodeForall j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanForallExprLoop_agrees b (v + 1) true 0 .default 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanLetExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanLetExpr b v) (valueSpec (fun j => (decodeLet j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanLetExprLoop_agrees b (v + 1) true 0 0 0 false 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanConstExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanConstExpr b v) (valueSpec (fun j => (decodeConst j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanConstExprLoop_agrees b (v + 1) true 0 0 [] (fun h => absurd h (by decide))) (by decide) _

theorem scanProjExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanProjExpr b v) (valueSpec (fun j => (decodeProj j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanProjExprLoop_agrees b (v + 1) true 0 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanAxiomDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanAxiomDecl b v) (valueSpec (fun j => (decodeAxiom j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanAxiomDeclLoop_agrees b (v + 1) true 0 false [] 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanDefDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanDefDecl b v) (valueSpec (fun j => (decodeDef j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanDefDeclLoop_agrees b (v + 1) true 0 [] (.regular 0) [] 0 "" 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanThmDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanThmDecl b v) (valueSpec (fun j => (decodeThm j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanThmDeclLoop_agrees b (v + 1) true 0 [] [] 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanOpaqueDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanOpaqueDecl b v) (valueSpec (fun j => (decodeOpaque j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanOpaqueDeclLoop_agrees b (v + 1) true 0 [] false [] 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanQuotDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanQuotDecl b v) (valueSpec (fun j => (decodeQuot j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanQuotDeclLoop_agrees b (v + 1) true 0 "" [] 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanIndDecl_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanIndDecl b v) (valueSpec (fun j => (decodeInductive j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanIndDeclLoop_agrees b (v + 1) true 0 [] [] [] (fun h => absurd h (by decide))) (by decide) _

/-- `max`/`imax`: an index list of two. -/
def pairRes (b : ByteArray) (v : USize) : ScanRes (Nat × Nat) :=
  match scanNatList b v with
  | .ok [a, d] e => .ok (a, d) e
  | .ok _ _ => .err ⟨v.toNat, .expectedList⟩
  | .err err => .err err

theorem pairRes_agrees (b : ByteArray) (v : USize) :
    Agrees b v (pairRes b v) (valueSpec Json.pair? (lineRest b v)) := by
  have h := scanNatList_agrees' b v
  have hs : valueSpec Json.pair? (lineRest b v) =
      (valueSpec Json.natList? (lineRest b v)).bind fun (xs, r) =>
        (match xs with | [a, d] => some (a, d) | _ => none).map (·, r) := by
    unfold valueSpec Json.pair?
    cases Json.parseValue (lineRest b v) with
    | none => rfl
    | some p =>
      obtain ⟨j, r⟩ := p
      simp only [Option.bind_some]
      cases j.natList? with
      | none => rfl
      | some xs => match xs with
        | [] => rfl
        | [_] => rfl
        | [_, _] => rfl
        | _ :: _ :: _ :: _ => rfl
  rw [hs]
  unfold pairRes
  cases hr : scanNatList b v with
  | err e => rw [hr] at h; rw [h.err_inv]; trivial
  | ok xs e =>
    rw [hr] at h
    obtain ⟨r, hsp, hrs, hep⟩ := h.ok_inv
    rw [hsp]
    simp only [Option.bind_some]
    match xs with
    | [] => trivial
    | [_] => trivial
    | [_, _] => exact ⟨rfl, hrs, hep⟩
    | _ :: _ :: _ :: _ => trivial

theorem pairRes_err {b : ByteArray} {v : USize} {err : ScanErr} (h : scanNatList b v = .err err) :
    pairRes b v = .err err := by
  unfold pairRes; rw [h]

theorem pairRes_ok {b : ByteArray} {v e : USize} {a d : Nat} (h : scanNatList b v = .ok [a, d] e) :
    pairRes b v = .ok (a, d) e := by
  unfold pairRes; rw [h]

theorem pairRes_bad {b : ByteArray} {v e : USize} {xs : List Nat} (h : scanNatList b v = .ok xs e)
    (hx : ∀ a d, xs = [a, d] → False) : pairRes b v = .err ⟨v.toNat, .expectedList⟩ := by
  unfold pairRes; rw [h]
  match xs, hx with
  | [], _ => rfl
  | [_], _ => rfl
  | [a, d], hx => exact absurd rfl (hx a d)
  | _ :: _ :: _ :: _, _ => rfl

/-! ## The JSON value skipper

The `meta` header's value is skipped (`skipValue` and its mutual
helpers), each skipper following one reader of the parser.  A
skipper's result `e` is read as `skipRes e` (`0` is its failure), the
parser's as `unitOf`: its rest only.  All seven agree at every
position (`skip_all`), by induction on the distance to the end of the
array, the skippers at one position in the order they call each other
there. -/

/-- A skipper's result. -/
def skipRes (e : USize) : ScanRes Unit := if e == 0 then .err ⟨0, .expectedObject⟩ else .ok () e

/-- A reader's result, its value dropped. -/
def unitOf (S : Option (α × List UInt8)) : Option (Unit × List UInt8) := S.map fun p => ((), p.2)

theorem ne_zero_of_lt {i e : USize} (h : i < e) : e ≠ 0 := by
  intro h0; subst h0; exact absurd (USize.lt_iff_toNat_lt.mp h) (by simp)

theorem skipRes_zero : skipRes 0 = .err ⟨0, .expectedObject⟩ := by rfl

theorem skipRes_ne {e : USize} (h : e ≠ 0) : skipRes e = .ok () e := by
  unfold skipRes; simp [h]

theorem skip_none {b : ByteArray} {i : USize} {S : Option (α × List UInt8)} (h : S = none) :
    Agrees b i (skipRes 0) (unitOf S) := by
  subst h; rw [skipRes_zero]; trivial

theorem unitOf_some {S : Option (α × List UInt8)} {r : List UInt8} (h : unitOf S = some ((), r)) :
    ∃ x, S = some (x, r) := by
  cases S with
  | none => cases h
  | some p => obtain ⟨x, r'⟩ := p; simp only [unitOf, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, true_and] at h; exact ⟨x, by rw [h]⟩

theorem unitOf_map {S : Option (α × List UInt8)} {f : α × List UInt8 → β × List UInt8}
    (hf : ∀ p, (f p).2 = p.2) : unitOf (S.map f) = unitOf S := by
  cases S <;> simp [unitOf, hf]

/-- A skipper's success, read off. -/
theorem skip_inv {b : ByteArray} {i e : USize} {S : Option (Unit × List UInt8)}
    (h : Agrees b i (skipRes e) S) (hne : e ≠ 0) :
    S = some ((), lineRest b e) ∧ lineRest b e <:+ lineRest b i ∧ e = posOf b i (lineRest b e) := by
  rw [skipRes_ne hne] at h
  obtain ⟨r, hs, hr, he⟩ := h.ok_inv
  have hre : lineRest b e = r := by rw [he, lineRest_posOf hr]
  rw [hre]; exact ⟨hs, hr, he⟩

/-- The skipper's success at a position past the reader's start. -/
theorem skip_ok {b : ByteArray} {i e : USize} {S : Option (Unit × List UInt8)}
    (hS : S = some ((), lineRest b e)) (hr : lineRest b e <:+ lineRest b i)
    (he : e = posOf b i (lineRest b e)) (hlt : (lineRest b e).length < (lineRest b i).length) :
    Agrees b i (skipRes e) S := by
  have hne := ne_zero_of_lt (show i < e by rw [he]; exact lt_posOf hr hlt)
  rw [skipRes_ne hne, hS]
  exact ⟨rfl, hr, he⟩

/-- Whitespace skipped, as a position on the line. -/
theorem ws_facts (b : ByteArray) (i : USize) :
    lineRest b (skipWs b i) = Json.skipWs (lineRest b i) ∧
    lineRest b (skipWs b i) <:+ lineRest b i ∧
    skipWs b i = posOf b i (lineRest b (skipWs b i)) ∧ i.toNat ≤ (skipWs b i).toNat := by
  have h1 := lineRest_skipWs b i
  have h2 : lineRest b (skipWs b i) <:+ lineRest b i := h1 ▸ skipWs_suffix b i
  have h3 : skipWs b i = posOf b i (lineRest b (skipWs b i)) := by rw [h1]; exact skipWs_eq b i
  refine ⟨h1, h2, h3, ?_⟩
  rw [h3, toNat_posOf h2]; omega

/-- The byte at a position of the line, and the step past it. -/
theorem head_facts {b : ByteArray} {j : USize} {c : UInt8} (h : byteAt b j = c) (hc0 : c ≠ 0)
    (hc : c ≠ 10) :
    j < b.usize ∧ lineRest b j = c :: lineRest b (j + 1) ∧ lineRest b (j + 1) <:+ lineRest b j ∧
    j + 1 = posOf b j (lineRest b (j + 1)) ∧ (j + 1).toNat = j.toNat + 1 := by
  obtain ⟨hj, hu⟩ := byteAt_eq_some h hc0
  have hu10 : b.uget j (usizeInBounds b j hj) ≠ 10 := by rw [hu]; exact hc
  obtain ⟨hs, hp⟩ := lineRest_step hj hu10
  refine ⟨hj, ?_, hs, hp, usizeStep b j hj⟩
  rw [lineRest_of_lt hj hu10, hu]

theorem lineRest_ne_head {b : ByteArray} {j : USize} {c : UInt8} (h : byteAt b j ≠ c) :
    ∀ t, lineRest b j ≠ c :: t := by
  intro t ht; exact h (byteAt_of_lineRest ht)

theorem byteAt_not_lt {b : ByteArray} {j : USize} (h : ¬ j < b.usize) : byteAt b j = 0 := by
  unfold byteAt; simp only [h, ↓reduceDIte]

theorem skipWs_not_lt {b : ByteArray} {j : USize} (h : ¬ j < b.usize) : skipWs b j = j := by
  rw [skipWs]; simp only [h, ↓reduceDIte]

/-! ### Numbers and literals -/

theorem parseNumber_minus (t : List UInt8) :
    Json.parseNumber (0x2D :: t) = (Json.parseInt t).map fun (n, r) => (-(n : Int), r) := rfl

theorem parseNumber_other {l : List UInt8} (h : ∀ t, l ≠ 0x2D :: t) :
    Json.parseNumber l = (Json.parseInt l).map fun (n, r) => ((n : Int), r) := by
  unfold Json.parseNumber
  split
  · rename_i r; exact absurd rfl (h r)
  · rfl

theorem numberEnd_spec (b : ByteArray) (i : USize) :
    match Json.parseNumber (lineRest b i) with
    | none => numberEnd b i = i
    | some (_, r) => r <:+ lineRest b i ∧ numberEnd b i = posOf b i r ∧
        r.length < (lineRest b i).length := by
  unfold numberEnd
  by_cases h45 : byteAt b i = 45
  · simp only [h45, BEq.rfl, ↓reduceIte]
    obtain ⟨hi, hL, hs, hp, -⟩ := head_facts h45 (by decide) (by decide)
    have hI := intEnd_spec b (i + 1)
    rw [hL, parseNumber_minus]
    cases hpi : Json.parseInt (lineRest b (i + 1)) with
    | none =>
      rw [hpi] at hI
      simp only [Option.map_none]
      simp [hI]
    | some p =>
      obtain ⟨n, r⟩ := p
      rw [hpi] at hI
      obtain ⟨hrs, hie, hlen, -⟩ := hI
      have hlt : i + 1 < intEnd b (i + 1) := by rw [hie]; exact lt_posOf hrs hlen
      have hne : (intEnd b (i + 1) == i + 1) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [h] at hlt; exact USize.lt_irrefl _ hlt
      simp only [Option.map_some, hne, Bool.false_eq_true, ↓reduceIte]
      rw [← hL]
      refine ⟨hrs.trans hs, ?_, ?_⟩
      · rw [hie]; conv => lhs; rw [hp]
        exact posOf_shift hs hrs
      · rw [hL]; simp only [List.length_cons]; omega
  · have h45' : (byteAt b i == 45) = false := by simpa using h45
    simp only [h45', Bool.false_eq_true, ↓reduceIte]
    rw [parseNumber_other (lineRest_ne_head h45)]
    have hI := intEnd_spec b i
    cases hpi : Json.parseInt (lineRest b i) with
    | none => rw [hpi] at hI; exact hI
    | some p =>
      obtain ⟨n, r⟩ := p
      rw [hpi] at hI
      exact ⟨hI.1, hI.2.1, hI.2.2.1⟩

theorem matchLit_of_prefix {b : ByteArray} {i : USize} {lit : ByteArray} {k : USize}
    (h : tailAt lit k <+: tailAt b i) : matchLit b i lit k = true := by
  fun_induction matchLit b i lit k with
  | case1 i k hk hi ih =>
    rw [tailAt_of_lt hk, tailAt_of_lt hi] at h
    obtain ⟨h1, h2⟩ := List.cons_prefix_cons.mp h
    simp [h1, ih h2]
  | case2 i k hk hi =>
    rw [tailAt_of_lt hk, tailAt_of_not_lt hi] at h
    exact absurd h (by simp)
  | case3 i k hk => rfl

theorem lineRest_prefix_tailAt (b : ByteArray) (i : USize) : lineRest b i <+: tailAt b i :=
  List.takeWhile_prefix _

/-- A literal after its first byte. -/
theorem skip_lit {b : ByteArray} {i : USize} {lit : ByteArray} {P : List UInt8} {J : Json}
    (hi : i < b.usize) (hc : b.uget i (usizeInBounds b i hi) ≠ 10) (hP : tailAt lit 0 = P)
    (h10 : ∀ x ∈ P, x ≠ 10) {m : USize} (hm : i + (P.length + 1).toUSize = m) :
    Agrees b i (skipRes (if matchLit b (i + 1) lit 0 then m else 0))
      (unitOf ((Json.literal P (lineRest b (i + 1))).map (J, ·))) := by
  have hL := lineRest_of_lt hi hc
  subst hm
  by_cases hm : matchLit b (i + 1) lit 0 = true
  · simp only [hm, ↓reduceIte]
    obtain ⟨T, hT⟩ := matchLit_prefix hm
    rw [hP] at hT
    have hX : lineRest b (i + 1) = P ++ T.takeWhile (· != 10) := by
      unfold lineRest
      rw [← hT, List.takeWhile_append_of_pos (fun x hx => by simpa using h10 x hx)]
    have hA := agrees_prefix (x := ()) (show lineRest b i = (b.uget i (usizeInBounds b i hi) :: P) ++
      T.takeWhile (· != 10) by rw [hL, hX]; rfl)
    have hlit : (Json.literal P (lineRest b (i + 1))).map (J, ·) = some (J, T.takeWhile (· != 10)) := by
      rw [hX, Json.literal_append]; rfl
    rw [hlit]
    obtain ⟨-, hr, he⟩ := hA
    have hlt : (T.takeWhile (· != 10)).length < (lineRest b i).length := by
      rw [hL, hX]; simp; omega
    have he' : i + (P.length + 1).toUSize = posOf b i (T.takeWhile (· != 10)) := he
    have hne := ne_zero_of_lt (show i < i + (P.length + 1).toUSize by
      rw [he']; exact lt_posOf hr hlt)
    rw [skipRes_ne hne]
    exact ⟨rfl, hr, he'⟩
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    apply skip_none
    cases hl : Json.literal P (lineRest b (i + 1)) with
    | none => rfl
    | some r =>
      exfalso; apply hm
      apply matchLit_of_prefix
      rw [hP]
      have := Json.literal_eq_some hl
      exact (show P <+: lineRest b (i + 1) from ⟨r, this.symm⟩).trans (lineRest_prefix_tailAt b _)

/-! ### The seven skippers -/

/-- All seven skippers agree at the position `i`. -/
def SkipAll (b : ByteArray) (i : USize) : Prop :=
  Agrees b i (skipRes (skipValue b i)) (unitOf (Json.parseValue (lineRest b i))) ∧
  Agrees b i (skipRes (skipElements b i)) (unitOf (Json.parseElements (lineRest b i))) ∧
  Agrees b i (skipRes (skipAfterElement b i)) (unitOf (Json.parseAfterElement (lineRest b i))) ∧
  Agrees b i (skipRes (skipArrayRest b i)) (unitOf (Json.parseArrayRest (lineRest b i))) ∧
  Agrees b i (skipRes (skipMembers b i)) (unitOf (Json.parseMembers (lineRest b i))) ∧
  Agrees b i (skipRes (skipAfterMember b i)) (unitOf (Json.parseAfterMember (lineRest b i))) ∧
  Agrees b i (skipRes (skipObjectRest b i)) (unitOf (Json.parseObjectRest (lineRest b i)))

theorem parseValue_null (t : List UInt8) :
    Json.parseValue (0x6E :: t) = (Json.literal [0x75, 0x6C, 0x6C] t).map (.null, ·) := by
  rw [Json.parseValue.eq_def]; simp

theorem parseValue_true (t : List UInt8) :
    Json.parseValue (0x74 :: t) = (Json.literal [0x72, 0x75, 0x65] t).map (.bool true, ·) := by
  rw [Json.parseValue.eq_def]; simp

theorem parseValue_false (t : List UInt8) :
    Json.parseValue (0x66 :: t) = (Json.literal [0x61, 0x6C, 0x73, 0x65] t).map (.bool false, ·) := by
  rw [Json.parseValue.eq_def]; simp

theorem parseValue_num {c : UInt8} (h1 : c ≠ 0x22) (h2 : c ≠ 0x5B) (h3 : c ≠ 0x7B) (h4 : c ≠ 0x6E)
    (h5 : c ≠ 0x74) (h6 : c ≠ 0x66) (t : List UInt8) :
    Json.parseValue (c :: t) = (Json.parseNumber (c :: t)).map fun (n, r) => (.num n, r) := by
  rw [Json.parseValue.eq_def]; simp [h1, h2, h3, h4, h5, h6]

theorem tail_lit (s : String) (P : List UInt8) (hP : s.toByteArray.data.toList = P)
    (h : P.length < 2 ^ 32) : tailAt s.toUTF8 0 = P := by
  have := USize.le_size
  have hn : s.toByteArray.size = P.length := by
    rw [← hP, Array.length_toList]; rfl
  rw [tailAt_zero_of_size_lt (by rw [String.toUTF8_eq_toByteArray, hn]; omega),
    String.toUTF8_eq_toByteArray, hP]

theorem skipValue_step {b : ByteArray} {i : USize} (hi : i < b.usize)
    (IH : ∀ j, i < j → SkipAll b j) :
    Agrees b i (skipRes (skipValue b i)) (unitOf (Json.parseValue (lineRest b i))) := by
  rw [skipValue]
  simp only [hi, ↓reduceDIte]
  have hstep := usizeStep b i hi
  have hlt1 : i < i + 1 := by rw [USize.lt_iff_toNat_lt, hstep]; omega
  by_cases h10 : b.uget i (usizeInBounds b i hi) = 10
  · have hL := lineRest_nl hi h10
    have hN := numberEnd_spec b i
    rw [hL] at hN
    simp only [show Json.parseNumber [] = none from rfl] at hN
    simp (config := { decide := true }) only [h10, hL, hN, BEq.rfl, ↓reduceIte]
    apply skip_none
    rw [Json.parseValue.eq_def]
  have hL := lineRest_of_lt hi h10
  obtain ⟨hs1, hp1⟩ := lineRest_step hi h10
  rw [hL]
  generalize hc : b.uget i (usizeInBounds b i hi) = c at hL h10 ⊢
  by_cases h34 : c = 0x22
  · subst h34
    simp only [BEq.rfl, ↓reduceIte]
    rw [parseValue_open_str]
    have hS := scanString_agrees b i
    rw [hL] at hS
    cases hr : scanString b i with
    | err e =>
      rw [hr] at hS
      apply skip_none
      have := hS.err_inv
      simp only [strSpec] at this
      rw [this]; rfl
    | ok x e =>
      rw [hr] at hS
      obtain ⟨r, hsp, hrs, hep⟩ := hS.ok_inv
      simp only [strSpec] at hsp
      have hre : lineRest b e = r := by rw [hep, lineRest_posOf hrs]
      simp only
      refine skip_ok (by rw [hsp, hre]; rfl) (hre ▸ hrs) (hre ▸ hep) ?_
      rw [hre, hL]
      have := Json.parseStringRest_length hsp
      simp only [List.length_cons]; omega
  by_cases h91 : c = 0x5B
  · subst h91
    simp only [show ((0x5B : UInt8) == 34) = false by decide, BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    rw [parseValue_open_arr, unitOf_map (fun ⟨_, _⟩ => rfl)]
    exact ((IH (i + 1) hlt1).2.2.2.1).shift hs1 hp1
  by_cases h123 : c = 0x7B
  · subst h123
    simp only [show ((0x7B : UInt8) == 34) = false by decide,
      show ((0x7B : UInt8) == 91) = false by decide, BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    rw [parseValue_open_obj, unitOf_map (fun ⟨_, _⟩ => rfl)]
    exact ((IH (i + 1) hlt1).2.2.2.2.2.2).shift hs1 hp1
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := hc ▸ h10
  by_cases h110 : c = 0x6E
  · subst h110
    simp only [show ((0x6E : UInt8) == 34) = false by decide,
      show ((0x6E : UInt8) == 91) = false by decide, show ((0x6E : UInt8) == 123) = false by decide,
      BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    rw [parseValue_null]
    exact skip_lit (J := .null) hi hc10 (tail_lit "ull" [117, 108, 108] rfl (by decide)) (by decide)
      (by rfl)
  by_cases h116 : c = 0x74
  · subst h116
    simp only [show ((0x74 : UInt8) == 34) = false by decide,
      show ((0x74 : UInt8) == 91) = false by decide, show ((0x74 : UInt8) == 123) = false by decide,
      show ((0x74 : UInt8) == 110) = false by decide, BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    rw [parseValue_true]
    exact skip_lit (J := .bool true) hi hc10 (tail_lit "rue" [114, 117, 101] rfl (by decide)) (by decide)
      (by rfl)
  by_cases h102 : c = 0x66
  · subst h102
    simp only [show ((0x66 : UInt8) == 34) = false by decide,
      show ((0x66 : UInt8) == 91) = false by decide, show ((0x66 : UInt8) == 123) = false by decide,
      show ((0x66 : UInt8) == 110) = false by decide, show ((0x66 : UInt8) == 116) = false by decide,
      BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    rw [parseValue_false]
    exact skip_lit (J := .bool false) hi hc10 (tail_lit "alse" [97, 108, 115, 101] rfl (by decide))
      (by decide) (by rfl)
  have hb : ∀ d : UInt8, c ≠ d → (c == d) = false := fun d h => by simpa using h
  simp only [hb _ h34, hb _ h91, hb _ h123, hb _ h110, hb _ h116, hb _ h102, Bool.false_eq_true,
    ↓reduceIte]
  rw [parseValue_num h34 h91 h123 h110 h116 h102, unitOf_map (fun ⟨_, _⟩ => rfl), ← hL]
  have hN := numberEnd_spec b i
  cases hpn : Json.parseNumber (lineRest b i) with
  | none =>
    rw [hpn] at hN
    simp only [hN, BEq.rfl, ↓reduceIte]
    exact skip_none rfl
  | some p =>
    obtain ⟨n, r⟩ := p
    rw [hpn] at hN
    obtain ⟨hrs, hne, hlen⟩ := hN
    have hlt : i < numberEnd b i := by rw [hne]; exact lt_posOf hrs hlen
    have hne' : (numberEnd b i == i) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [h] at hlt; exact USize.lt_irrefl _ hlt
    simp only [hne', Bool.false_eq_true, ↓reduceIte]
    have hre : lineRest b (numberEnd b i) = r := by rw [hne, lineRest_posOf hrs]
    exact skip_ok (by rw [hre]; rfl) (hre ▸ hrs) (hre ▸ hne) (by rw [hre]; exact hlen)

theorem parseAfterElement_none {l : List UInt8} (h1 : ∀ r, Json.skipWs l ≠ 0x2C :: r)
    (h2 : ∀ r, Json.skipWs l ≠ 0x5D :: r) : Json.parseAfterElement l = none := by
  rw [Json.parseAfterElement.eq_def]; split
  · rename_i r h; exact absurd h (h1 r)
  · rename_i r h; exact absurd h (h2 r)
  · rfl

theorem parseAfterMember_none {l : List UInt8} (h1 : ∀ r, Json.skipWs l ≠ 0x2C :: r)
    (h2 : ∀ r, Json.skipWs l ≠ 0x7D :: r) : Json.parseAfterMember l = none := by
  rw [Json.parseAfterMember.eq_def]; split
  · rename_i r h; exact absurd h (h1 r)
  · rename_i r h; exact absurd h (h2 r)
  · rfl

theorem lt_of_le_lt_step {i j k : USize} (hij : i.toNat ≤ j.toNat) (hj : (j + 1).toNat = j.toNat + 1)
    (hk : (j + 1).toNat ≤ k.toNat) : i < k := by
  rw [USize.lt_iff_toNat_lt]; omega

theorem lineRest_ne_nil_lt {b : ByteArray} {i : USize} {x : Json} {r : List UInt8}
    (h : Json.parseValue (lineRest b i) = some (x, r)) : i < b.usize := by
  by_cases hi : i < b.usize
  · exact hi
  · rw [lineRest_of_not_lt hi, Json.parseValue.eq_def] at h
    cases h

/-- The closing bracket after whitespace. -/
theorem skip_close {b : ByteArray} {i j : USize} {c : UInt8} (hc0 : c ≠ 0) (hc10 : c ≠ 10)
    (hj : byteAt b j = c) (hws : lineRest b j <:+ lineRest b i) (hwp : j = posOf b i (lineRest b j))
    {S : Option (α × List UInt8)} (hS : S = some (x, lineRest b (j + 1))) :
    Agrees b i (skipRes (j + 1)) (unitOf S) := by
  obtain ⟨hju, -, hs1, hp1, hst⟩ := head_facts hj hc0 hc10
  have hne : j + 1 ≠ 0 := ne_zero_of_lt (show j < j + 1 by rw [USize.lt_iff_toNat_lt, hst]; omega)
  rw [skipRes_ne hne, hS]
  exact (show Agrees b j (.ok () (j + 1)) (some ((), lineRest b (j + 1))) from
    ⟨rfl, hs1, hp1⟩).shift hws hwp

theorem skipElements_step {b : ByteArray} {i : USize}
    (hV : Agrees b i (skipRes (skipValue b i)) (unitOf (Json.parseValue (lineRest b i))))
    (IH : ∀ j, i < j → SkipAll b j) :
    Agrees b i (skipRes (skipElements b i)) (unitOf (Json.parseElements (lineRest b i))) := by
  rw [skipElements, parseElements_item]
  by_cases h0 : skipValue b i = 0
  · simp only [h0, BEq.rfl, ↓reduceIte]
    rw [h0, skipRes_zero] at hV
    apply skip_none
    cases hp : Json.parseValue (lineRest b i) with
    | none => rfl
    | some p => rw [hp] at hV; exact absurd hV.err_inv (by simp [unitOf])
  · obtain ⟨hS, hs, hp⟩ := skip_inv hV h0
    obtain ⟨v, hpv⟩ := unitOf_some hS
    have hlt : i < skipValue b i := by rw [hp]; exact lt_posOf hs (parseValue_length hpv)
    have hiu := lineRest_ne_nil_lt hpv
    have h0' : (skipValue b i == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte, hlt, hiu, and_self, ↓reduceDIte]
    rw [hpv, Option.bind_some, unitOf_map (fun ⟨_, _⟩ => rfl)]
    exact ((IH _ hlt).2.2.1).shift hs hp

theorem skipAfterElement_step {b : ByteArray} {i : USize} (hi : i < b.usize)
    (IH : ∀ j, i < j → SkipAll b j) :
    Agrees b i (skipRes (skipAfterElement b i)) (unitOf (Json.parseAfterElement (lineRest b i))) := by
  rw [skipAfterElement]
  obtain ⟨hw1, hws, hwp, hwle⟩ := ws_facts b i
  generalize skipWs b i = j at hw1 hws hwp hwle ⊢
  by_cases h44 : byteAt b j = 44
  · obtain ⟨hju, hL, hs1, hp1, hst⟩ := head_facts h44 (by decide) (by decide)
    simp only [h44, BEq.rfl, ↓reduceIte]
    rw [Json.parseAfterElement_comma (by rw [← hw1, hL])]
    obtain ⟨hk1, hks, hkp, hkle⟩ := ws_facts b (j + 1)
    rw [← hk1]
    have hik := lt_of_le_lt_step hwle hst hkle
    simp only [hik, hi, and_self, ↓reduceDIte]
    exact ((((IH _ hik).2.1).shift hks hkp).shift hs1 hp1).shift hws hwp
  · have h44' : (byteAt b j == 44) = false := by simpa using h44
    simp only [h44', Bool.false_eq_true, ↓reduceIte]
    by_cases h93 : byteAt b j = 93
    · obtain ⟨hju, hL, -, -, -⟩ := head_facts h93 (by decide) (by decide)
      simp only [h93, BEq.rfl, ↓reduceIte]
      exact skip_close (x := ([] : List Json)) (by decide) (by decide) h93 hws hwp
        (Json.parseAfterElement_close (by rw [← hw1, hL]))
    · have h93' : (byteAt b j == 93) = false := by simpa using h93
      simp only [h93', Bool.false_eq_true, ↓reduceIte]
      exact skip_none (parseAfterElement_none (hw1 ▸ lineRest_ne_head h44) (hw1 ▸ lineRest_ne_head h93))

theorem skipArrayRest_step {b : ByteArray} {i : USize}
    (hEL : Agrees b i (skipRes (skipElements b i)) (unitOf (Json.parseElements (lineRest b i))))
    (IH : ∀ j, i < j → SkipAll b j) :
    Agrees b i (skipRes (skipArrayRest b i)) (unitOf (Json.parseArrayRest (lineRest b i))) := by
  rw [skipArrayRest]
  obtain ⟨hw1, hws, hwp, hwle⟩ := ws_facts b i
  generalize skipWs b i = j at hw1 hws hwp hwle ⊢
  by_cases h93 : byteAt b j = 93
  · obtain ⟨hju, hL, -, -, -⟩ := head_facts h93 (by decide) (by decide)
    simp only [h93, BEq.rfl, ↓reduceIte]
    exact skip_close (x := ([] : List Json)) (by decide) (by decide) h93 hws hwp
      (Json.parseArrayRest_close (by rw [← hw1, hL]))
  · have h93' : (byteAt b j == 93) = false := by simpa using h93
    have hij : i ≤ j := USize.le_iff_toNat_le.mpr hwle
    simp only [h93', Bool.false_eq_true, ↓reduceIte, hij, ↓reduceDIte]
    rw [Json.parseArrayRest_open (hw1 ▸ lineRest_ne_head h93), ← hw1]
    by_cases hji : j = i
    · subst hji; exact hEL
    · have hlt : i < j := by
        rw [USize.lt_iff_toNat_lt]
        have : j.toNat ≠ i.toNat := fun h => hji (USize.toNat_inj.mp h)
        omega
      exact ((IH _ hlt).2.1).shift hws hwp

theorem skipAfterMember_step {b : ByteArray} {i : USize} (hi : i < b.usize)
    (IH : ∀ j, i < j → SkipAll b j) :
    Agrees b i (skipRes (skipAfterMember b i)) (unitOf (Json.parseAfterMember (lineRest b i))) := by
  rw [skipAfterMember]
  obtain ⟨hw1, hws, hwp, hwle⟩ := ws_facts b i
  generalize skipWs b i = j at hw1 hws hwp hwle ⊢
  by_cases h44 : byteAt b j = 44
  · obtain ⟨hju, hL, hs1, hp1, hst⟩ := head_facts h44 (by decide) (by decide)
    simp only [h44, BEq.rfl, ↓reduceIte]
    rw [Json.parseAfterMember_comma (by rw [← hw1, hL])]
    obtain ⟨hk1, hks, hkp, hkle⟩ := ws_facts b (j + 1)
    rw [← hk1]
    have hik := lt_of_le_lt_step hwle hst hkle
    simp only [hik, hi, and_self, ↓reduceDIte]
    exact ((((IH _ hik).2.2.2.2.1).shift hks hkp).shift hs1 hp1).shift hws hwp
  · have h44' : (byteAt b j == 44) = false := by simpa using h44
    simp only [h44', Bool.false_eq_true, ↓reduceIte]
    by_cases h125 : byteAt b j = 125
    · obtain ⟨hju, hL, -, -, -⟩ := head_facts h125 (by decide) (by decide)
      simp only [h125, BEq.rfl, ↓reduceIte]
      exact skip_close (x := ([] : List (String × Json))) (by decide) (by decide) h125 hws hwp
        (Json.parseAfterMember_close (by rw [← hw1, hL]))
    · have h125' : (byteAt b j == 125) = false := by simpa using h125
      simp only [h125', Bool.false_eq_true, ↓reduceIte]
      exact skip_none (parseAfterMember_none (hw1 ▸ lineRest_ne_head h44) (hw1 ▸ lineRest_ne_head h125))

theorem skipObjectRest_step {b : ByteArray} {i : USize}
    (hMB : Agrees b i (skipRes (skipMembers b i)) (unitOf (Json.parseMembers (lineRest b i))))
    (IH : ∀ j, i < j → SkipAll b j) :
    Agrees b i (skipRes (skipObjectRest b i)) (unitOf (Json.parseObjectRest (lineRest b i))) := by
  rw [skipObjectRest]
  obtain ⟨hw1, hws, hwp, hwle⟩ := ws_facts b i
  generalize skipWs b i = j at hw1 hws hwp hwle ⊢
  by_cases h125 : byteAt b j = 125
  · obtain ⟨hju, hL, -, -, -⟩ := head_facts h125 (by decide) (by decide)
    simp only [h125, BEq.rfl, ↓reduceIte]
    exact skip_close (x := ([] : List (String × Json))) (by decide) (by decide) h125 hws hwp
      (Json.parseObjectRest_close (by rw [← hw1, hL]))
  · have h125' : (byteAt b j == 125) = false := by simpa using h125
    have hij : i ≤ j := USize.le_iff_toNat_le.mpr hwle
    simp only [h125', Bool.false_eq_true, ↓reduceIte, hij, ↓reduceDIte]
    rw [Json.parseObjectRest_open (hw1 ▸ lineRest_ne_head h125), ← hw1]
    by_cases hji : j = i
    · subst hji; exact hMB
    · have hlt : i < j := by
        rw [USize.lt_iff_toNat_lt]
        have : j.toNat ≠ i.toNat := fun h => hji (USize.toNat_inj.mp h)
        omega
      exact ((IH _ hlt).2.2.2.2.1).shift hws hwp

theorem skipMembers_step {b : ByteArray} {i : USize} (hi : i < b.usize)
    (IH : ∀ j, i < j → SkipAll b j) :
    Agrees b i (skipRes (skipMembers b i)) (unitOf (Json.parseMembers (lineRest b i))) := by
  rw [skipMembers]
  by_cases h34 : byteAt b i = 34
  · obtain ⟨-, hL, -, -, -⟩ := head_facts h34 (by decide) (by decide)
    simp only [h34, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hL, Json.parseMembers_eq]
    have hS := scanString_agrees b i
    rw [hL] at hS
    simp only [strSpec] at hS
    cases hr : scanString b i with
    | err e =>
      rw [hr] at hS
      simp only
      rw [hS.err_inv]
      exact skip_none rfl
    | ok x e =>
      rw [hr] at hS
      obtain ⟨r₁, hsp, hrs, hep⟩ := hS.ok_inv
      have hre : lineRest b e = r₁ := by rw [hep, lineRest_posOf hrs]
      have hlen1 := Json.parseStringRest_length hsp
      have hie : i < e := by
        rw [hep]; refine lt_posOf hrs ?_; rw [hL]; simp only [List.length_cons]; omega
      simp only
      rw [hsp]
      simp only
      rw [← hre]
      obtain ⟨hj1, hjs, hjp, hjle⟩ := ws_facts b e
      rw [← hj1]
      generalize skipWs b e = j at hj1 hjs hjp hjle ⊢
      by_cases h58 : byteAt b j = 58
      · obtain ⟨hju, hL2, hs2, hp2, hst2⟩ := head_facts h58 (by decide) (by decide)
        simp only [h58, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hL2]
        simp only
        obtain ⟨hk1, hks, hkp, hkle⟩ := ws_facts b (j + 1)
        rw [← hk1]
        have hej := lt_of_le_lt_step hjle hst2 hkle
        have hik : i < skipWs b (j + 1) := USize.lt_trans hie hej
        simp only [hik, hi, and_self, ↓reduceDIte]
        generalize skipWs b (j + 1) = k at hk1 hks hkp hkle hej hik ⊢
        have hV := (IH k hik).1
        by_cases h0 : skipValue b k = 0
        · simp only [h0, BEq.rfl, ↓reduceIte]
          rw [h0, skipRes_zero] at hV
          apply skip_none
          cases hp : Json.parseValue (lineRest b k) with
          | none => rfl
          | some p => rw [hp] at hV; exact absurd hV.err_inv (by simp [unitOf])
        · obtain ⟨hS3, hs3, hp3⟩ := skip_inv hV h0
          obtain ⟨v, hpv⟩ := unitOf_some hS3
          have hke : k < skipValue b k := by rw [hp3]; exact lt_posOf hs3 (parseValue_length hpv)
          have hie₂ : i < skipValue b k := USize.lt_trans hik hke
          have h0' : (skipValue b k == 0) = false := by simpa using h0
          simp only [h0', Bool.false_eq_true, ↓reduceIte, hie₂, and_self, ↓reduceDIte]
          rw [hpv]
          simp only
          have hguard : (lineRest b (skipValue b k)).length < (lineRest b (i + 1)).length := by
            have a1 := parseValue_length hpv
            have a2 := hks.length_le
            have a3 := hjs.length_le
            have a4 := hrs.length_le
            have a5 : (lineRest b (j + 1)).length < (lineRest b j).length := by
              rw [hL2]; simp
            rw [hre] at a3
            omega
          simp only [hguard, ↓reduceDIte]
          rw [unitOf_map (fun ⟨_, _⟩ => rfl)]
          exact ((((((IH _ hie₂).2.2.2.2.2.1).shift hs3 hp3).shift hks hkp).shift hs2 hp2).shift
            hjs hjp).shift (hre ▸ hrs) (hre ▸ hep)
      · have h58' : (byteAt b j != 58) = true := by simpa using h58
        simp only [h58', ↓reduceIte]
        apply skip_none
        split
        · rename_i r₂ h; exact absurd (byteAt_of_lineRest h) h58
        · rfl
  · have h34' : (byteAt b i != 34) = true := by simpa using h34
    simp only [h34', ↓reduceIte]
    exact skip_none (parseMembers_ne_quote (lineRest_ne_head h34))

theorem skip_base {b : ByteArray} {i : USize} (hi : ¬ i < b.usize) : SkipAll b i := by
  have hL := lineRest_of_not_lt hi
  have hb := byteAt_not_lt hi
  have hw := skipWs_not_lt hi
  have hv0 : skipValue b i = 0 := by rw [skipValue]; simp only [hi, ↓reduceDIte]
  have he0 : skipElements b i = 0 := by rw [skipElements]; simp [hv0]
  have hm0 : skipMembers b i = 0 := by rw [skipMembers]; simp [hb]
  have hpe : Json.parseElements [] = none := parseElements_nil
  have hpm : Json.parseMembers [] = none := parseMembers_ne_quote (by simp)
  have hsw : Json.skipWs [] = [] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hL]
  · rw [hv0]; exact skip_none (by rw [Json.parseValue.eq_def])
  · rw [he0]; exact skip_none hpe
  · rw [skipAfterElement]; simp only [hw, hb]
    exact skip_none (parseAfterElement_none (by simp [hsw]) (by simp [hsw]))
  · rw [skipArrayRest]; simp only [hw, hb, USize.le_refl, ↓reduceDIte, he0]
    exact skip_none (by rw [parseArrayRest_eq, hsw]; exact hpe)
  · rw [hm0]; exact skip_none hpm
  · rw [skipAfterMember]; simp only [hw, hb]
    exact skip_none (parseAfterMember_none (by simp [hsw]) (by simp [hsw]))
  · rw [skipObjectRest]; simp only [hw, hb, USize.le_refl, ↓reduceDIte, hm0]
    exact skip_none (by rw [parseObjectRest_eq, hsw]; exact hpm)

/-- **The skippers agree with the parser's readers** at every position. -/
theorem skip_all (b : ByteArray) (i : USize) : SkipAll b i := by
  suffices h : ∀ d, ∀ i : USize, b.size - i.toNat = d → SkipAll b i from h _ i rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd
    by_cases hi : i < b.usize
    · have IH : ∀ j, i < j → SkipAll b j := fun j hj => by
        have h1 := usizeInBounds b i hi
        have h2 := USize.lt_iff_toNat_lt.mp hj
        exact ih (b.size - j.toNat) (by omega) j rfl
      have hV := skipValue_step hi IH
      have hEL := skipElements_step hV IH
      have hMB := skipMembers_step hi IH
      exact ⟨hV, hEL, skipAfterElement_step hi IH, skipArrayRest_step hEL IH, hMB,
        skipAfterMember_step hi IH, skipObjectRest_step hMB IH⟩
    · exact skip_base hi

/-- The `meta` header's value, skipped. -/
def metaRes (b : ByteArray) (v : USize) : ScanRes Unit :=
  if byteAt b v != 123 then .err ⟨v.toNat, .expectedObject⟩
  else if skipValue b v == 0 then .err ⟨v.toNat, .expectedObject⟩
  else .ok () (skipValue b v)

theorem metaRes_agrees (b : ByteArray) (v : USize) :
    Agrees b v (metaRes b v) (valueSpec Json.object? (lineRest b v)) := by
  unfold metaRes
  by_cases h123 : byteAt b v = 123
  · obtain ⟨-, hL, -, -, -⟩ := head_facts h123 (by decide) (by decide)
    have hb : (byteAt b v != 123) = false := by simp [h123]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hV := (skip_all b v).1
    have hs : valueSpec Json.object? (lineRest b v) = unitOf (Json.parseValue (lineRest b v)) := by
      unfold valueSpec unitOf
      rw [hL, parseValue_open_obj]
      cases Json.parseObjectRest (lineRest b (v + 1)) with
      | none => rfl
      | some p => rfl
    rw [hs]
    by_cases h0 : skipValue b v = 0
    · simp only [h0, BEq.rfl, ↓reduceIte]
      rw [h0, skipRes_zero] at hV
      rw [hV.err_inv]; trivial
    · have h0' : (skipValue b v == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte]
      rw [skipRes_ne h0] at hV
      exact hV
  · have hb : (byteAt b v != 123) = true := by simpa using h123
    simp only [hb, ↓reduceIte]
    apply agrees_none
    unfold valueSpec
    cases hp : Json.parseValue (lineRest b v) with
    | none => rfl
    | some p =>
      obtain ⟨j, r⟩ := p
      cases j with
      | obj kvs =>
        obtain ⟨t, ht⟩ := (parseValue_head hp).2 kvs rfl
        exact absurd (byteAt_of_lineRest ht) h123
      | _ => rfl

theorem metaRes_err1 {b : ByteArray} {v : USize} (hb : (byteAt b v != 123) = true) :
    metaRes b v = .err ⟨v.toNat, .expectedObject⟩ := by
  unfold metaRes; simp only [hb, ↓reduceIte]

theorem metaRes_err2 {b : ByteArray} {v : USize} (hb : ¬ (byteAt b v != 123) = true)
    (he : (skipValue b v == 0) = true) : metaRes b v = .err ⟨v.toNat, .expectedObject⟩ := by
  unfold metaRes; simp only [hb, he, Bool.false_eq_true, ↓reduceIte]

theorem metaRes_ok {b : ByteArray} {v : USize} (hb : ¬ (byteAt b v != 123) = true)
    (he : ¬ (skipValue b v == 0) = true) : metaRes b v = .ok () (skipValue b v) := by
  unfold metaRes; simp only [hb, he, Bool.false_eq_true, ↓reduceIte]

/-! ## The `mdata` payload -/

theorem scanMdataExprLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (ex : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanMdataExprLoop b i w seen ex)
      (objSpec (bitTable (keysOf mdataFields) mdataFields) 3 ExprRec.mdata w seen ex (lineRest b i)) := by
  have hfu : bitTable (keysOf mdataFields) mdataFields .kUnknown = none := rfl
  fun_induction scanMdataExprLoop b i w seen ex
  case case1 i w seen ex h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen ex h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen ex h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen ex h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen ex h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen ex h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen ex h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen ex h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup hb =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (metaRes_agrees b _) (metaRes_err1 hb)
  case case12 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup hb e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (metaRes_agrees b _) (metaRes_err2 hb he)
  case case13 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup hb e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (metaRes_agrees b _) (metaRes_ok hb he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case14 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup hb e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (metaRes_agrees b _) (metaRes_ok hb he)) hj
  case case15 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case16 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case17 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case18 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case19 i w seen ex h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case20 i w seen ex h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case21 i w seen ex h => exact obj_end h

theorem scanMdataExpr_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanMdataExpr b v) (valueSpec (fun j => (decodeMdata j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanMdataExprLoop_agrees b (v + 1) true 0 0 (fun h => absurd h (by decide))) (by decide) _

/-! ## The line's case lemmas -/

section LineCases
variable {b : ByteArray} {i : USize} {w : Bool} {seen : UInt32} {st : LineSt}

theorem line_of_obj (e' : ScanErr)
    (h : Agrees b i (.err ⟨0, .expectedObject⟩) (objSpec lineFields 0 lineFin w seen st (lineRest b i))) :
    Agrees b i (.err e' : ScanRes LineRec) (lineSpec w seen st (lineRest b i)) := by
  apply agrees_none; unfold lineSpec; rw [h.err_inv]; rfl

theorem line_ws (hi : i < b.usize) (hws : isWs (b.uget i (usizeInBounds b i hi)) = true)
    {res : ScanRes LineRec} (ih : Agrees b (i + 1) res (lineSpec w seen st (lineRest b (i + 1)))) :
    Agrees b i res (lineSpec w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) ≠ 10 := by intro h; rw [h] at hws; simp [isWs] at hws
  unfold lineSpec at ih ⊢
  rw [lineRest_of_lt hi hc, objSpec_ws lineFields 0 lineFin hws]
  exact ih.step hi hc

theorem line_comma (hi : i < b.usize) (h44 : (b.uget i (usizeInBounds b i hi) == 44) = true)
    (hw : ¬ w = true) (hseen : w = false → seen ≠ 0) {res : ScanRes LineRec}
    (ih : Agrees b (i + 1) res (lineSpec true seen st (lineRest b (i + 1)))) :
    Agrees b i res (lineSpec w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x2C := by simpa using h44
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := by rw [hc]; decide
  have hw' : w = false := by simpa using hw
  subst hw'
  unfold lineSpec at ih ⊢
  rw [lineRest_of_lt hi hc10, hc, objSpec_comma _ _ _ _ _ hseen]
  exact ih.step hi hc10

theorem line_close_err (hi : i < b.usize) (h125 : (b.uget i (usizeInBounds b i hi) == 125) = true)
    (hbad : (w && seen != 0) = true ∨ lineFin st = none) {e : ScanErr} :
    Agrees b i (.err e) (lineSpec w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x7D := by simpa using h125
  apply agrees_none
  unfold lineSpec
  rw [lineRest_of_lt hi (by rw [hc]; decide), hc, objSpec_close]
  rcases hbad with h | h
  · simp [h]
  · simp [h]

theorem line_close_ok (hi : i < b.usize) (h125 : (b.uget i (usizeInBounds b i hi) == 125) = true)
    (h1 : ¬ (w && seen != 0) = true) {r : LineRec} (hr : lineFin st = some r) :
    Agrees b i (.ok r (i + 1)) (lineSpec w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x7D := by simpa using h125
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := by rw [hc]; decide
  obtain ⟨hs, hp⟩ := lineRest_step hi hc10
  unfold lineSpec
  rw [lineRest_of_lt hi hc10, hc, objSpec_close]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, UInt32.and_zero, bne_self_eq_false,
    Option.bind_some, hr, Option.map_some]
  exact ⟨rfl, hs, hp⟩

end LineCases

/-- A slot's value read, as an equation of the specifications. -/
theorem objSpec_read_eq {σ α β : Type} {fields : Key → Option (BitField σ)} {req : UInt32}
    {fin : σ → α} {b : ByteArray} {i : USize} {seen : UInt32} {st : σ}
    (hfu : fields .kUnknown = none) (hi : i < b.usize)
    (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true)
    (hke : ¬ (keyEnd b (i + 1) == 0) = true) (hv : ¬ (valueAt b i (keyEnd b (i + 1)) == i) = true)
    {K : Key} (hk : keyOfMember b i (keyEnd b (i + 1)) = K)
    {m : UInt32} {D : Json → Option β} {set : β → σ → σ}
    (hf : fields K = some (BitField.of m D set))
    (hdup : ¬ (seen &&& m != 0) = true)
    {R : ScanRes β} (hR : Agrees b (valueAt b i (keyEnd b (i + 1))) R
      (valueSpec D (lineRest b (valueAt b i (keyEnd b (i + 1))))))
    {x : β} {e : USize} (hres : R = .ok x e) :
    objSpec fields req fin true seen st (lineRest b i) =
      objSpec fields req fin false (seen ||| m) (set x st) (lineRest b e) ∧
    lineRest b e <:+ lineRest b i ∧ e = posOf b i (lineRest b e) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  subst hres
  have hke' : keyEnd b (i + 1) ≠ 0 := by simpa using hke
  have hv' : valueAt b i (keyEnd b (i + 1)) ≠ i := by simpa using hv
  obtain ⟨hvs, -, hvp⟩ := member_pos hi hc hke' hv'
  obtain ⟨r, hspec, hrs, hep⟩ := hR.ok_inv
  have hre : lineRest b e = r := by rw [hep, lineRest_posOf hrs]
  refine ⟨?_, hre ▸ hrs.trans hvs, ?_⟩
  · rw [objSpec_member fields req fin hfu hi hc, hk]
    have hm : (BitField.of m D set).mask = m := rfl
    simp only [hke, hv, Bool.false_eq_true, ↓reduceIte, hf, hm, hdup]
    rw [bind_read_of, hspec]
    simp only [Option.bind_some]
    rw [hre]
  · rw [hre, hep]
    conv => lhs; rw [hvp]
    exact posOf_shift hvs hrs

theorem line_read_ok {b : ByteArray} {i : USize} {w : Bool} {seen : UInt32} {st : LineSt}
    (hi : i < b.usize) (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true) (hw : ¬ (!w) = true)
    (hke : ¬ (keyEnd b (i + 1) == 0) = true) (hv : ¬ (valueAt b i (keyEnd b (i + 1)) == i) = true)
    {K : Key} (hk : keyOfMember b i (keyEnd b (i + 1)) = K)
    {m : UInt32} {D : Json → Option β} {set : β → LineSt → LineSt}
    (hf : lineFields K = some (BitField.of m D set))
    (hdup : ¬ (seen &&& m != 0) = true)
    {R : ScanRes β} (hR : Agrees b (valueAt b i (keyEnd b (i + 1))) R
      (valueSpec D (lineRest b (valueAt b i (keyEnd b (i + 1))))))
    {x : β} {e : USize} (hres : R = .ok x e) {res : ScanRes LineRec} {seen' : UInt32} {st' : LineSt}
    (ih : Agrees b e res (lineSpec false seen' st' (lineRest b e)))
    (hseen : seen ||| m = seen') (hst : set x st = st') :
    Agrees b i res (lineSpec w seen st (lineRest b i)) := by
  have hw' : w = true := by simpa using hw
  subst hw' hseen hst
  obtain ⟨heq, hs, hp⟩ := objSpec_read_eq (req := 0) (fin := lineFin) (seen := seen) (st := st) rfl hi h34
    hke hv hk hf hdup hR hres
  unfold lineSpec at ih ⊢
  rw [heq]
  exact ih.shift hs hp

/-! ## The seen-bits of the scanner's state -/

theorem idxOf_isSome (k : UInt8) (idx : Nat) : (idxOf k idx).isSome = (k != 0) := by
  unfold idxOf
  by_cases h0 : k = 0
  · subst h0; rfl
  · have : (k == 0) = false := by simpa using h0
    have hb : (k != 0) = true := by simp [bne, this]
    simp only [this, Bool.false_eq_true, ↓reduceIte, hb]
    split <;> (try split) <;> rfl

theorem seenOf_ne_iff (k : UInt8) (idx : Nat) (pl : LinePayload) :
    (seenOf (idxOf k idx, pl.toSpec) != 0) = (k != 0 || !pl.isAbsent) := by
  unfold seenOf
  rw [show (idxOf k idx, pl.toSpec).2 = pl.toSpec from rfl, LinePayload.toSpec_isAbsent]
  rw [show (idxOf k idx, pl).1 = idxOf k idx from rfl, idxOf_isSome]
  generalize (k != 0) = a; generalize pl.isAbsent = p; revert a p; decide

theorem seenOf_ne_zero {st : LineSt} (h : st.1.isSome = true ∨ st.2.isAbsent = false) :
    seenOf st ≠ 0 := by
  unfold seenOf
  rcases h with h | h
  · rw [h]; generalize st.2.isAbsent = p; revert p; decide
  · rw [h]; generalize st.1.isSome = a; revert a; decide

theorem lineFin_mismatch {k : UInt8} {idx : Nat} {pl : LinePayload} (hk3 : k ≤ 3)
    (h0 : pl = .absent → False) (h1 : ∀ r, pl = .name r → k = 1 → False)
    (h2 : ∀ r, pl = .level r → k = 2 → False) (h3 : ∀ r, pl = .expr r → k = 3 → False)
    (h4 : ∀ d, pl = .decl d → k = 0 → False) (h5 : pl = .header → k = 0 → False) :
    lineFin (idxOf k idx, pl.toSpec) = none := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    have h := UInt8.le_iff_toNat_le.mp hk3
    have h3' : (3 : UInt8).toNat = 3 := rfl
    rw [h3'] at h
    have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
    rcases this with h | h | h | h
    · exact .inl (UInt8.toNat_inj.mp h)
    · exact .inr (.inl (UInt8.toNat_inj.mp h))
    · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h)))
    · exact .inr (.inr (.inr (UInt8.toNat_inj.mp h)))
  rcases hk with rfl | rfl | rfl | rfl <;> cases pl <;>
    simp_all [lineFin, closeLine, idxOf, LinePayload.toSpec] <;> rfl

/-! ## The loop -/

/-- **The line loop agrees with the line schema** from every point
inside the line. -/
theorem scanLineLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (idxKind : UInt8) (idx : Nat)
    (pl : LinePayload) (hw : w = false → seenOf (idxOf idxKind idx, pl.toSpec) ≠ 0) (hk3 : idxKind ≤ 3) :
    Agrees b i (scanLineLoop b i w idxKind idx pl)
      (lineSpec w (seenOf (idxOf idxKind idx, pl.toSpec)) (idxOf idxKind idx, pl.toSpec) (lineRest b i)) := by
  have hfu : lineFields .kUnknown = none := rfl
  fun_induction scanLineLoop b i w idxKind idx pl
  case case1 i w k8 idx pl hi c hws ih =>
    exact line_ws hi hws (ih hw hk3)
  case case2 i w k8 idx pl hi c hws h125 hbad =>
    exact line_close_err hi h125 (.inl (by rw [seenOf_ne_iff]; exact hbad))
  case case3 i w idx hi c hws h125 r hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case4 i w idx hi c hws h125 r hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case5 i w idx hi c hws h125 r hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case6 i w idx hi c hws h125 d hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case7 i w idx hi c hws h125 hbad =>
    exact line_close_ok hi h125 (by rw [seenOf_ne_iff]; exact hbad) rfl
  case case8 i w k8 idx hi c hws h125 hbad =>
    exact line_close_err hi h125 (.inr (by first | rfl | simp [lineFin, closeLine]))
  case case9 i w k8 idx pl hi c hws h125 hbad hm hm1 hm2 hm3 hm4 hm5 =>
    exact line_close_err hi h125 (.inr (lineFin_mismatch hk3 hm hm1 hm2 hm3 hm4 hm5))
  case case10 i k8 idx pl hi c hws h125 h44 =>
    exact line_of_obj _ (obj_comma_err hi h44 rfl)
  case case11 i w k8 idx pl hi c hws h125 h44 hnw ih =>
    exact line_comma hi h44 hnw hw (ih (fun h => absurd h (by decide)) hk3)
  case case12 i w k8 idx pl hi c hws h125 h44 h34 hnw =>
    exact line_of_obj _ (obj_quote_notwant hi h34 hnw)
  case case13 i w k8 idx pl hi c hws h125 h44 h34 hnw ke hke =>
    exact line_of_obj _ (obj_nokey hfu hi h34 hnw (.inl hke))
  case case14 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv =>
    exact line_of_obj _ (obj_nokey hfu hi h34 hnw (.inr hv))
  case case15 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_idx, idxOf_isSome]; exact hdup) rfl)
  case case16 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case17 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_idx, idxOf_isSome]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inl (by rw [hk] <;> rfl))) (by rw [hk] <;> decide))
      (by rw [hk]; exact seen_or1 (by rw [idxOf_isSome]; simpa using hdup) _ _) (by rw [hk] <;> rfl)
  case case18 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case19 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_idx, idxOf_isSome]; exact hdup) rfl)
  case case20 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case21 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_idx, idxOf_isSome]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inl (by rw [hk] <;> rfl))) (by rw [hk] <;> decide))
      (by rw [hk]; exact seen_or1 (by rw [idxOf_isSome]; simpa using hdup) _ _) (by rw [hk] <;> rfl)
  case case22 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case23 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_idx, idxOf_isSome]; exact hdup) rfl)
  case case24 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case25 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_idx, idxOf_isSome]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inl (by rw [hk] <;> rfl))) (by rw [hk] <;> decide))
      (by rw [hk]; exact seen_or1 (by rw [idxOf_isSome]; simpa using hdup) _ _) (by rw [hk] <;> rfl)
  case case26 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case27 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case28 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case29 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj n ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case30 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case31 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case32 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case33 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj n ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case34 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case35 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case36 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case37 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj n ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case38 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case39 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case40 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he))
  case case41 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj n ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (natRes_agrees b _) (natRes_ok he) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case42 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case43 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case44 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (pairRes_agrees b _) (pairRes_err hres))
  case case45 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e a d hj hres ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (pairRes_agrees b _) (pairRes_ok hres) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case46 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e a d hj hres =>
    exact absurd (obj_read_progress hi h34 hke hv (pairRes_agrees b _) (pairRes_ok hres)) hj
  case case47 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup xs e hres hx =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (pairRes_agrees b _) (pairRes_bad hres hx))
  case case48 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case49 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (pairRes_agrees b _) (pairRes_err hres))
  case case50 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e a d hj hres ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (pairRes_agrees b _) (pairRes_ok hres) (ih (fun _ => seenOf_ne_zero (.inr (by rw [hk] <;> rfl))) hk3)
      (seen_or2 _ (by simpa using hdup) (by rw [hk] <;> rfl)) (by rw [hk] <;> rfl)
  case case51 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup e a d hj hres =>
    exact absurd (obj_read_progress hi h34 hke hv (pairRes_agrees b _) (pairRes_ok hres)) hj
  case case52 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup xs e hres hx =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (pairRes_agrees b _) (pairRes_bad hres hx))
  case case53 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case54 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanStrName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case55 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanStrName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case56 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanStrName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case57 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case58 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanNumName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case59 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanNumName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case60 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanNumName_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case61 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case62 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanAppExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case63 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanAppExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case64 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanAppExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case65 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case66 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanLamExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case67 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanLamExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case68 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanLamExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case69 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case70 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanForallExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case71 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanForallExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case72 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanForallExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case73 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case74 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanLetExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case75 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanLetExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case76 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanLetExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case77 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case78 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanConstExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case79 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanConstExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case80 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanConstExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case81 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case82 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanProjExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case83 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanProjExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case84 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanProjExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case85 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case86 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanMdataExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case87 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanMdataExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case88 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup r e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanMdataExpr_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case89 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case90 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanQuotedNat_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case91 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup n e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanQuotedNat_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case92 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup n e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanQuotedNat_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case93 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case94 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanString_agrees' b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case95 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup s e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanString_agrees' b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case96 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup s e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanString_agrees' b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case97 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case98 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanAxiomDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case99 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanAxiomDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case100 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanAxiomDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case101 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case102 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanDefDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case103 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanDefDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case104 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanDefDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case105 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case106 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanThmDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case107 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanThmDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case108 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanThmDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case109 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case110 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanOpaqueDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case111 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanOpaqueDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case112 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanOpaqueDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case113 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case114 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanQuotDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case115 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanQuotDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case116 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanQuotDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case117 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case118 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup err hres =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (scanIndDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)))
  case case119 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (scanIndDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres)) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case120 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup d e hres hj =>
    exact absurd (obj_read_progress hi h34 hke hv (scanIndDecl_agrees b _) (by first | exact hres | (rw [hk] at hres; exact hres))) hj
  case case121 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup =>
    exact line_of_obj _ (obj_dup hfu hi h34 hnw hk (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup) rfl)
  case case122 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup hb =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (metaRes_agrees b _) (metaRes_err1 hb))
  case case123 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup hb e he =>
    exact line_of_obj _ (obj_read_err hfu hi h34 hnw hke hv hk rfl (metaRes_agrees b _) (metaRes_err2 hb he))
  case case124 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup hb e he hj ih =>
    exact line_read_ok hi h34 hnw hke hv hk rfl (by (try simp only [BitField.of]); rw [seen_pl, LinePayload.toSpec_isAbsent]; exact hdup)
      (metaRes_agrees b _) (metaRes_ok hb he) (ih (fun _ => seenOf_ne_zero (.inr rfl)) hk3)
      (seen_or2 _ (by simpa using hdup) rfl) rfl
  case case125 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hk hdup hb e he hj =>
    exact absurd (obj_read_progress hi h34 hke hv (metaRes_agrees b _) (metaRes_ok hb he)) hj
  case case126 i w k8 idx pl hi c hws h125 h44 h34 hnw ke v hke hv k hkn hkn1 hkn2 hkn3 hkn4 hkn5 hkn6 hkn7 hkn8 hkn9 hkn10 hkn11 hkn12 hkn13 hkn14 hkn15 hkn16 hkn17 hkn18 hkn19 hkn20 hkn21 hkn22 hkn23 hkn24 hkn25 hkn26 =>
    refine line_of_obj _ (obj_unknown hfu hi h34 hnw ?_)
    show lineFields k = none
    clear_value k
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case127 i w k8 idx pl hi c hws h125 h44 h34 =>
    exact line_of_obj _ (obj_other hi hws h125 h44 h34)
  case case128 i w k8 idx pl hi =>
    exact line_of_obj _ (obj_end hi)

end LeanExport.Scan
