module

import all Verif.LeanExport.Proof.Keys
public import Verif.LeanExport.Proof.Fields
import all Verif.LeanExport.Proof.Fields
public import Verif.LeanExport.Proof.Scalars
import all Verif.LeanExport.Proof.Scalars
import all Verif.LeanExport.Proof.JsonParseCorrect

/-!
# The slot loops are the generic object decode

Every object of the format is read by a slot loop of the scanner, and
specified by `decodeObject` with the kind's field list
(`Verif.LeanExport.Spec.Schema`), which decodes as the list's bit
table with the scanner's bits (`decodeObject_toOption_obj`,
`Verif.LeanExport.Proof.Fields`).  `objSpec` is the specification
at a point inside the object: the rest of its members as the JSON
parser reads them (`objFrom`, by where the loop stands — after `{`,
after a member, after a comma), decoded from the loop's state on.  Each
loop agrees with it (`…Loop_agrees`), by the loop's own induction, one
step lemma per case shape.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-- The rest of an object's members, read from where a slot loop
stands: after its `{` (`w`, nothing seen), after a comma (`w`), or
after a member. -/
def objFrom (w : Bool) (seen : UInt32) (l : List UInt8) :
    Option (List (String × Json) × List UInt8) :=
  if !w then Json.parseAfterMember l
  else if seen == 0 then Json.parseObjectRest l
  else Json.parseMembers (Json.skipWs l)

/-- The specification of a slot loop standing at the line `l`. -/
def objSpec (fields : Key → Option (BitField σ)) (req : UInt32) (fin : σ → α)
    (w : Bool) (seen : UInt32) (st : σ) (l : List UInt8) : Option (α × List UInt8) :=
  (objFrom w seen l).bind fun (kvs, r) => (decodeRest fields req fin kvs seen st).map (·, r)

/-! ### The parser's object readers, non-dependently -/

theorem parseAfterMember_eq (l : List UInt8) :
    Json.parseAfterMember l = match Json.skipWs l with
      | 0x2C :: r => Json.parseMembers (Json.skipWs r)
      | 0x7D :: r => some ([], r)
      | _ => none := by
  rw [Json.parseAfterMember.eq_def]
  split <;> simp_all

theorem parseObjectRest_eq (l : List UInt8) :
    Json.parseObjectRest l = match Json.skipWs l with
      | 0x7D :: r => some ([], r)
      | l' => Json.parseMembers l' := by
  rw [Json.parseObjectRest.eq_def]
  split <;> simp_all

theorem parseMembers_ne_quote {l : List UInt8} (h : ∀ t, l ≠ 0x22 :: t) :
    Json.parseMembers l = none := by
  rw [Json.parseMembers.eq_def]
  split
  · rename_i l₁; exact absurd rfl (h l₁)
  · rfl

theorem skipWs_cons_ws {c : UInt8} (hc : isWs c = true) (l : List UInt8) :
    Json.skipWs (c :: l) = Json.skipWs l := by
  simp [Json.skipWs, isWs_json hc]

theorem skipWs_cons_not {c : UInt8} (hc : Json.isWs c = false) (l : List UInt8) :
    Json.skipWs (c :: l) = c :: l := by
  simp [Json.skipWs, hc]

theorem isWs_json_false {c : UInt8} (hws : isWs c = false) (h10 : c ≠ 10) : Json.isWs c = false :=
  not_isWs_json hws h10

theorem objFrom_cons_ws {c : UInt8} (hc : isWs c = true) (w : Bool) (seen : UInt32) (l : List UInt8) :
    objFrom w seen (c :: l) = objFrom w seen l := by
  unfold objFrom
  rw [parseAfterMember_eq, parseAfterMember_eq, parseObjectRest_eq, parseObjectRest_eq,
    skipWs_cons_ws hc]

theorem objFrom_true_quote (seen : UInt32) (t : List UInt8) :
    objFrom true seen (0x22 :: t) = Json.parseMembers (0x22 :: t) := by
  have hn : Json.skipWs (0x22 :: t) = 0x22 :: t := skipWs_cons_not (by decide) t
  unfold objFrom
  by_cases hs : seen = 0
  · subst hs; simp [parseObjectRest_eq, hn]
  · have : (seen == 0) = false := by simpa using hs
    simp [this, hn]

section Steps
variable {σ α : Type} (fields : Key → Option (BitField σ)) (req : UInt32) (fin : σ → α)

theorem objSpec_ws {c : UInt8} (hc : isWs c = true) (w : Bool) (seen : UInt32) (st : σ)
    (l : List UInt8) :
    objSpec fields req fin w seen st (c :: l) = objSpec fields req fin w seen st l := by
  unfold objSpec; rw [objFrom_cons_ws hc]

theorem objSpec_close (w : Bool) (seen : UInt32) (st : σ) (l : List UInt8) :
    objSpec fields req fin w seen st (0x7D :: l) =
      if w && seen != 0 then none
      else if (seen &&& req) != req then none else some (fin st, l) := by
  have hn : Json.skipWs (0x7D :: l) = 0x7D :: l := skipWs_cons_not (by decide) l
  unfold objSpec objFrom
  cases w with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, parseAfterMember_eq, hn, Option.bind_some,
      Bool.false_and, Bool.false_eq_true]
    simp [decodeRest, decodeBits]
  | true =>
    by_cases hs : seen = 0
    · subst hs
      simp [parseObjectRest_eq, hn, decodeRest, decodeBits]
    · have : (seen == 0) = false := by simpa using hs
      simp [this, hn, parseMembers_ne_quote, hs]

theorem objSpec_comma (w : Bool) (seen : UInt32) (hw : w = false → seen ≠ 0) (st : σ)
    (l : List UInt8) :
    objSpec fields req fin w seen st (0x2C :: l) =
      if w then none else objSpec fields req fin true seen st l := by
  have hn : Json.skipWs (0x2C :: l) = 0x2C :: l := skipWs_cons_not (by decide) l
  unfold objSpec objFrom
  cases w with
  | false =>
    have : (seen == 0) = false := by simpa using hw rfl
    simp [parseAfterMember_eq, hn, this]
  | true =>
    by_cases hs : seen = 0
    · subst hs
      simp [parseObjectRest_eq, hn, parseMembers_ne_quote]
    · have : (seen == 0) = false := by simpa using hs
      simp [this, hn, parseMembers_ne_quote]

theorem objSpec_quote_notwant (seen : UInt32) (st : σ) (l : List UInt8) :
    objSpec fields req fin false seen st (0x22 :: l) = none := by
  have hn : Json.skipWs (0x22 :: l) = 0x22 :: l := skipWs_cons_not (by decide) l
  simp [objSpec, objFrom, parseAfterMember_eq, hn]

theorem objSpec_other {c : UInt8} (hws : isWs c = false) (h1 : c ≠ 0x7D) (h2 : c ≠ 0x2C)
    (h3 : c ≠ 0x22) (h4 : c ≠ 10) (w : Bool) (seen : UInt32) (st : σ) (l : List UInt8) :
    objSpec fields req fin w seen st (c :: l) = none := by
  have hn : Json.skipWs (c :: l) = c :: l := skipWs_cons_not (isWs_json_false hws h4) l
  unfold objSpec objFrom
  cases w with
  | false => simp [parseAfterMember_eq, hn, h1, h2]
  | true =>
    by_cases hs : seen = 0
    · subst hs; simp [parseObjectRest_eq, hn, h1, parseMembers_ne_quote, h3]
    · have : (seen == 0) = false := by simpa using hs
      simp [this, hn, parseMembers_ne_quote, h3]

theorem objSpec_nil (w : Bool) (seen : UInt32) (st : σ) :
    objSpec fields req fin w seen st [] = none := by
  unfold objSpec objFrom
  cases w with
  | false => simp [parseAfterMember_eq, Json.skipWs]
  | true =>
    by_cases hs : seen = 0
    · subst hs; simp [parseObjectRest_eq, Json.skipWs, parseMembers_ne_quote]
    · have : (seen == 0) = false := by simpa using hs
      simp [this, Json.skipWs, parseMembers_ne_quote]

/-- The member step, read through the scanner's key, colon and value
positions. -/
theorem objSpec_member (hfu : fields .kUnknown = none) {b : ByteArray} {i : USize}
    (hi : i < b.usize) (hc : b.uget i (usizeInBounds b i hi) = 0x22) (seen : UInt32) (st : σ) :
    objSpec fields req fin true seen st (lineRest b i) =
      if keyEnd b (i + 1) == 0 then none
      else if valueAt b i (keyEnd b (i + 1)) == i then none
      else
        match fields (keyOfMember b i (keyEnd b (i + 1))) with
        | none => none
        | some f =>
          if (seen &&& f.mask) != 0 then none
          else
            (Json.parseValue (lineRest b (valueAt b i (keyEnd b (i + 1))))).bind fun (jv, r₃) =>
              (f.read jv st).bind fun st' => objSpec fields req fin false (seen ||| f.mask) st' r₃ := by
  have hL := lineRest_of_lt hi (by rw [hc]; decide)
  rw [hc] at hL
  rw [hL]
  unfold objSpec
  rw [objFrom_true_quote, Json.parseMembers_eq]
  by_cases hk0 : keyEnd b (i + 1) = 0
  · simp [hk0, keyEnd_zero hi hk0]
  have hk0' : (keyEnd b (i + 1) == 0) = false := by simpa using hk0
  simp only [hk0', Bool.false_eq_true, ↓reduceIte]
  obtain ⟨body, hbody, hkm, hsuf, hpos, hke⟩ := member_key rfl hk0
  obtain ⟨hvi, hvn⟩ := valueAt_spec b i (keyEnd b (i + 1)) hi hke hpos hsuf
  have hps : Json.parseStringRest (lineRest b (i + 1)) =
      (Json.unescape body).map (·, lineRest b (keyEnd b (i + 1) + 1)) := by
    unfold Json.parseStringRest; rw [hbody]
  rw [hps, hkm]
  cases hu : Json.unescape body with
  | none =>
    simp only [Option.map_none, hfu]
    split <;> rfl
  | some k =>
    simp only [Option.map_some]
    by_cases hv : valueAt b i (keyEnd b (i + 1)) = i
    · have := hvi hv
      simp only [hv, BEq.rfl, ↓reduceIte]
      first
        | rfl
        | (split
           · rename_i r₂ h; exact absurd h (this r₂)
           · rfl)
    · have hv' : (valueAt b i (keyEnd b (i + 1)) == i) = false := by simpa using hv
      simp only [hv', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r₂, hcol, hsk, hvs, hvp⟩ := hvn hv
      simp only [hcol]
      rw [hsk]
      cases hpv : Json.parseValue (lineRest b (valueAt b i (keyEnd b (i + 1)))) with
      | none =>
        simp only [Option.bind_none]
        split
        · rfl
        · split <;> rfl
      | some p =>
        obtain ⟨jv, r₃⟩ := p
        have hguard : r₃.length < (lineRest b (i + 1)).length := by
          have h1 := (parseValue_suffix hpv).length_le
          have h2 := hvs.length_le
          have h3 := hsuf.length_le
          have h4 : (lineRest b (keyEnd b (i + 1) + 1)).length < (lineRest b (i + 1)).length := by
            have := Json.strBody_length hbody; exact this
          have h5 := parseValue_length hpv
          omega
        simp only [hguard, ↓reduceDIte, Option.bind_some]
        cases hf : fields (Key.ofString k) with
        | none =>
          cases hpa : Json.parseAfterMember r₃ with
          | none => rfl
          | some q => obtain ⟨kvs, r⟩ := q; simp [decodeRest_cons, hf]
        | some f =>
          simp only
          by_cases hd : ((seen &&& f.mask) != 0) = true
          · simp only [hd, ↓reduceIte]
            cases hpa : Json.parseAfterMember r₃ with
            | none => rfl
            | some q => obtain ⟨kvs, r⟩ := q; simp [decodeRest_cons, hf, hd]
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            cases hpa : Json.parseAfterMember r₃ with
            | none => cases f.read jv st <;> simp [objFrom, hpa]
            | some q =>
              obtain ⟨kvs, r⟩ := q
              simp only [Option.map_some, Option.bind_some, decodeRest_cons, hf, hd,
                Bool.false_eq_true, ↓reduceIte]
              cases f.read jv st <;> simp [objFrom, hpa]

/-- Where a member's value stands. -/
theorem member_pos {b : ByteArray} {i : USize} (hi : i < b.usize)
    (hc : b.uget i (usizeInBounds b i hi) = 0x22) (h0 : keyEnd b (i + 1) ≠ 0)
    (hv : valueAt b i (keyEnd b (i + 1)) ≠ i) :
    lineRest b (valueAt b i (keyEnd b (i + 1))) <:+ lineRest b i ∧
    (lineRest b (valueAt b i (keyEnd b (i + 1)))).length < (lineRest b i).length ∧
    valueAt b i (keyEnd b (i + 1)) = posOf b i (lineRest b (valueAt b i (keyEnd b (i + 1)))) := by
  have hL := lineRest_of_lt hi (by rw [hc]; decide)
  obtain ⟨body, hbody, _, hsuf, hpos, hke⟩ := member_key rfl h0
  obtain ⟨-, hvn⟩ := valueAt_spec b i (keyEnd b (i + 1)) hi hke hpos hsuf
  obtain ⟨r₂, -, -, hvs, hvp⟩ := hvn hv
  have h1 : lineRest b (i + 1) <:+ lineRest b i := by rw [hL]; exact List.suffix_cons _ _
  have h2 : i + 1 = posOf b i (lineRest b (i + 1)) := by
    refine ((posOf_eq_iff h1).mpr ?_)
    rw [hL, usizeStep b i hi]; simp
  have hlen := Json.strBody_length hbody
  refine ⟨hvs.trans (hsuf.trans h1), ?_, ?_⟩
  · have := hvs.length_le
    rw [hL]; simp; omega
  · calc valueAt b i (keyEnd b (i + 1))
        = posOf b (keyEnd b (i + 1) + 1) (lineRest b (valueAt b i (keyEnd b (i + 1)))) := hvp
      _ = posOf b (posOf b (i + 1) (lineRest b (keyEnd b (i + 1) + 1)))
            (lineRest b (valueAt b i (keyEnd b (i + 1)))) := by rw [← hpos]
      _ = posOf b (i + 1) (lineRest b (valueAt b i (keyEnd b (i + 1)))) := posOf_shift hsuf hvs
      _ = posOf b (posOf b i (lineRest b (i + 1))) (lineRest b (valueAt b i (keyEnd b (i + 1)))) := by
            rw [← h2]
      _ = posOf b i (lineRest b (valueAt b i (keyEnd b (i + 1)))) :=
            posOf_shift h1 (hvs.trans hsuf)

end Steps

/-- A reader's result read into a bind: the specification's bind is the
scanner's, at the rest of the line where the scanner stops. -/
theorem Agrees.bind {b : ByteArray} {v : USize} {res : ScanRes β}
    {spec : Option (β × List UInt8)} (h : Agrees b v res spec) (G : β → List UInt8 → Option γ) :
    spec.bind (fun (x, r) => G x r) =
      match res with
      | .ok x e => G x (lineRest b e)
      | .err _ => none := by
  cases res with
  | err e => cases spec with
    | none => rfl
    | some p => exact absurd h (by simp [Agrees])
  | ok x e => cases spec with
    | none => exact absurd h (by simp [Agrees])
    | some p =>
      obtain ⟨y, r⟩ := p
      obtain ⟨rfl, hr, rfl⟩ := h
      simp [lineRest_posOf hr]

theorem bind_read_of (D : Json → Option β) (set : β → σ → σ) (m : UInt32) (st : σ)
    (l : List UInt8) (G : σ → List UInt8 → Option γ) :
    (Json.parseValue l).bind (fun (jv, r₃) => ((BitField.of m D set).read jv st).bind fun st' => G st' r₃) =
      (valueSpec D l).bind (fun (x, r) => G (set x st) r) := by
  unfold valueSpec BitField.of
  cases Json.parseValue l with
  | none => rfl
  | some p =>
    obtain ⟨jv, r⟩ := p
    simp only [Option.bind_some]
    cases D jv <;> rfl

/-! ## The cases of a slot loop

One lemma per case shape of the loops' functional induction, stated
with the case's own hypotheses. -/

section Cases
variable {σ α : Type} {fields : Key → Option (BitField σ)} {req : UInt32} {fin : σ → α}
  {b : ByteArray} {i : USize} {w : Bool} {seen : UInt32} {st : σ}

/-- A step over a byte of the line. -/
theorem Agrees.step {res : ScanRes β} {spec : Option (β × List UInt8)} (hi : i < b.usize)
    (hc : b.uget i (usizeInBounds b i hi) ≠ 10) (h : Agrees b (i + 1) res spec) :
    Agrees b i res spec := by
  have hL := lineRest_of_lt hi hc
  have h1 : lineRest b (i + 1) <:+ lineRest b i := by rw [hL]; exact List.suffix_cons _ _
  refine h.shift h1 ((posOf_eq_iff h1).mpr ?_)
  rw [hL, usizeStep b i hi]; simp

theorem lineRest_step {b : ByteArray} {i : USize} (hi : i < b.usize)
    (hc : b.uget i (usizeInBounds b i hi) ≠ 10) :
    lineRest b (i + 1) <:+ lineRest b i ∧ i + 1 = posOf b i (lineRest b (i + 1)) := by
  have hL := lineRest_of_lt hi hc
  have h1 : lineRest b (i + 1) <:+ lineRest b i := by rw [hL]; exact List.suffix_cons _ _
  refine ⟨h1, (posOf_eq_iff h1).mpr ?_⟩
  rw [hL, usizeStep b i hi]; simp

theorem Agrees.ok_inv {res : β} {e : USize} {spec : Option (β × List UInt8)}
    (h : Agrees b i (.ok res e) spec) :
    ∃ r, spec = some (res, r) ∧ r <:+ lineRest b i ∧ e = posOf b i r := by
  cases spec with
  | none => exact absurd h (by simp [Agrees])
  | some p =>
    obtain ⟨y, r⟩ := p
    obtain ⟨rfl, hr, rfl⟩ := h
    exact ⟨r, rfl, hr, rfl⟩

theorem Agrees.err_inv {e : ScanErr} {spec : Option (β × List UInt8)}
    (h : Agrees b i (.err e) spec) : spec = none := by
  cases spec with
  | none => rfl
  | some p => exact absurd h (by simp [Agrees])

theorem agrees_none {e : ScanErr} {spec : Option (β × List UInt8)} (h : spec = none) :
    Agrees b i (.err e) spec := by
  subst h; trivial

theorem obj_ws (hi : i < b.usize) (hws : isWs (b.uget i (usizeInBounds b i hi)) = true)
    {res : ScanRes α} (ih : Agrees b (i + 1) res (objSpec fields req fin w seen st (lineRest b (i + 1)))) :
    Agrees b i res (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) ≠ 10 := by intro h; rw [h] at hws; simp [isWs] at hws
  rw [lineRest_of_lt hi hc, objSpec_ws fields req fin hws]
  exact ih.step hi hc

theorem obj_close_err (hi : i < b.usize) (h125 : (b.uget i (usizeInBounds b i hi) == 125) = true)
    (_hws : ¬ isWs (b.uget i (usizeInBounds b i hi)) = true)
    (hbad : (w && seen != 0) = true ∨ (seen &&& req != req) = true) {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x7D := by simpa using h125
  apply agrees_none
  rw [lineRest_of_lt hi (by rw [hc]; decide), hc, objSpec_close]
  rcases hbad with h | h
  · simp [h]
  · split <;> simp_all

theorem obj_close_ok (hi : i < b.usize) (h125 : (b.uget i (usizeInBounds b i hi) == 125) = true)
    (h1 : ¬ (w && seen != 0) = true) (h2 : ¬ (seen &&& req != req) = true) {r : α}
    (hr : fin st = r) :
    Agrees b i (.ok r (i + 1)) (objSpec fields req fin w seen st (lineRest b i)) := by
  subst hr
  have hc : b.uget i (usizeInBounds b i hi) = 0x7D := by simpa using h125
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := by rw [hc]; decide
  obtain ⟨hs, hp⟩ := lineRest_step hi hc10
  rw [lineRest_of_lt hi hc10, hc, objSpec_close]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, hs, hp⟩

theorem obj_comma_err (hi : i < b.usize) (h44 : (b.uget i (usizeInBounds b i hi) == 44) = true)
    (hw : w = true) {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x2C := by simpa using h44
  apply agrees_none
  subst hw
  rw [lineRest_of_lt hi (by rw [hc]; decide), hc, objSpec_comma _ _ _ _ _ (by simp)]
  rfl

theorem obj_comma (hi : i < b.usize) (h44 : (b.uget i (usizeInBounds b i hi) == 44) = true)
    (hw : ¬ w = true) (hseen : w = false → seen ≠ 0) {res : ScanRes α}
    (ih : Agrees b (i + 1) res (objSpec fields req fin true seen st (lineRest b (i + 1)))) :
    Agrees b i res (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x2C := by simpa using h44
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := by rw [hc]; decide
  have hw' : w = false := by simpa using hw
  subst hw'
  rw [lineRest_of_lt hi hc10, hc, objSpec_comma _ _ _ _ _ hseen]
  exact ih.step hi hc10

theorem obj_quote_notwant (hi : i < b.usize) (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true)
    (hw : (!w) = true) {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  have hw' : w = false := by simpa using hw
  subst hw'
  apply agrees_none
  rw [lineRest_of_lt hi (by rw [hc]; decide), hc, objSpec_quote_notwant]

theorem obj_other (hi : i < b.usize) (hws : ¬ isWs (b.uget i (usizeInBounds b i hi)) = true)
    (h125 : ¬ (b.uget i (usizeInBounds b i hi) == 125) = true)
    (h44 : ¬ (b.uget i (usizeInBounds b i hi) == 44) = true)
    (h34 : ¬ (b.uget i (usizeInBounds b i hi) == 34) = true) {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  apply agrees_none
  by_cases h10 : b.uget i (usizeInBounds b i hi) = 10
  · rw [lineRest_nl hi h10, objSpec_nil]
  · rw [lineRest_of_lt hi h10]
    exact objSpec_other fields req fin (by simpa using hws) (by simpa using h125)
      (by simpa using h44) (by simpa using h34) h10 w seen st _

theorem obj_end (hi : ¬ i < b.usize) {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  apply agrees_none
  rw [lineRest_of_not_lt hi, objSpec_nil]

/-- The key or the colon is missing. -/
theorem obj_nokey (hfu : fields .kUnknown = none) (hi : i < b.usize)
    (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true) (hw : ¬ (!w) = true)
    (hbad : (keyEnd b (i + 1) == 0) = true ∨ (valueAt b i (keyEnd b (i + 1)) == i) = true)
    {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  have hw' : w = true := by simpa using hw
  subst hw'
  apply agrees_none
  rw [objSpec_member fields req fin hfu hi hc]
  rcases hbad with h | h <;> simp [h]

/-- A key the kind does not have. -/
theorem obj_unknown (hfu : fields .kUnknown = none) (hi : i < b.usize)
    (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true) (hw : ¬ (!w) = true)
    (hf : fields (keyOfMember b i (keyEnd b (i + 1))) = none) {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  have hw' : w = true := by simpa using hw
  subst hw'
  apply agrees_none
  rw [objSpec_member fields req fin hfu hi hc]
  simp [hf]

/-- A key the object has already seen. -/
theorem obj_dup (hfu : fields .kUnknown = none) (hi : i < b.usize)
    (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true) (hw : ¬ (!w) = true)
    {K : Key} (hk : keyOfMember b i (keyEnd b (i + 1)) = K) {m : UInt32}
    (hdup : (seen &&& m != 0) = true) (hm : (fields K).map BitField.mask = some m) {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  have hw' : w = true := by simpa using hw
  subst hw'
  apply agrees_none
  rw [objSpec_member fields req fin hfu hi hc, hk]
  cases hf : fields K with
  | none => rw [hf] at hm; cases hm
  | some f =>
    rw [hf] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    subst hm
    simp [hdup]

/-- A slot whose value a reader `R` reads, failing. -/
theorem obj_read_err (hfu : fields .kUnknown = none) (hi : i < b.usize)
    (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true) (hw : ¬ (!w) = true)
    (hke : ¬ (keyEnd b (i + 1) == 0) = true) (hv : ¬ (valueAt b i (keyEnd b (i + 1)) == i) = true)
    {K : Key} (hk : keyOfMember b i (keyEnd b (i + 1)) = K)
    {m : UInt32} {D : Json → Option β} {set : β → σ → σ}
    (hf : fields K = some (BitField.of m D set))
    {R : ScanRes β} (hR : Agrees b (valueAt b i (keyEnd b (i + 1))) R
      (valueSpec D (lineRest b (valueAt b i (keyEnd b (i + 1))))))
    {e' : ScanErr} (hres : R = .err e') {e : ScanErr} :
    Agrees b i (.err e) (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  have hw' : w = true := by simpa using hw
  subst hw' hres
  apply agrees_none
  rw [objSpec_member fields req fin hfu hi hc, hk]
  simp only [hke, hv, Bool.false_eq_true, ↓reduceIte, hf]
  split
  · rfl
  · rw [bind_read_of, hR.err_inv]; rfl

/-- A slot whose value a reader `R` reads, and the loop going on. -/
theorem obj_read_ok (hfu : fields .kUnknown = none) (hi : i < b.usize)
    (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true) (hw : ¬ (!w) = true)
    (hke : ¬ (keyEnd b (i + 1) == 0) = true) (hv : ¬ (valueAt b i (keyEnd b (i + 1)) == i) = true)
    {K : Key} (hk : keyOfMember b i (keyEnd b (i + 1)) = K)
    {m : UInt32} {D : Json → Option β} {set : β → σ → σ}
    (hf : fields K = some (BitField.of m D set))
    (hdup : ¬ (seen &&& m != 0) = true)
    {R : ScanRes β} (hR : Agrees b (valueAt b i (keyEnd b (i + 1))) R
      (valueSpec D (lineRest b (valueAt b i (keyEnd b (i + 1))))))
    {x : β} {e : USize} (hres : R = .ok x e) {res : ScanRes α} {st' : σ}
    (ih : Agrees b e res (objSpec fields req fin false (seen ||| m) st' (lineRest b e)))
    (hst : set x st = st') :
    Agrees b i res (objSpec fields req fin w seen st (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  have hw' : w = true := by simpa using hw
  subst hw' hres
  have hke' : keyEnd b (i + 1) ≠ 0 := by simpa using hke
  have hv' : valueAt b i (keyEnd b (i + 1)) ≠ i := by simpa using hv
  obtain ⟨hvs, -, hvp⟩ := member_pos hi hc hke' hv'
  subst hst
  obtain ⟨r, hspec, hrs, hep⟩ := hR.ok_inv
  rw [objSpec_member fields req fin hfu hi hc, hk]
  have hm : (BitField.of m D set).mask = m := rfl
  simp only [hke, hv, Bool.false_eq_true, ↓reduceIte, hf, hm, hdup]
  rw [bind_read_of, hspec]
  have hre : lineRest b e = r := by rw [hep, lineRest_posOf hrs]
  simp only [Option.bind_some]
  rw [← hre]
  refine ih.shift (hre ▸ hrs.trans hvs) ?_
  rw [hre, hep]
  conv => lhs; rw [hvp]
  exact posOf_shift hvs hrs

/-- The progress guard of a slot is never false. -/
theorem obj_read_progress (hi : i < b.usize)
    (h34 : (b.uget i (usizeInBounds b i hi) == 34) = true)
    (hke : ¬ (keyEnd b (i + 1) == 0) = true) (hv : ¬ (valueAt b i (keyEnd b (i + 1)) == i) = true)
    {D : Json → Option β} {R : ScanRes β}
    (hR : Agrees b (valueAt b i (keyEnd b (i + 1))) R
      (valueSpec D (lineRest b (valueAt b i (keyEnd b (i + 1))))))
    {x : β} {e : USize} (hres : R = .ok x e) : i < e := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x22 := by simpa using h34
  have hke' : keyEnd b (i + 1) ≠ 0 := by simpa using hke
  have hv' : valueAt b i (keyEnd b (i + 1)) ≠ i := by simpa using hv
  obtain ⟨hvs, hvl, hvp⟩ := member_pos hi hc hke' hv'
  subst hres
  obtain ⟨_, -, hrs, hep⟩ := hR.ok_inv
  have h1 := toNat_posOf hrs
  have h2 := toNat_posOf hvs
  rw [← hep] at h1
  rw [← hvp] at h2
  have := hrs.length_le
  rw [USize.lt_iff_toNat_lt]; omega

end Cases

/-! ## The loops -/

theorem natRes_err {b : ByteArray} {v : USize} (h : (numEnd b v == v) = true) :
    natRes b v = .err ⟨v.toNat, .expectedNat⟩ := by
  simp [natRes, h]

theorem natRes_ok {b : ByteArray} {v : USize} (h : ¬ (numEnd b v == v) = true) :
    natRes b v = .ok (readNatAt b v (numEnd b v)) (numEnd b v) := by
  simp [natRes, h]

theorem or_mask_ne_zero {seen m : UInt32} (h : m ≠ 0) : seen ||| m ≠ 0 := by
  intro h0
  apply h
  have := congrArg UInt32.toNat h0
  simp only [UInt32.toNat_or, UInt32.toNat_zero] at this
  have h2 : m.toNat ≤ seen.toNat ||| m.toNat := Nat.right_le_or
  apply UInt32.toNat_inj.mp; simp; omega

theorem scanString_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanString b v) (valueSpec Json.str? (lineRest b v)) := by
  rw [valueSpec_str]; exact scanString_agrees b v

theorem scanBool_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanBool b v) (valueSpec Json.bool? (lineRest b v)) := scanBool_agrees b v

theorem scanBinderInfo_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanBinderInfo b v) (valueSpec Json.binderInfo? (lineRest b v)) :=
  scanBinderInfo_agrees b v

/-! ## The list loops -/

/-- The rest of an array's elements, read from where a list loop
stands: after its `[` (`w`, nothing read), after a comma (`w`), or
after an element. -/
def arrFrom (w empty : Bool) (l : List UInt8) : Option (List Json × List UInt8) :=
  if !w then Json.parseAfterElement l
  else if empty then Json.parseArrayRest l
  else Json.parseElements (Json.skipWs l)

/-- The specification of a list loop with the items `acc` read (newest
first), standing at the line `l`. -/
def arrSpec (D : Json → Option β) (w : Bool) (acc : List β) (l : List UInt8) :
    Option (List β × List UInt8) :=
  (arrFrom w acc.isEmpty l).bind fun (xs, r) => (xs.mapM D).map fun ys => (acc.reverse ++ ys, r)

theorem parseAfterElement_eq (l : List UInt8) :
    Json.parseAfterElement l = match Json.skipWs l with
      | 0x2C :: r => Json.parseElements (Json.skipWs r)
      | 0x5D :: r => some ([], r)
      | _ => none := by
  rw [Json.parseAfterElement.eq_def]
  split <;> simp_all

theorem parseArrayRest_eq (l : List UInt8) :
    Json.parseArrayRest l = match Json.skipWs l with
      | 0x5D :: r => some ([], r)
      | l' => Json.parseElements l' := by
  rw [Json.parseArrayRest.eq_def]
  split <;> simp_all

theorem arrFrom_cons_ws {c : UInt8} (hc : isWs c = true) (w e : Bool) (l : List UInt8) :
    arrFrom w e (c :: l) = arrFrom w e l := by
  unfold arrFrom
  rw [parseAfterElement_eq, parseAfterElement_eq, parseArrayRest_eq, parseArrayRest_eq,
    skipWs_cons_ws hc]

theorem parseElements_nil : Json.parseElements [] = none := by
  rw [Json.parseElements_eq]; rw [Json.parseValue.eq_def]

theorem parseValue_closing {c : UInt8} (hc : c = 0x5D ∨ c = 0x2C) (t : List UInt8) :
    Json.parseValue (c :: t) = none := by
  rw [Json.parseValue.eq_def]
  rcases hc with rfl | rfl <;>
    simp [Json.parseNumber, Json.parseInt, Json.isDigit]

theorem parseElements_closing {c : UInt8} (hc : c = 0x5D ∨ c = 0x2C) (t : List UInt8) :
    Json.parseElements (c :: t) = none := by
  rw [Json.parseElements_eq, parseValue_closing hc]

/-- Reading an element: the item's value, then the rest after it. -/
theorem parseElements_item (l : List UInt8) :
    Json.parseElements l = (Json.parseValue l).bind fun (v, r) =>
      (Json.parseAfterElement r).map fun (vs, r) => (v :: vs, r) := by
  rw [Json.parseElements_eq]
  cases h : Json.parseValue l with
  | none => rfl
  | some p =>
    obtain ⟨v, r⟩ := p
    simp only [Option.bind_some, parseValue_length h, ↓reduceIte]

/-- A value's first byte: a number starts with a digit or `-`, an object with `{`. -/
theorem parseValue_head {l r : List UInt8} {v : Json} (h : Json.parseValue l = some (v, r)) :
    (∀ n, v = .num n → ∃ c t, l = c :: t ∧ (c = 0x2D ∨ isDigit c = true)) ∧
    (∀ kvs, v = .obj kvs → ∃ t, l = 0x7B :: t) := by
  obtain ⟨s, rfl, hv⟩ := Json.parseValue_sound h
  refine ⟨fun n hn => ?_, fun kvs hk => ?_⟩
  · subst hn
    cases hv with
    | num hn =>
      obtain ⟨c, t, rfl, hc⟩ := hn.head
      refine ⟨c, t ++ r, rfl, ?_⟩
      rcases hc with h | h
      · exact .inl h
      · exact .inr ((isDigit_json ▸ (Json.isDigit_iff c).mpr h))
  · subst hk
    cases hv with
    | emptyObj _ => exact ⟨_, rfl⟩
    | @obj w₁ s' w₂ kvs' _ _ _ => exact ⟨w₁ ++ s' ++ w₂ ++ 0x7D :: r, by simp⟩

theorem nat_other {b : ByteArray} {i : USize} (hi : i < b.usize)
    (hd : ¬ (isDigit (b.uget i (usizeInBounds b i hi)) || b.uget i (usizeInBounds b i hi) == 45) = true) :
    ∀ v r, Json.parseValue (lineRest b i) = some (v, r) → Json.nat? v = none := by
  intro v r hv
  cases v with
  | num n =>
    obtain ⟨c, t, hl, hc⟩ := (parseValue_head hv).1 n rfl
    exfalso; apply hd
    by_cases h10 : b.uget i (usizeInBounds b i hi) = 10
    · rw [lineRest_nl hi h10] at hl; cases hl
    · rw [lineRest_of_lt hi h10] at hl
      simp only [List.cons.injEq] at hl
      rw [hl.1]; rcases hc with h | h <;> simp [h]
  | _ => rfl

theorem obj_other_head {b : ByteArray} {i : USize} (hi : i < b.usize)
    (hd : ¬ (b.uget i (usizeInBounds b i hi) == 123) = true)
    (f : Json → Except DecodeErr α) (hf : ∀ j, (∀ kvs, j ≠ .obj kvs) → (f j).toOption = none) :
    ∀ v r, Json.parseValue (lineRest b i) = some (v, r) → (f v).toOption = none := by
  intro v r hv
  apply hf
  intro kvs hk
  obtain ⟨t, hl⟩ := (parseValue_head hv).2 kvs hk
  apply hd
  by_cases h10 : b.uget i (usizeInBounds b i hi) = 10
  · rw [lineRest_nl hi h10] at hl; cases hl
  · rw [lineRest_of_lt hi h10] at hl
    simp only [List.cons.injEq] at hl
    rw [hl.1]; rfl

section ListCases
variable {β : Type} {D : Json → Option β} {b : ByteArray} {i : USize} {w : Bool} {acc : List β}

theorem arr_ws (hi : i < b.usize) (hws : isWs (b.uget i (usizeInBounds b i hi)) = true)
    {res : ScanRes (List β)} (ih : Agrees b (i + 1) res (arrSpec D w acc (lineRest b (i + 1)))) :
    Agrees b i res (arrSpec D w acc (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) ≠ 10 := by intro h; rw [h] at hws; simp [isWs] at hws
  rw [lineRest_of_lt hi hc]
  unfold arrSpec; rw [arrFrom_cons_ws hws]
  exact ih.step hi hc

theorem arr_close (hi : i < b.usize) (h93 : (b.uget i (usizeInBounds b i hi) == 93) = true)
    (hw : ¬ (w && !acc.isEmpty) = true) :
    Agrees b i (.ok acc.reverse (i + 1)) (arrSpec D w acc (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x5D := by simpa using h93
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := by rw [hc]; decide
  obtain ⟨hs, hp⟩ := lineRest_step hi hc10
  have hn : Json.skipWs (0x5D :: lineRest b (i + 1)) = 0x5D :: lineRest b (i + 1) :=
    skipWs_cons_not (by decide) _
  have : arrSpec D w acc (lineRest b i) = some (acc.reverse, lineRest b (i + 1)) := by
    rw [lineRest_of_lt hi hc10, hc]
    unfold arrSpec arrFrom
    cases w with
    | false => simp [parseAfterElement_eq, hn]
    | true =>
      cases acc with
      | nil => simp [parseArrayRest_eq, hn]
      | cons _ _ => simp at hw
  rw [this]
  exact ⟨rfl, hs, hp⟩

theorem arr_close_err (hi : i < b.usize) (h93 : (b.uget i (usizeInBounds b i hi) == 93) = true)
    (hw : (w && !acc.isEmpty) = true) {e : ScanErr} :
    Agrees b i (.err e) (arrSpec D w acc (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x5D := by simpa using h93
  have hn : Json.skipWs (0x5D :: lineRest b (i + 1)) = 0x5D :: lineRest b (i + 1) :=
    skipWs_cons_not (by decide) _
  apply agrees_none
  rw [lineRest_of_lt hi (by rw [hc]; decide), hc]
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨rfl, hne⟩ := hw
  unfold arrSpec arrFrom
  simp [hne, hn, parseElements_closing (.inl rfl)]

theorem arr_comma_err (hi : i < b.usize) (h44 : (b.uget i (usizeInBounds b i hi) == 44) = true)
    (hw : w = true) {e : ScanErr} :
    Agrees b i (.err e) (arrSpec D w acc (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x2C := by simpa using h44
  have hn : Json.skipWs (0x2C :: lineRest b (i + 1)) = 0x2C :: lineRest b (i + 1) :=
    skipWs_cons_not (by decide) _
  apply agrees_none
  rw [lineRest_of_lt hi (by rw [hc]; decide), hc]
  subst hw
  unfold arrSpec arrFrom
  cases acc <;> simp [parseArrayRest_eq, hn, parseElements_closing (.inr rfl)]

theorem arr_comma (hi : i < b.usize) (h44 : (b.uget i (usizeInBounds b i hi) == 44) = true)
    (hw : ¬ w = true) (hacc : w = false → acc ≠ []) {res : ScanRes (List β)}
    (ih : Agrees b (i + 1) res (arrSpec D true acc (lineRest b (i + 1)))) :
    Agrees b i res (arrSpec D w acc (lineRest b i)) := by
  have hc : b.uget i (usizeInBounds b i hi) = 0x2C := by simpa using h44
  have hc10 : b.uget i (usizeInBounds b i hi) ≠ 10 := by rw [hc]; decide
  have hn : Json.skipWs (0x2C :: lineRest b (i + 1)) = 0x2C :: lineRest b (i + 1) :=
    skipWs_cons_not (by decide) _
  have hw' : w = false := by simpa using hw
  subst hw'
  have hne := hacc rfl
  rw [lineRest_of_lt hi hc10, hc]
  have : arrSpec D false acc (0x2C :: lineRest b (i + 1)) = arrSpec D true acc (lineRest b (i + 1)) := by
    unfold arrSpec arrFrom
    have : acc.isEmpty = false := by cases acc <;> simp_all
    simp [parseAfterElement_eq, hn, this]
  rw [this]
  exact ih.step hi hc10

/-- An item where none may stand. -/
theorem arr_item_notwant (hi : i < b.usize) (hws : ¬ isWs (b.uget i (usizeInBounds b i hi)) = true)
    (h93 : ¬ (b.uget i (usizeInBounds b i hi) == 93) = true)
    (h44 : ¬ (b.uget i (usizeInBounds b i hi) == 44) = true) (hw : (!w) = true) {e : ScanErr} :
    Agrees b i (.err e) (arrSpec D w acc (lineRest b i)) := by
  have hw' : w = false := by simpa using hw
  subst hw'
  apply agrees_none
  by_cases h10 : b.uget i (usizeInBounds b i hi) = 10
  · rw [lineRest_nl hi h10]; simp [arrSpec, arrFrom, parseAfterElement_eq, Json.skipWs]
  · rw [lineRest_of_lt hi h10]
    have hn := skipWs_cons_not (isWs_json_false (by simpa using hws) h10) (lineRest b (i + 1))
    simp only [arrSpec, arrFrom, Bool.not_false, ↓reduceIte, parseAfterElement_eq, hn]
    have h1 : b.uget i (usizeInBounds b i hi) ≠ 0x2C := by simpa using h44
    have h2 : b.uget i (usizeInBounds b i hi) ≠ 0x5D := by simpa using h93
    split
    · rename_i r h; simp at h; exact absurd h.1 h1
    · rename_i r h; simp at h; exact absurd h.1 h2
    · rfl

/-- An item, read by a reader `R` that agrees with `D`. -/
theorem arr_item (hi : i < b.usize) (hws : ¬ isWs (b.uget i (usizeInBounds b i hi)) = true)
    (h93 : ¬ (b.uget i (usizeInBounds b i hi) == 93) = true) (hw : ¬ (!w) = true)
    {R : ScanRes β} (hR : Agrees b i R (valueSpec D (lineRest b i))) :
    arrSpec D w acc (lineRest b i) = match R with
      | .ok x e => arrSpec D false (x :: acc) (lineRest b e)
      | .err _ => none := by
  have hw' : w = true := by simpa using hw
  subst hw'
  have hsk : Json.skipWs (lineRest b i) = lineRest b i := by
    by_cases h10 : b.uget i (usizeInBounds b i hi) = 10
    · rw [lineRest_nl hi h10]; rfl
    · rw [lineRest_of_lt hi h10]
      exact skipWs_cons_not (isWs_json_false (by simpa using hws) h10) _
  have hfrom : arrFrom true acc.isEmpty (lineRest b i) = Json.parseElements (lineRest b i) := by
    unfold arrFrom
    cases acc.isEmpty
    · simp [hsk]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, parseArrayRest_eq, hsk]
      split
      · rename_i r h
        exfalso; apply h93
        by_cases h10 : b.uget i (usizeInBounds b i hi) = 10
        · rw [lineRest_nl hi h10] at h; cases h
        · rw [lineRest_of_lt hi h10] at h; simp at h; simp [h.1]
      · rfl
  have key : arrSpec D true acc (lineRest b i) =
      (valueSpec D (lineRest b i)).bind (fun p => arrSpec D false (p.1 :: acc) p.2) := by
    unfold arrSpec valueSpec
    rw [hfrom, parseElements_item]
    cases Json.parseValue (lineRest b i) with
    | none => rfl
    | some p =>
      obtain ⟨v, r⟩ := p
      simp only [Option.bind_some]
      cases hd : D v with
      | none =>
        simp only [Option.map_none, Option.bind_none]
        cases Json.parseAfterElement r with
        | none => rfl
        | some q => obtain ⟨vs, r'⟩ := q; simp [List.mapM_cons, hd]
      | some x =>
        simp only [Option.map_some, Option.bind_some, arrFrom, Bool.not_false, ↓reduceIte]
        cases Json.parseAfterElement r with
        | none => rfl
        | some q =>
          obtain ⟨vs, r'⟩ := q
          simp only [Option.map_some, Option.bind_some, List.mapM_cons, hd]
          cases List.mapM D vs <;> simp
  rw [key]
  cases R with
  | err e => have h := hR.err_inv; simp only [h, Option.bind_none]
  | ok x e =>
    obtain ⟨r, hspec, hrs, hep⟩ := hR.ok_inv
    have hre : lineRest b e = r := by rw [hep, lineRest_posOf hrs]
    simp only [hspec, Option.bind_some, hre]

theorem arr_item_err (hi : i < b.usize) (hws : ¬ isWs (b.uget i (usizeInBounds b i hi)) = true)
    (h93 : ¬ (b.uget i (usizeInBounds b i hi) == 93) = true) (hw : ¬ (!w) = true)
    {R : ScanRes β} (hR : Agrees b i R (valueSpec D (lineRest b i))) {e' : ScanErr}
    (hres : R = .err e') {e : ScanErr} :
    Agrees b i (.err e) (arrSpec D w acc (lineRest b i)) := by
  subst hres
  apply agrees_none
  exact arr_item hi hws h93 hw hR

theorem arr_item_ok (hi : i < b.usize) (hws : ¬ isWs (b.uget i (usizeInBounds b i hi)) = true)
    (h93 : ¬ (b.uget i (usizeInBounds b i hi) == 93) = true) (hw : ¬ (!w) = true)
    {R : ScanRes β} (hR : Agrees b i R (valueSpec D (lineRest b i))) {x : β} {e : USize}
    (hres : R = .ok x e) {res : ScanRes (List β)}
    (ih : Agrees b e res (arrSpec D false (x :: acc) (lineRest b e))) :
    Agrees b i res (arrSpec D w acc (lineRest b i)) := by
  subst hres
  rw [arr_item hi hws h93 hw hR]
  obtain ⟨r, -, hrs, hep⟩ := hR.ok_inv
  have hre : lineRest b e = r := by rw [hep, lineRest_posOf hrs]
  exact ih.shift (hre ▸ hrs) (by rw [hre]; exact hep)

theorem arr_item_progress {R : ScanRes β} (hR : Agrees b i R (valueSpec D (lineRest b i)))
    {x : β} {e : USize} (hres : R = .ok x e) : i < e := by
  subst hres
  obtain ⟨r, hspec, hrs, hep⟩ := hR.ok_inv
  unfold valueSpec at hspec
  cases hp : Json.parseValue (lineRest b i) with
  | none => rw [hp] at hspec; cases hspec
  | some p =>
    obtain ⟨v, r'⟩ := p
    rw [hp] at hspec
    simp only [Option.bind_some] at hspec
    cases hd : D v with
    | none => rw [hd] at hspec; simp at hspec
    | some y =>
      rw [hd] at hspec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hspec
      obtain ⟨-, rfl⟩ := hspec
      rw [hep]; exact lt_posOf hrs (parseValue_length hp)

theorem arr_other (hi : i < b.usize) (hws : ¬ isWs (b.uget i (usizeInBounds b i hi)) = true)
    (h93 : ¬ (b.uget i (usizeInBounds b i hi) == 93) = true)
    (h44 : ¬ (b.uget i (usizeInBounds b i hi) == 44) = true)
    (hD : ∀ v r, Json.parseValue (lineRest b i) = some (v, r) → D v = none) {e : ScanErr} :
    Agrees b i (.err e) (arrSpec D w acc (lineRest b i)) := by
  apply agrees_none
  cases w with
  | false => exact (arr_item_notwant hi hws h93 h44 rfl (acc := acc) (D := D) (e := e)).err_inv
  | true =>
    have hR : Agrees b i (.err e : ScanRes β) (valueSpec D (lineRest b i)) := by
      apply agrees_none
      unfold valueSpec
      cases h : Json.parseValue (lineRest b i) with
      | none => rfl
      | some p => obtain ⟨v, r⟩ := p; simp [hD v r h]
    rw [arr_item hi hws h93 (by decide) hR]

theorem arr_end (hi : ¬ i < b.usize) {e : ScanErr} :
    Agrees b i (.err e) (arrSpec D w acc (lineRest b i)) := by
  apply agrees_none
  rw [lineRest_of_not_lt hi]
  cases w <;> cases acc <;>
    simp [arrSpec, arrFrom, parseAfterElement_eq, parseArrayRest_eq, Json.skipWs, parseElements_nil]

end ListCases

/-! ## Wrappers -/

theorem byteAt_of_lineRest {b : ByteArray} {v : USize} {c : UInt8} {t : List UInt8}
    (h : lineRest b v = c :: t) : byteAt b v = c := by
  by_cases hv : v < b.usize
  · by_cases h10 : b.uget v (usizeInBounds b v hv) = 10
    · rw [lineRest_nl hv h10] at h; cases h
    · rw [lineRest_of_lt hv h10] at h
      simp only [List.cons.injEq] at h
      unfold byteAt; simp only [hv, ↓reduceDIte, h.1]
  · rw [lineRest_of_not_lt hv] at h; cases h

theorem byteAt_eq_some {b : ByteArray} {v : USize} {c : UInt8} (h : byteAt b v = c) (hc : c ≠ 0) :
    ∃ hv : v < b.usize, b.uget v (usizeInBounds b v hv) = c := by
  unfold byteAt at h
  split at h
  · rename_i hv; exact ⟨hv, h⟩
  · exact absurd h.symm hc

/-- A value's first byte, for a string and an array. -/
theorem parseValue_head' {l r : List UInt8} {v : Json} (h : Json.parseValue l = some (v, r)) :
    (∀ s, v = .str s → ∃ t, l = 0x22 :: t) ∧ (∀ xs, v = .arr xs → ∃ t, l = 0x5B :: t) := by
  obtain ⟨s, rfl, hv⟩ := Json.parseValue_sound h
  refine ⟨fun str hs => ?_, fun xs hx => ?_⟩
  · subst hs
    cases hv with
    | str hs => cases hs with | mk _ => exact ⟨_, rfl⟩
  · subst hx
    cases hv with
    | emptyArr _ => exact ⟨_, rfl⟩
    | @arr w₁ s' w₂ xs' _ _ _ => exact ⟨w₁ ++ s' ++ w₂ ++ 0x5D :: r, by simp⟩

theorem parseValue_open_obj (t : List UInt8) :
    Json.parseValue (0x7B :: t) = (Json.parseObjectRest t).map fun (kvs, r) => (.obj kvs, r) := by
  rw [Json.parseValue.eq_def]; simp

theorem parseValue_open_arr (t : List UInt8) :
    Json.parseValue (0x5B :: t) = (Json.parseArrayRest t).map fun (xs, r) => (.arr xs, r) := by
  rw [Json.parseValue.eq_def]; simp

theorem parseValue_open_str (t : List UInt8) :
    Json.parseValue (0x22 :: t) = (Json.parseStringRest t).map fun (s, r) => (.str s, r) := by
  rw [Json.parseValue.eq_def]; simp

theorem objSpec_open {order : List Key} {fields : List (Field σ)} (hfit : BitsFit order fields)
    (init : σ) (fin : σ → α) (t : List UInt8) :
    objSpec (bitTable order fields) (reqMask order fields) fin true 0 init t =
      valueSpec (fun j => (decodeObject fields init fin j).toOption) (0x7B :: t) := by
  unfold objSpec valueSpec objFrom
  rw [parseValue_open_obj]
  cases Json.parseObjectRest t with
  | none => rfl
  | some p =>
    obtain ⟨kvs, r⟩ := p
    simp [decodeObject_toOption_obj hfit]

/-- An object reader: `{`, then its slot loop. -/
theorem objWrap_agrees {order : List Key} {fields : List (Field σ)} {init : σ} {fin : σ → α}
    {b : ByteArray} {v : USize} {L : ScanRes α}
    (hL : Agrees b (v + 1) L
      (objSpec (bitTable order fields) (reqMask order fields) fin true 0 init (lineRest b (v + 1))))
    (hfit : BitsFit order fields) (e : ScanErr) :
    Agrees b v (if byteAt b v == 123 then L else .err e)
      (valueSpec (fun j => (decodeObject fields init fin j).toOption) (lineRest b v)) := by
  by_cases h : byteAt b v = 123
  · obtain ⟨hv, hc⟩ := byteAt_eq_some h (by decide)
    have hc10 : b.uget v (usizeInBounds b v hv) ≠ 10 := by rw [hc]; decide
    simp only [h, BEq.rfl, ↓reduceIte]
    rw [lineRest_of_lt hv hc10, hc, ← objSpec_open hfit]
    exact hL.step hv hc10
  · have h' : (byteAt b v == 123) = false := by simpa using h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    apply agrees_none
    unfold valueSpec
    cases hp : Json.parseValue (lineRest b v) with
    | none => rfl
    | some p =>
      obtain ⟨j, r⟩ := p
      simp only [Option.bind_some]
      rw [decodeObject_toOption_nonobj]
      · rfl
      · intro kvs hk
        obtain ⟨t, ht⟩ := (parseValue_head hp).2 kvs hk
        exact h (byteAt_of_lineRest ht)

/-! ## List wrappers -/

/-- A list of items, each read by `D`. -/
def listD (D : Json → Option β) : Json → Option (List β)
  | .arr xs => xs.mapM D
  | _ => none

theorem natList_eq_listD : Json.natList? = listD Json.nat? := by
  funext j; cases j <;> rfl

theorem mapM_toOption (item : Json → Except DecodeErr α) (xs : List Json) :
    (xs.mapM item).toOption = xs.mapM (fun j => (item j).toOption) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    cases hx : item x with
    | error e => rfl
    | ok y =>
      simp only [Except.toOption, bind, Except.bind] at ih ⊢
      cases hm : xs.mapM item with
      | error e => rw [hm] at ih; simp only at ih; rw [← ih]; rfl
      | ok ys => rw [hm] at ih; simp only at ih; rw [← ih]; rfl

theorem decodeList_eq_listD (item : Json → Except DecodeErr α) :
    decodeList item = listD (fun j => (item j).toOption) := by
  funext j; cases j <;> simp [decodeList, listD, mapM_toOption]

theorem arrSpec_open (D : Json → Option β) (t : List UInt8) :
    arrSpec D true [] t = valueSpec (listD D) (0x5B :: t) := by
  unfold arrSpec valueSpec arrFrom
  rw [parseValue_open_arr]
  cases Json.parseArrayRest t with
  | none => rfl
  | some p =>
    obtain ⟨xs, r⟩ := p
    simp [listD]

theorem listWrap_agrees {D : Json → Option β} {b : ByteArray} {v : USize} {L : ScanRes (List β)}
    (hL : Agrees b (v + 1) L (arrSpec D true [] (lineRest b (v + 1)))) (e : ScanErr) :
    Agrees b v (if byteAt b v == 91 then L else .err e) (valueSpec (listD D) (lineRest b v)) := by
  by_cases h : byteAt b v = 91
  · obtain ⟨hv, hc⟩ := byteAt_eq_some h (by decide)
    have hc10 : b.uget v (usizeInBounds b v hv) ≠ 10 := by rw [hc]; decide
    simp only [h, BEq.rfl, ↓reduceIte]
    rw [lineRest_of_lt hv hc10, hc, ← arrSpec_open]
    exact hL.step hv hc10
  · have h' : (byteAt b v == 91) = false := by simpa using h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    apply agrees_none
    unfold valueSpec
    cases hp : Json.parseValue (lineRest b v) with
    | none => rfl
    | some p =>
      obtain ⟨j, r⟩ := p
      simp only [Option.bind_some]
      cases j with
      | arr xs =>
        obtain ⟨t, ht⟩ := (parseValue_head' hp).2 xs rfl
        exact absurd (byteAt_of_lineRest ht) h
      | _ => rfl

theorem scanNatListLoop_agrees (b : ByteArray) (i : USize) (acc : List Nat) (w : Bool)
    (hacc : w = false → acc ≠ []) :
    Agrees b i (scanNatListLoop b i acc w) (arrSpec Json.nat? w acc (lineRest b i)) := by
  fun_induction scanNatListLoop b i acc w
  case case1 i acc w h c hws ih => exact arr_ws h hws (ih hacc)
  case case2 i acc w h c hws h93 hbad => exact arr_close_err h h93 hbad
  case case3 i acc w h c hws h93 hok => exact arr_close h h93 hok
  case case4 i acc h c hws h93 h44 => exact arr_comma_err h h44 rfl
  case case5 i acc w h c hws h93 h44 hw ih =>
    exact arr_comma h h44 hw hacc (ih (fun h => absurd h (by decide)))
  case case6 i acc w h c hws h93 h44 hd hnw => exact arr_item_notwant h hws h93 h44 hnw
  case case7 i acc w h c hws h93 h44 hd hnw e he =>
    exact arr_item_err h hws h93 hnw (natRes_agrees b i) (natRes_err he)
  case case8 i acc w h c hws h93 h44 hd hnw e he hj ih =>
    exact arr_item_ok h hws h93 hnw (natRes_agrees b i) (natRes_ok he) (ih (fun _ => by simp))
  case case9 i acc w h c hws h93 h44 hd hnw e he hj =>
    exact absurd (arr_item_progress (natRes_agrees b i) (natRes_ok he)) hj
  case case10 i acc w h c hws h93 h44 hd => exact arr_other h hws h93 h44 (nat_other h hd)
  case case11 i acc w h => exact arr_end h

theorem scanNatList_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanNatList b v) (valueSpec Json.natList? (lineRest b v)) := by
  rw [natList_eq_listD]
  exact listWrap_agrees (scanNatListLoop_agrees b (v + 1) [] true (fun h => absurd h (by decide))) _

/-! ## `hints` -/

theorem matchLit_prefix {b : ByteArray} {i : USize} {lit : ByteArray} {k : USize}
    (h : matchLit b i lit k = true) : tailAt lit k <+: tailAt b i := by
  fun_induction matchLit b i lit k with
  | case1 i k hk hi ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [tailAt_of_lt hk, tailAt_of_lt hi, h.1]
    exact List.prefix_cons_inj _ |>.mpr (ih h.2)
  | case2 i k hk hi => cases h
  | case3 i k hk => rw [tailAt_of_not_lt hk]; exact List.nil_prefix

theorem lineRest_quoted_lit {b : ByteArray} {v : USize} {lit : ByteArray} {P : List UInt8}
    (h34 : byteAt b v = 34) (hm : matchLit b (v + 1) lit 0 = true) (hP : tailAt lit 0 = P)
    (h10 : ∀ x ∈ P, x ≠ 10) : ∃ X, lineRest b v = (34 :: P) ++ X := by
  obtain ⟨hv, hc⟩ := byteAt_eq_some h34 (by decide)
  obtain ⟨T, hT⟩ := matchLit_prefix hm
  rw [hP] at hT
  refine ⟨T.takeWhile (· != 10), ?_⟩
  unfold lineRest
  rw [tailAt_of_lt hv, hc, ← hT, List.cons_append, List.takeWhile_cons_of_pos (by decide),
    List.takeWhile_append_of_pos (fun x hx => by simpa using h10 x hx)]

theorem toUSize_add (v : USize) (n : Nat) : (v.toNat + n).toUSize = v + n.toUSize := by
  apply USize.toNat_inj.mp
  simp [Nat.toUSize, USize.toNat_add, USize.toNat_ofNat']

theorem agrees_prefix {b : ByteArray} {v : USize} {P X : List UInt8} (hL : lineRest b v = P ++ X)
    {x : β} : Agrees b v (.ok x (v + P.length.toUSize)) (some (x, X)) := by
  refine ⟨rfl, ⟨P, hL.symm⟩, ?_⟩
  unfold posOf
  rw [hL, List.length_append, Nat.add_sub_cancel, toUSize_add]

theorem parseStringRest_lit {P : List UInt8} {s : String} (hP : Json.strBody (P ++ [34]) = some (P, []))
    (hu : Json.unescape P = some s) (X : List UInt8) :
    Json.parseStringRest (P ++ 34 :: X) = some (s, X) := by
  obtain ⟨-, hok⟩ := Json.strBody_sound hP
  unfold Json.parseStringRest
  rw [Json.strBody_complete hok X]; simp only [hu]; rfl

/-- `{"regular": n}`, as an object kind of one required key. -/
def hintFields : Key → Option (BitField (Option Nat))
  | .kRegular => some (.of 1 Json.nat? fun n _ => some n)
  | _ => none

def hintFin (o : Option Nat) : HintsRec := .regular (o.getD 0)

theorem hintFields_ne {K : Key} (h : K ≠ .kRegular) : hintFields K = none := by
  unfold hintFields; split
  · exact absurd rfl h
  · rfl

theorem hints_obj (kvs : List (String × Json)) :
    Json.hints? (.obj kvs) = decodeRest hintFields 1 hintFin kvs 0 none := by
  have h0 : ((0 : UInt32) &&& 1 != 0) = false := by decide
  have h1 : ((0 : UInt32) ||| 1) = 1 := by decide
  have h2 : ((1 : UInt32) &&& 1 != 0) = true := by decide
  match kvs with
  | [] => rfl
  | [(k, v)] =>
    rw [decodeRest_cons]
    unfold Json.hints?
    by_cases hk : k = "regular"
    · subst hk
      have hr : Key.ofString "regular" = .kRegular := rfl
      simp only [hr, ↓reduceIte, hintFields, BitField.of, h0, Bool.false_eq_true, h1]
      cases v.nat? with
      | none => rfl
      | some n => simp [decodeRest, decodeBits, hintFin]
    · have hk' : Key.ofString k ≠ .kRegular := fun h =>
        hk (Key.ofString_inj (h.trans (rfl : Key.kRegular = Key.ofString "regular"))
          (by rw [h]; decide))
      simp only [hk, ↓reduceIte, hintFields_ne hk']
  | (k, v) :: (k₂, v₂) :: rest =>
    rw [decodeRest_cons]
    by_cases hk : Key.ofString k = .kRegular
    · simp only [hk, hintFields, BitField.of, h0, Bool.false_eq_true, ↓reduceIte, h1]
      cases v.nat? with
      | none => rfl
      | some n =>
        simp only [Option.map_some, Option.bind_some]
        rw [decodeRest_cons]
        by_cases hk₂ : Key.ofString k₂ = .kRegular
        · simp only [hk₂, hintFields, BitField.of, h2, ↓reduceIte]; rfl
        · simp only [hintFields_ne hk₂]; rfl
    · simp only [hintFields_ne hk]; rfl

theorem skipWs_skipWs (l : List UInt8) : Json.skipWs (Json.skipWs l) = Json.skipWs l :=
  Json.skipWs_of_noWsHead (Json.noWsHead_skipWs l)

theorem objSpec_skipWs (fields : Key → Option (BitField σ)) (req : UInt32) (fin : σ → α) (w : Bool)
    (seen : UInt32) (st : σ) (l : List UInt8) :
    objSpec fields req fin w seen st (Json.skipWs l) = objSpec fields req fin w seen st l := by
  unfold objSpec objFrom
  rw [parseAfterMember_eq, parseAfterMember_eq, parseObjectRest_eq, parseObjectRest_eq,
    skipWs_skipWs]

theorem parseMembers_ne_nil {l r : List UInt8} {kvs : List (String × Json)}
    (h : Json.parseMembers l = some (kvs, r)) : ∃ k v kvs', kvs = (k, v) :: kvs' := by
  rw [Json.parseMembers.eq_def] at h
  split at h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨kvs', r'⟩, -, he⟩ := h
            cases he
            exact ⟨_, _, _, rfl⟩
          · cases h
      · cases h
  · cases h

/-- After a member, another member of `hints` is a duplicate or unknown. -/
theorem objSpec_hint_full (st : Option Nat) (l : List UInt8) :
    objSpec hintFields 1 hintFin true 1 st l = none := by
  unfold objSpec objFrom
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have : ((1 : UInt32) == 0) = false := by decide
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  cases hp : Json.parseMembers (Json.skipWs l) with
  | none => rfl
  | some p =>
    obtain ⟨kvs, r⟩ := p
    obtain ⟨k, v, kvs', rfl⟩ := parseMembers_ne_nil hp
    simp only [Option.bind_some]
    rw [decodeRest_cons]
    by_cases hk : Key.ofString k = .kRegular
    · simp only [hk, hintFields]; rfl
    · simp only [hintFields_ne hk]; rfl

theorem agrees_skipWs {b : ByteArray} {i : USize} {res : ScanRes α} {S : List UInt8 → Option (α × List UInt8)}
    (hS : S (lineRest b i) = S (Json.skipWs (lineRest b i)))
    (h : Agrees b (skipWs b i) res (S (lineRest b (skipWs b i)))) :
    Agrees b i res (S (lineRest b i)) := by
  rw [hS, ← lineRest_skipWs]
  refine h.shift (by rw [lineRest_skipWs]; exact skipWs_suffix b i) ?_
  rw [lineRest_skipWs]; exact skipWs_eq b i

theorem not_isWs_skipWs {b : ByteArray} {q : USize} (hq : q < b.usize)
    (hs : lineRest b q = Json.skipWs l) : ¬ isWs (b.uget q (usizeInBounds b q hq)) = true := by
  intro hws
  have h10 : b.uget q (usizeInBounds b q hq) ≠ 10 := by
    intro h; rw [h] at hws; simp [isWs] at hws
  have := skipWs_skipWs l
  rw [← hs, lineRest_of_lt hq h10, skipWs_cons_ws hws] at this
  have h1 := congrArg List.length this
  have h2 := Json.skipWs_length (lineRest b (q + 1))
  simp only [List.length_cons] at h1
  omega

/-- The tail of `{"regular": n}`: the closing brace. -/
theorem hint_tail (b : ByteArray) (e : USize) (n : Nat) :
    Agrees b e (if byteAt b (skipWs b e) == 125 then .ok (HintsRec.regular n) (skipWs b e + 1)
        else .err ⟨(skipWs b e).toNat, .expectedComma⟩)
      (objSpec hintFields 1 hintFin false (0 ||| 1) (some n) (lineRest b e)) := by
  refine agrees_skipWs (S := objSpec hintFields 1 hintFin false (0 ||| 1) (some n))
    (objSpec_skipWs _ _ _ _ _ _ _).symm ?_
  generalize hq : skipWs b e = q
  have hs : lineRest b q = Json.skipWs (lineRest b e) := by rw [← hq, lineRest_skipWs]
  by_cases hqi : q < b.usize
  · have hws := not_isWs_skipWs hqi hs
    by_cases h125 : (b.uget q (usizeInBounds b q hqi) == 125) = true
    · have hb : byteAt b q = 125 := by unfold byteAt; simp only [hqi, ↓reduceDIte]; simpa using h125
      simp only [hb, BEq.rfl, ↓reduceIte]
      exact obj_close_ok hqi h125 (by decide) (by decide) rfl
    · have hb : (byteAt b q == 125) = false := by
        unfold byteAt; simp only [hqi, ↓reduceDIte]; simpa using h125
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases h44 : (b.uget q (usizeInBounds b q hqi) == 44) = true
      · exact obj_comma hqi h44 (by decide) (fun _ => by decide)
          (agrees_none (objSpec_hint_full _ _))
      · by_cases h34 : (b.uget q (usizeInBounds b q hqi) == 34) = true
        · exact obj_quote_notwant hqi h34 rfl
        · exact obj_other hqi hws h125 h44 h34
  · have hb : byteAt b q = 0 := by unfold byteAt; simp only [hqi, ↓reduceDIte]
    simp only [hb]
    exact obj_end hqi

theorem hints_lit {b : ByteArray} {v : USize} {lit : ByteArray} {P : List UInt8} {s : String}
    {h : HintsRec} (h34 : byteAt b v = 34) (hm : matchLit b (v + 1) lit 0 = true)
    (hP : tailAt lit 0 = P ++ [34]) (h10 : ∀ x ∈ P ++ [34], x ≠ 10)
    (hb : Json.strBody (P ++ [34]) = some (P, [])) (hu : Json.unescape P = some s)
    (hh : HintsRec.ofString? s = some h) :
    Agrees b v (.ok h (v + ((P ++ [34]).length + 1).toUSize))
      ((strSpec (lineRest b v)).bind fun (s, r) => (HintsRec.ofString? s).map (·, r)) := by
  obtain ⟨X, hX⟩ := lineRest_quoted_lit h34 hm hP h10
  have hs : strSpec (lineRest b v) = some (s, X) := by
    rw [hX]
    show Json.parseStringRest ((P ++ [34]) ++ X) = _
    rw [List.append_assoc, List.singleton_append]
    exact parseStringRest_lit hb hu X
  rw [hs]
  simp only [Option.bind_some, hh, Option.map_some]
  exact agrees_prefix hX

theorem tail_abbrev : tailAt "abbrev\"".toUTF8 0 = [97, 98, 98, 114, 101, 118] ++ [34] := by
  have h7 : "abbrev\"".toByteArray.size = 7 := rfl
  have := USize.le_size
  rw [tailAt_zero_of_size_lt (by rw [String.toUTF8_eq_toByteArray, h7]; omega),
    String.toUTF8_eq_toByteArray]
  rfl

theorem tail_opaque : tailAt "opaque\"".toUTF8 0 = [111, 112, 97, 113, 117, 101] ++ [34] := by
  have h7 : "opaque\"".toByteArray.size = 7 := rfl
  have := USize.le_size
  rw [tailAt_zero_of_size_lt (by rw [String.toUTF8_eq_toByteArray, h7]; omega),
    String.toUTF8_eq_toByteArray]
  rfl

theorem unescape_plain {P : List UInt8} (hp : P ≠ []) (hp5 : ∀ b ∈ P, b ≠ 0x5C) {s : String}
    (hs : String.fromUTF8? ⟨⟨P⟩⟩ = some s) : Json.unescape P = some s := by
  rw [show P = P ++ [] from (List.append_nil P).symm, Json.unescape_run hp hp5 (by simp), hs]
  rw [Json.unescape.eq_def]
  simp

theorem scanHints_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanHints b v) (valueSpec Json.hints? (lineRest b v)) := by
  unfold scanHints
  by_cases h34 : byteAt b v = 34
  · simp only [h34, BEq.rfl, ↓reduceIte]
    obtain ⟨hv, hc⟩ := byteAt_eq_some h34 (by decide)
    have hL := lineRest_of_lt hv (by rw [hc]; decide)
    rw [hc] at hL
    have hspec : valueSpec Json.hints? (lineRest b v) =
        (strSpec (lineRest b v)).bind fun (s, r) => (HintsRec.ofString? s).map (·, r) := by
      rw [hL]; unfold valueSpec strSpec; rw [parseValue_open_str]
      simp only
      cases Json.parseStringRest (lineRest b (v + 1)) with
      | none => rfl
      | some p => obtain ⟨s, r⟩ := p; rfl
    rw [hspec]
    by_cases ha : matchLit b (v + 1) "abbrev\"".toUTF8 0 = true
    · simp only [ha, ↓reduceIte]
      exact hints_lit h34 ha tail_abbrev (by decide) (by simp [Json.strBody])
        (unescape_plain (by simp) (by decide) rfl) rfl
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      by_cases ho : matchLit b (v + 1) "opaque\"".toUTF8 0 = true
      · simp only [ho, ↓reduceIte]
        exact hints_lit h34 ho tail_opaque (by decide) (by simp [Json.strBody])
          (unescape_plain (by simp) (by decide) rfl) rfl
      · simp only [ho, Bool.false_eq_true, ↓reduceIte]
        have hS := scanString_agrees b v
        split
        · rename_i err hr
          rw [hr] at hS
          apply agrees_none
          rw [hS.err_inv]; rfl
        · rename_i x e hr
          rw [hr] at hS
          obtain ⟨r, hs, hrs, hep⟩ := hS.ok_inv
          rw [hs]
          simp only [Option.bind_some]
          split
          · rename_i y hy
            simp only [hy, Option.map_some]
            exact ⟨rfl, hrs, hep⟩
          · rename_i hy
            simp only [hy, Option.map_none]
            trivial
  · have h34' : (byteAt b v == 34) = false := by simpa using h34
    simp only [h34', Bool.false_eq_true, ↓reduceIte]
    by_cases h123 : byteAt b v = 123
    · simp only [h123, BEq.rfl, ↓reduceIte]
      obtain ⟨hv, hc⟩ := byteAt_eq_some h123 (by decide)
      have hc10 : b.uget v (usizeInBounds b v hv) ≠ 10 := by rw [hc]; decide
      have hfu : hintFields .kUnknown = none := rfl
      have hspec : valueSpec Json.hints? (lineRest b v) =
          objSpec hintFields 1 hintFin true 0 none (lineRest b (v + 1)) := by
        rw [lineRest_of_lt hv hc10, hc]; unfold valueSpec objSpec objFrom; rw [parseValue_open_obj]
        cases Json.parseObjectRest (lineRest b (v + 1)) with
        | none => rfl
        | some p => obtain ⟨kvs, r⟩ := p; simp [hints_obj]
      rw [hspec]
      refine Agrees.step hv hc10 ?_
      refine agrees_skipWs (S := objSpec hintFields 1 hintFin true 0 none)
        (objSpec_skipWs _ _ _ _ _ _ _).symm ?_
      generalize hp : skipWs b (v + 1) = p
      have hs : lineRest b p = Json.skipWs (lineRest b (v + 1)) := by rw [← hp, lineRest_skipWs]
      by_cases hpi : p < b.usize
      · have hws := not_isWs_skipWs hpi hs
        by_cases hb34 : (b.uget p (usizeInBounds b p hpi) == 34) = true
        · have hb : byteAt b p = 34 := by
            unfold byteAt; simp only [hpi, ↓reduceDIte]; simpa using hb34
          simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hke : (keyEnd b (p + 1) == 0) = true
          · simp only [hke, ↓reduceIte]
            exact obj_nokey hfu hpi hb34 (by decide) (.inl hke)
          · simp only [hke, Bool.false_eq_true, ↓reduceIte]
            by_cases hk : keyOfMember b p (keyEnd b (p + 1)) = .kRegular
            · simp only [hk]
              by_cases hvv : (valueAt b p (keyEnd b (p + 1)) == p) = true
              · simp only [hvv, ↓reduceIte]
                exact obj_nokey hfu hpi hb34 (by decide) (.inr hvv)
              · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
                by_cases he : (numEnd b (valueAt b p (keyEnd b (p + 1))) ==
                    valueAt b p (keyEnd b (p + 1))) = true
                · simp only [he, ↓reduceIte]
                  exact obj_read_err hfu hpi hb34 (by decide) hke hvv hk rfl (natRes_agrees b _)
                    (natRes_err he)
                · simp only [he, Bool.false_eq_true, ↓reduceIte]
                  exact obj_read_ok hfu hpi hb34 (by decide) hke hvv hk rfl (by decide)
                    (natRes_agrees b _) (natRes_ok he) (hint_tail b _ _) rfl
            · split
              · rename_i hk'; exact absurd hk' hk
              · exact obj_unknown hfu hpi hb34 (by decide) (hintFields_ne hk)
        · have hb : (byteAt b p != 34) = true := by
            unfold byteAt; simp only [hpi, ↓reduceDIte]; simpa using hb34
          simp only [hb, ↓reduceIte]
          by_cases h125 : (b.uget p (usizeInBounds b p hpi) == 125) = true
          · exact obj_close_err hpi h125 hws (.inr (by decide))
          · by_cases h44 : (b.uget p (usizeInBounds b p hpi) == 44) = true
            · exact obj_comma_err hpi h44 rfl
            · exact obj_other hpi hws h125 h44 hb34
      · have hb : byteAt b p = 0 := by unfold byteAt; simp only [hpi, ↓reduceDIte]
        simp only [hb]
        exact obj_end hpi
    · have h123' : (byteAt b v == 123) = false := by simpa using h123
      simp only [h123', Bool.false_eq_true, ↓reduceIte]
      apply agrees_none
      unfold valueSpec
      cases hp : Json.parseValue (lineRest b v) with
      | none => rfl
      | some p =>
        obtain ⟨j, r⟩ := p
        simp only [Option.bind_some]
        cases j with
        | str s =>
          obtain ⟨t, ht⟩ := (parseValue_head' hp).1 s rfl
          exact absurd (byteAt_of_lineRest ht) h34
        | obj kvs =>
          obtain ⟨t, ht⟩ := (parseValue_head hp).2 kvs rfl
          exact absurd (byteAt_of_lineRest ht) h123
        | _ => rfl

theorem scanStrNameLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (pre : Nat) (s : String) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanStrNameLoop b i w seen pre s)
      (objSpec (bitTable (keysOf strNameFields) strNameFields) 3 (fun (p, s) => NameRec.str p s) w seen (pre, s) (lineRest b i)) := by
  have hfu : bitTable (keysOf strNameFields) strNameFields .kUnknown = none := rfl
  fun_induction scanStrNameLoop b i w seen pre s
  case case1 i w seen pre s h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen pre s h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen pre s h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen pre s h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen pre s h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen pre s h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen pre s h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen pre s h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case12 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case14 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanString_agrees' b _) hres
  case case16 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanString_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanString_agrees' b _) hres) hj
  case case18 i w seen pre s h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case19 i w seen pre s h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case20 i w seen pre s h => exact obj_end h

theorem scanNumNameLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (n : Nat) (pre : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanNumNameLoop b i w seen n pre)
      (objSpec (bitTable (keysOf numNameFields) numNameFields) 3 (fun (n, p) => NameRec.num p n) w seen (n, pre) (lineRest b i)) := by
  have hfu : bitTable (keysOf numNameFields) numNameFields .kUnknown = none := rfl
  fun_induction scanNumNameLoop b i w seen n pre
  case case1 i w seen n pre h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen n pre h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen n pre h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen n pre h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen n pre h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen n pre h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen n pre h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen n pre h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case12 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case14 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case16 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case18 i w seen n pre h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case19 i w seen n pre h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case20 i w seen n pre h => exact obj_end h

theorem scanAppExprLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (arg : Nat) (fn : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanAppExprLoop b i w seen arg fn)
      (objSpec (bitTable (keysOf appFields) appFields) 3 (fun (a, f) => ExprRec.app f a) w seen (arg, fn) (lineRest b i)) := by
  have hfu : bitTable (keysOf appFields) appFields .kUnknown = none := rfl
  fun_induction scanAppExprLoop b i w seen arg fn
  case case1 i w seen arg fn h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen arg fn h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen arg fn h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen arg fn h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen arg fn h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen arg fn h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen arg fn h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen arg fn h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case12 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case14 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case16 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case18 i w seen arg fn h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case19 i w seen arg fn h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case20 i w seen arg fn h => exact obj_end h

theorem scanLamExprLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (bi : BinderInfoRec) (bd : Nat) (nm : Nat) (ty : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanLamExprLoop b i w seen bi bd nm ty)
      (objSpec (bitTable (keysOf binderFields) binderFields) 15 (fun (bi, b, n, t) => ExprRec.lam n bi t b) w seen (bi, bd, nm, ty) (lineRest b i)) := by
  have hfu : bitTable (keysOf binderFields) binderFields .kUnknown = none := rfl
  fun_induction scanLamExprLoop b i w seen bi bd nm ty
  case case1 i w seen bi bd nm ty h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen bi bd nm ty h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen bi bd nm ty h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen bi bd nm ty h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen bi bd nm ty h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen bi bd nm ty h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen bi bd nm ty h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBinderInfo_agrees' b _) hres
  case case12 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBinderInfo_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBinderInfo_agrees' b _) hres) hj
  case case14 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case16 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case18 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case20 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case22 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case24 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case26 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case27 i w seen bi bd nm ty h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case28 i w seen bi bd nm ty h => exact obj_end h

theorem scanForallExprLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (bi : BinderInfoRec) (bd : Nat) (nm : Nat) (ty : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanForallExprLoop b i w seen bi bd nm ty)
      (objSpec (bitTable (keysOf binderFields) binderFields) 15 (fun (bi, b, n, t) => ExprRec.forallE n bi t b) w seen (bi, bd, nm, ty) (lineRest b i)) := by
  have hfu : bitTable (keysOf binderFields) binderFields .kUnknown = none := rfl
  fun_induction scanForallExprLoop b i w seen bi bd nm ty
  case case1 i w seen bi bd nm ty h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen bi bd nm ty h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen bi bd nm ty h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen bi bd nm ty h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen bi bd nm ty h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen bi bd nm ty h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen bi bd nm ty h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBinderInfo_agrees' b _) hres
  case case12 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBinderInfo_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBinderInfo_agrees' b _) hres) hj
  case case14 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case16 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case18 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case20 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case22 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case24 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case26 i w seen bi bd nm ty h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case27 i w seen bi bd nm ty h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case28 i w seen bi bd nm ty h => exact obj_end h

theorem scanLetExprLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (bd : Nat) (nm : Nat) (nd : Bool) (ty : Nat) (vl : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanLetExprLoop b i w seen bd nm nd ty vl)
      (objSpec (bitTable (keysOf letFields) letFields) 31 (fun (b, n, d, t, v) => ExprRec.letE n t v b d) w seen (bd, nm, nd, ty, vl) (lineRest b i)) := by
  have hfu : bitTable (keysOf letFields) letFields .kUnknown = none := rfl
  fun_induction scanLetExprLoop b i w seen bd nm nd ty vl
  case case1 i w seen bd nm nd ty vl h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen bd nm nd ty vl h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen bd nm nd ty vl h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen bd nm nd ty vl h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen bd nm nd ty vl h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen bd nm nd ty vl h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case12 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case14 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case16 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case18 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case20 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case22 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case24 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case26 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case27 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case28 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case29 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case30 i w seen bd nm nd ty vl h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 hk4 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case31 i w seen bd nm nd ty vl h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case32 i w seen bd nm nd ty vl h => exact obj_end h

theorem scanConstExprLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (nm : Nat) (us : List Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanConstExprLoop b i w seen nm us)
      (objSpec (bitTable (keysOf constFields) constFields) 3 (fun (n, us) => ExprRec.const n us) w seen (nm, us) (lineRest b i)) := by
  have hfu : bitTable (keysOf constFields) constFields .kUnknown = none := rfl
  fun_induction scanConstExprLoop b i w seen nm us
  case case1 i w seen nm us h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen nm us h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen nm us h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen nm us h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen nm us h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen nm us h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen nm us h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen nm us h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case12 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case14 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case16 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case18 i w seen nm us h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case19 i w seen nm us h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case20 i w seen nm us h => exact obj_end h

theorem scanProjExprLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (ix : Nat) (st : Nat) (tn : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanProjExprLoop b i w seen ix st tn)
      (objSpec (bitTable (keysOf projFields) projFields) 7 (fun (i, s, t) => ExprRec.proj t i s) w seen (ix, st, tn) (lineRest b i)) := by
  have hfu : bitTable (keysOf projFields) projFields .kUnknown = none := rfl
  fun_induction scanProjExprLoop b i w seen ix st tn
  case case1 i w seen ix st tn h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen ix st tn h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen ix st tn h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen ix st tn h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen ix st tn h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen ix st tn h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen ix st tn h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen ix st tn h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case12 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case14 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case16 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case18 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case20 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case22 i w seen ix st tn h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case23 i w seen ix st tn h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case24 i w seen ix st tn h => exact obj_end h

theorem scanRuleLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (ct : Nat) (nf : Nat) (rhs : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanRuleLoop b i w seen ct nf rhs)
      (objSpec (bitTable (keysOf ruleFields) ruleFields) 7 id w seen (⟨ct, nf, rhs⟩ : RuleRec) (lineRest b i)) := by
  have hfu : bitTable (keysOf ruleFields) ruleFields .kUnknown = none := rfl
  fun_induction scanRuleLoop b i w seen ct nf rhs
  case case1 i w seen ct nf rhs h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen ct nf rhs h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen ct nf rhs h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen ct nf rhs h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen ct nf rhs h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen ct nf rhs h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen ct nf rhs h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case12 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case14 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case16 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case18 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case20 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case22 i w seen ct nf rhs h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case23 i w seen ct nf rhs h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case24 i w seen ct nf rhs h => exact obj_end h

theorem scanRule_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanRule b v) (valueSpec (fun j => (decodeRule j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanRuleLoop_agrees b (v + 1) true 0 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanRuleListLoop_agrees (b : ByteArray) (i : USize) (acc : List RuleRec) (w : Bool)
    (hacc : w = false → acc ≠ []) :
    Agrees b i (scanRuleListLoop b i acc w)
      (arrSpec (fun j => (decodeRule j).toOption) w acc (lineRest b i)) := by
  fun_induction scanRuleListLoop b i acc w
  case case1 i acc w h c hws ih => exact arr_ws h hws (ih hacc)
  case case2 i acc w h c hws h93 hbad => exact arr_close_err h h93 hbad
  case case3 i acc w h c hws h93 hok => exact arr_close h h93 hok
  case case4 i acc h c hws h93 h44 => exact arr_comma_err h h44 rfl
  case case5 i acc w h c hws h93 h44 hw ih =>
    exact arr_comma h h44 hw hacc (ih (fun h => absurd h (by decide)))
  case case6 i acc w h c hws h93 h44 hd hnw => exact arr_item_notwant h hws h93 h44 hnw
  case case7 i acc w h c hws h93 h44 hd hnw err hres =>
    exact arr_item_err h hws h93 hnw (scanRule_agrees b i) hres
  case case8 i acc w h c hws h93 h44 hd hnw x e hres hj ih =>
    exact arr_item_ok h hws h93 hnw (scanRule_agrees b i) hres (ih (fun _ => by simp))
  case case9 i acc w h c hws h93 h44 hd hnw x e hres hj =>
    exact absurd (arr_item_progress (scanRule_agrees b i) hres) hj
  case case10 i acc w h c hws h93 h44 hd =>
    exact arr_other h hws h93 h44
      (obj_other_head h hd decodeRule (decodeObject_toOption_nonobj _ _ _))
  case case11 i acc w h => exact arr_end h

theorem scanRules_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanRules b v) (valueSpec (decodeList decodeRule) (lineRest b v)) := by
  rw [decodeList_eq_listD]
  exact listWrap_agrees (scanRuleListLoop_agrees b (v + 1) [] true (fun h => absurd h (by decide))) _

theorem scanIndRecLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (isUns : Bool) (kf : Bool) (lps : List Nat) (nm : Nat) (nIdx : Nat) (nMin : Nat) (nMot : Nat) (nP : Nat) (rules : List RuleRec) (ty : Nat) (al : List Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanIndRecLoop b i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al)
      (objSpec (bitTable (keysOf indRecFields) indRecFields) 2047 id w seen (⟨⟨nm, lps, ty⟩, isUns, kf, nIdx, nMin, nMot, nP, rules, al⟩ : IndRecRec) (lineRest b i)) := by
  have hfu : bitTable (keysOf indRecFields) indRecFields .kUnknown = none := rfl
  fun_induction scanIndRecLoop b i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al
  case case1 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case12 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case14 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case16 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case18 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case20 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case22 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case24 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case26 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case27 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case28 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case29 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case30 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case31 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case32 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case33 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case34 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case35 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case36 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case37 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case38 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case39 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case40 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case41 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case42 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case43 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case44 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case45 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case46 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case47 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanRules_agrees' b _) hres
  case case48 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanRules_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case49 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanRules_agrees' b _) hres) hj
  case case50 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case51 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case52 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case53 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case54 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case55 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case56 i w seen isUns kf lps nm nIdx nMin nMot nP rules ty al h => exact obj_end h

theorem scanIndTypeLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (ctors : List Nat) (isRec : Bool) (isUns : Bool) (lps : List Nat) (nm : Nat) (nIdx : Nat) (nNest : Nat) (nP : Nat) (ty : Nat) (al : List Nat) (fI fK fP fE fL : Bool) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanIndTypeLoop b i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL)
      (objSpec (bitTable (keysOf indTypeFields) indTypeFields) 32767 id w seen
        (⟨⟨nm, lps, ty⟩, ctors, isRec, isUns, nIdx, nNest, nP, al, fI, fK, fP, fE, fL⟩ : IndTypeRec) (lineRest b i)) := by
  have hfu : bitTable (keysOf indTypeFields) indTypeFields .kUnknown = none := rfl
  fun_induction scanIndTypeLoop b i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL
  case case1 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case12 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case14 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case16 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case18 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case20 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case22 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case24 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case26 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case27 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case28 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case29 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case30 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case31 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case32 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case33 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case34 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case35 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case36 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case37 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case38 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case39 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case40 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case41 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case42 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case43 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case44 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case45 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case46 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case47 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case48 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case49 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case50 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case51 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case52 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case53 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case54 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case55 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case56 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case57 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case58 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case59 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case60 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case61 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case62 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case63 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case64 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case65 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case66 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case67 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case68 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case69 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case70 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11 hk12 hk13 hk14 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case71 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case72 i w seen ctors isRec isUns lps nm nIdx nNest nP ty al fI fK fP fE fL h => exact obj_end h

theorem scanIndCtorLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (isUns : Bool) (lps : List Nat) (nm : Nat) (nF : Nat) (nP : Nat) (ty : Nat) (ci : Nat) (ind : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanIndCtorLoop b i w seen isUns lps nm nF nP ty ci ind)
      (objSpec (bitTable (keysOf indCtorFields) indCtorFields) 255 id w seen (⟨⟨nm, lps, ty⟩, isUns, nF, nP, ci, ind⟩ : IndCtorRec) (lineRest b i)) := by
  have hfu : bitTable (keysOf indCtorFields) indCtorFields .kUnknown = none := rfl
  fun_induction scanIndCtorLoop b i w seen isUns lps nm nF nP ty ci ind
  case case1 i w seen isUns lps nm nF nP ty ci ind h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen isUns lps nm nF nP ty ci ind h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen isUns lps nm nF nP ty ci ind h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case12 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case14 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case16 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case18 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case20 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case22 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case24 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case26 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case27 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case28 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case29 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case30 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case31 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case32 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case33 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case34 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case35 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case36 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case37 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case38 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case39 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case40 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case41 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case42 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 hk4 hk5 hk6 hk7 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case43 i w seen isUns lps nm nF nP ty ci ind h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case44 i w seen isUns lps nm nF nP ty ci ind h => exact obj_end h

theorem scanIndRec_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanIndRec b v) (valueSpec (fun j => (decodeIndRec j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanIndRecLoop_agrees b (v + 1) true 0 false false [] 0 0 0 0 0 [] 0 [] (fun h => absurd h (by decide))) (by decide) _

theorem scanIndRecListLoop_agrees (b : ByteArray) (i : USize) (acc : List IndRecRec) (w : Bool)
    (hacc : w = false → acc ≠ []) :
    Agrees b i (scanIndRecListLoop b i acc w)
      (arrSpec (fun j => (decodeIndRec j).toOption) w acc (lineRest b i)) := by
  fun_induction scanIndRecListLoop b i acc w
  case case1 i acc w h c hws ih => exact arr_ws h hws (ih hacc)
  case case2 i acc w h c hws h93 hbad => exact arr_close_err h h93 hbad
  case case3 i acc w h c hws h93 hok => exact arr_close h h93 hok
  case case4 i acc h c hws h93 h44 => exact arr_comma_err h h44 rfl
  case case5 i acc w h c hws h93 h44 hw ih =>
    exact arr_comma h h44 hw hacc (ih (fun h => absurd h (by decide)))
  case case6 i acc w h c hws h93 h44 hd hnw => exact arr_item_notwant h hws h93 h44 hnw
  case case7 i acc w h c hws h93 h44 hd hnw err hres =>
    exact arr_item_err h hws h93 hnw (scanIndRec_agrees b i) hres
  case case8 i acc w h c hws h93 h44 hd hnw x e hres hj ih =>
    exact arr_item_ok h hws h93 hnw (scanIndRec_agrees b i) hres (ih (fun _ => by simp))
  case case9 i acc w h c hws h93 h44 hd hnw x e hres hj =>
    exact absurd (arr_item_progress (scanIndRec_agrees b i) hres) hj
  case case10 i acc w h c hws h93 h44 hd =>
    exact arr_other h hws h93 h44
      (obj_other_head h hd decodeIndRec (decodeObject_toOption_nonobj _ _ _))
  case case11 i acc w h => exact arr_end h

theorem scanIndRecs_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanIndRecs b v) (valueSpec (decodeList decodeIndRec) (lineRest b v)) := by
  rw [decodeList_eq_listD]
  exact listWrap_agrees (scanIndRecListLoop_agrees b (v + 1) [] true (fun h => absurd h (by decide))) _

theorem scanIndType_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanIndType b v) (valueSpec (fun j => (decodeIndType j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanIndTypeLoop_agrees b (v + 1) true 0 [] false false [] 0 0 0 0 0 []
    false false false false false (fun h => absurd h (by decide))) (by decide) _

theorem scanIndTypeListLoop_agrees (b : ByteArray) (i : USize) (acc : List IndTypeRec) (w : Bool)
    (hacc : w = false → acc ≠ []) :
    Agrees b i (scanIndTypeListLoop b i acc w)
      (arrSpec (fun j => (decodeIndType j).toOption) w acc (lineRest b i)) := by
  fun_induction scanIndTypeListLoop b i acc w
  case case1 i acc w h c hws ih => exact arr_ws h hws (ih hacc)
  case case2 i acc w h c hws h93 hbad => exact arr_close_err h h93 hbad
  case case3 i acc w h c hws h93 hok => exact arr_close h h93 hok
  case case4 i acc h c hws h93 h44 => exact arr_comma_err h h44 rfl
  case case5 i acc w h c hws h93 h44 hw ih =>
    exact arr_comma h h44 hw hacc (ih (fun h => absurd h (by decide)))
  case case6 i acc w h c hws h93 h44 hd hnw => exact arr_item_notwant h hws h93 h44 hnw
  case case7 i acc w h c hws h93 h44 hd hnw err hres =>
    exact arr_item_err h hws h93 hnw (scanIndType_agrees b i) hres
  case case8 i acc w h c hws h93 h44 hd hnw x e hres hj ih =>
    exact arr_item_ok h hws h93 hnw (scanIndType_agrees b i) hres (ih (fun _ => by simp))
  case case9 i acc w h c hws h93 h44 hd hnw x e hres hj =>
    exact absurd (arr_item_progress (scanIndType_agrees b i) hres) hj
  case case10 i acc w h c hws h93 h44 hd =>
    exact arr_other h hws h93 h44
      (obj_other_head h hd decodeIndType (decodeObject_toOption_nonobj _ _ _))
  case case11 i acc w h => exact arr_end h

theorem scanIndTypes_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanIndTypes b v) (valueSpec (decodeList decodeIndType) (lineRest b v)) := by
  rw [decodeList_eq_listD]
  exact listWrap_agrees (scanIndTypeListLoop_agrees b (v + 1) [] true (fun h => absurd h (by decide))) _

theorem scanIndCtor_agrees (b : ByteArray) (v : USize) :
    Agrees b v (scanIndCtor b v) (valueSpec (fun j => (decodeIndCtor j).toOption) (lineRest b v)) :=
  objWrap_agrees (scanIndCtorLoop_agrees b (v + 1) true 0 false [] 0 0 0 0 0 0 (fun h => absurd h (by decide))) (by decide) _

theorem scanIndCtorListLoop_agrees (b : ByteArray) (i : USize) (acc : List IndCtorRec) (w : Bool)
    (hacc : w = false → acc ≠ []) :
    Agrees b i (scanIndCtorListLoop b i acc w)
      (arrSpec (fun j => (decodeIndCtor j).toOption) w acc (lineRest b i)) := by
  fun_induction scanIndCtorListLoop b i acc w
  case case1 i acc w h c hws ih => exact arr_ws h hws (ih hacc)
  case case2 i acc w h c hws h93 hbad => exact arr_close_err h h93 hbad
  case case3 i acc w h c hws h93 hok => exact arr_close h h93 hok
  case case4 i acc h c hws h93 h44 => exact arr_comma_err h h44 rfl
  case case5 i acc w h c hws h93 h44 hw ih =>
    exact arr_comma h h44 hw hacc (ih (fun h => absurd h (by decide)))
  case case6 i acc w h c hws h93 h44 hd hnw => exact arr_item_notwant h hws h93 h44 hnw
  case case7 i acc w h c hws h93 h44 hd hnw err hres =>
    exact arr_item_err h hws h93 hnw (scanIndCtor_agrees b i) hres
  case case8 i acc w h c hws h93 h44 hd hnw x e hres hj ih =>
    exact arr_item_ok h hws h93 hnw (scanIndCtor_agrees b i) hres (ih (fun _ => by simp))
  case case9 i acc w h c hws h93 h44 hd hnw x e hres hj =>
    exact absurd (arr_item_progress (scanIndCtor_agrees b i) hres) hj
  case case10 i acc w h c hws h93 h44 hd =>
    exact arr_other h hws h93 h44
      (obj_other_head h hd decodeIndCtor (decodeObject_toOption_nonobj _ _ _))
  case case11 i acc w h => exact arr_end h

theorem scanIndCtors_agrees' (b : ByteArray) (v : USize) :
    Agrees b v (scanIndCtors b v) (valueSpec (decodeList decodeIndCtor) (lineRest b v)) := by
  rw [decodeList_eq_listD]
  exact listWrap_agrees (scanIndCtorListLoop_agrees b (v + 1) [] true (fun h => absurd h (by decide))) _

/-! ### The declarations' bit orders

The scanner's bit order of the keys of `thm`, `def` and `opaque`; every
other kind lists its fields in that order (`keysOf`). -/

def thmOrder : List Key := [.kAll, .kLevelParams, .kName, .kType, .kValue]
def defOrder : List Key := [.kAll, .kHints, .kLevelParams, .kName, .kSafety, .kType, .kValue]
def opaqueOrder : List Key := [.kAll, .kIsUnsafe, .kLevelParams, .kName, .kType, .kValue]

theorem scanAxiomDeclLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (isUns : Bool) (lps : List Nat) (nm : Nat) (ty : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanAxiomDeclLoop b i w seen isUns lps nm ty)
      (objSpec (bitTable (keysOf axiomFields) axiomFields) 15 (fun d => DeclRec.ax d.cv d.isUnsafe) w seen ({ cv := ⟨nm, lps, ty⟩, isUnsafe := isUns } : DeclFields) (lineRest b i)) := by
  have hfu : bitTable (keysOf axiomFields) axiomFields .kUnknown = none := rfl
  fun_induction scanAxiomDeclLoop b i w seen isUns lps nm ty
  case case1 i w seen isUns lps nm ty h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen isUns lps nm ty h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen isUns lps nm ty h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen isUns lps nm ty h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen isUns lps nm ty h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen isUns lps nm ty h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case12 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case14 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case16 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case18 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case20 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case22 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case24 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case26 i w seen isUns lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case27 i w seen isUns lps nm ty h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case28 i w seen isUns lps nm ty h => exact obj_end h

theorem scanDefDeclLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (al : List Nat) (hints : HintsRec) (lps : List Nat) (nm : Nat) (safety : String) (ty : Nat) (vl : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanDefDeclLoop b i w seen al hints lps nm safety ty vl)
      (objSpec (bitTable defOrder defFields) 127 (fun d => DeclRec.defn d.cv d.value d.hints d.safety d.all) w seen ({ cv := ⟨nm, lps, ty⟩, value := vl, hints := hints, safety := safety, all := al } : DeclFields) (lineRest b i)) := by
  have hfu : bitTable defOrder defFields .kUnknown = none := rfl
  fun_induction scanDefDeclLoop b i w seen al hints lps nm safety ty vl
  case case1 i w seen al hints lps nm safety ty vl h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen al hints lps nm safety ty vl h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen al hints lps nm safety ty vl h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen al hints lps nm safety ty vl h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen al hints lps nm safety ty vl h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen al hints lps nm safety ty vl h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case12 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case14 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanHints_agrees' b _) hres
  case case16 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanHints_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanHints_agrees' b _) hres) hj
  case case18 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case20 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case22 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case24 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case26 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case27 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanString_agrees' b _) hres
  case case28 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanString_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case29 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanString_agrees' b _) hres) hj
  case case30 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case31 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case32 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case33 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case34 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case35 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case36 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case37 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case38 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 hk4 hk5 hk6 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case39 i w seen al hints lps nm safety ty vl h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case40 i w seen al hints lps nm safety ty vl h => exact obj_end h

theorem scanThmDeclLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (al : List Nat) (lps : List Nat) (nm : Nat) (ty : Nat) (vl : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanThmDeclLoop b i w seen al lps nm ty vl)
      (objSpec (bitTable thmOrder thmFields) 31 (fun d => DeclRec.thm d.cv d.value d.all) w seen ({ cv := ⟨nm, lps, ty⟩, value := vl, all := al } : DeclFields) (lineRest b i)) := by
  have hfu : bitTable thmOrder thmFields .kUnknown = none := rfl
  fun_induction scanThmDeclLoop b i w seen al lps nm ty vl
  case case1 i w seen al lps nm ty vl h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen al lps nm ty vl h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen al lps nm ty vl h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen al lps nm ty vl h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen al lps nm ty vl h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen al lps nm ty vl h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case12 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case14 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case16 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case18 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case20 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case22 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case24 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case26 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case27 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case28 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case29 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case30 i w seen al lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 hk4 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case31 i w seen al lps nm ty vl h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case32 i w seen al lps nm ty vl h => exact obj_end h

theorem scanOpaqueDeclLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (al : List Nat) (isUns : Bool) (lps : List Nat) (nm : Nat) (ty : Nat) (vl : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanOpaqueDeclLoop b i w seen al isUns lps nm ty vl)
      (objSpec (bitTable opaqueOrder opaqueFields) 61 (fun d => DeclRec.opaq d.cv d.value d.isUnsafe d.all) w seen ({ cv := ⟨nm, lps, ty⟩, isUnsafe := isUns, value := vl, all := al } : DeclFields) (lineRest b i)) := by
  have hfu : bitTable opaqueOrder opaqueFields .kUnknown = none := rfl
  fun_induction scanOpaqueDeclLoop b i w seen al isUns lps nm ty vl
  case case1 i w seen al isUns lps nm ty vl h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen al isUns lps nm ty vl h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen al isUns lps nm ty vl h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen al isUns lps nm ty vl h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen al isUns lps nm ty vl h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen al isUns lps nm ty vl h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case12 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case14 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanBool_agrees' b _) hres
  case case16 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanBool_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanBool_agrees' b _) hres) hj
  case case18 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case20 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case22 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case24 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case26 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case27 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case28 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case29 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case30 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case31 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case32 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case33 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case34 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 hk4 hk5 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case35 i w seen al isUns lps nm ty vl h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case36 i w seen al isUns lps nm ty vl h => exact obj_end h

theorem scanQuotDeclLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (kind : String) (lps : List Nat) (nm : Nat) (ty : Nat) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanQuotDeclLoop b i w seen kind lps nm ty)
      (objSpec (bitTable (keysOf quotFields) quotFields) 15 (fun d => DeclRec.quot d.cv d.kind) w seen ({ cv := ⟨nm, lps, ty⟩, kind := kind } : DeclFields) (lineRest b i)) := by
  have hfu : bitTable (keysOf quotFields) quotFields .kUnknown = none := rfl
  fun_induction scanQuotDeclLoop b i w seen kind lps nm ty
  case case1 i w seen kind lps nm ty h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen kind lps nm ty h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen kind lps nm ty h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen kind lps nm ty h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen kind lps nm ty h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen kind lps nm ty h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen kind lps nm ty h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanString_agrees' b _) hres
  case case12 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanString_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanString_agrees' b _) hres) hj
  case case14 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanNatList_agrees' b _) hres
  case case16 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanNatList_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanNatList_agrees' b _) hres) hj
  case case18 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case20 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case22 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case23 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (natRes_agrees b _) (natRes_err he)
  case case24 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (natRes_agrees b _) (natRes_ok he)
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case25 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk hdup e he hj =>
    exact absurd (obj_read_progress h h34 hke hv (natRes_agrees b _) (natRes_ok he)) hj
  case case26 i w seen kind lps nm ty h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 hk3 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case27 i w seen kind lps nm ty h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case28 i w seen kind lps nm ty h => exact obj_end h

theorem scanIndDeclLoop_agrees (b : ByteArray) (i : USize) (w : Bool) (seen : UInt32)
    (ctors : List IndCtorRec) (recs : List IndRecRec) (types : List IndTypeRec) (hw : w = false → seen ≠ 0) :
    Agrees b i (scanIndDeclLoop b i w seen ctors recs types)
      (objSpec (bitTable (keysOf indFields) indFields) 7 (fun (cs, rs, ts) => DeclRec.ind ts cs rs) w seen (ctors, recs, types) (lineRest b i)) := by
  have hfu : bitTable (keysOf indFields) indFields .kUnknown = none := rfl
  fun_induction scanIndDeclLoop b i w seen ctors recs types
  case case1 i w seen ctors recs types h c hc ih => exact obj_ws h hc (ih hw)
  case case2 i w seen ctors recs types h c hws h125 hbad => exact obj_close_err h h125 hws (.inl hbad)
  case case3 i w seen ctors recs types h c hws h125 h1 hbad => exact obj_close_err h h125 hws (.inr hbad)
  case case4 i w seen ctors recs types h c hws h125 h1 h2 => exact obj_close_ok h h125 h1 h2 rfl
  case case5 i seen ctors recs types h c hws h125 h44 => exact obj_comma_err h h44 rfl
  case case6 i w seen ctors recs types h c hws h125 h44 hnw ih =>
    exact obj_comma h h44 hnw hw (ih (fun h => absurd h (by decide)))
  case case7 i w seen ctors recs types h c hws h125 h44 h34 hnw => exact obj_quote_notwant h h34 hnw
  case case8 i w seen ctors recs types h c hws h125 h44 h34 hnw ke hke => exact obj_nokey hfu h h34 hnw (.inl hke)
  case case9 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv => exact obj_nokey hfu h h34 hnw (.inr hv)
  case case10 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case11 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanIndCtors_agrees' b _) hres
  case case12 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanIndCtors_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case13 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanIndCtors_agrees' b _) hres) hj
  case case14 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case15 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanIndRecs_agrees' b _) hres
  case case16 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanIndRecs_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case17 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanIndRecs_agrees' b _) hres) hj
  case case18 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup =>
    exact obj_dup hfu h h34 hnw hk hdup rfl
  case case19 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup err hres =>
    exact obj_read_err hfu h h34 hnw hke hv hk rfl (scanIndTypes_agrees' b _) hres
  case case20 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj ih =>
    exact obj_read_ok hfu h h34 hnw hke hv hk rfl hdup (scanIndTypes_agrees' b _) hres
      (ih (fun _ => or_mask_ne_zero (by decide))) rfl
  case case21 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk hdup x e hres hj =>
    exact absurd (obj_read_progress h h34 hke hv (scanIndTypes_agrees' b _) hres) hj
  case case22 i w seen ctors recs types h c hws h125 h44 h34 hnw ke v hke hv hk0 hk1 hk2 =>
    refine obj_unknown hfu h h34 hnw ?_
    generalize keyOfMember b i ke = k at *
    cases k <;> first | rfl | exact absurd rfl ‹_›
  case case23 i w seen ctors recs types h c hws h125 h44 h34 => exact obj_other h hws h125 h44 h34
  case case24 i w seen ctors recs types h => exact obj_end h

end LeanExport.Scan
