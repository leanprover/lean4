module

public import Verif.LeanExport.Spec.Schema
import all Verif.LeanExport.Spec.Schema
public import LeanExport.Scan.Writer
import all LeanExport.Scan.Writer
import Verif.LeanExport.Proof.LineFold
import all Verif.LeanExport.Proof.LineFold
import Verif.LeanExport.Proof.Scalars

/-!
# The JSON value of a record

`lineJson r` is the JSON value that `LeanExport.Scan.writeLine` writes for the record `r`: its
members in the order the writer writes them. `decodeLine_lineJson` shows that the schema decodes it
back to `r`.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-! ## The values -/

/-- A natural number as a JSON number. -/
abbrev jnat (n : Nat) : Json := .num n

def jnats (ns : List Nat) : Json := .arr (ns.map jnat)

/-- The decimal digits of `n`, most significant first. -/
def natChars (n : Nat) : List Char :=
  if n < 10 then [Char.ofNat (48 + n)] else natChars (n / 10) ++ [Char.ofNat (48 + n % 10)]

/-- The digits of `n` as a string, the `natVal` literal. -/
def natString (n : Nat) : String := String.ofList (natChars n)

/-- The lowercase hexadecimal digit `d`, as a character. -/
def hexChar (d : UInt8) : Char := Char.ofNat (hexDigit d).toNat

/-- The bytes `bs`, two lowercase hexadecimal digits each. -/
def hexChars (bs : List UInt8) : List Char := bs.flatMap fun x => [hexChar (x / 16), hexChar (x % 16)]

/-- The bytes of `b` in hexadecimal, the `byteArrayVal` literal. -/
def hexString (b : ByteArray) : String := String.ofList (hexChars b.data.toList)

def BinderInfoRec.json (bi : BinderInfoRec) : Json := .str bi.spelling

def HintsRec.json : HintsRec → Json
  | .abbrev => .str "abbrev"
  | .opaque => .str "opaque"
  | .regular n => .obj [("regular", jnat n)]

def RuleRec.json (r : RuleRec) : Json :=
  .obj [("ctor", jnat r.ctor), ("nfields", jnat r.nfields), ("rhs", jnat r.rhs)]

def NameRec.json : NameRec → String × Json
  | .str pre s => ("str", .obj [("pre", jnat pre), ("str", .str s)])
  | .num pre n => ("num", .obj [("i", jnat n), ("pre", jnat pre)])

def LevelRec.json : LevelRec → String × Json
  | .succ u => ("succ", jnat u)
  | .max u v => ("max", jnats [u, v])
  | .imax u v => ("imax", jnats [u, v])
  | .param n => ("param", jnat n)

def binderJson (name : Nat) (bi : BinderInfoRec) (type body : Nat) : Json :=
  .obj [("binderInfo", bi.json), ("body", jnat body), ("name", jnat name), ("type", jnat type)]

/-- An expression line's members. -/
def ExprRec.json (i : Nat) : ExprRec → List (String × Json)
  | .bvar k => [("bvar", jnat k), ("ie", jnat i)]
  | .byteArrayVal b => [("byteArrayVal", .str (hexString b)), ("ie", jnat i)]
  | .app fn arg => [("app", .obj [("arg", jnat arg), ("fn", jnat fn)]), ("ie", jnat i)]
  | .const name us => [("const", .obj [("name", jnat name), ("us", jnats us)]), ("ie", jnat i)]
  | .forallE name bi type body => [("forallE", binderJson name bi type body), ("ie", jnat i)]
  | .lam name bi type body => [("ie", jnat i), ("lam", binderJson name bi type body)]
  | .letE name type value body nondep =>
    [("ie", jnat i), ("letE", .obj [("body", jnat body), ("name", jnat name),
      ("nondep", .bool nondep), ("type", jnat type), ("value", jnat value)])]
  | .mdata e => [("ie", jnat i), ("mdata", .obj [("data", .obj []), ("expr", jnat e)])]
  | .natVal n => [("ie", jnat i), ("natVal", .str (natString n))]
  | .proj typeName idx struct =>
    [("ie", jnat i), ("proj", .obj [("idx", jnat idx), ("struct", jnat struct),
      ("typeName", jnat typeName)])]
  | .sort u => [("ie", jnat i), ("sort", jnat u)]
  | .strVal s => [("ie", jnat i), ("strVal", .str s)]

/-- The `levelParams` and `name` members of a declaration. -/
def CVRec.json (cv : CVRec) : List (String × Json) :=
  [("levelParams", jnats cv.levelParams), ("name", jnat cv.name)]

def IndTypeRec.json (t : IndTypeRec) : Json :=
  .obj ([("all", jnats t.all), ("ctors", jnats t.ctors), ("hasEta", .bool t.hasEta),
    ("hasLargeElim", .bool t.hasLargeElim), ("hasProjections", .bool t.hasProjections),
    ("isImpredicative", .bool t.isImpredicative), ("isK", .bool t.isK), ("isRec", .bool t.isRec),
    ("isUnsafe", .bool t.isUnsafe)] ++ t.cv.json ++
    [("numIndices", jnat t.numIndices), ("numNested", jnat t.numNested),
      ("numParams", jnat t.numParams), ("type", jnat t.cv.type)])

def IndCtorRec.json (c : IndCtorRec) : Json :=
  .obj ([("cidx", jnat c.cidx), ("induct", jnat c.induct), ("isUnsafe", .bool c.isUnsafe)] ++
    c.cv.json ++ [("numFields", jnat c.numFields), ("numParams", jnat c.numParams),
      ("type", jnat c.cv.type)])

def IndRecRec.json (r : IndRecRec) : Json :=
  .obj ([("all", jnats r.all), ("isUnsafe", .bool r.isUnsafe), ("k", .bool r.k)] ++ r.cv.json ++
    [("numIndices", jnat r.numIndices), ("numMinors", jnat r.numMinors),
      ("numMotives", jnat r.numMotives), ("numParams", jnat r.numParams),
      ("rules", .arr (r.rules.map RuleRec.json)), ("type", jnat r.cv.type)])

def DeclRec.json : DeclRec → String × Json
  | .ax cv isUnsafe =>
    ("axiom", .obj ([("isUnsafe", .bool isUnsafe)] ++ cv.json ++ [("type", jnat cv.type)]))
  | .defn cv value hints safety all =>
    ("def", .obj ([("all", jnats all), ("hints", hints.json)] ++ cv.json ++
      [("safety", .str safety), ("type", jnat cv.type), ("value", jnat value)]))
  | .thm cv value all =>
    ("thm", .obj ([("all", jnats all)] ++ cv.json ++
      [("type", jnat cv.type), ("value", jnat value)]))
  | .opaq cv value isUnsafe all =>
    ("opaque", .obj ([("all", jnats all), ("isUnsafe", .bool isUnsafe)] ++ cv.json ++
      [("type", jnat cv.type), ("value", jnat value)]))
  | .quot cv kind =>
    ("quot", .obj ([("kind", .str kind)] ++ cv.json ++ [("type", jnat cv.type)]))
  | .ind types ctors recs =>
    ("inductive", .obj [("ctors", .arr (ctors.map IndCtorRec.json)),
      ("recs", .arr (recs.map IndRecRec.json)), ("types", .arr (types.map IndTypeRec.json))])

/-- The JSON value of a line. -/
def lineJson : LineRec → Json
  | .name i r => .obj [("in", jnat i), r.json]
  | .level i r => .obj [("il", jnat i), r.json]
  | .expr i r => .obj (r.json i)
  | .decl d => .obj [d.json]
  | .header => .obj [("meta", .obj [])]

/-! ## Decoding -/

theorem nat?_jnat (n : Nat) : (jnat n).nat? = some n := by simp [Json.nat?]

theorem decodeList_map {item : Json → Option α} {j : α → Json} (h : ∀ x, item (j x) = some x) :
    ∀ xs : List α, decodeList item (.arr (xs.map j)) = some xs
  | [] => rfl
  | x :: xs => by
    have := decodeList_map h xs
    simp only [decodeList] at this ⊢
    simp [List.mapM_cons, h, this]

theorem natList?_jnats (ns : List Nat) : (jnats ns).natList? = some ns := by
  have := decodeList_map (item := Json.nat?) nat?_jnat ns
  simpa [decodeList, jnats, Json.natList?] using this

theorem decodeRule_json (r : RuleRec) : decodeRule r.json = some r := by
  simp [decodeRule, RuleRec.json, decodeObject, ruleFields, readMembers, fieldOf, Field.of, nat?_jnat]

theorem decodeIndType_json (t : IndTypeRec) : decodeIndType t.json = some t := by
  simp [decodeIndType, IndTypeRec.json, CVRec.json, decodeObject, indTypeFields, readMembers, fieldOf,
    Field.of, nat?_jnat, natList?_jnats, Json.bool?]

theorem decodeIndCtor_json (c : IndCtorRec) : decodeIndCtor c.json = some c := by
  simp [decodeIndCtor, IndCtorRec.json, CVRec.json, decodeObject, indCtorFields, readMembers,
    fieldOf, Field.of, nat?_jnat, natList?_jnats, Json.bool?]

theorem decodeIndRec_json (r : IndRecRec) : decodeIndRec r.json = some r := by
  simp [decodeIndRec, IndRecRec.json, CVRec.json, decodeObject, indRecFields, readMembers,
    fieldOf, Field.of, nat?_jnat, natList?_jnats, Json.bool?, decodeList_map decodeRule_json]

theorem digitChar (k : Nat) (h : k < 10) :
    (Char.ofNat (48 + k)).isDigit = true ∧ (Char.ofNat (48 + k)).toNat - 48 = k := by
  revert k; decide

theorem natChars_spec (n : Nat) : natChars n ≠ [] ∧ (∀ c ∈ natChars n, c.isDigit) ∧
    (natChars n).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold natChars
    split
    · have := digitChar n (by omega)
      simp [this]
    · have := digitChar (n % 10) (by omega)
      obtain ⟨_, h2, h3⟩ := ih (n / 10) (by omega)
      refine ⟨by simp, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact h2 c hc
        · exact this.1
      · simp only [List.foldl_append, h3, List.foldl_cons, List.foldl_nil, this.2]
        omega

theorem natVal?_natString (n : Nat) : Json.natVal? (.str (natString n)) = some n := by
  obtain ⟨h1, h2, h3⟩ := natChars_spec n
  simp [Json.natVal?, Spec.decimalValue?, natString, h1]
  exact ⟨h2, h3⟩

theorem hexDigit?_hexChar : ∀ d : UInt8, d < 16 → Spec.hexDigit? (hexChar d) = some d.toNat :=
  uint8_forall (by decide +kernel)

theorem div16_lt : ∀ x : UInt8, x / 16 < 16 := uint8_forall (by decide +kernel)

theorem mod16_lt : ∀ x : UInt8, x % 16 < 16 := uint8_forall (by decide +kernel)

theorem ofNat_hex : ∀ x : UInt8, 16 * UInt8.ofNat (x.toNat / 16) + UInt8.ofNat (x.toNat % 16) = x :=
  uint8_forall (by decide +kernel)

theorem hexBytes?_hexChars : ∀ bs : List UInt8, Spec.hexBytes? (hexChars bs) = some bs
  | [] => rfl
  | x :: bs => by
    have h1 := hexDigit?_hexChar (x / 16) (div16_lt x)
    have h2 := hexDigit?_hexChar (x % 16) (mod16_lt x)
    simp [hexChars] at hexBytes?_hexChars ⊢
    simp [Spec.hexBytes?, h1, h2, hexBytes?_hexChars bs, ofNat_hex]

theorem byteArrayVal?_hexString (b : ByteArray) :
    Json.byteArrayVal? (.str (hexString b)) = some b := by
  simp [Json.byteArrayVal?, Spec.hexValue?, hexString, hexBytes?_hexChars]

theorem binderInfo?_json (bi : BinderInfoRec) : bi.json.binderInfo? = some bi := by
  cases bi <;> rfl

theorem hints?_json (h : HintsRec) : h.json.hints? = some h := by
  cases h <;> simp [HintsRec.json, Json.hints?, Spec.hintsOfString?, nat?_jnat]

set_option linter.unusedSimpArgs false in
/-- **The schema decodes a record's JSON value to the record.** -/
theorem decodeLine_lineJson (r : LineRec) : decodeLine (lineJson r) = some r := by
  cases r with
  | name i r =>
    cases r <;>
    simp [lineJson, decodeLine_obj_eq_foldLine, foldLine,
      decodeLineMembers, decodeLineMember, memberRead, closeLine, FoldPayload.isAbsent,
      decodeObject, readMembers, fieldOf, Field.of, Field.check, nat?_jnat, natList?_jnats,
      Json.bool?, Json.str?, Json.object?, NameRec.json, decodeStrName, decodeNumName, strNameFields,
      numNameFields]
  | level i r =>
    cases r <;>
    simp [lineJson, decodeLine_obj_eq_foldLine, foldLine,
      decodeLineMembers, decodeLineMember, memberRead, closeLine, FoldPayload.isAbsent,
      decodeObject, readMembers, fieldOf, Field.of, Field.check, nat?_jnat, natList?_jnats,
      Json.bool?, Json.str?, Json.object?, LevelRec.json, Json.natPair?]
  | expr i r =>
    cases r <;>
    simp [lineJson, decodeLine_obj_eq_foldLine, foldLine,
      decodeLineMembers, decodeLineMember, memberRead, closeLine, FoldPayload.isAbsent,
      decodeObject, readMembers, fieldOf, Field.of, Field.check, nat?_jnat, natList?_jnats,
      Json.bool?, Json.str?, Json.object?, ExprRec.json, binderJson, binderInfo?_json, natVal?_natString,
      byteArrayVal?_hexString,
      decodeApp, decodeLam, decodeForall, decodeLet, decodeConst, decodeProj, decodeMdata,
      appFields, binderFields, letFields, constFields, projFields, mdataFields]
  | decl d =>
    cases d <;>
    simp [lineJson, DeclRec.json, CVRec.json, decodeLine_obj_eq_foldLine, foldLine,
      decodeLineMembers, decodeLineMember, memberRead, closeLine, FoldPayload.isAbsent,
      decodeAxiom, decodeDef, decodeThm, decodeOpaque, decodeQuot, decodeInductive, axiomFields,
      defFields, thmFields, opaqueFields, quotFields, indFields, cvFields, allField, valueField,
      isUnsafeField, decodeObject, readMembers, fieldOf, Field.of, nat?_jnat, natList?_jnats,
      Json.bool?, Json.str?, hints?_json, decodeList_map decodeIndType_json,
      decodeList_map decodeIndCtor_json, decodeList_map decodeIndRec_json]
  | header => rfl

end LeanExport.Scan
