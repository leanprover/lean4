module

import all LeanExport.Scan.Writer
import all Verif.LeanExport.Proof.Kit
public import Verif.LeanExport.Proof.WriterText
import all Verif.LeanExport.Proof.WriterText
public import Verif.LeanExport.Proof.WriterJson
import all Verif.LeanExport.Proof.WriterJson
public meta import Lean.Meta.Tactic.Simp.Types
import Lean.Expr
import all Init.Data.Repr

/-!
# The writer writes the compact JSON text

Each of the writer's functions appends the `render`ing (`Verif.LeanExport.Proof.WriterText`) of the
JSON value (`Verif.LeanExport.Proof.WriterJson`) of what it writes: `writeLine_data` for a line.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

open Lean Meta Simp in
/-- Evaluates `lit "…"` to its list of bytes. -/
simproc reduceLit (lit _) := fun e => do
  let_expr lit s := e | return .continue
  let .lit (.strVal str) := s | return .continue
  let u8 := mkConst ``UInt8
  let rhs ← mkListLit u8 (← str.toUTF8.toList.mapM fun b => mkNumeral u8 b.toNat)
  let h₁ := mkApp (mkConst ``lit_eq_toByteArray) s
  let some (_, _, mid) := (← inferType h₁).eq? | return .continue
  let pf := mkApp6 (mkConst ``Eq.trans [1]) (mkApp (mkConst ``List [0]) u8) e mid rhs h₁
    (← mkEqRefl rhs)
  return .done { expr := rhs, proof? := some pf }

/-! ## Scalars -/

@[simp] theorem data_push (b : ByteArray) (x : UInt8) :
    (b.push x).data.toList = b.data.toList ++ [x] := by
  simp [ByteArray.push]

@[simp] theorem data_pushLit (b : ByteArray) (s : String) :
    (pushLit b s).data.toList = b.data.toList ++ lit s := by
  simp [pushLit, lit]

theorem render_jnat (n : Nat) : render (jnat n) = natBytes n := by
  simp [render]

theorem pushDigits64_data (b : ByteArray) :
    ∀ (fuel : Nat) (n : UInt64), n.toNat < 10 ^ (fuel + 1) →
      (pushDigits64 b n (fuel + 1)).data.toList = b.data.toList ++ natBytes n.toNat := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hlt : n < 10 := by rw [UInt64.lt_iff_toNat_lt]; simpa using hn
    have hlt' : n.toNat < 10 := by simpa using hn
    rw [pushDigits64, natBytes]
    simp only [hlt, hlt', ↓reduceIte, data_push]
    congr 3
  | succ fuel ih =>
    intro n hn
    rw [pushDigits64]
    split
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hlt' : n.toNat < 10 := by simpa using hlt
      rw [natBytes]
      simp only [hlt', ↓reduceIte, data_push]
      congr 3
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt] at hge
      simp only [UInt64.reduceToNat] at hge
      have h10 : (n / 10).toNat < 10 ^ (fuel + 1) := by
        rw [UInt64.toNat_div]; simp only [UInt64.reduceToNat]
        rw [Nat.pow_succ] at hn; omega
      rw [data_push, ih _ h10]
      have hge' : ¬ n.toNat < 10 := by omega
      conv => rhs; rw [natBytes]; simp only [hge', ↓reduceIte]
      rw [List.append_assoc, UInt64.toNat_div]
      congr 3

theorem lit_digitChar (d : Nat) (h : d < 10) :
    lit (.singleton d.digitChar) = [48 + d.toUInt8] := by
  rw [lit_toList, String.toList_singleton, List.flatMap_singleton]
  exact (by decide +kernel : ∀ d : Fin 10,
    String.utf8EncodeChar (Nat.digitChar d) = [48 + Nat.toUInt8 d]) ⟨d, h⟩

/-- `Nat.repr` spells a number with the bytes of `natBytes`. -/
theorem lit_repr (n : Nat) : lit n.repr = natBytes n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natBytes]
    split
    · rw [Nat.repr_of_lt (by assumption), lit_digitChar n (by assumption)]
    · rw [Nat.repr_of_ge (by omega), lit_append, lit_digitChar _ (Nat.mod_lt _ (by omega)),
        ih _ (by omega)]

@[simp] theorem pushNat_data (b : ByteArray) (n : Nat) :
    (pushNat b n).data.toList = b.data.toList ++ render (jnat n) := by
  rw [render_jnat, pushNat]
  split
  · rename_i h
    rw [natBytes]; simp only [h, ↓reduceIte, data_push]
  split
  · rename_i h
    have h64 : n.toUInt64.toNat = n := by simp; omega
    have := pushDigits64_data b 19 n.toUInt64 (by rw [h64]; simp [UInt64.size] at h ⊢; omega)
    rwa [h64] at this
  · rw [data_pushLit, lit_repr]

theorem pushEscaped_data (s : String) : ∀ (k i : Nat) (b : ByteArray), s.utf8ByteSize - i = k →
    (pushEscaped b s i).data.toList = b.data.toList ++ ((lit s).drop i).flatMap escByte := by
  have hlen : (lit s).length = s.utf8ByteSize := by
    simp [lit_eq_toByteArray, ← String.size_toByteArray]
  intro k
  induction k with
  | zero =>
    intro i b hk
    rw [pushEscaped]
    have : (lit s).drop i = [] := List.drop_of_length_le (by omega)
    simp [show ¬ i < s.utf8ByteSize by omega, this]
  | succ k ih =>
    intro i b hk
    have hi : i < s.utf8ByteSize := by omega
    have hi' : i < (lit s).length := by omega
    rw [pushEscaped]
    simp only [hi, ↓reduceDIte]
    rw [ih (i + 1) _ (by omega), List.drop_eq_getElem_cons hi', List.flatMap_cons,
      ← List.append_assoc]
    congr 1
    have hc : s.getUTF8Byte ⟨i⟩ hi = (lit s)[i]'(by omega) := by
      simp [String.getUTF8Byte_eq_getElem, lit_eq_toByteArray]; rfl
    rw [hc]
    generalize (lit s)[i] = c
    by_cases h1 : c = 34 <;> by_cases h2 : c = 92 <;> by_cases h3 : c < 32 <;>
      by_cases h4 : c = 10 <;> by_cases h5 : c = 13 <;>
      simp only [beq_iff_eq, h1, h2, h3, h4, h5, ↓reduceIte, escByte] <;> simp_all

@[simp] theorem pushStr_data (b : ByteArray) (s : String) :
    (pushStr b s).data.toList = b.data.toList ++ render (.str s) := by
  simp [pushStr, pushEscaped_data s _ 0 _ rfl, render, strBytes]

/-- The two lowercase hexadecimal digits of a byte. -/
abbrev hexPair (x : UInt8) : List UInt8 := [hexDigit (x / 16), hexDigit (x % 16)]

theorem pushHexFrom_data (a : ByteArray) : ∀ (k i : Nat) (b : ByteArray), a.size - i = k →
    (pushHexFrom b a i).data.toList = b.data.toList ++ (a.data.toList.drop i).flatMap hexPair := by
  intro k
  induction k with
  | zero =>
    intro i b hk
    have hi : ¬ i < a.size := by omega
    have : a.data.toList.drop i = [] := List.drop_of_length_le (by
      simp only [Array.length_toList]; exact Nat.le_of_not_lt hi)
    rw [pushHexFrom]
    simp only [hi, ↓reduceDIte, this, List.flatMap_nil, List.append_nil]
  | succ k ih =>
    intro i b hk
    have hi : i < a.size := by omega
    have hi' : i < a.data.toList.length := by simp only [Array.length_toList]; exact hi
    rw [pushHexFrom]
    simp only [hi, ↓reduceDIte]
    rw [ih (i + 1) _ (by omega), List.drop_eq_getElem_cons hi',
      List.flatMap_cons, data_push, data_push]
    have : a[i] = a.data.toList[i] := by simp [ByteArray.getElem_eq_getElem_data]
    rw [this]
    simp only [hexPair, List.append_assoc, List.cons_append, List.nil_append]

theorem hexChar_esc : ∀ d : UInt8, d < 16 →
    (String.utf8EncodeChar (hexChar d)).flatMap escByte = [hexDigit d] :=
  uint8_forall (by decide +kernel)

theorem esc_hexString (a : ByteArray) :
    (lit (hexString a)).flatMap escByte = a.data.toList.flatMap hexPair := by
  rw [hexString, lit_toList, String.toList_ofList, List.flatMap_assoc, hexChars, List.flatMap_assoc]
  generalize a.data.toList = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hexChar_esc _ (div16_lt x),
      hexChar_esc _ (mod16_lt x), hexPair, List.cons_append, List.nil_append]

@[simp] theorem pushHex_data (b : ByteArray) (a : ByteArray) :
    (pushHex b a).data.toList = b.data.toList ++ render (.str (hexString a)) := by
  rw [pushHex, data_push, pushHexFrom_data a _ 0 _ rfl, data_push, List.drop_zero, render, strBytes,
    esc_hexString]
  simp

@[simp] theorem pushBool_data (b : ByteArray) (x : Bool) :
    (pushBool b x).data.toList = b.data.toList ++ render (.bool x) := by
  cases x <;> simp [pushBool, render]

/-! ## Lists -/

theorem pushNatListRest_data : ∀ (b : ByteArray) (ns : List Nat),
    (pushNatListRest b ns).data.toList = b.data.toList ++ renderElems (ns.map jnat)
  | b, [] => by simp [pushNatListRest, renderElems]
  | b, n :: ns => by simp [pushNatListRest, pushNatListRest_data _ ns, renderElems]

@[simp] theorem pushNatList_data (b : ByteArray) (ns : List Nat) :
    (pushNatList b ns).data.toList = b.data.toList ++ render (jnats ns) := by
  cases ns <;> simp [pushNatList, jnats, render, pushNatListRest_data]

theorem pushListWith_data {f : ByteArray → α → ByteArray} {j : α → Json}
    (hf : ∀ b x, (f b x).data.toList = b.data.toList ++ render (j x)) (b : ByteArray) (xs : List α) :
    (pushListWith f b xs).data.toList = b.data.toList ++ render (.arr (xs.map j)) := by
  have go : ∀ (b : ByteArray) (xs : List α),
      (pushListWith.go f b xs).data.toList = b.data.toList ++ renderElems (xs.map j) := by
    intro b xs
    induction xs generalizing b with
    | nil => simp [pushListWith.go, renderElems]
    | cons x xs ih => simp [pushListWith.go, ih, hf, renderElems]
  cases xs <;> simp [pushListWith, render, go, hf]

/-! ## Records -/

@[simp] theorem pushRule_data (b : ByteArray) (r : RuleRec) :
    (pushRule b r).data.toList = b.data.toList ++ render r.json := by
  simp [pushRule, RuleRec.json, render, renderMembers, strBytes, escByte]

@[simp] theorem toByteArray_data_toList (s : String) : s.toByteArray.data.toList = lit s :=
  (lit_eq_toByteArray s).symm

theorem digit_esc (k : Nat) (h : k < 10) :
    (String.utf8EncodeChar (Char.ofNat (48 + k))).flatMap escByte = [48 + k.toUInt8] := by
  revert k; decide

@[simp] theorem esc_natString (n : Nat) : (lit (natString n)).flatMap escByte = natBytes n := by
  rw [natString, lit_toList, String.toList_ofList, List.flatMap_assoc]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natChars, natBytes]
    split
    · simp [digit_esc n ‹_›]
    · simp [ih (n / 10) (by omega), digit_esc (n % 10) (by omega)]

@[simp] theorem pushHints_data (b : ByteArray) (h : HintsRec) :
    (pushHints b h).data.toList = b.data.toList ++ render h.json := by
  cases h <;> simp [pushHints, HintsRec.json, render, renderMembers, strBytes, escByte]

theorem pushRulesRest_data : ∀ (b : ByteArray) (rs : List RuleRec),
    (pushRulesRest b rs).data.toList = b.data.toList ++ renderElems (rs.map RuleRec.json)
  | b, [] => by simp [pushRulesRest, renderElems]
  | b, r :: rs => by simp [pushRulesRest, pushRulesRest_data _ rs, renderElems]

@[simp] theorem pushRules_data (b : ByteArray) (rs : List RuleRec) :
    (pushRules b rs).data.toList = b.data.toList ++ render (.arr (rs.map RuleRec.json)) := by
  cases rs <;> simp [pushRules, render, pushRulesRest_data]

set_option maxRecDepth 8000 in
@[simp] theorem pushIndType_data (b : ByteArray) (t : IndTypeRec) :
    (pushIndType b t).data.toList = b.data.toList ++ render t.json := by
  simp [pushIndType, pushLevelParamsName, IndTypeRec.json, CVRec.json, render, renderMembers, strBytes, escByte]

@[simp] theorem pushIndCtor_data (b : ByteArray) (c : IndCtorRec) :
    (pushIndCtor b c).data.toList = b.data.toList ++ render c.json := by
  simp [pushIndCtor, pushLevelParamsName, IndCtorRec.json, CVRec.json, render, renderMembers, strBytes, escByte]

@[simp] theorem pushIndRec_data (b : ByteArray) (r : IndRecRec) :
    (pushIndRec b r).data.toList = b.data.toList ++ render r.json := by
  simp [pushIndRec, pushLevelParamsName, IndRecRec.json, CVRec.json, render, renderMembers, strBytes, escByte]

/-! ## Lines -/

set_option maxRecDepth 8000 in
set_option linter.unusedSimpArgs false in
/-- **The writer appends the record's compact JSON text and a newline.** -/
theorem writeLine_data (r : LineRec) (b : ByteArray) :
    (writeLine r b).data.toList = b.data.toList ++ render (lineJson r) ++ [10] := by
  cases r with
  | name i r => cases r <;> simp [writeLine, writeNameLine, lineJson, NameRec.json, render, renderMembers, strBytes, escByte]
  | level i r => cases r <;> simp [writeLine, writeLevelLine, lineJson, LevelRec.json, jnats, render, renderMembers, strBytes, escByte]
  | expr i r =>
    cases r <;> simp [writeLine, writeExprLine, writeMdataLine, pushBinder, lineJson, ExprRec.json,
      binderJson, BinderInfoRec.json, render, renderMembers, strBytes, escByte]
  | decl d =>
    cases d <;> simp [writeLine, writeDeclLine, pushDecl, pushLevelParamsName, lineJson,
      DeclRec.json, CVRec.json, pushListWith_data pushIndCtor_data,
      pushListWith_data pushIndRec_data, pushListWith_data pushIndType_data, render, renderMembers, strBytes, escByte]
  | header => simp [writeLine, lineJson, render, renderMembers, strBytes, escByte]

end LeanExport.Scan
