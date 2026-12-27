module

import all Verif.LeanExport.Proof.Scalars
public import Verif.LeanExport.Proof.Kit
import all Verif.LeanExport.Proof.Kit
import all Verif.LeanExport.Proof.JsonParseCorrect
public import Verif.LeanExport.Proof.JsonParse
import all Verif.LeanExport.Proof.JsonParse

/-!
# The key classifier against the key table

`keyAt` classifies a key by its first byte, its length and an unrolled
compare of the rest (`LeanExport.Scan.Scanner`).  On the
raw bytes `k` of a key, it is the table lookup `keyOf k` — the
spelling whose bytes are `k` — and a key it knows is plain ASCII, whose
text (`Json.unescape`) is its spelling, so `keyOf` agrees with
`Key.ofString` on it (`keyOf_sound`).
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-- The key whose spelling's bytes are `k`; `kUnknown` outside the
dialect. -/
def keyOf (k : List UInt8) : Key :=
  match keyTable.find? fun (s, _) => lit s == k with
  | some (_, key) => key
  | none => .kUnknown

section KeyTable

/- The key table is 69 entries long, and the classifier is proved
against it by unfolding `List.find?` over all of them. -/
set_option maxRecDepth 4000

/-! ### The key table's literals -/

theorem lit_all : lit "all" = [97, 108, 108] := by rw [lit_eq_toByteArray]; rfl
theorem lit_app : lit "app" = [97, 112, 112] := by rw [lit_eq_toByteArray]; rfl
theorem lit_arg : lit "arg" = [97, 114, 103] := by rw [lit_eq_toByteArray]; rfl
theorem lit_axiom : lit "axiom" = [97, 120, 105, 111, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_binderInfo :
    lit "binderInfo" = [98, 105, 110, 100, 101, 114, 73, 110, 102, 111] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_body : lit "body" = [98, 111, 100, 121] := by rw [lit_eq_toByteArray]; rfl
theorem lit_bvar : lit "bvar" = [98, 118, 97, 114] := by rw [lit_eq_toByteArray]; rfl
theorem lit_byteArrayVal :
    lit "byteArrayVal" = [98, 121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_cidx : lit "cidx" = [99, 105, 100, 120] := by rw [lit_eq_toByteArray]; rfl
theorem lit_const : lit "const" = [99, 111, 110, 115, 116] := by rw [lit_eq_toByteArray]; rfl
theorem lit_ctor : lit "ctor" = [99, 116, 111, 114] := by rw [lit_eq_toByteArray]; rfl
theorem lit_ctors : lit "ctors" = [99, 116, 111, 114, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_data : lit "data" = [100, 97, 116, 97] := by rw [lit_eq_toByteArray]; rfl
theorem lit_def : lit "def" = [100, 101, 102] := by rw [lit_eq_toByteArray]; rfl
theorem lit_expr : lit "expr" = [101, 120, 112, 114] := by rw [lit_eq_toByteArray]; rfl
theorem lit_fn : lit "fn" = [102, 110] := by rw [lit_eq_toByteArray]; rfl
theorem lit_forallE :
    lit "forallE" = [102, 111, 114, 97, 108, 108, 69] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_hasEta :
    lit "hasEta" = [104, 97, 115, 69, 116, 97] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_hasLargeElim :
    lit "hasLargeElim" = [104, 97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_hasProjections :
    lit "hasProjections" = [104, 97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_hints : lit "hints" = [104, 105, 110, 116, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_i : lit "i" = [105] := by rw [lit_eq_toByteArray]; rfl
theorem lit_idx : lit "idx" = [105, 100, 120] := by rw [lit_eq_toByteArray]; rfl
theorem lit_ie : lit "ie" = [105, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_il : lit "il" = [105, 108] := by rw [lit_eq_toByteArray]; rfl
theorem lit_imax : lit "imax" = [105, 109, 97, 120] := by rw [lit_eq_toByteArray]; rfl
theorem lit_in : lit "in" = [105, 110] := by rw [lit_eq_toByteArray]; rfl
theorem lit_induct :
    lit "induct" = [105, 110, 100, 117, 99, 116] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_inductive :
    lit "inductive" = [105, 110, 100, 117, 99, 116, 105, 118, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_isImpredicative :
    lit "isImpredicative" = [105, 115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_isK :
    lit "isK" = [105, 115, 75] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_isRec : lit "isRec" = [105, 115, 82, 101, 99] := by rw [lit_eq_toByteArray]; rfl
theorem lit_isUnsafe :
    lit "isUnsafe" = [105, 115, 85, 110, 115, 97, 102, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_k : lit "k" = [107] := by rw [lit_eq_toByteArray]; rfl
theorem lit_kind : lit "kind" = [107, 105, 110, 100] := by rw [lit_eq_toByteArray]; rfl
theorem lit_lam : lit "lam" = [108, 97, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_letE : lit "letE" = [108, 101, 116, 69] := by rw [lit_eq_toByteArray]; rfl
theorem lit_levelParams :
    lit "levelParams" = [108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_max : lit "max" = [109, 97, 120] := by rw [lit_eq_toByteArray]; rfl
theorem lit_mdata : lit "mdata" = [109, 100, 97, 116, 97] := by rw [lit_eq_toByteArray]; rfl
theorem lit_meta : lit "meta" = [109, 101, 116, 97] := by rw [lit_eq_toByteArray]; rfl
theorem lit_name : lit "name" = [110, 97, 109, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_natVal : lit "natVal" = [110, 97, 116, 86, 97, 108] := by rw [lit_eq_toByteArray]; rfl
theorem lit_nfields :
    lit "nfields" = [110, 102, 105, 101, 108, 100, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_nondep :
    lit "nondep" = [110, 111, 110, 100, 101, 112] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_num : lit "num" = [110, 117, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_numFields :
    lit "numFields" = [110, 117, 109, 70, 105, 101, 108, 100, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numIndices :
    lit "numIndices" = [110, 117, 109, 73, 110, 100, 105, 99, 101, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numMinors :
    lit "numMinors" = [110, 117, 109, 77, 105, 110, 111, 114, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numMotives :
    lit "numMotives" = [110, 117, 109, 77, 111, 116, 105, 118, 101, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numNested :
    lit "numNested" = [110, 117, 109, 78, 101, 115, 116, 101, 100] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_numParams :
    lit "numParams" = [110, 117, 109, 80, 97, 114, 97, 109, 115] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_opaque :
    lit "opaque" = [111, 112, 97, 113, 117, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_param : lit "param" = [112, 97, 114, 97, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_pre : lit "pre" = [112, 114, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_proj : lit "proj" = [112, 114, 111, 106] := by rw [lit_eq_toByteArray]; rfl
theorem lit_quot : lit "quot" = [113, 117, 111, 116] := by rw [lit_eq_toByteArray]; rfl
theorem lit_recs : lit "recs" = [114, 101, 99, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_regular :
    lit "regular" = [114, 101, 103, 117, 108, 97, 114] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_rhs : lit "rhs" = [114, 104, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_rules : lit "rules" = [114, 117, 108, 101, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_safety :
    lit "safety" = [115, 97, 102, 101, 116, 121] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_sort : lit "sort" = [115, 111, 114, 116] := by rw [lit_eq_toByteArray]; rfl
theorem lit_str : lit "str" = [115, 116, 114] := by rw [lit_eq_toByteArray]; rfl
theorem lit_strVal :
    lit "strVal" = [115, 116, 114, 86, 97, 108] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_struct :
    lit "struct" = [115, 116, 114, 117, 99, 116] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_succ : lit "succ" = [115, 117, 99, 99] := by rw [lit_eq_toByteArray]; rfl
theorem lit_thm : lit "thm" = [116, 104, 109] := by rw [lit_eq_toByteArray]; rfl
theorem lit_type : lit "type" = [116, 121, 112, 101] := by rw [lit_eq_toByteArray]; rfl
theorem lit_typeName :
    lit "typeName" = [116, 121, 112, 101, 78, 97, 109, 101] := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_types : lit "types" = [116, 121, 112, 101, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_us : lit "us" = [117, 115] := by rw [lit_eq_toByteArray]; rfl
theorem lit_value : lit "value" = [118, 97, 108, 117, 101] := by rw [lit_eq_toByteArray]; rfl

/-! ### `keyOf`, first byte by first byte -/

theorem keyOf_97 (k' : List UInt8) : keyOf (97 :: k') =
    if k' = [108, 108] then Key.kAll
    else if k' = [112, 112] then Key.kApp
    else if k' = [114, 103] then Key.kArg
    else if k' = [120, 105, 111, 109] then Key.kAxiom
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [108, 108]
  case pos => subst h0; simp
  by_cases h1 : k' = [112, 112]
  case pos => subst h1; simp
  by_cases h2 : k' = [114, 103]
  case pos => subst h2; simp
  by_cases h3 : k' = [120, 105, 111, 109]
  case pos => subst h3; simp
  have b0 : (([108, 108] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([112, 112] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([114, 103] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([120, 105, 111, 109] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  simp only [b0, b1, b2, b3]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem keyOf_98 (k' : List UInt8) : keyOf (98 :: k') =
    if k' = [105, 110, 100, 101, 114, 73, 110, 102, 111] then Key.kBinderInfo
    else if k' = [111, 100, 121] then Key.kBody
    else if k' = [118, 97, 114] then Key.kBvar
    else if k' = [121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108] then Key.kByteArrayVal
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [105, 110, 100, 101, 114, 73, 110, 102, 111]
  case pos => subst h0; simp
  by_cases h1 : k' = [111, 100, 121]
  case pos => subst h1; simp
  by_cases h2 : k' = [118, 97, 114]
  case pos => subst h2; simp
  by_cases h3 : k' = [121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108]
  case pos => subst h3; simp
  have b0 : (([105, 110, 100, 101, 114, 73, 110, 102, 111] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([111, 100, 121] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([118, 97, 114] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  simp only [b0, b1, b2, b3]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem keyOf_99 (k' : List UInt8) : keyOf (99 :: k') =
    if k' = [105, 100, 120] then Key.kCidx
    else if k' = [111, 110, 115, 116] then Key.kConst
    else if k' = [116, 111, 114] then Key.kCtor
    else if k' = [116, 111, 114, 115] then Key.kCtors
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [105, 100, 120]
  case pos => subst h0; simp
  by_cases h1 : k' = [111, 110, 115, 116]
  case pos => subst h1; simp
  by_cases h2 : k' = [116, 111, 114]
  case pos => subst h2; simp
  by_cases h3 : k' = [116, 111, 114, 115]
  case pos => subst h3; simp
  have b0 : (([105, 100, 120] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([111, 110, 115, 116] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([116, 111, 114] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([116, 111, 114, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  simp only [b0, b1, b2, b3]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem keyOf_100 (k' : List UInt8) : keyOf (100 :: k') =
    if k' = [97, 116, 97] then Key.kData
    else if k' = [101, 102] then Key.kDef
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [97, 116, 97]
  case pos => subst h0; simp
  by_cases h1 : k' = [101, 102]
  case pos => subst h1; simp
  have b0 : (([97, 116, 97] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([101, 102] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  simp only [b0, b1]
  rw [ite_eq_right h0, ite_eq_right h1]

theorem keyOf_101 (k' : List UInt8) : keyOf (101 :: k') =
    if k' = [120, 112, 114] then Key.kExpr
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [120, 112, 114]
  case pos => subst h0; simp
  have b0 : (([120, 112, 114] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  simp only [b0]
  rw [ite_eq_right h0]

theorem keyOf_102 (k' : List UInt8) : keyOf (102 :: k') =
    if k' = [110] then Key.kFn
    else if k' = [111, 114, 97, 108, 108, 69] then Key.kForallE
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [110]
  case pos => subst h0; simp
  by_cases h1 : k' = [111, 114, 97, 108, 108, 69]
  case pos => subst h1; simp
  have b0 : (([110] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([111, 114, 97, 108, 108, 69] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  simp only [b0, b1]
  rw [ite_eq_right h0, ite_eq_right h1]

theorem keyOf_104 (k' : List UInt8) : keyOf (104 :: k') =
    if k' = [97, 115, 69, 116, 97] then Key.kHasEta
    else if k' = [97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] then Key.kHasLargeElim
    else if k' = [97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] then Key.kHasProjections
    else if k' = [105, 110, 116, 115] then Key.kHints
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [97, 115, 69, 116, 97]
  case pos => subst h0; simp
  by_cases h1 : k' = [97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109]
  case pos => subst h1; simp
  by_cases h2 : k' = [97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115]
  case pos => subst h2; simp
  by_cases h3 : k' = [105, 110, 116, 115]
  case pos => subst h3; simp
  have b0 : (([97, 115, 69, 116, 97] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([105, 110, 116, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  simp only [b0, b1, b2, b3]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem keyOf_105 (k' : List UInt8) : keyOf (105 :: k') =
    if k' = [] then Key.kI
    else if k' = [100, 120] then Key.kIdx
    else if k' = [101] then Key.kIe
    else if k' = [108] then Key.kIl
    else if k' = [109, 97, 120] then Key.kImax
    else if k' = [110] then Key.kIn
    else if k' = [110, 100, 117, 99, 116] then Key.kInduct
    else if k' = [110, 100, 117, 99, 116, 105, 118, 101] then Key.kInductive
    else if k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] then Key.kIsImpredicative
    else if k' = [115, 75] then Key.kIsK
    else if k' = [115, 82, 101, 99] then Key.kIsRec
    else if k' = [115, 85, 110, 115, 97, 102, 101] then Key.kIsUnsafe
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = []
  case pos => subst h0; simp
  by_cases h1 : k' = [100, 120]
  case pos => subst h1; simp
  by_cases h2 : k' = [101]
  case pos => subst h2; simp
  by_cases h3 : k' = [108]
  case pos => subst h3; simp
  by_cases h4 : k' = [109, 97, 120]
  case pos => subst h4; simp
  by_cases h5 : k' = [110]
  case pos => subst h5; simp
  by_cases h6 : k' = [110, 100, 117, 99, 116]
  case pos => subst h6; simp
  by_cases h7 : k' = [110, 100, 117, 99, 116, 105, 118, 101]
  case pos => subst h7; simp
  by_cases h8 : k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101]
  case pos => subst h8; simp
  by_cases h9 : k' = [115, 75]
  case pos => subst h9; simp
  by_cases h10 : k' = [115, 82, 101, 99]
  case pos => subst h10; simp
  by_cases h11 : k' = [115, 85, 110, 115, 97, 102, 101]
  case pos => subst h11; simp
  have b0 : k'.isEmpty = false := by
    cases k' with
    | nil => exact absurd rfl h0
    | cons _ _ => rfl
  have b1 : (([100, 120] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([108] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  have b4 : (([109, 97, 120] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h4
  have b5 : (([110] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h5
  have b6 : (([110, 100, 117, 99, 116] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h6
  have b7 : (([110, 100, 117, 99, 116, 105, 118, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h7
  have b8 : (([115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h8
  have b9 : (([115, 75] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h9
  have b10 : (([115, 82, 101, 99] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h10
  have b11 : (([115, 85, 110, 115, 97, 102, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h11
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h11]

theorem keyOf_107 (k' : List UInt8) : keyOf (107 :: k') =
    if k' = [] then Key.kK
    else if k' = [105, 110, 100] then Key.kKind
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = []
  case pos => subst h0; simp
  by_cases h1 : k' = [105, 110, 100]
  case pos => subst h1; simp
  have b0 : k'.isEmpty = false := by
    cases k' with
    | nil => exact absurd rfl h0
    | cons _ _ => rfl
  have b1 : (([105, 110, 100] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  simp only [b0, b1]
  rw [ite_eq_right h0, ite_eq_right h1]

theorem keyOf_108 (k' : List UInt8) : keyOf (108 :: k') =
    if k' = [97, 109] then Key.kLam
    else if k' = [101, 116, 69] then Key.kLetE
    else if k' = [101, 118, 101, 108, 80, 97, 114, 97, 109, 115] then Key.kLevelParams
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [97, 109]
  case pos => subst h0; simp
  by_cases h1 : k' = [101, 116, 69]
  case pos => subst h1; simp
  by_cases h2 : k' = [101, 118, 101, 108, 80, 97, 114, 97, 109, 115]
  case pos => subst h2; simp
  have b0 : (([97, 109] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([101, 116, 69] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([101, 118, 101, 108, 80, 97, 114, 97, 109, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  simp only [b0, b1, b2]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

theorem keyOf_109 (k' : List UInt8) : keyOf (109 :: k') =
    if k' = [97, 120] then Key.kMax
    else if k' = [100, 97, 116, 97] then Key.kMdata
    else if k' = [101, 116, 97] then Key.kMeta
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [97, 120]
  case pos => subst h0; simp
  by_cases h1 : k' = [100, 97, 116, 97]
  case pos => subst h1; simp
  by_cases h2 : k' = [101, 116, 97]
  case pos => subst h2; simp
  have b0 : (([97, 120] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([100, 97, 116, 97] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([101, 116, 97] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  simp only [b0, b1, b2]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

theorem keyOf_110 (k' : List UInt8) : keyOf (110 :: k') =
    if k' = [97, 109, 101] then Key.kName
    else if k' = [97, 116, 86, 97, 108] then Key.kNatVal
    else if k' = [102, 105, 101, 108, 100, 115] then Key.kNfields
    else if k' = [111, 110, 100, 101, 112] then Key.kNondep
    else if k' = [117, 109] then Key.kNum
    else if k' = [117, 109, 70, 105, 101, 108, 100, 115] then Key.kNumFields
    else if k' = [117, 109, 73, 110, 100, 105, 99, 101, 115] then Key.kNumIndices
    else if k' = [117, 109, 77, 105, 110, 111, 114, 115] then Key.kNumMinors
    else if k' = [117, 109, 77, 111, 116, 105, 118, 101, 115] then Key.kNumMotives
    else if k' = [117, 109, 78, 101, 115, 116, 101, 100] then Key.kNumNested
    else if k' = [117, 109, 80, 97, 114, 97, 109, 115] then Key.kNumParams
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [97, 109, 101]
  case pos => subst h0; simp
  by_cases h1 : k' = [97, 116, 86, 97, 108]
  case pos => subst h1; simp
  by_cases h2 : k' = [102, 105, 101, 108, 100, 115]
  case pos => subst h2; simp
  by_cases h3 : k' = [111, 110, 100, 101, 112]
  case pos => subst h3; simp
  by_cases h4 : k' = [117, 109]
  case pos => subst h4; simp
  by_cases h5 : k' = [117, 109, 70, 105, 101, 108, 100, 115]
  case pos => subst h5; simp
  by_cases h6 : k' = [117, 109, 73, 110, 100, 105, 99, 101, 115]
  case pos => subst h6; simp
  by_cases h7 : k' = [117, 109, 77, 105, 110, 111, 114, 115]
  case pos => subst h7; simp
  by_cases h8 : k' = [117, 109, 77, 111, 116, 105, 118, 101, 115]
  case pos => subst h8; simp
  by_cases h9 : k' = [117, 109, 78, 101, 115, 116, 101, 100]
  case pos => subst h9; simp
  by_cases h10 : k' = [117, 109, 80, 97, 114, 97, 109, 115]
  case pos => subst h10; simp
  have b0 : (([97, 109, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([97, 116, 86, 97, 108] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([102, 105, 101, 108, 100, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([111, 110, 100, 101, 112] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  have b4 : (([117, 109] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h4
  have b5 : (([117, 109, 70, 105, 101, 108, 100, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h5
  have b6 : (([117, 109, 73, 110, 100, 105, 99, 101, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h6
  have b7 : (([117, 109, 77, 105, 110, 111, 114, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h7
  have b8 : (([117, 109, 77, 111, 116, 105, 118, 101, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h8
  have b9 : (([117, 109, 78, 101, 115, 116, 101, 100] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h9
  have b10 : (([117, 109, 80, 97, 114, 97, 109, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h10
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
    ite_eq_right h8, ite_eq_right h9, ite_eq_right h10]

theorem keyOf_111 (k' : List UInt8) : keyOf (111 :: k') =
    if k' = [112, 97, 113, 117, 101] then Key.kOpaque
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [112, 97, 113, 117, 101]
  case pos => subst h0; simp
  have b0 : (([112, 97, 113, 117, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  simp only [b0]
  rw [ite_eq_right h0]

theorem keyOf_112 (k' : List UInt8) : keyOf (112 :: k') =
    if k' = [97, 114, 97, 109] then Key.kParam
    else if k' = [114, 101] then Key.kPre
    else if k' = [114, 111, 106] then Key.kProj
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [97, 114, 97, 109]
  case pos => subst h0; simp
  by_cases h1 : k' = [114, 101]
  case pos => subst h1; simp
  by_cases h2 : k' = [114, 111, 106]
  case pos => subst h2; simp
  have b0 : (([97, 114, 97, 109] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([114, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([114, 111, 106] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  simp only [b0, b1, b2]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

theorem keyOf_113 (k' : List UInt8) : keyOf (113 :: k') =
    if k' = [117, 111, 116] then Key.kQuot
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [117, 111, 116]
  case pos => subst h0; simp
  have b0 : (([117, 111, 116] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  simp only [b0]
  rw [ite_eq_right h0]

theorem keyOf_114 (k' : List UInt8) : keyOf (114 :: k') =
    if k' = [101, 99, 115] then Key.kRecs
    else if k' = [101, 103, 117, 108, 97, 114] then Key.kRegular
    else if k' = [104, 115] then Key.kRhs
    else if k' = [117, 108, 101, 115] then Key.kRules
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [101, 99, 115]
  case pos => subst h0; simp
  by_cases h1 : k' = [101, 103, 117, 108, 97, 114]
  case pos => subst h1; simp
  by_cases h2 : k' = [104, 115]
  case pos => subst h2; simp
  by_cases h3 : k' = [117, 108, 101, 115]
  case pos => subst h3; simp
  have b0 : (([101, 99, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([101, 103, 117, 108, 97, 114] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([104, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([117, 108, 101, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  simp only [b0, b1, b2, b3]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem keyOf_115 (k' : List UInt8) : keyOf (115 :: k') =
    if k' = [97, 102, 101, 116, 121] then Key.kSafety
    else if k' = [111, 114, 116] then Key.kSort
    else if k' = [116, 114] then Key.kStr
    else if k' = [116, 114, 86, 97, 108] then Key.kStrVal
    else if k' = [116, 114, 117, 99, 116] then Key.kStruct
    else if k' = [117, 99, 99] then Key.kSucc
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [97, 102, 101, 116, 121]
  case pos => subst h0; simp
  by_cases h1 : k' = [111, 114, 116]
  case pos => subst h1; simp
  by_cases h2 : k' = [116, 114]
  case pos => subst h2; simp
  by_cases h3 : k' = [116, 114, 86, 97, 108]
  case pos => subst h3; simp
  by_cases h4 : k' = [116, 114, 117, 99, 116]
  case pos => subst h4; simp
  by_cases h5 : k' = [117, 99, 99]
  case pos => subst h5; simp
  have b0 : (([97, 102, 101, 116, 121] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([111, 114, 116] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([116, 114] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([116, 114, 86, 97, 108] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  have b4 : (([116, 114, 117, 99, 116] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h4
  have b5 : (([117, 99, 99] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h5
  simp only [b0, b1, b2, b3, b4, b5]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]

theorem keyOf_116 (k' : List UInt8) : keyOf (116 :: k') =
    if k' = [104, 109] then Key.kThm
    else if k' = [121, 112, 101] then Key.kType
    else if k' = [121, 112, 101, 78, 97, 109, 101] then Key.kTypeName
    else if k' = [121, 112, 101, 115] then Key.kTypes
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [104, 109]
  case pos => subst h0; simp
  by_cases h1 : k' = [121, 112, 101]
  case pos => subst h1; simp
  by_cases h2 : k' = [121, 112, 101, 78, 97, 109, 101]
  case pos => subst h2; simp
  by_cases h3 : k' = [121, 112, 101, 115]
  case pos => subst h3; simp
  have b0 : (([104, 109] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  have b1 : (([121, 112, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h1
  have b2 : (([121, 112, 101, 78, 97, 109, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h2
  have b3 : (([121, 112, 101, 115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h3
  simp only [b0, b1, b2, b3]
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem keyOf_117 (k' : List UInt8) : keyOf (117 :: k') =
    if k' = [115] then Key.kUs
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [115]
  case pos => subst h0; simp
  have b0 : (([115] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  simp only [b0]
  rw [ite_eq_right h0]

theorem keyOf_118 (k' : List UInt8) : keyOf (118 :: k') =
    if k' = [97, 108, 117, 101] then Key.kValue
    else Key.kUnknown := by
  unfold keyOf keyTable
  simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body,
    lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints,
    lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec,
    lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata,
    lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields,
    lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque,
    lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules,
    lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type,
    lit_typeName, lit_types, lit_us, lit_value]
  simp
  by_cases h0 : k' = [97, 108, 117, 101]
  case pos => subst h0; simp
  have b0 : (([97, 108, 117, 101] : List UInt8) == k') = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact Ne.symm h0
  simp only [b0]
  rw [ite_eq_right h0]

/-! ### The classifier's arithmetic -/

theorem usz1 : ((1 : USize)).toNat = 1 := by simp
theorem usz2 : ((2 : USize)).toNat = 2 := by simp
theorem usz3 : ((3 : USize)).toNat = 3 := by simp
theorem usz4 : ((4 : USize)).toNat = 4 := by simp
theorem usz5 : ((5 : USize)).toNat = 5 := by simp
theorem usz6 : ((6 : USize)).toNat = 6 := by simp
theorem usz7 : ((7 : USize)).toNat = 7 := by simp
theorem usz8 : ((8 : USize)).toNat = 8 := by simp
theorem usz9 : ((9 : USize)).toNat = 9 := by simp
theorem usz10 : ((10 : USize)).toNat = 10 := by simp
theorem usz11 : ((11 : USize)).toNat = 11 := by simp
theorem usz12 : ((12 : USize)).toNat = 12 := by simp
theorem usz13 : ((13 : USize)).toNat = 13 := by simp
theorem usz14 : ((14 : USize)).toNat = 14 := by simp
theorem usz15 : ((15 : USize)).toNat = 15 := by simp

theorem kl_beq {kl c : USize} (h : kl.toNat = c.toNat) : (kl == c) = true := by
  simp only [beq_iff_eq]
  exact USize.toNat_inj.mp h

theorem kl_beq_ne {kl c : USize} (h : ¬ kl.toNat = c.toNat) : ¬ (kl == c) = true := by
  simp only [beq_iff_eq]
  intro hx
  exact h (by rw [hx])

theorem keyOf_nil : keyOf [] = Key.kUnknown := by
  unfold keyOf keyTable
  simp only [lit_eq_toByteArray]
  rfl

/-! ### The unrolled literal compares

`keyAt` compares a key's tail by `litN b j c₀ … c_{n-1}`, an unrolled
chain of `byteAt` equalities; when the key has exactly `n` more bytes,
every read is inside the key and the chain is the list equality. -/

/-- One byte of a key: the tail at `j` starts with `c`, so `byteAt b j = c`
and the tail at `j + 1` is the rest. -/
theorem key_byte_step {b : ByteArray} {j : USize} {c : UInt8} {t : List UInt8}
    (h : tailAt b j = c :: t) : byteAt b j = c ∧ tailAt b (j + 1) = t := by
  have hlt : j < b.usize := by
    by_cases hlt : j < b.usize
    · exact hlt
    · rw [tailAt_of_not_lt hlt] at h; exact absurd h (by simp)
  have hx := tailAt_of_lt hlt
  rw [h] at hx
  injection hx with h1 h2
  exact ⟨by rw [byteAt_eq, h]; rfl, h2.symm⟩

/-- A small `USize` literal step, `j + (m + 1) = j + m + 1`. -/
theorem usize_lit_step (j : USize) (m : Nat) (hm : m + 1 < 2 ^ 32) :
    j + (m + 1).toUSize = j + m.toUSize + 1 := by
  rw [USize.add_assoc]; congr 1
  apply USize.toNat_inj.mp
  have h1 : m + 1 < USize.size := Nat.lt_of_lt_of_le hm USize.le_size
  have h2 : m < USize.size := by omega
  have h3 : (1 : Nat) < USize.size := by omega
  simp only [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat', USize.size] at *
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have : (1 : USize).toNat = 1 := by
    simp only [USize.toNat_ofNat] at *; exact Nat.mod_eq_of_lt h3
  rw [this, Nat.mod_eq_of_lt h1]
theorem usize_add_2 (j : USize) : j + 2 = j + 1 + 1 := usize_lit_step j 1 (by decide)
theorem usize_add_3 (j : USize) : j + 3 = j + 2 + 1 := usize_lit_step j 2 (by decide)
theorem usize_add_4 (j : USize) : j + 4 = j + 3 + 1 := usize_lit_step j 3 (by decide)
theorem usize_add_5 (j : USize) : j + 5 = j + 4 + 1 := usize_lit_step j 4 (by decide)
theorem usize_add_6 (j : USize) : j + 6 = j + 5 + 1 := usize_lit_step j 5 (by decide)
theorem usize_add_7 (j : USize) : j + 7 = j + 6 + 1 := usize_lit_step j 6 (by decide)
theorem usize_add_8 (j : USize) : j + 8 = j + 7 + 1 := usize_lit_step j 7 (by decide)
theorem usize_add_9 (j : USize) : j + 9 = j + 8 + 1 := usize_lit_step j 8 (by decide)
theorem usize_add_10 (j : USize) : j + 10 = j + 9 + 1 := usize_lit_step j 9 (by decide)
theorem usize_add_11 (j : USize) : j + 11 = j + 10 + 1 := usize_lit_step j 10 (by decide)
theorem usize_add_12 (j : USize) : j + 12 = j + 11 + 1 := usize_lit_step j 11 (by decide)
theorem usize_add_13 (j : USize) : j + 13 = j + 12 + 1 := usize_lit_step j 12 (by decide)

theorem lit1_key (b : ByteArray) (j : USize) (c0 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 1) :
    (lit1 b j c0 = true) = (k' = [c0]) := by
  rcases k' with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit1
  obtain ⟨e0, t0⟩ := key_byte_step hT
  simp only [e0, beq_iff_eq, List.cons.injEq, and_true]

theorem lit2_key (b : ByteArray) (j : USize) (c0 c1 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 2) :
    (lit2 b j c0 c1 = true) = (k' = [c0, c1]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit2
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  simp only [e0, e1, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]

theorem lit3_key (b : ByteArray) (j : USize) (c0 c1 c2 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 3) :
    (lit3 b j c0 c1 c2 = true) = (k' = [c0, c1, c2]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit3
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  simp only [usize_add_2, e0, e1, e2, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit4_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 4) :
    (lit4 b j c0 c1 c2 c3 = true) = (k' = [c0, c1, c2, c3]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit4
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  simp only [usize_add_3, usize_add_2, e0, e1, e2, e3, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit5_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 5) :
    (lit5 b j c0 c1 c2 c3 c4 = true) = (k' = [c0, c1, c2, c3, c4]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit5
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  simp only [usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit6_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 c5 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 6) :
    (lit6 b j c0 c1 c2 c3 c4 c5 = true) = (k' = [c0, c1, c2, c3, c4, c5]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit6
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  obtain ⟨e5, t5⟩ := key_byte_step t4
  simp only [usize_add_5, usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, e5, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit7_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 c5 c6 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 7) :
    (lit7 b j c0 c1 c2 c3 c4 c5 c6 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit7
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  obtain ⟨e5, t5⟩ := key_byte_step t4
  obtain ⟨e6, t6⟩ := key_byte_step t5
  simp only [usize_add_6, usize_add_5, usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, e5, e6, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit8_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 c5 c6 c7 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 8) :
    (lit8 b j c0 c1 c2 c3 c4 c5 c6 c7 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit8
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  obtain ⟨e5, t5⟩ := key_byte_step t4
  obtain ⟨e6, t6⟩ := key_byte_step t5
  obtain ⟨e7, t7⟩ := key_byte_step t6
  simp only [usize_add_7, usize_add_6, usize_add_5, usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, e5, e6, e7, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit9_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 9) :
    (lit9 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit9
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  obtain ⟨e5, t5⟩ := key_byte_step t4
  obtain ⟨e6, t6⟩ := key_byte_step t5
  obtain ⟨e7, t7⟩ := key_byte_step t6
  obtain ⟨e8, t8⟩ := key_byte_step t7
  simp only [usize_add_8, usize_add_7, usize_add_6, usize_add_5, usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, e5, e6, e7, e8, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit10_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 10) :
    (lit10 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit10
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  obtain ⟨e5, t5⟩ := key_byte_step t4
  obtain ⟨e6, t6⟩ := key_byte_step t5
  obtain ⟨e7, t7⟩ := key_byte_step t6
  obtain ⟨e8, t8⟩ := key_byte_step t7
  obtain ⟨e9, t9⟩ := key_byte_step t8
  simp only [usize_add_9, usize_add_8, usize_add_7, usize_add_6, usize_add_5, usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit11_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 11) :
    (lit11 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit11
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  obtain ⟨e5, t5⟩ := key_byte_step t4
  obtain ⟨e6, t6⟩ := key_byte_step t5
  obtain ⟨e7, t7⟩ := key_byte_step t6
  obtain ⟨e8, t8⟩ := key_byte_step t7
  obtain ⟨e9, t9⟩ := key_byte_step t8
  obtain ⟨e10, t10⟩ := key_byte_step t9
  simp only [usize_add_10, usize_add_9, usize_add_8, usize_add_7, usize_add_6, usize_add_5, usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit13_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 13) :
    (lit13 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit13
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  obtain ⟨e5, t5⟩ := key_byte_step t4
  obtain ⟨e6, t6⟩ := key_byte_step t5
  obtain ⟨e7, t7⟩ := key_byte_step t6
  obtain ⟨e8, t8⟩ := key_byte_step t7
  obtain ⟨e9, t9⟩ := key_byte_step t8
  obtain ⟨e10, t10⟩ := key_byte_step t9
  obtain ⟨e11, t11⟩ := key_byte_step t10
  obtain ⟨e12, t12⟩ := key_byte_step t11
  simp only [usize_add_12, usize_add_11, usize_add_10, usize_add_9, usize_add_8, usize_add_7, usize_add_6, usize_add_5, usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

theorem lit14_key (b : ByteArray) (j : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : UInt8) (k' r : List UInt8)
    (hT : tailAt b j = k' ++ 34 :: r) (hl : k'.length = 14) :
    (lit14 b j c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 = true) = (k' = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) := by
  rcases k' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl <;> try omega
  simp only [List.cons_append, List.nil_append] at hT
  unfold lit14
  obtain ⟨e0, t0⟩ := key_byte_step hT
  obtain ⟨e1, t1⟩ := key_byte_step t0
  obtain ⟨e2, t2⟩ := key_byte_step t1
  obtain ⟨e3, t3⟩ := key_byte_step t2
  obtain ⟨e4, t4⟩ := key_byte_step t3
  obtain ⟨e5, t5⟩ := key_byte_step t4
  obtain ⟨e6, t6⟩ := key_byte_step t5
  obtain ⟨e7, t7⟩ := key_byte_step t6
  obtain ⟨e8, t8⟩ := key_byte_step t7
  obtain ⟨e9, t9⟩ := key_byte_step t8
  obtain ⟨e10, t10⟩ := key_byte_step t9
  obtain ⟨e11, t11⟩ := key_byte_step t10
  obtain ⟨e12, t12⟩ := key_byte_step t11
  obtain ⟨e13, t13⟩ := key_byte_step t12
  simp only [usize_add_13, usize_add_12, usize_add_11, usize_add_10, usize_add_9, usize_add_8, usize_add_7, usize_add_6, usize_add_5, usize_add_4, usize_add_3, usize_add_2, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, beq_iff_eq, Bool.and_eq_true, List.cons.injEq, and_true]
  simp only [and_assoc]

/-- The classifier — first byte, length, one unrolled compare — is the
table lookup. -/
theorem keyAt_eq {b : ByteArray} {i kl : USize} {k r : List UInt8}
    (happ : tailAt b (i + 1) = k ++ 34 :: r) (hkl : kl.toNat = k.length) :
    keyAt b i kl = keyOf k := by
  cases k with
  | nil =>
    have hb : byteAt b (i + 1) = 34 := by rw [byteAt_eq, happ]; rfl
    unfold keyAt
    rw [hb]
    exact keyOf_nil.symm
  | cons c k' =>
    have hb : byteAt b (i + 1) = c := by rw [byteAt_eq, happ]; rfl
    have hi1lt : i + 1 < b.usize := by
      by_cases hn : i + 1 < b.usize
      · exact hn
      · rw [tailAt_of_not_lt hn] at happ
        simp at happ
    have hT2 : tailAt b (i + 1 + 1) = k' ++ 34 :: r := by
      have hx := tailAt_of_lt hi1lt
      rw [happ] at hx
      injection hx with _ hx2
      exact hx2.symm
    simp only [List.length_cons] at hkl
    unfold keyAt
    rw [hb]
    split
    · -- 'a'
      rw [keyOf_97]
      by_cases hL0 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 112 112 k' r hT2 (by simp [hL0]),
          lit2_key b (i + 1 + 1) 114 103 k' r hT2 (by simp [hL0]),
          lit2_key b (i + 1 + 1) 108 108 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [112, 112]
        case pos => subst e0; simp
        by_cases e1 : k' = [114, 103]
        case pos => subst e1; simp
        by_cases e2 : k' = [108, 108]
        case pos => subst e2; simp
        have n3 : ¬ k' = [120, 105, 111, 109] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right e2, ite_eq_right e0, ite_eq_right e1, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL1 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 120 105 111 109 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [120, 105, 111, 109]
        case pos => subst e0; simp
        have n0 : ¬ k' = [108, 108] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n1 : ¬ k' = [112, 112] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n2 : ¬ k' = [114, 103] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      have m0 : ¬ k' = [108, 108] := by
        intro hx
        exact hL0 (by simp [hx])
      have m1 : ¬ k' = [112, 112] := by
        intro hx
        exact hL0 (by simp [hx])
      have m2 : ¬ k' = [114, 103] := by
        intro hx
        exact hL0 (by simp [hx])
      have m3 : ¬ k' = [120, 105, 111, 109] := by
        intro hx
        exact hL1 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3]
    · -- 'b'
      rw [keyOf_98]
      by_cases hL0 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 111 100 121 k' r hT2 (by simp [hL0]),
          lit3_key b (i + 1 + 1) 118 97 114 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [111, 100, 121]
        case pos => subst e0; simp
        by_cases e1 : k' = [118, 97, 114]
        case pos => subst e1; simp
        have n0 : ¬ k' = [105, 110, 100, 101, 114, 73, 110, 102, 111] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n3 : ¬ k' = [121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right e1, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL1 : k'.length = 9
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz10]))]
        simp only [lit9_key b (i + 1 + 1) 105 110 100 101 114 73 110 102 111 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [105, 110, 100, 101, 114, 73, 110, 102, 111]
        case pos => subst e0; simp
        have n1 : ¬ k' = [111, 100, 121] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n2 : ¬ k' = [118, 97, 114] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n3 : ¬ k' = [121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right e0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz10]; omega))]
      by_cases hL2 : k'.length = 11
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz12]))]
        simp only [lit11_key b (i + 1 + 1) 121 116 101 65 114 114 97 121 86 97 108 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108]
        case pos => subst e0; simp
        have n0 : ¬ k' = [105, 110, 100, 101, 114, 73, 110, 102, 111] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n1 : ¬ k' = [111, 100, 121] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n2 : ¬ k' = [118, 97, 114] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz12]; omega))]
      have m0 : ¬ k' = [105, 110, 100, 101, 114, 73, 110, 102, 111] := by
        intro hx
        exact hL1 (by simp [hx])
      have m1 : ¬ k' = [111, 100, 121] := by
        intro hx
        exact hL0 (by simp [hx])
      have m2 : ¬ k' = [118, 97, 114] := by
        intro hx
        exact hL0 (by simp [hx])
      have m3 : ¬ k' = [121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108] := by
        intro hx
        exact hL2 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3]
    · -- 'c'
      rw [keyOf_99]
      by_cases hL0 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 111 110 115 116 k' r hT2 (by simp [hL0]),
          lit4_key b (i + 1 + 1) 116 111 114 115 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [111, 110, 115, 116]
        case pos => subst e0; simp
        by_cases e1 : k' = [116, 111, 114, 115]
        case pos => subst e1; simp
        have n0 : ¬ k' = [105, 100, 120] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n2 : ¬ k' = [116, 111, 114] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2, ite_eq_right e1]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      by_cases hL1 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 116 111 114 k' r hT2 (by simp [hL1]),
          lit3_key b (i + 1 + 1) 105 100 120 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [116, 111, 114]
        case pos => subst e0; simp
        by_cases e1 : k' = [105, 100, 120]
        case pos => subst e1; simp
        have n1 : ¬ k' = [111, 110, 115, 116] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n3 : ¬ k' = [116, 111, 114, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right e1, ite_eq_right n1, ite_eq_right e0, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      have m0 : ¬ k' = [105, 100, 120] := by
        intro hx
        exact hL1 (by simp [hx])
      have m1 : ¬ k' = [111, 110, 115, 116] := by
        intro hx
        exact hL0 (by simp [hx])
      have m2 : ¬ k' = [116, 111, 114] := by
        intro hx
        exact hL1 (by simp [hx])
      have m3 : ¬ k' = [116, 111, 114, 115] := by
        intro hx
        exact hL0 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3]
    · -- 'd'
      rw [keyOf_100]
      by_cases hL0 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 101 102 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [101, 102]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 116, 97] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right e0, ite_eq_right n0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL1 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 97 116 97 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [97, 116, 97]
        case pos => subst e0; simp
        have n0 : ¬ k' = [101, 102] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right e0, ite_eq_right n0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      have m0 : ¬ k' = [101, 102] := by
        intro hx
        exact hL0 (by simp [hx])
      have m1 : ¬ k' = [97, 116, 97] := by
        intro hx
        exact hL1 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1]
    · -- 'e'
      rw [keyOf_101]
      by_cases hL0 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 120 112 114 k' r hT2 (by simp [hL0])]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      have m0 : ¬ k' = [120, 112, 114] := by
        intro hx
        exact hL0 (by simp [hx])
      simp only [ite_eq_right m0]
    · -- 'f'
      rw [keyOf_102]
      by_cases hL0 : k'.length = 1
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz2]))]
        simp only [lit1_key b (i + 1 + 1) 110 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [110]
        case pos => subst e0; simp
        have n1 : ¬ k' = [111, 114, 97, 108, 108, 69] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right e0, ite_eq_right n1]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz2]; omega))]
      by_cases hL1 : k'.length = 6
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz7]))]
        simp only [lit6_key b (i + 1 + 1) 111 114 97 108 108 69 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [111, 114, 97, 108, 108, 69]
        case pos => subst e0; simp
        have n0 : ¬ k' = [110] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right n0, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz7]; omega))]
      have m0 : ¬ k' = [110] := by
        intro hx
        exact hL0 (by simp [hx])
      have m1 : ¬ k' = [111, 114, 97, 108, 108, 69] := by
        intro hx
        exact hL1 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1]
    · -- 'h'
      rw [keyOf_104]
      by_cases hL0 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 105 110 116 115 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [105, 110, 116, 115]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 115, 69, 116, 97] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n1 : ¬ k' = [97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n2 : ¬ k' = [97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      by_cases hL1 : k'.length = 5
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz6]))]
        simp only [lit5_key b (i + 1 + 1) 97 115 69 116 97 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [97, 115, 69, 116, 97]
        case pos => subst e0; simp
        have n1 : ¬ k' = [97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n2 : ¬ k' = [97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n3 : ¬ k' = [105, 110, 116, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right e0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz6]; omega))]
      by_cases hL2 : k'.length = 11
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz12]))]
        simp only [lit11_key b (i + 1 + 1) 97 115 76 97 114 103 101 69 108 105 109 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 115, 69, 116, 97] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n2 : ¬ k' = [97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n3 : ¬ k' = [105, 110, 116, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz12]; omega))]
      by_cases hL3 : k'.length = 13
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL3, usz14]))]
        simp only [lit13_key b (i + 1 + 1) 97 115 80 114 111 106 101 99 116 105 111 110 115 k' r hT2 (by simp [hL3])]
        by_cases e0 : k' = [97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 115, 69, 116, 97] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n1 : ¬ k' = [97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n3 : ¬ k' = [105, 110, 116, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right e0, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz14]; omega))]
      have m0 : ¬ k' = [97, 115, 69, 116, 97] := by
        intro hx
        exact hL1 (by simp [hx])
      have m1 : ¬ k' = [97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109] := by
        intro hx
        exact hL2 (by simp [hx])
      have m2 : ¬ k' = [97, 115, 80, 114, 111, 106, 101, 99, 116, 105, 111, 110, 115] := by
        intro hx
        exact hL3 (by simp [hx])
      have m3 : ¬ k' = [105, 110, 116, 115] := by
        intro hx
        exact hL0 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3]
    · -- 'i'
      rw [keyOf_105]
      by_cases hL0 : k'.length = 1
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz2]))]
        simp only [lit1_key b (i + 1 + 1) 101 k' r hT2 (by simp [hL0]),
          lit1_key b (i + 1 + 1) 110 k' r hT2 (by simp [hL0]),
          lit1_key b (i + 1 + 1) 108 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [101]
        case pos => subst e0; simp
        by_cases e1 : k' = [110]
        case pos => subst e1; simp
        by_cases e2 : k' = [108]
        case pos => subst e2; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n1 : ¬ k' = [100, 120] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n4 : ¬ k' = [109, 97, 120] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n6 : ¬ k' = [110, 100, 117, 99, 116] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n7 : ¬ k' = [110, 100, 117, 99, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n8 : ¬ k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n9 : ¬ k' = [115, 75] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n10 : ¬ k' = [115, 82, 101, 99] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n12 : ¬ k' = [115, 85, 110, 115, 97, 102, 101] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right e0, ite_eq_right e2, ite_eq_right n4, ite_eq_right e1, ite_eq_right n6, ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10, ite_eq_right n12]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz2]; omega))]
      by_cases hL1 : k'.length = 0
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz1]))]
        have hnil : k' = [] := List.eq_nil_of_length_eq_zero hL1
        subst hnil
        simp
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz1]; omega))]
      by_cases hL2 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 100 120 k' r hT2 (by simp [hL2]),
          lit2_key b (i + 1 + 1) 115 75 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [100, 120]
        case pos => subst e0; simp
        by_cases e1 : k' = [115, 75]
        case pos => subst e1; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n2 : ¬ k' = [101] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n3 : ¬ k' = [108] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n4 : ¬ k' = [109, 97, 120] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n5 : ¬ k' = [110] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n6 : ¬ k' = [110, 100, 117, 99, 116] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n7 : ¬ k' = [110, 100, 117, 99, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n8 : ¬ k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n10 : ¬ k' = [115, 82, 101, 99] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n12 : ¬ k' = [115, 85, 110, 115, 97, 102, 101] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right n7, ite_eq_right n8, ite_eq_right e1, ite_eq_right n10, ite_eq_right n12]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL3 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL3, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 109 97 120 k' r hT2 (by simp [hL3])]
        by_cases e0 : k' = [109, 97, 120]
        case pos => subst e0; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n1 : ¬ k' = [100, 120] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n2 : ¬ k' = [101] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n3 : ¬ k' = [108] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n5 : ¬ k' = [110] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n6 : ¬ k' = [110, 100, 117, 99, 116] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n7 : ¬ k' = [110, 100, 117, 99, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n8 : ¬ k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n9 : ¬ k' = [115, 75] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n10 : ¬ k' = [115, 82, 101, 99] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n12 : ¬ k' = [115, 85, 110, 115, 97, 102, 101] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right e0, ite_eq_right n5, ite_eq_right n6, ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10, ite_eq_right n12]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL4 : k'.length = 8
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL4, usz9]))]
        simp only [lit8_key b (i + 1 + 1) 110 100 117 99 116 105 118 101 k' r hT2 (by simp [hL4])]
        by_cases e0 : k' = [110, 100, 117, 99, 116, 105, 118, 101]
        case pos => subst e0; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n1 : ¬ k' = [100, 120] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n2 : ¬ k' = [101] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n3 : ¬ k' = [108] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n4 : ¬ k' = [109, 97, 120] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n5 : ¬ k' = [110] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n6 : ¬ k' = [110, 100, 117, 99, 116] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n8 : ¬ k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n9 : ¬ k' = [115, 75] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n10 : ¬ k' = [115, 82, 101, 99] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n12 : ¬ k' = [115, 85, 110, 115, 97, 102, 101] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right e0, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10, ite_eq_right n12]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz9]; omega))]
      by_cases hL5 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL5, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 115 82 101 99 k' r hT2 (by simp [hL5])]
        by_cases e0 : k' = [115, 82, 101, 99]
        case pos => subst e0; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n1 : ¬ k' = [100, 120] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n2 : ¬ k' = [101] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n3 : ¬ k' = [108] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n4 : ¬ k' = [109, 97, 120] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n5 : ¬ k' = [110] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n6 : ¬ k' = [110, 100, 117, 99, 116] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n7 : ¬ k' = [110, 100, 117, 99, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n8 : ¬ k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n9 : ¬ k' = [115, 75] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n12 : ¬ k' = [115, 85, 110, 115, 97, 102, 101] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right e0, ite_eq_right n12]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      by_cases hL7 : k'.length = 7
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL7, usz8]))]
        simp only [lit7_key b (i + 1 + 1) 115 85 110 115 97 102 101 k' r hT2 (by simp [hL7])]
        by_cases e0 : k' = [115, 85, 110, 115, 97, 102, 101]
        case pos => subst e0; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n1 : ¬ k' = [100, 120] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n2 : ¬ k' = [101] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n3 : ¬ k' = [108] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n4 : ¬ k' = [109, 97, 120] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n5 : ¬ k' = [110] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n6 : ¬ k' = [110, 100, 117, 99, 116] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n7 : ¬ k' = [110, 100, 117, 99, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n8 : ¬ k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n9 : ¬ k' = [115, 75] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        have n10 : ¬ k' = [115, 82, 101, 99] := by
          intro hx
          rw [hx] at hL7
          simp at hL7
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz8]; omega))]
      by_cases hL8 : k'.length = 5
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL8, usz6]))]
        simp only [lit5_key b (i + 1 + 1) 110 100 117 99 116 k' r hT2 (by simp [hL8])]
        by_cases e0 : k' = [110, 100, 117, 99, 116]
        case pos => subst e0; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n1 : ¬ k' = [100, 120] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n2 : ¬ k' = [101] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n3 : ¬ k' = [108] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n4 : ¬ k' = [109, 97, 120] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n5 : ¬ k' = [110] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n7 : ¬ k' = [110, 100, 117, 99, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n8 : ¬ k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n9 : ¬ k' = [115, 75] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n10 : ¬ k' = [115, 82, 101, 99] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        have n12 : ¬ k' = [115, 85, 110, 115, 97, 102, 101] := by
          intro hx
          rw [hx] at hL8
          simp at hL8
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right e0, ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10, ite_eq_right n12]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz6]; omega))]
      by_cases hL9 : k'.length = 14
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL9, usz15]))]
        simp only [lit14_key b (i + 1 + 1) 115 73 109 112 114 101 100 105 99 97 116 105 118 101 k' r hT2 (by simp [hL9])]
        by_cases e0 : k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101]
        case pos => subst e0; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n1 : ¬ k' = [100, 120] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n2 : ¬ k' = [101] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n3 : ¬ k' = [108] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n4 : ¬ k' = [109, 97, 120] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n5 : ¬ k' = [110] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n6 : ¬ k' = [110, 100, 117, 99, 116] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n7 : ¬ k' = [110, 100, 117, 99, 116, 105, 118, 101] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n9 : ¬ k' = [115, 75] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n10 : ¬ k' = [115, 82, 101, 99] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        have n12 : ¬ k' = [115, 85, 110, 115, 97, 102, 101] := by
          intro hx
          rw [hx] at hL9
          simp at hL9
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6, ite_eq_right n7, ite_eq_right e0, ite_eq_right n9, ite_eq_right n10, ite_eq_right n12]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz15]; omega))]
      have m0 : ¬ k' = [] := by
        intro hx
        exact hL1 (by simp [hx])
      have m1 : ¬ k' = [100, 120] := by
        intro hx
        exact hL2 (by simp [hx])
      have m2 : ¬ k' = [101] := by
        intro hx
        exact hL0 (by simp [hx])
      have m3 : ¬ k' = [108] := by
        intro hx
        exact hL0 (by simp [hx])
      have m4 : ¬ k' = [109, 97, 120] := by
        intro hx
        exact hL3 (by simp [hx])
      have m5 : ¬ k' = [110] := by
        intro hx
        exact hL0 (by simp [hx])
      have m6 : ¬ k' = [110, 100, 117, 99, 116] := by
        intro hx
        exact hL8 (by simp [hx])
      have m7 : ¬ k' = [110, 100, 117, 99, 116, 105, 118, 101] := by
        intro hx
        exact hL4 (by simp [hx])
      have m8 : ¬ k' = [115, 73, 109, 112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101] := by
        intro hx
        exact hL9 (by simp [hx])
      have m9 : ¬ k' = [115, 75] := by
        intro hx
        exact hL2 (by simp [hx])
      have m10 : ¬ k' = [115, 82, 101, 99] := by
        intro hx
        exact hL5 (by simp [hx])
      have m12 : ¬ k' = [115, 85, 110, 115, 97, 102, 101] := by
        intro hx
        exact hL7 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3, ite_eq_right m4, ite_eq_right m5, ite_eq_right m6, ite_eq_right m7, ite_eq_right m8, ite_eq_right m9, ite_eq_right m10, ite_eq_right m12]
    · -- 'k'
      rw [keyOf_107]
      by_cases hL0 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 105 110 100 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [105, 110, 100]
        case pos => subst e0; simp
        have n0 : ¬ k' = [] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right n0, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL1 : k'.length = 0
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz1]))]
        have hnil : k' = [] := List.eq_nil_of_length_eq_zero hL1
        subst hnil
        simp
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz1]; omega))]
      have m0 : ¬ k' = [] := by
        intro hx
        exact hL1 (by simp [hx])
      have m1 : ¬ k' = [105, 110, 100] := by
        intro hx
        exact hL0 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1]
    · -- 'l'
      rw [keyOf_108]
      by_cases hL0 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 97 109 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [97, 109]
        case pos => subst e0; simp
        have n1 : ¬ k' = [101, 116, 69] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n2 : ¬ k' = [101, 118, 101, 108, 80, 97, 114, 97, 109, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right e0, ite_eq_right n1, ite_eq_right n2]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL1 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 101 116 69 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [101, 116, 69]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 109] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n2 : ¬ k' = [101, 118, 101, 108, 80, 97, 114, 97, 109, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL2 : k'.length = 10
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz11]))]
        simp only [lit10_key b (i + 1 + 1) 101 118 101 108 80 97 114 97 109 115 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [101, 118, 101, 108, 80, 97, 114, 97, 109, 115]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 109] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n1 : ¬ k' = [101, 116, 69] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz11]; omega))]
      have m0 : ¬ k' = [97, 109] := by
        intro hx
        exact hL0 (by simp [hx])
      have m1 : ¬ k' = [101, 116, 69] := by
        intro hx
        exact hL1 (by simp [hx])
      have m2 : ¬ k' = [101, 118, 101, 108, 80, 97, 114, 97, 109, 115] := by
        intro hx
        exact hL2 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2]
    · -- 'm'
      rw [keyOf_109]
      by_cases hL0 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 97 120 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [97, 120]
        case pos => subst e0; simp
        have n0 : ¬ k' = [101, 116, 97] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n1 : ¬ k' = [100, 97, 116, 97] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right e0, ite_eq_right n0, ite_eq_right n1]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL1 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 101 116 97 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [101, 116, 97]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 120] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n1 : ¬ k' = [100, 97, 116, 97] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right e0, ite_eq_right n0, ite_eq_right n1]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL2 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 100 97 116 97 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [100, 97, 116, 97]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 120] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n1 : ¬ k' = [101, 116, 97] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right e0, ite_eq_right n0, ite_eq_right n1]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      have m0 : ¬ k' = [97, 120] := by
        intro hx
        exact hL0 (by simp [hx])
      have m1 : ¬ k' = [101, 116, 97] := by
        intro hx
        exact hL1 (by simp [hx])
      have m2 : ¬ k' = [100, 97, 116, 97] := by
        intro hx
        exact hL2 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2]
    · -- 'n'
      rw [keyOf_110]
      by_cases hL0 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 97 109 101 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [97, 109, 101]
        case pos => subst e0; simp
        have n1 : ¬ k' = [97, 116, 86, 97, 108] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n2 : ¬ k' = [102, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n3 : ¬ k' = [111, 110, 100, 101, 112] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n4 : ¬ k' = [117, 109] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n5 : ¬ k' = [117, 109, 70, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n6 : ¬ k' = [117, 109, 73, 110, 100, 105, 99, 101, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n7 : ¬ k' = [117, 109, 77, 105, 110, 111, 114, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n8 : ¬ k' = [117, 109, 77, 111, 116, 105, 118, 101, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n9 : ¬ k' = [117, 109, 78, 101, 115, 116, 101, 100] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n10 : ¬ k' = [117, 109, 80, 97, 114, 97, 109, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right e0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6,
          ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL1 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 117 109 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [117, 109]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 109, 101] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n1 : ¬ k' = [97, 116, 86, 97, 108] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n2 : ¬ k' = [102, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n3 : ¬ k' = [111, 110, 100, 101, 112] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n5 : ¬ k' = [117, 109, 70, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n6 : ¬ k' = [117, 109, 73, 110, 100, 105, 99, 101, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n7 : ¬ k' = [117, 109, 77, 105, 110, 111, 114, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n8 : ¬ k' = [117, 109, 77, 111, 116, 105, 118, 101, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n9 : ¬ k' = [117, 109, 78, 101, 115, 116, 101, 100] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n10 : ¬ k' = [117, 109, 80, 97, 114, 97, 109, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right e0, ite_eq_right n5, ite_eq_right n6,
          ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL2 : k'.length = 5
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz6]))]
        simp only [lit5_key b (i + 1 + 1) 97 116 86 97 108 k' r hT2 (by simp [hL2]),
          lit5_key b (i + 1 + 1) 111 110 100 101 112 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [97, 116, 86, 97, 108]
        case pos => subst e0; simp
        by_cases e1 : k' = [111, 110, 100, 101, 112]
        case pos => subst e1; simp
        have n0 : ¬ k' = [97, 109, 101] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n2 : ¬ k' = [102, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n4 : ¬ k' = [117, 109] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n5 : ¬ k' = [117, 109, 70, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n6 : ¬ k' = [117, 109, 73, 110, 100, 105, 99, 101, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n7 : ¬ k' = [117, 109, 77, 105, 110, 111, 114, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n8 : ¬ k' = [117, 109, 77, 111, 116, 105, 118, 101, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n9 : ¬ k' = [117, 109, 78, 101, 115, 116, 101, 100] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n10 : ¬ k' = [117, 109, 80, 97, 114, 97, 109, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2, ite_eq_right e1, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6,
          ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz6]; omega))]
      by_cases hL3 : k'.length = 6
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL3, usz7]))]
        simp only [lit6_key b (i + 1 + 1) 102 105 101 108 100 115 k' r hT2 (by simp [hL3])]
        by_cases e0 : k' = [102, 105, 101, 108, 100, 115]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 109, 101] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n1 : ¬ k' = [97, 116, 86, 97, 108] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n3 : ¬ k' = [111, 110, 100, 101, 112] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n4 : ¬ k' = [117, 109] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n5 : ¬ k' = [117, 109, 70, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n6 : ¬ k' = [117, 109, 73, 110, 100, 105, 99, 101, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n7 : ¬ k' = [117, 109, 77, 105, 110, 111, 114, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n8 : ¬ k' = [117, 109, 77, 111, 116, 105, 118, 101, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n9 : ¬ k' = [117, 109, 78, 101, 115, 116, 101, 100] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n10 : ¬ k' = [117, 109, 80, 97, 114, 97, 109, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right e0, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right n6,
          ite_eq_right n7, ite_eq_right n8, ite_eq_right n9, ite_eq_right n10]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz7]; omega))]
      by_cases hL4 : k'.length = 8
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL4, usz9]))]
        simp only [lit8_key b (i + 1 + 1) 117 109 80 97 114 97 109 115 k' r hT2 (by simp [hL4]),
          lit8_key b (i + 1 + 1) 117 109 70 105 101 108 100 115 k' r hT2 (by simp [hL4]),
          lit8_key b (i + 1 + 1) 117 109 77 105 110 111 114 115 k' r hT2 (by simp [hL4]),
          lit8_key b (i + 1 + 1) 117 109 78 101 115 116 101 100 k' r hT2 (by simp [hL4])]
        by_cases e0 : k' = [117, 109, 80, 97, 114, 97, 109, 115]
        case pos => subst e0; simp
        by_cases e1 : k' = [117, 109, 70, 105, 101, 108, 100, 115]
        case pos => subst e1; simp
        by_cases e2 : k' = [117, 109, 77, 105, 110, 111, 114, 115]
        case pos => subst e2; simp
        by_cases e3 : k' = [117, 109, 78, 101, 115, 116, 101, 100]
        case pos => subst e3; simp
        have n0 : ¬ k' = [97, 109, 101] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n1 : ¬ k' = [97, 116, 86, 97, 108] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n2 : ¬ k' = [102, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n3 : ¬ k' = [111, 110, 100, 101, 112] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n4 : ¬ k' = [117, 109] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n6 : ¬ k' = [117, 109, 73, 110, 100, 105, 99, 101, 115] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        have n8 : ¬ k' = [117, 109, 77, 111, 116, 105, 118, 101, 115] := by
          intro hx
          rw [hx] at hL4
          simp at hL4
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right e1, ite_eq_right n6,
          ite_eq_right e2, ite_eq_right n8, ite_eq_right e3, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz9]; omega))]
      by_cases hL5 : k'.length = 9
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL5, usz10]))]
        simp only [lit9_key b (i + 1 + 1) 117 109 73 110 100 105 99 101 115 k' r hT2 (by simp [hL5]),
          lit9_key b (i + 1 + 1) 117 109 77 111 116 105 118 101 115 k' r hT2 (by simp [hL5])]
        by_cases e0 : k' = [117, 109, 73, 110, 100, 105, 99, 101, 115]
        case pos => subst e0; simp
        by_cases e1 : k' = [117, 109, 77, 111, 116, 105, 118, 101, 115]
        case pos => subst e1; simp
        have n0 : ¬ k' = [97, 109, 101] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n1 : ¬ k' = [97, 116, 86, 97, 108] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n2 : ¬ k' = [102, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n3 : ¬ k' = [111, 110, 100, 101, 112] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n4 : ¬ k' = [117, 109] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n5 : ¬ k' = [117, 109, 70, 105, 101, 108, 100, 115] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n7 : ¬ k' = [117, 109, 77, 105, 110, 111, 114, 115] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n9 : ¬ k' = [117, 109, 78, 101, 115, 116, 101, 100] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        have n10 : ¬ k' = [117, 109, 80, 97, 114, 97, 109, 115] := by
          intro hx
          rw [hx] at hL5
          simp at hL5
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5, ite_eq_right e0,
          ite_eq_right n7, ite_eq_right e1, ite_eq_right n9, ite_eq_right n10]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz10]; omega))]
      have m0 : ¬ k' = [97, 109, 101] := by
        intro hx
        exact hL0 (by simp [hx])
      have m1 : ¬ k' = [97, 116, 86, 97, 108] := by
        intro hx
        exact hL2 (by simp [hx])
      have m2 : ¬ k' = [102, 105, 101, 108, 100, 115] := by
        intro hx
        exact hL3 (by simp [hx])
      have m3 : ¬ k' = [111, 110, 100, 101, 112] := by
        intro hx
        exact hL2 (by simp [hx])
      have m4 : ¬ k' = [117, 109] := by
        intro hx
        exact hL1 (by simp [hx])
      have m5 : ¬ k' = [117, 109, 70, 105, 101, 108, 100, 115] := by
        intro hx
        exact hL4 (by simp [hx])
      have m6 : ¬ k' = [117, 109, 73, 110, 100, 105, 99, 101, 115] := by
        intro hx
        exact hL5 (by simp [hx])
      have m7 : ¬ k' = [117, 109, 77, 105, 110, 111, 114, 115] := by
        intro hx
        exact hL4 (by simp [hx])
      have m8 : ¬ k' = [117, 109, 77, 111, 116, 105, 118, 101, 115] := by
        intro hx
        exact hL5 (by simp [hx])
      have m9 : ¬ k' = [117, 109, 78, 101, 115, 116, 101, 100] := by
        intro hx
        exact hL4 (by simp [hx])
      have m10 : ¬ k' = [117, 109, 80, 97, 114, 97, 109, 115] := by
        intro hx
        exact hL4 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3, ite_eq_right m4, ite_eq_right m5, ite_eq_right m6,
        ite_eq_right m7, ite_eq_right m8, ite_eq_right m9, ite_eq_right m10]
    · -- 'o'
      rw [keyOf_111]
      by_cases hL0 : k'.length = 5
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz6]))]
        simp only [lit5_key b (i + 1 + 1) 112 97 113 117 101 k' r hT2 (by simp [hL0])]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz6]; omega))]
      have m0 : ¬ k' = [112, 97, 113, 117, 101] := by
        intro hx
        exact hL0 (by simp [hx])
      simp only [ite_eq_right m0]
    · -- 'p'
      rw [keyOf_112]
      by_cases hL0 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 114 101 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [114, 101]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 114, 97, 109] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n2 : ¬ k' = [114, 111, 106] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL1 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 97 114 97 109 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [97, 114, 97, 109]
        case pos => subst e0; simp
        have n1 : ¬ k' = [114, 101] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n2 : ¬ k' = [114, 111, 106] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right e0, ite_eq_right n1, ite_eq_right n2]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      by_cases hL2 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 114 111 106 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [114, 111, 106]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 114, 97, 109] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n1 : ¬ k' = [114, 101] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      have m0 : ¬ k' = [97, 114, 97, 109] := by
        intro hx
        exact hL1 (by simp [hx])
      have m1 : ¬ k' = [114, 101] := by
        intro hx
        exact hL0 (by simp [hx])
      have m2 : ¬ k' = [114, 111, 106] := by
        intro hx
        exact hL2 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2]
    · -- 'q'
      rw [keyOf_113]
      by_cases hL0 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 117 111 116 k' r hT2 (by simp [hL0])]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      have m0 : ¬ k' = [117, 111, 116] := by
        intro hx
        exact hL0 (by simp [hx])
      simp only [ite_eq_right m0]
    · -- 'r'
      rw [keyOf_114]
      by_cases hL0 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 101 99 115 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [101, 99, 115]
        case pos => subst e0; simp
        have n1 : ¬ k' = [101, 103, 117, 108, 97, 114] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n2 : ¬ k' = [104, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n3 : ¬ k' = [117, 108, 101, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right e0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL1 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 117 108 101 115 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [117, 108, 101, 115]
        case pos => subst e0; simp
        have n0 : ¬ k' = [101, 99, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n1 : ¬ k' = [101, 103, 117, 108, 97, 114] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n2 : ¬ k' = [104, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      by_cases hL2 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 104 115 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [104, 115]
        case pos => subst e0; simp
        have n0 : ¬ k' = [101, 99, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n1 : ¬ k' = [101, 103, 117, 108, 97, 114] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n3 : ¬ k' = [117, 108, 101, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right e0, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL3 : k'.length = 6
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL3, usz7]))]
        simp only [lit6_key b (i + 1 + 1) 101 103 117 108 97 114 k' r hT2 (by simp [hL3])]
        by_cases e0 : k' = [101, 103, 117, 108, 97, 114]
        case pos => subst e0; simp
        have n0 : ¬ k' = [101, 99, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n2 : ¬ k' = [104, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n3 : ¬ k' = [117, 108, 101, 115] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz7]; omega))]
      have m0 : ¬ k' = [101, 99, 115] := by
        intro hx
        exact hL0 (by simp [hx])
      have m1 : ¬ k' = [101, 103, 117, 108, 97, 114] := by
        intro hx
        exact hL3 (by simp [hx])
      have m2 : ¬ k' = [104, 115] := by
        intro hx
        exact hL2 (by simp [hx])
      have m3 : ¬ k' = [117, 108, 101, 115] := by
        intro hx
        exact hL1 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3]
    · -- 's'
      rw [keyOf_115]
      by_cases hL0 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 116 114 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [116, 114]
        case pos => subst e0; simp
        have n0 : ¬ k' = [97, 102, 101, 116, 121] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n1 : ¬ k' = [111, 114, 116] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n3 : ¬ k' = [116, 114, 86, 97, 108] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n4 : ¬ k' = [116, 114, 117, 99, 116] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n5 : ¬ k' = [117, 99, 99] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right e0, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL1 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 111 114 116 k' r hT2 (by simp [hL1]),
          lit3_key b (i + 1 + 1) 117 99 99 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [111, 114, 116]
        case pos => subst e0; simp
        by_cases e1 : k' = [117, 99, 99]
        case pos => subst e1; simp
        have n0 : ¬ k' = [97, 102, 101, 116, 121] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n2 : ¬ k' = [116, 114] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n3 : ¬ k' = [116, 114, 86, 97, 108] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n4 : ¬ k' = [116, 114, 117, 99, 116] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4, ite_eq_right e1]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL2 : k'.length = 5
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz6]))]
        simp only [lit5_key b (i + 1 + 1) 116 114 117 99 116 k' r hT2 (by simp [hL2]),
          lit5_key b (i + 1 + 1) 116 114 86 97 108 k' r hT2 (by simp [hL2]),
          lit5_key b (i + 1 + 1) 97 102 101 116 121 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [116, 114, 117, 99, 116]
        case pos => subst e0; simp
        by_cases e1 : k' = [116, 114, 86, 97, 108]
        case pos => subst e1; simp
        by_cases e2 : k' = [97, 102, 101, 116, 121]
        case pos => subst e2; simp
        have n1 : ¬ k' = [111, 114, 116] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n2 : ¬ k' = [116, 114] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n5 : ¬ k' = [117, 99, 99] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right e2, ite_eq_right n1, ite_eq_right n2, ite_eq_right e1, ite_eq_right e0, ite_eq_right n5]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz6]; omega))]
      have m0 : ¬ k' = [97, 102, 101, 116, 121] := by
        intro hx
        exact hL2 (by simp [hx])
      have m1 : ¬ k' = [111, 114, 116] := by
        intro hx
        exact hL1 (by simp [hx])
      have m2 : ¬ k' = [116, 114] := by
        intro hx
        exact hL0 (by simp [hx])
      have m3 : ¬ k' = [116, 114, 86, 97, 108] := by
        intro hx
        exact hL2 (by simp [hx])
      have m4 : ¬ k' = [116, 114, 117, 99, 116] := by
        intro hx
        exact hL2 (by simp [hx])
      have m5 : ¬ k' = [117, 99, 99] := by
        intro hx
        exact hL1 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3, ite_eq_right m4, ite_eq_right m5]
    · -- 't'
      rw [keyOf_116]
      by_cases hL0 : k'.length = 3
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz4]))]
        simp only [lit3_key b (i + 1 + 1) 121 112 101 k' r hT2 (by simp [hL0])]
        by_cases e0 : k' = [121, 112, 101]
        case pos => subst e0; simp
        have n0 : ¬ k' = [104, 109] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n2 : ¬ k' = [121, 112, 101, 78, 97, 109, 101] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        have n3 : ¬ k' = [121, 112, 101, 115] := by
          intro hx
          rw [hx] at hL0
          simp at hL0
        simp only [ite_eq_right n0, ite_eq_right e0, ite_eq_right n2, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz4]; omega))]
      by_cases hL1 : k'.length = 7
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL1, usz8]))]
        simp only [lit7_key b (i + 1 + 1) 121 112 101 78 97 109 101 k' r hT2 (by simp [hL1])]
        by_cases e0 : k' = [121, 112, 101, 78, 97, 109, 101]
        case pos => subst e0; simp
        have n0 : ¬ k' = [104, 109] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n1 : ¬ k' = [121, 112, 101] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        have n3 : ¬ k' = [121, 112, 101, 115] := by
          intro hx
          rw [hx] at hL1
          simp at hL1
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right e0, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz8]; omega))]
      by_cases hL2 : k'.length = 2
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL2, usz3]))]
        simp only [lit2_key b (i + 1 + 1) 104 109 k' r hT2 (by simp [hL2])]
        by_cases e0 : k' = [104, 109]
        case pos => subst e0; simp
        have n1 : ¬ k' = [121, 112, 101] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n2 : ¬ k' = [121, 112, 101, 78, 97, 109, 101] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        have n3 : ¬ k' = [121, 112, 101, 115] := by
          intro hx
          rw [hx] at hL2
          simp at hL2
        simp only [ite_eq_right e0, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz3]; omega))]
      by_cases hL3 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL3, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 121 112 101 115 k' r hT2 (by simp [hL3])]
        by_cases e0 : k' = [121, 112, 101, 115]
        case pos => subst e0; simp
        have n0 : ¬ k' = [104, 109] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n1 : ¬ k' = [121, 112, 101] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        have n2 : ¬ k' = [121, 112, 101, 78, 97, 109, 101] := by
          intro hx
          rw [hx] at hL3
          simp at hL3
        simp only [ite_eq_right n0, ite_eq_right n1, ite_eq_right n2, ite_eq_right e0]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      have m0 : ¬ k' = [104, 109] := by
        intro hx
        exact hL2 (by simp [hx])
      have m1 : ¬ k' = [121, 112, 101] := by
        intro hx
        exact hL0 (by simp [hx])
      have m2 : ¬ k' = [121, 112, 101, 78, 97, 109, 101] := by
        intro hx
        exact hL1 (by simp [hx])
      have m3 : ¬ k' = [121, 112, 101, 115] := by
        intro hx
        exact hL3 (by simp [hx])
      simp only [ite_eq_right m0, ite_eq_right m1, ite_eq_right m2, ite_eq_right m3]
    · -- 'u'
      rw [keyOf_117]
      by_cases hL0 : k'.length = 1
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz2]))]
        simp only [lit1_key b (i + 1 + 1) 115 k' r hT2 (by simp [hL0])]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz2]; omega))]
      have m0 : ¬ k' = [115] := by
        intro hx
        exact hL0 (by simp [hx])
      simp only [ite_eq_right m0]
    · -- 'v'
      rw [keyOf_118]
      by_cases hL0 : k'.length = 4
      case pos =>
        rw [ite_eq_left (kl_beq (by rw [hkl, hL0, usz5]))]
        simp only [lit4_key b (i + 1 + 1) 97 108 117 101 k' r hT2 (by simp [hL0])]
      rw [ite_eq_right (kl_beq_ne (by rw [hkl, usz5]; omega))]
      have m0 : ¬ k' = [97, 108, 117, 101] := by
        intro hx
        exact hL0 (by simp [hx])
      simp only [ite_eq_right m0]
    · rename_i _ e97 e98 e99 e100 e101 e102 e104 e105 e107 e108 e109 e110 e111 e112 e113 e114 e115
         e116 e117 e118
      have f97 : ((97 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e97 hx.symm
      have f98 : ((98 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e98 hx.symm
      have f99 : ((99 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e99 hx.symm
      have f100 : ((100 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e100 hx.symm
      have f101 : ((101 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e101 hx.symm
      have f102 : ((102 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e102 hx.symm
      have f104 : ((104 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e104 hx.symm
      have f105 : ((105 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e105 hx.symm
      have f107 : ((107 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e107 hx.symm
      have f108 : ((108 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e108 hx.symm
      have f109 : ((109 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e109 hx.symm
      have f110 : ((110 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e110 hx.symm
      have f111 : ((111 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e111 hx.symm
      have f112 : ((112 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e112 hx.symm
      have f113 : ((113 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e113 hx.symm
      have f114 : ((114 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e114 hx.symm
      have f115 : ((115 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e115 hx.symm
      have f116 : ((116 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e116 hx.symm
      have f117 : ((117 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e117 hx.symm
      have f118 : ((118 : UInt8) == c) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun hx => e118 hx.symm
      have hu : keyOf (c :: k') = Key.kUnknown := by
        unfold keyOf keyTable
        simp only [List.find?_cons, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo,
          lit_body, lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn,
          lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints, lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct,
          lit_inductive, lit_isImpredicative, lit_isK, lit_isRec, lit_isUnsafe, lit_k, lit_kind, lit_lam,
          lit_letE, lit_levelParams, lit_max, lit_mdata, lit_meta, lit_name, lit_natVal, lit_nfields,
          lit_nondep, lit_num, lit_numFields, lit_numIndices, lit_numMinors, lit_numMotives,
          lit_numNested, lit_numParams, lit_opaque, lit_param, lit_pre, lit_proj,
          lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules, lit_safety, lit_sort, lit_str,
          lit_strVal, lit_struct, lit_succ, lit_thm, lit_type, lit_typeName, lit_types, lit_us,
          lit_value]
        simp [f97, f98, f99, f100, f101, f102, f104, f105, f107, f108, f109, f110, f111, f112, f113,
          f114, f115, f116, f117, f118]
      rw [hu]

end KeyTable

/-! ## A key the classifier knows is its spelling's text -/

theorem fromUTF8_lit (s : String) : String.fromUTF8? ⟨⟨lit s⟩⟩ = some s := by
  rw [Json.fromUTF8_eq_some_iff, lit_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode]

theorem lit_inj {s t : String} (h : lit s = lit t) : s = t := by
  have := fromUTF8_lit s
  rw [h, fromUTF8_lit t] at this
  exact (Option.some.inj this).symm

theorem keyTable_noesc : ∀ e ∈ keyTable, ∀ x ∈ lit e.1, x ≠ 92 := by
  simp only [keyTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body, lit_bvar, lit_byteArrayVal, lit_cidx, lit_const, lit_ctor, lit_ctors, lit_data, lit_def, lit_expr, lit_fn, lit_forallE, lit_hasEta, lit_hasLargeElim, lit_hasProjections, lit_hints, lit_i, lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative, lit_isK, lit_isRec, lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams, lit_max, lit_mdata, lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num, lit_numFields, lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested, lit_numParams, lit_opaque, lit_param, lit_pre, lit_proj, lit_quot, lit_recs, lit_regular, lit_rhs, lit_rules, lit_safety, lit_sort, lit_str, lit_strVal, lit_struct, lit_succ, lit_thm, lit_type, lit_typeName, lit_types, lit_us, lit_value]
  simp

/-- **The table lookup on a key's bytes is `Key.ofString` of its text**,
for every key the table knows. -/
theorem keyOf_sound {k : List UInt8} (h : keyOf k ≠ .kUnknown) :
    ∃ s, Json.unescape k = some s ∧ Key.ofString s = keyOf k := by
  unfold keyOf at h ⊢
  cases hf : keyTable.find? (fun (s, _) => lit s == k) with
  | none => rw [hf] at h; exact absurd rfl h
  | some e =>
    obtain ⟨s0, key⟩ := e
    have hmem := List.mem_of_find?_eq_some hf
    have hk : lit s0 = k := by simpa using List.find?_some hf
    subst hk
    refine ⟨s0, ?_, ?_⟩
    · rw [unescape_noesc (keyTable_noesc _ hmem), fromUTF8_lit]
    · unfold Key.ofString
      have : (keyTable.find? fun x => x.1 == s0) = keyTable.find? (fun (s, _) => lit s == lit s0) := by
        congr 1
        funext x
        obtain ⟨t, _⟩ := x
        simp only
        by_cases ht : t = s0
        · subst ht; simp
        · have : lit t ≠ lit s0 := fun hx => ht (lit_inj hx)
          rw [beq_eq_false_iff_ne.mpr ht, beq_eq_false_iff_ne.mpr this]
      rw [this, hf]

end LeanExport.Scan
