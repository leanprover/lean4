// Lean compiler output
// Module: Lean.Fmt.Core.Basic
// Imports: public import Init.Data.Hashable public import Init.Data.Ord.Basic public import Std.Data.HashMap.Basic import Init.Data
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint16_t lean_uint16_of_nat(lean_object*);
uint16_t lean_uint16_shift_left(uint16_t, uint16_t);
uint16_t lean_uint16_lor(uint16_t, uint16_t);
uint8_t lean_uint8_of_nat(lean_object*);
uint8_t lean_uint8_land(uint8_t, uint8_t);
uint8_t lean_bool_to_uint8(uint8_t);
uint8_t lean_uint8_lor(uint8_t, uint8_t);
uint8_t lean_uint8_shift_left(uint8_t, uint8_t);
uint16_t lean_uint8_to_uint16(uint8_t);
uint16_t lean_uint16_shift_right(uint16_t, uint16_t);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Nat_add___boxed(lean_object*, lean_object*);
lean_object* l_Option_merge___redArg(lean_object*, lean_object*, lean_object*);
uint16_t lean_uint16_complement(uint16_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* l_UInt8_toUInt64___boxed(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_UInt8_decEq___boxed(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Nat_decEq___boxed(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Array_zipIdx___redArg(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_UInt64_ofNat___boxed(lean_object*);
uint64_t lean_uint8_to_uint64(uint8_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Nat_reprFast___boxed(lean_object*);
size_t lean_usize_of_nat(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_instInhabitedFullnessState___aux__1;
LEAN_EXPORT uint8_t l_Lean_Fmt_instInhabitedFullnessState;
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqFullnessState___aux__1(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqFullnessState___aux__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instBEqFullnessState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt8_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instBEqFullnessState___closed__0 = (const lean_object*)&l_Lean_Fmt_instBEqFullnessState___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instBEqFullnessState = (const lean_object*)&l_Lean_Fmt_instBEqFullnessState___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableFullnessState___aux__1(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableFullnessState___aux__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_instHashableFullnessState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt8_toUInt64___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instHashableFullnessState___closed__0 = (const lean_object*)&l_Lean_Fmt_instHashableFullnessState___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instHashableFullnessState = (const lean_object*)&l_Lean_Fmt_instHashableFullnessState___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_mk(uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_mk___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_isFullBefore(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_isFullBefore___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_isFullAfter(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_isFullAfter___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_isInitialBefore(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_isInitialBefore___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_isInitialAfter(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_isInitialAfter___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_setFullBefore(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_setFullBefore___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_setFullAfter(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_setFullAfter___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_setInitialBefore(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_setInitialBefore___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_setInitialAfter(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_setInitialAfter___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_contains(uint16_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow(lean_object*, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPred(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPred___boxed(lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_finalAny(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_finalAny___boxed(lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_finalAll(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_finalAll___boxed(lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_initialAny(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_initialAny___boxed(lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_initialAll(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_initialAll___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_anySplit___lam__0(uint8_t, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_anySplit___lam__1(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___boxed(lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_newlineFailureSet_spec__0(lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_newlineFailureSet_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_newlineFailureSet___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l_Lean_Fmt_newlineFailureSet___closed__0;
LEAN_EXPORT uint16_t l_Lean_Fmt_newlineFailureSet;
LEAN_EXPORT uint8_t l_Lean_Fmt_textFails___lam__0(uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_textFails___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_textFails(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_textFails___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet_spec__0(lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet___closed__0;
LEAN_EXPORT uint16_t l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet;
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet_spec__0(lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet___closed__0;
LEAN_EXPORT uint16_t l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet;
LEAN_EXPORT uint16_t l_Lean_Fmt_textFailureSet(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_textFailureSet___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTagId___aux__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTagId;
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqTagId___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqTagId___aux__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instBEqTagId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instBEqTagId___closed__0 = (const lean_object*)&l_Lean_Fmt_instBEqTagId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instBEqTagId = (const lean_object*)&l_Lean_Fmt_instBEqTagId___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableTagId___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableTagId___aux__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_instHashableTagId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_ofNat___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instHashableTagId___closed__0 = (const lean_object*)&l_Lean_Fmt_instHashableTagId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instHashableTagId = (const lean_object*)&l_Lean_Fmt_instHashableTagId___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Fmt_instOrdTagId___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instOrdTagId___aux__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_instOrdTagId___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instOrdTagId___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instOrdTagId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_instOrdTagId___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instOrdTagId___closed__0 = (const lean_object*)&l_Lean_Fmt_instOrdTagId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instOrdTagId = (const lean_object*)&l_Lean_Fmt_instOrdTagId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___aux__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instReprTagId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_instReprTagId___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instReprTagId___closed__0 = (const lean_object*)&l_Lean_Fmt_instReprTagId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instReprTagId = (const lean_object*)&l_Lean_Fmt_instReprTagId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instToStringTagId___aux__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instToStringTagId___aux__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_instToStringTagId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_reprFast___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instToStringTagId___closed__0 = (const lean_object*)&l_Lean_Fmt_instToStringTagId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instToStringTagId = (const lean_object*)&l_Lean_Fmt_instToStringTagId___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instHAddTagIdNat___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instHAddTagIdNat___aux__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instHAddTagIdNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instHAddTagIdNat___closed__0 = (const lean_object*)&l_Lean_Fmt_instHAddTagIdNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instHAddTagIdNat = (const lean_object*)&l_Lean_Fmt_instHAddTagIdNat___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_max___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_max___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_AlwaysEmptiness_max(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_max___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomic_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomic_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomic_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomic_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_max___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_max___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_Atomicness_max(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_max___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_instReprAssertion___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "<assertion>"};
static const lean_object* l_Lean_Fmt_instReprAssertion___lam__0___closed__0 = (const lean_object*)&l_Lean_Fmt_instReprAssertion___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_instReprAssertion___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprAssertion___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Fmt_instReprAssertion___lam__0___closed__1 = (const lean_object*)&l_Lean_Fmt_instReprAssertion___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprAssertion___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprAssertion___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instReprAssertion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_instReprAssertion___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instReprAssertion___closed__0 = (const lean_object*)&l_Lean_Fmt_instReprAssertion___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instReprAssertion = (const lean_object*)&l_Lean_Fmt_instReprAssertion___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override(lean_object*);
static const lean_ctor_object l_Lean_Fmt_Doc_newline___override___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_Doc_newline___override___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_newline___override___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Fmt_Doc_newline___override___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l_Lean_Fmt_Doc_newline___override___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline___override(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_atomicness___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_atomicness___override___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg___boxed(lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_neverFailsSet___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFailsSet___override___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_containsGuarded___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_containsGuarded___override___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg___boxed(lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_failureSet___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failureSet___override___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged___override___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged___override(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_Doc_flattened___override___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_Doc_flattened___override___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_flattened___override___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded___override___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded___override(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing___override___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing___override(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_Doc_either___override___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_either___override___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_Doc_either___override___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_either___override___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_failureSet___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failureSet___override___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysEmptiness___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysEmptiness___override___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysNonEmptiness___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysNonEmptiness___override___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_atomicness___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_atomicness___override___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_neverFailsSet___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFailsSet___override___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_containsGuarded___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_containsGuarded___override___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text___override(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(uint8_t, uint16_t, uint8_t, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(uint16_t, uint8_t, lean_object*, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(uint16_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(uint8_t, uint16_t, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(uint16_t, lean_object*, uint8_t, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(uint16_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append___override___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append___override(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16(uint16_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17(uint16_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23(uint16_t, lean_object*, lean_object*, uint8_t, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25(uint16_t, uint8_t, lean_object*, lean_object*, lean_object*, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc(lean_object*);
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Fmt.Doc.failure"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__2;
static lean_once_cell_t l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__3;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Fmt.Doc.newline"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__6_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Fmt.Doc.text"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__7 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__7_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__8_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Fmt.Doc.tagged"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__11_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__12_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Fmt.Doc.flattened"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__13 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__13_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__13_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__14_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__15 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__15_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Fmt.Doc.unflattenable"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__16 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__16_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__16_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__17 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__17_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__17_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__18 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__18_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Fmt.Doc.indented"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__19 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__19_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__19_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__20 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__20_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__20_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__21 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__21_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Fmt.Doc.aligned"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__22 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__22_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__22_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__23 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__23_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__23_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__24 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__24_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Fmt.Doc.unindented"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__25 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__25_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__25_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__26 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__26_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__26_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__27 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__27_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Fmt.Doc.final"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__28 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__28_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__28_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__29 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__29_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__29_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__30 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__30_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Fmt.Doc.initial"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__31 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__31_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__31_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__32 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__32_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__32_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__33 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__33_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.Fmt.Doc.free"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__34 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__34_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__34_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__35 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__35_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__35_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__36 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__36_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Fmt.Doc.guarded"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__37 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__37_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__37_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__38 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__38_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__38_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__39 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__39_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__39_value),((lean_object*)&l_Lean_Fmt_instReprAssertion___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__40 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__40_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__40_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__41 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__41_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Fmt.Doc.costing"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__42 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__42_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__42_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__43 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__43_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__43_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__44 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__44_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Fmt.Doc.either"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__45 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__45_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__45_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__46 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__46_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__46_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__47 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__47_value;
static const lean_string_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Fmt.Doc.append"};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__48 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__48_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__48_value)}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__49 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__49_value;
static const lean_ctor_object l_Lean_Fmt_instReprDoc_repr___redArg___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__49_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___closed__50 = (const lean_object*)&l_Lean_Fmt_instReprDoc_repr___redArg___closed__50_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isFailure___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isFailure___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isFailure(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isFailure___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_neverFails___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFails___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_neverFails(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFails___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hasContextDependentFailure___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_hasContextDependentFailure(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hasContextDependentFailure___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysNonEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isCompoundAtomic___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isCompoundAtomic___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isCompoundAtomic(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isCompoundAtomic___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAtomic___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAtomic___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAtomic(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAtomic___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_Doc_empty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Fmt_Doc_empty___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_empty___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Fmt_Doc_empty___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_empty___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maybeFlattened___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maybeFlattened(lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_Doc_nl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Fmt_Doc_nl___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_nl___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Fmt_Doc_nl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_nl___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_nl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_nl___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl(lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_break___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_break___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_break___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_break___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break(lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_hardNl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_hardNl___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_hardNl___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_hardNl___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nested___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nested(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNested___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNested(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_oneOf___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_oneOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instAppendDoc___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_instAppendDoc___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instAppendDoc___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_instAppendDoc___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_join___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_join(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_joinUsing___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_joinUsing(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_Doc_fill___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_fill___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_Doc_fill___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_fill___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_Doc_fillUsingSpace___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_fillUsingSpace___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__0_value;
static const lean_array_object l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__1 = (const lean_object*)&l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrappingWith___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrappingWith(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_Doc_fillWrapping___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_fillWrapping___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable_default(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_splitFillGroups___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_splitFillGroups(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey_default(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_PtrKey_ofKey___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_PtrKey_ofKey(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqPtrKey___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instBEqPtrKey___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_instBEqPtrKey___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_instBEqPtrKey___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashablePtrKey___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Fmt_instHashablePtrKey___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_instHashablePtrKey___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_instHashablePtrKey___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey_hash___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_instHashableBEqCacheKey_hash___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_beq___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_beq___redArg___closed__0;
static lean_once_cell_t l_Lean_Fmt_Doc_beq___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_beq___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable(lean_object*, lean_object*, lean_object*);
static uint8_t _init_l_Lean_Fmt_instInhabitedFullnessState___aux__1(void){
_start:
{
uint8_t v___x_1_; 
v___x_1_ = 0;
return v___x_1_;
}
}
static uint8_t _init_l_Lean_Fmt_instInhabitedFullnessState(void){
_start:
{
uint8_t v___x_2_; 
v___x_2_ = 0;
return v___x_2_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqFullnessState___aux__1(uint8_t v_a_3_, uint8_t v_b_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_uint8_dec_eq(v_a_3_, v_b_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqFullnessState___aux__1___boxed(lean_object* v_a_6_, lean_object* v_b_7_){
_start:
{
uint8_t v_a_boxed_8_; uint8_t v_b_boxed_9_; uint8_t v_res_10_; lean_object* v_r_11_; 
v_a_boxed_8_ = lean_unbox(v_a_6_);
v_b_boxed_9_ = lean_unbox(v_b_7_);
v_res_10_ = l_Lean_Fmt_instBEqFullnessState___aux__1(v_a_boxed_8_, v_b_boxed_9_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableFullnessState___aux__1(uint8_t v_n_14_){
_start:
{
uint64_t v___x_15_; 
v___x_15_ = lean_uint8_to_uint64(v_n_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableFullnessState___aux__1___boxed(lean_object* v_n_16_){
_start:
{
uint8_t v_n_boxed_17_; uint64_t v_res_18_; lean_object* v_r_19_; 
v_n_boxed_17_ = lean_unbox(v_n_16_);
v_res_18_ = l_Lean_Fmt_instHashableFullnessState___aux__1(v_n_boxed_17_);
v_r_19_ = lean_box_uint64(v_res_18_);
return v_r_19_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_mk(uint8_t v_isFullBefore_22_, uint8_t v_isFullAfter_23_, uint8_t v_isInitialBefore_24_, uint8_t v_isInitialAfter_25_){
_start:
{
uint8_t v___x_26_; uint8_t v___x_27_; uint8_t v___x_28_; uint8_t v___x_29_; uint8_t v___x_30_; uint8_t v___x_31_; uint8_t v___x_32_; uint8_t v___x_33_; uint8_t v___x_34_; uint8_t v___x_35_; uint8_t v___x_36_; uint8_t v___x_37_; uint8_t v___x_38_; 
v___x_26_ = lean_bool_to_uint8(v_isInitialBefore_24_);
v___x_27_ = 3;
v___x_28_ = lean_uint8_shift_left(v___x_26_, v___x_27_);
v___x_29_ = lean_bool_to_uint8(v_isInitialAfter_25_);
v___x_30_ = 2;
v___x_31_ = lean_uint8_shift_left(v___x_29_, v___x_30_);
v___x_32_ = lean_uint8_lor(v___x_28_, v___x_31_);
v___x_33_ = lean_bool_to_uint8(v_isFullBefore_22_);
v___x_34_ = 1;
v___x_35_ = lean_uint8_shift_left(v___x_33_, v___x_34_);
v___x_36_ = lean_uint8_lor(v___x_32_, v___x_35_);
v___x_37_ = lean_bool_to_uint8(v_isFullAfter_23_);
v___x_38_ = lean_uint8_lor(v___x_36_, v___x_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_mk___boxed(lean_object* v_isFullBefore_39_, lean_object* v_isFullAfter_40_, lean_object* v_isInitialBefore_41_, lean_object* v_isInitialAfter_42_){
_start:
{
uint8_t v_isFullBefore_boxed_43_; uint8_t v_isFullAfter_boxed_44_; uint8_t v_isInitialBefore_boxed_45_; uint8_t v_isInitialAfter_boxed_46_; uint8_t v_res_47_; lean_object* v_r_48_; 
v_isFullBefore_boxed_43_ = lean_unbox(v_isFullBefore_39_);
v_isFullAfter_boxed_44_ = lean_unbox(v_isFullAfter_40_);
v_isInitialBefore_boxed_45_ = lean_unbox(v_isInitialBefore_41_);
v_isInitialAfter_boxed_46_ = lean_unbox(v_isInitialAfter_42_);
v_res_47_ = l_Lean_Fmt_FullnessState_mk(v_isFullBefore_boxed_43_, v_isFullAfter_boxed_44_, v_isInitialBefore_boxed_45_, v_isInitialAfter_boxed_46_);
v_r_48_ = lean_box(v_res_47_);
return v_r_48_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_isFullBefore(uint8_t v_s_49_){
_start:
{
uint8_t v___x_50_; uint8_t v___x_51_; uint8_t v___x_52_; uint8_t v___x_53_; 
v___x_50_ = 2;
v___x_51_ = lean_uint8_land(v_s_49_, v___x_50_);
v___x_52_ = 0;
v___x_53_ = lean_uint8_dec_eq(v___x_51_, v___x_52_);
if (v___x_53_ == 0)
{
uint8_t v___x_54_; 
v___x_54_ = 1;
return v___x_54_;
}
else
{
uint8_t v___x_55_; 
v___x_55_ = 0;
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_isFullBefore___boxed(lean_object* v_s_56_){
_start:
{
uint8_t v_s_boxed_57_; uint8_t v_res_58_; lean_object* v_r_59_; 
v_s_boxed_57_ = lean_unbox(v_s_56_);
v_res_58_ = l_Lean_Fmt_FullnessState_isFullBefore(v_s_boxed_57_);
v_r_59_ = lean_box(v_res_58_);
return v_r_59_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_isFullAfter(uint8_t v_s_60_){
_start:
{
uint8_t v___x_61_; uint8_t v___x_62_; uint8_t v___x_63_; uint8_t v___x_64_; 
v___x_61_ = 1;
v___x_62_ = lean_uint8_land(v_s_60_, v___x_61_);
v___x_63_ = 0;
v___x_64_ = lean_uint8_dec_eq(v___x_62_, v___x_63_);
if (v___x_64_ == 0)
{
uint8_t v___x_65_; 
v___x_65_ = 1;
return v___x_65_;
}
else
{
uint8_t v___x_66_; 
v___x_66_ = 0;
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_isFullAfter___boxed(lean_object* v_s_67_){
_start:
{
uint8_t v_s_boxed_68_; uint8_t v_res_69_; lean_object* v_r_70_; 
v_s_boxed_68_ = lean_unbox(v_s_67_);
v_res_69_ = l_Lean_Fmt_FullnessState_isFullAfter(v_s_boxed_68_);
v_r_70_ = lean_box(v_res_69_);
return v_r_70_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_isInitialBefore(uint8_t v_s_71_){
_start:
{
uint8_t v___x_72_; uint8_t v___x_73_; uint8_t v___x_74_; uint8_t v___x_75_; 
v___x_72_ = 8;
v___x_73_ = lean_uint8_land(v_s_71_, v___x_72_);
v___x_74_ = 0;
v___x_75_ = lean_uint8_dec_eq(v___x_73_, v___x_74_);
if (v___x_75_ == 0)
{
uint8_t v___x_76_; 
v___x_76_ = 1;
return v___x_76_;
}
else
{
uint8_t v___x_77_; 
v___x_77_ = 0;
return v___x_77_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_isInitialBefore___boxed(lean_object* v_s_78_){
_start:
{
uint8_t v_s_boxed_79_; uint8_t v_res_80_; lean_object* v_r_81_; 
v_s_boxed_79_ = lean_unbox(v_s_78_);
v_res_80_ = l_Lean_Fmt_FullnessState_isInitialBefore(v_s_boxed_79_);
v_r_81_ = lean_box(v_res_80_);
return v_r_81_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_isInitialAfter(uint8_t v_s_82_){
_start:
{
uint8_t v___x_83_; uint8_t v___x_84_; uint8_t v___x_85_; uint8_t v___x_86_; 
v___x_83_ = 4;
v___x_84_ = lean_uint8_land(v_s_82_, v___x_83_);
v___x_85_ = 0;
v___x_86_ = lean_uint8_dec_eq(v___x_84_, v___x_85_);
if (v___x_86_ == 0)
{
uint8_t v___x_87_; 
v___x_87_ = 1;
return v___x_87_;
}
else
{
uint8_t v___x_88_; 
v___x_88_ = 0;
return v___x_88_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_isInitialAfter___boxed(lean_object* v_s_89_){
_start:
{
uint8_t v_s_boxed_90_; uint8_t v_res_91_; lean_object* v_r_92_; 
v_s_boxed_90_ = lean_unbox(v_s_89_);
v_res_91_ = l_Lean_Fmt_FullnessState_isInitialAfter(v_s_boxed_90_);
v_r_92_ = lean_box(v_res_91_);
return v_r_92_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_setFullBefore(uint8_t v_s_93_, uint8_t v_isFullBefore_94_){
_start:
{
uint8_t v___x_95_; uint8_t v___x_96_; uint8_t v___x_97_; uint8_t v___x_98_; uint8_t v___x_99_; uint8_t v___x_100_; 
v___x_95_ = 253;
v___x_96_ = lean_uint8_land(v_s_93_, v___x_95_);
v___x_97_ = lean_bool_to_uint8(v_isFullBefore_94_);
v___x_98_ = 1;
v___x_99_ = lean_uint8_shift_left(v___x_97_, v___x_98_);
v___x_100_ = lean_uint8_lor(v___x_96_, v___x_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_setFullBefore___boxed(lean_object* v_s_101_, lean_object* v_isFullBefore_102_){
_start:
{
uint8_t v_s_boxed_103_; uint8_t v_isFullBefore_boxed_104_; uint8_t v_res_105_; lean_object* v_r_106_; 
v_s_boxed_103_ = lean_unbox(v_s_101_);
v_isFullBefore_boxed_104_ = lean_unbox(v_isFullBefore_102_);
v_res_105_ = l_Lean_Fmt_FullnessState_setFullBefore(v_s_boxed_103_, v_isFullBefore_boxed_104_);
v_r_106_ = lean_box(v_res_105_);
return v_r_106_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_setFullAfter(uint8_t v_s_107_, uint8_t v_isFullAfter_108_){
_start:
{
uint8_t v___x_109_; uint8_t v___x_110_; uint8_t v___x_111_; uint8_t v___x_112_; 
v___x_109_ = 254;
v___x_110_ = lean_uint8_land(v_s_107_, v___x_109_);
v___x_111_ = lean_bool_to_uint8(v_isFullAfter_108_);
v___x_112_ = lean_uint8_lor(v___x_110_, v___x_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_setFullAfter___boxed(lean_object* v_s_113_, lean_object* v_isFullAfter_114_){
_start:
{
uint8_t v_s_boxed_115_; uint8_t v_isFullAfter_boxed_116_; uint8_t v_res_117_; lean_object* v_r_118_; 
v_s_boxed_115_ = lean_unbox(v_s_113_);
v_isFullAfter_boxed_116_ = lean_unbox(v_isFullAfter_114_);
v_res_117_ = l_Lean_Fmt_FullnessState_setFullAfter(v_s_boxed_115_, v_isFullAfter_boxed_116_);
v_r_118_ = lean_box(v_res_117_);
return v_r_118_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_setInitialBefore(uint8_t v_s_119_, uint8_t v_isInitialBefore_120_){
_start:
{
uint8_t v___x_121_; uint8_t v___x_122_; uint8_t v___x_123_; uint8_t v___x_124_; uint8_t v___x_125_; uint8_t v___x_126_; 
v___x_121_ = 247;
v___x_122_ = lean_uint8_land(v_s_119_, v___x_121_);
v___x_123_ = lean_bool_to_uint8(v_isInitialBefore_120_);
v___x_124_ = 3;
v___x_125_ = lean_uint8_shift_left(v___x_123_, v___x_124_);
v___x_126_ = lean_uint8_lor(v___x_122_, v___x_125_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_setInitialBefore___boxed(lean_object* v_s_127_, lean_object* v_isInitialBefore_128_){
_start:
{
uint8_t v_s_boxed_129_; uint8_t v_isInitialBefore_boxed_130_; uint8_t v_res_131_; lean_object* v_r_132_; 
v_s_boxed_129_ = lean_unbox(v_s_127_);
v_isInitialBefore_boxed_130_ = lean_unbox(v_isInitialBefore_128_);
v_res_131_ = l_Lean_Fmt_FullnessState_setInitialBefore(v_s_boxed_129_, v_isInitialBefore_boxed_130_);
v_r_132_ = lean_box(v_res_131_);
return v_r_132_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessState_setInitialAfter(uint8_t v_s_133_, uint8_t v_isInitialAfter_134_){
_start:
{
uint8_t v___x_135_; uint8_t v___x_136_; uint8_t v___x_137_; uint8_t v___x_138_; uint8_t v___x_139_; uint8_t v___x_140_; 
v___x_135_ = 251;
v___x_136_ = lean_uint8_land(v_s_133_, v___x_135_);
v___x_137_ = lean_bool_to_uint8(v_isInitialAfter_134_);
v___x_138_ = 2;
v___x_139_ = lean_uint8_shift_left(v___x_137_, v___x_138_);
v___x_140_ = lean_uint8_lor(v___x_136_, v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessState_setInitialAfter___boxed(lean_object* v_s_141_, lean_object* v_isInitialAfter_142_){
_start:
{
uint8_t v_s_boxed_143_; uint8_t v_isInitialAfter_boxed_144_; uint8_t v_res_145_; lean_object* v_r_146_; 
v_s_boxed_143_ = lean_unbox(v_s_141_);
v_isInitialAfter_boxed_144_ = lean_unbox(v_isInitialAfter_142_);
v_res_145_ = l_Lean_Fmt_FullnessState_setInitialAfter(v_s_boxed_143_, v_isInitialAfter_boxed_144_);
v_r_146_ = lean_box(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_contains(uint16_t v_set_147_, uint8_t v_s_148_){
_start:
{
uint16_t v___x_149_; uint16_t v___x_150_; uint16_t v___x_151_; uint16_t v___x_152_; uint16_t v___x_153_; uint8_t v___x_154_; 
v___x_149_ = lean_uint8_to_uint16(v_s_148_);
v___x_150_ = lean_uint16_shift_right(v_set_147_, v___x_149_);
v___x_151_ = 1;
v___x_152_ = lean_uint16_land(v___x_150_, v___x_151_);
v___x_153_ = 0;
v___x_154_ = lean_uint16_dec_eq(v___x_152_, v___x_153_);
if (v___x_154_ == 0)
{
uint8_t v___x_155_; 
v___x_155_ = 1;
return v___x_155_;
}
else
{
uint8_t v___x_156_; 
v___x_156_ = 0;
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_contains___boxed(lean_object* v_set_157_, lean_object* v_s_158_){
_start:
{
uint16_t v_set_boxed_159_; uint8_t v_s_boxed_160_; uint8_t v_res_161_; lean_object* v_r_162_; 
v_set_boxed_159_ = lean_unbox(v_set_157_);
v_s_boxed_160_ = lean_unbox(v_s_158_);
v_res_161_ = l_Lean_Fmt_FullnessStateSet_contains(v_set_boxed_159_, v_s_boxed_160_);
v_r_162_ = lean_box(v_res_161_);
return v_r_162_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow(lean_object* v_p_163_, lean_object* v_x_164_, uint16_t v_x_165_){
_start:
{
lean_object* v_zero_166_; uint8_t v_isZero_167_; 
v_zero_166_ = lean_unsigned_to_nat(0u);
v_isZero_167_ = lean_nat_dec_eq(v_x_164_, v_zero_166_);
if (v_isZero_167_ == 1)
{
lean_dec(v_x_164_);
lean_dec_ref(v_p_163_);
return v_x_165_;
}
else
{
lean_object* v_one_168_; lean_object* v_n_169_; uint8_t v_s_170_; lean_object* v___x_171_; lean_object* v___x_172_; uint8_t v___x_173_; 
v_one_168_ = lean_unsigned_to_nat(1u);
v_n_169_ = lean_nat_sub(v_x_164_, v_one_168_);
lean_dec(v_x_164_);
v_s_170_ = lean_uint8_of_nat(v_n_169_);
v___x_171_ = lean_box(v_s_170_);
lean_inc_ref(v_p_163_);
v___x_172_ = lean_apply_1(v_p_163_, v___x_171_);
v___x_173_ = lean_unbox(v___x_172_);
if (v___x_173_ == 0)
{
v_x_164_ = v_n_169_;
goto _start;
}
else
{
uint16_t v___x_175_; uint16_t v___x_176_; uint16_t v___x_177_; uint16_t v___x_178_; 
v___x_175_ = 1;
v___x_176_ = lean_uint16_of_nat(v_n_169_);
v___x_177_ = lean_uint16_shift_left(v___x_175_, v___x_176_);
v___x_178_ = lean_uint16_lor(v_x_165_, v___x_177_);
v_x_164_ = v_n_169_;
v_x_165_ = v___x_178_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___boxed(lean_object* v_p_180_, lean_object* v_x_181_, lean_object* v_x_182_){
_start:
{
uint16_t v_x_68__boxed_183_; uint16_t v_res_184_; lean_object* v_r_185_; 
v_x_68__boxed_183_ = lean_unbox(v_x_182_);
v_res_184_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow(v_p_180_, v_x_181_, v_x_68__boxed_183_);
v_r_185_ = lean_box(v_res_184_);
return v_r_185_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPred(lean_object* v_p_186_){
_start:
{
lean_object* v___x_187_; uint16_t v___x_188_; uint16_t v___x_189_; 
v___x_187_ = lean_unsigned_to_nat(16u);
v___x_188_ = 0;
v___x_189_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow(v_p_186_, v___x_187_, v___x_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPred___boxed(lean_object* v_p_190_){
_start:
{
uint16_t v_res_191_; lean_object* v_r_192_; 
v_res_191_ = l_Lean_Fmt_FullnessStateSet_ofPred(v_p_190_);
v_r_192_ = lean_box(v_res_191_);
return v_r_192_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_finalAny(uint16_t v_inner_193_){
_start:
{
uint16_t v___x_194_; uint16_t v___x_195_; uint16_t v___x_196_; uint16_t v___x_197_; uint16_t v___x_198_; 
v___x_194_ = 1;
v___x_195_ = lean_uint16_shift_left(v_inner_193_, v___x_194_);
v___x_196_ = lean_uint16_lor(v___x_195_, v_inner_193_);
v___x_197_ = 43690;
v___x_198_ = lean_uint16_land(v___x_196_, v___x_197_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_finalAny___boxed(lean_object* v_inner_199_){
_start:
{
uint16_t v_inner_boxed_200_; uint16_t v_res_201_; lean_object* v_r_202_; 
v_inner_boxed_200_ = lean_unbox(v_inner_199_);
v_res_201_ = l_Lean_Fmt_FullnessStateSet_finalAny(v_inner_boxed_200_);
v_r_202_ = lean_box(v_res_201_);
return v_r_202_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_finalAll(uint16_t v_inner_203_){
_start:
{
uint16_t v___x_204_; uint16_t v___x_205_; uint16_t v___x_206_; uint16_t v___x_207_; uint16_t v___x_208_; 
v___x_204_ = 1;
v___x_205_ = lean_uint16_shift_left(v_inner_203_, v___x_204_);
v___x_206_ = lean_uint16_land(v___x_205_, v_inner_203_);
v___x_207_ = 43690;
v___x_208_ = lean_uint16_land(v___x_206_, v___x_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_finalAll___boxed(lean_object* v_inner_209_){
_start:
{
uint16_t v_inner_boxed_210_; uint16_t v_res_211_; lean_object* v_r_212_; 
v_inner_boxed_210_ = lean_unbox(v_inner_209_);
v_res_211_ = l_Lean_Fmt_FullnessStateSet_finalAll(v_inner_boxed_210_);
v_r_212_ = lean_box(v_res_211_);
return v_r_212_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_initialAny(uint16_t v_inner_213_){
_start:
{
uint16_t v___x_214_; uint16_t v___x_215_; uint16_t v___x_216_; uint16_t v___x_217_; uint16_t v___x_218_; 
v___x_214_ = 8;
v___x_215_ = lean_uint16_shift_left(v_inner_213_, v___x_214_);
v___x_216_ = lean_uint16_lor(v___x_215_, v_inner_213_);
v___x_217_ = 65280;
v___x_218_ = lean_uint16_land(v___x_216_, v___x_217_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_initialAny___boxed(lean_object* v_inner_219_){
_start:
{
uint16_t v_inner_boxed_220_; uint16_t v_res_221_; lean_object* v_r_222_; 
v_inner_boxed_220_ = lean_unbox(v_inner_219_);
v_res_221_ = l_Lean_Fmt_FullnessStateSet_initialAny(v_inner_boxed_220_);
v_r_222_ = lean_box(v_res_221_);
return v_r_222_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_initialAll(uint16_t v_inner_223_){
_start:
{
uint16_t v___x_224_; uint16_t v___x_225_; uint16_t v___x_226_; uint16_t v___x_227_; uint16_t v___x_228_; 
v___x_224_ = 8;
v___x_225_ = lean_uint16_shift_left(v_inner_223_, v___x_224_);
v___x_226_ = lean_uint16_land(v___x_225_, v_inner_223_);
v___x_227_ = 65280;
v___x_228_ = lean_uint16_land(v___x_226_, v___x_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_initialAll___boxed(lean_object* v_inner_229_){
_start:
{
uint16_t v_inner_boxed_230_; uint16_t v_res_231_; lean_object* v_r_232_; 
v_inner_boxed_230_ = lean_unbox(v_inner_229_);
v_res_231_ = l_Lean_Fmt_FullnessStateSet_initialAll(v_inner_boxed_230_);
v_r_232_ = lean_box(v_res_231_);
return v_r_232_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_anySplit___lam__0(uint8_t v_s_233_, lean_object* v_p_234_, uint8_t v_isMidFull_235_, uint8_t v_isMidInitial_236_){
_start:
{
uint8_t v___x_237_; uint8_t v___x_238_; uint8_t v___x_239_; uint8_t v___x_240_; uint8_t v___x_241_; uint8_t v___x_242_; uint8_t v___x_243_; uint8_t v___x_244_; uint8_t v___x_245_; uint8_t v___x_246_; uint8_t v___x_247_; uint8_t v___x_248_; uint8_t v___x_249_; uint8_t v___x_250_; uint8_t v___x_251_; uint8_t v___x_252_; uint8_t v___x_253_; uint8_t v___x_254_; uint8_t v___x_255_; uint8_t v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_237_ = 254;
v___x_238_ = lean_uint8_land(v_s_233_, v___x_237_);
v___x_239_ = lean_bool_to_uint8(v_isMidFull_235_);
v___x_240_ = lean_uint8_lor(v___x_238_, v___x_239_);
v___x_241_ = 251;
v___x_242_ = lean_uint8_land(v___x_240_, v___x_241_);
v___x_243_ = lean_bool_to_uint8(v_isMidInitial_236_);
v___x_244_ = 2;
v___x_245_ = lean_uint8_shift_left(v___x_243_, v___x_244_);
v___x_246_ = lean_uint8_lor(v___x_242_, v___x_245_);
v___x_247_ = 253;
v___x_248_ = lean_uint8_land(v_s_233_, v___x_247_);
v___x_249_ = 1;
v___x_250_ = lean_uint8_shift_left(v___x_239_, v___x_249_);
v___x_251_ = lean_uint8_lor(v___x_248_, v___x_250_);
v___x_252_ = 247;
v___x_253_ = lean_uint8_land(v___x_251_, v___x_252_);
v___x_254_ = 3;
v___x_255_ = lean_uint8_shift_left(v___x_243_, v___x_254_);
v___x_256_ = lean_uint8_lor(v___x_253_, v___x_255_);
v___x_257_ = lean_box(v___x_246_);
v___x_258_ = lean_box(v___x_256_);
v___x_259_ = lean_apply_2(v_p_234_, v___x_257_, v___x_258_);
v___x_260_ = lean_unbox(v___x_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___lam__0___boxed(lean_object* v_s_261_, lean_object* v_p_262_, lean_object* v_isMidFull_263_, lean_object* v_isMidInitial_264_){
_start:
{
uint8_t v_s_boxed_265_; uint8_t v_isMidFull_boxed_266_; uint8_t v_isMidInitial_boxed_267_; uint8_t v_res_268_; lean_object* v_r_269_; 
v_s_boxed_265_ = lean_unbox(v_s_261_);
v_isMidFull_boxed_266_ = lean_unbox(v_isMidFull_263_);
v_isMidInitial_boxed_267_ = lean_unbox(v_isMidInitial_264_);
v_res_268_ = l_Lean_Fmt_FullnessStateSet_anySplit___lam__0(v_s_boxed_265_, v_p_262_, v_isMidFull_boxed_266_, v_isMidInitial_boxed_267_);
v_r_269_ = lean_box(v_res_268_);
return v_r_269_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_anySplit___lam__1(lean_object* v_p_270_, uint8_t v_s_271_){
_start:
{
uint8_t v___x_272_; uint8_t v___x_273_; 
v___x_272_ = 0;
lean_inc_ref(v_p_270_);
v___x_273_ = l_Lean_Fmt_FullnessStateSet_anySplit___lam__0(v_s_271_, v_p_270_, v___x_272_, v___x_272_);
if (v___x_273_ == 0)
{
uint8_t v___x_274_; uint8_t v___x_275_; 
v___x_274_ = 1;
lean_inc_ref(v_p_270_);
v___x_275_ = l_Lean_Fmt_FullnessStateSet_anySplit___lam__0(v_s_271_, v_p_270_, v___x_273_, v___x_274_);
if (v___x_275_ == 0)
{
uint8_t v___x_276_; 
lean_inc_ref(v_p_270_);
v___x_276_ = l_Lean_Fmt_FullnessStateSet_anySplit___lam__0(v_s_271_, v_p_270_, v___x_274_, v___x_275_);
if (v___x_276_ == 0)
{
uint8_t v___x_277_; 
v___x_277_ = l_Lean_Fmt_FullnessStateSet_anySplit___lam__0(v_s_271_, v_p_270_, v___x_274_, v___x_274_);
return v___x_277_;
}
else
{
lean_dec_ref(v_p_270_);
return v___x_276_;
}
}
else
{
lean_dec_ref(v_p_270_);
return v___x_275_;
}
}
else
{
lean_dec_ref(v_p_270_);
return v___x_273_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___lam__1___boxed(lean_object* v_p_278_, lean_object* v_s_279_){
_start:
{
uint8_t v_s_boxed_280_; uint8_t v_res_281_; lean_object* v_r_282_; 
v_s_boxed_280_ = lean_unbox(v_s_279_);
v_res_281_ = l_Lean_Fmt_FullnessStateSet_anySplit___lam__1(v_p_278_, v_s_boxed_280_);
v_r_282_ = lean_box(v_res_281_);
return v_r_282_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit(lean_object* v_p_283_){
_start:
{
lean_object* v___f_284_; lean_object* v___x_285_; uint16_t v___x_286_; uint16_t v___x_287_; 
v___f_284_ = lean_alloc_closure((void*)(l_Lean_Fmt_FullnessStateSet_anySplit___lam__1___boxed), 2, 1);
lean_closure_set(v___f_284_, 0, v_p_283_);
v___x_285_ = lean_unsigned_to_nat(16u);
v___x_286_ = 0;
v___x_287_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow(v___f_284_, v___x_285_, v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___boxed(lean_object* v_p_288_){
_start:
{
uint16_t v_res_289_; lean_object* v_r_290_; 
v_res_289_ = l_Lean_Fmt_FullnessStateSet_anySplit(v_p_288_);
v_r_290_ = lean_box(v_res_289_);
return v_r_290_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_newlineFailureSet_spec__0(lean_object* v_x_291_, uint16_t v_x_292_){
_start:
{
lean_object* v_zero_293_; uint8_t v_isZero_294_; 
v_zero_293_ = lean_unsigned_to_nat(0u);
v_isZero_294_ = lean_nat_dec_eq(v_x_291_, v_zero_293_);
if (v_isZero_294_ == 1)
{
lean_dec(v_x_291_);
return v_x_292_;
}
else
{
lean_object* v_one_295_; lean_object* v_n_296_; uint8_t v_s_303_; uint8_t v___x_304_; uint8_t v___x_305_; uint8_t v___x_306_; uint8_t v___x_307_; 
v_one_295_ = lean_unsigned_to_nat(1u);
v_n_296_ = lean_nat_sub(v_x_291_, v_one_295_);
lean_dec(v_x_291_);
v_s_303_ = lean_uint8_of_nat(v_n_296_);
v___x_304_ = 1;
v___x_305_ = lean_uint8_land(v_s_303_, v___x_304_);
v___x_306_ = 0;
v___x_307_ = lean_uint8_dec_eq(v___x_305_, v___x_306_);
if (v___x_307_ == 0)
{
goto v___jp_297_;
}
else
{
uint8_t v___x_308_; uint8_t v___x_309_; uint8_t v___x_310_; 
v___x_308_ = 8;
v___x_309_ = lean_uint8_land(v_s_303_, v___x_308_);
v___x_310_ = lean_uint8_dec_eq(v___x_309_, v___x_306_);
if (v___x_310_ == 0)
{
goto v___jp_297_;
}
else
{
v_x_291_ = v_n_296_;
goto _start;
}
}
v___jp_297_:
{
uint16_t v___x_298_; uint16_t v___x_299_; uint16_t v___x_300_; uint16_t v___x_301_; 
v___x_298_ = 1;
v___x_299_ = lean_uint16_of_nat(v_n_296_);
v___x_300_ = lean_uint16_shift_left(v___x_298_, v___x_299_);
v___x_301_ = lean_uint16_lor(v_x_292_, v___x_300_);
v_x_291_ = v_n_296_;
v_x_292_ = v___x_301_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_newlineFailureSet_spec__0___boxed(lean_object* v_x_312_, lean_object* v_x_313_){
_start:
{
uint16_t v_x_141__boxed_314_; uint16_t v_res_315_; lean_object* v_r_316_; 
v_x_141__boxed_314_ = lean_unbox(v_x_313_);
v_res_315_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_newlineFailureSet_spec__0(v_x_312_, v_x_141__boxed_314_);
v_r_316_ = lean_box(v_res_315_);
return v_r_316_;
}
}
static uint16_t _init_l_Lean_Fmt_newlineFailureSet___closed__0(void){
_start:
{
uint16_t v___x_317_; lean_object* v___x_318_; uint16_t v___x_319_; 
v___x_317_ = 0;
v___x_318_ = lean_unsigned_to_nat(16u);
v___x_319_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_newlineFailureSet_spec__0(v___x_318_, v___x_317_);
return v___x_319_;
}
}
static uint16_t _init_l_Lean_Fmt_newlineFailureSet(void){
_start:
{
uint16_t v___x_320_; 
v___x_320_ = lean_uint16_once(&l_Lean_Fmt_newlineFailureSet___closed__0, &l_Lean_Fmt_newlineFailureSet___closed__0_once, _init_l_Lean_Fmt_newlineFailureSet___closed__0);
return v___x_320_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_textFails___lam__0(uint8_t v_isEmpty_321_, uint8_t v_before_322_, uint8_t v_after_323_){
_start:
{
if (v_before_322_ == 0)
{
return v_after_323_;
}
else
{
if (v_after_323_ == 0)
{
return v_before_322_;
}
else
{
if (v_isEmpty_321_ == 0)
{
return v_after_323_;
}
else
{
uint8_t v___x_324_; 
v___x_324_ = 0;
return v___x_324_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_textFails___lam__0___boxed(lean_object* v_isEmpty_325_, lean_object* v_before_326_, lean_object* v_after_327_){
_start:
{
uint8_t v_isEmpty_boxed_328_; uint8_t v_before_boxed_329_; uint8_t v_after_boxed_330_; uint8_t v_res_331_; lean_object* v_r_332_; 
v_isEmpty_boxed_328_ = lean_unbox(v_isEmpty_325_);
v_before_boxed_329_ = lean_unbox(v_before_326_);
v_after_boxed_330_ = lean_unbox(v_after_327_);
v_res_331_ = l_Lean_Fmt_textFails___lam__0(v_isEmpty_boxed_328_, v_before_boxed_329_, v_after_boxed_330_);
v_r_332_ = lean_box(v_res_331_);
return v_r_332_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_textFails(uint8_t v_isEmpty_333_, uint8_t v_state_334_){
_start:
{
uint8_t v___y_336_; uint8_t v___y_337_; uint8_t v___y_346_; uint8_t v___y_347_; uint8_t v___y_355_; uint8_t v___x_362_; uint8_t v___x_363_; uint8_t v___x_364_; uint8_t v___x_365_; 
v___x_362_ = 2;
v___x_363_ = lean_uint8_land(v_state_334_, v___x_362_);
v___x_364_ = 0;
v___x_365_ = lean_uint8_dec_eq(v___x_363_, v___x_364_);
if (v___x_365_ == 0)
{
uint8_t v___x_366_; 
v___x_366_ = 1;
v___y_355_ = v___x_366_;
goto v___jp_354_;
}
else
{
uint8_t v___x_367_; 
v___x_367_ = 0;
v___y_355_ = v___x_367_;
goto v___jp_354_;
}
v___jp_335_:
{
uint8_t v___x_338_; uint8_t v___x_339_; uint8_t v___x_340_; uint8_t v___x_341_; 
v___x_338_ = 4;
v___x_339_ = lean_uint8_land(v_state_334_, v___x_338_);
v___x_340_ = 0;
v___x_341_ = lean_uint8_dec_eq(v___x_339_, v___x_340_);
if (v___x_341_ == 0)
{
uint8_t v___x_342_; uint8_t v___x_343_; 
v___x_342_ = 1;
v___x_343_ = l_Lean_Fmt_textFails___lam__0(v_isEmpty_333_, v___y_337_, v___x_342_);
return v___x_343_;
}
else
{
uint8_t v___x_344_; 
v___x_344_ = l_Lean_Fmt_textFails___lam__0(v_isEmpty_333_, v___y_337_, v___y_336_);
return v___x_344_;
}
}
v___jp_345_:
{
uint8_t v___x_348_; 
v___x_348_ = l_Lean_Fmt_textFails___lam__0(v_isEmpty_333_, v___y_346_, v___y_347_);
if (v___x_348_ == 0)
{
uint8_t v___x_349_; uint8_t v___x_350_; uint8_t v___x_351_; uint8_t v___x_352_; 
v___x_349_ = 8;
v___x_350_ = lean_uint8_land(v_state_334_, v___x_349_);
v___x_351_ = 0;
v___x_352_ = lean_uint8_dec_eq(v___x_350_, v___x_351_);
if (v___x_352_ == 0)
{
uint8_t v___x_353_; 
v___x_353_ = 1;
v___y_336_ = v___x_348_;
v___y_337_ = v___x_353_;
goto v___jp_335_;
}
else
{
v___y_336_ = v___x_348_;
v___y_337_ = v___x_348_;
goto v___jp_335_;
}
}
else
{
return v___x_348_;
}
}
v___jp_354_:
{
uint8_t v___x_356_; uint8_t v___x_357_; uint8_t v___x_358_; uint8_t v___x_359_; 
v___x_356_ = 1;
v___x_357_ = lean_uint8_land(v_state_334_, v___x_356_);
v___x_358_ = 0;
v___x_359_ = lean_uint8_dec_eq(v___x_357_, v___x_358_);
if (v___x_359_ == 0)
{
uint8_t v___x_360_; 
v___x_360_ = 1;
v___y_346_ = v___y_355_;
v___y_347_ = v___x_360_;
goto v___jp_345_;
}
else
{
uint8_t v___x_361_; 
v___x_361_ = 0;
v___y_346_ = v___y_355_;
v___y_347_ = v___x_361_;
goto v___jp_345_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_textFails___boxed(lean_object* v_isEmpty_368_, lean_object* v_state_369_){
_start:
{
uint8_t v_isEmpty_boxed_370_; uint8_t v_state_boxed_371_; uint8_t v_res_372_; lean_object* v_r_373_; 
v_isEmpty_boxed_370_ = lean_unbox(v_isEmpty_368_);
v_state_boxed_371_ = lean_unbox(v_state_369_);
v_res_372_ = l_Lean_Fmt_textFails(v_isEmpty_boxed_370_, v_state_boxed_371_);
v_r_373_ = lean_box(v_res_372_);
return v_r_373_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet_spec__0(lean_object* v_x_374_, uint16_t v_x_375_){
_start:
{
lean_object* v_zero_376_; uint8_t v_isZero_377_; 
v_zero_376_ = lean_unsigned_to_nat(0u);
v_isZero_377_ = lean_nat_dec_eq(v_x_374_, v_zero_376_);
if (v_isZero_377_ == 1)
{
lean_dec(v_x_374_);
return v_x_375_;
}
else
{
uint8_t v___x_378_; lean_object* v_one_379_; lean_object* v_n_380_; uint8_t v_s_381_; uint8_t v___x_382_; 
v___x_378_ = 1;
v_one_379_ = lean_unsigned_to_nat(1u);
v_n_380_ = lean_nat_sub(v_x_374_, v_one_379_);
lean_dec(v_x_374_);
v_s_381_ = lean_uint8_of_nat(v_n_380_);
v___x_382_ = l_Lean_Fmt_textFails(v___x_378_, v_s_381_);
if (v___x_382_ == 0)
{
v_x_374_ = v_n_380_;
goto _start;
}
else
{
uint16_t v___x_384_; uint16_t v___x_385_; uint16_t v___x_386_; uint16_t v___x_387_; 
v___x_384_ = 1;
v___x_385_ = lean_uint16_of_nat(v_n_380_);
v___x_386_ = lean_uint16_shift_left(v___x_384_, v___x_385_);
v___x_387_ = lean_uint16_lor(v_x_375_, v___x_386_);
v_x_374_ = v_n_380_;
v_x_375_ = v___x_387_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet_spec__0___boxed(lean_object* v_x_389_, lean_object* v_x_390_){
_start:
{
uint16_t v_x_30__boxed_391_; uint16_t v_res_392_; lean_object* v_r_393_; 
v_x_30__boxed_391_ = lean_unbox(v_x_390_);
v_res_392_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet_spec__0(v_x_389_, v_x_30__boxed_391_);
v_r_393_ = lean_box(v_res_392_);
return v_r_393_;
}
}
static uint16_t _init_l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet___closed__0(void){
_start:
{
uint16_t v___x_394_; lean_object* v___x_395_; uint16_t v___x_396_; 
v___x_394_ = 0;
v___x_395_ = lean_unsigned_to_nat(16u);
v___x_396_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet_spec__0(v___x_395_, v___x_394_);
return v___x_396_;
}
}
static uint16_t _init_l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet(void){
_start:
{
uint16_t v___x_397_; 
v___x_397_ = lean_uint16_once(&l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet___closed__0, &l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet___closed__0_once, _init_l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet___closed__0);
return v___x_397_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet_spec__0(lean_object* v_x_398_, uint16_t v_x_399_){
_start:
{
lean_object* v_zero_400_; uint8_t v_isZero_401_; 
v_zero_400_ = lean_unsigned_to_nat(0u);
v_isZero_401_ = lean_nat_dec_eq(v_x_398_, v_zero_400_);
if (v_isZero_401_ == 1)
{
lean_dec(v_x_398_);
return v_x_399_;
}
else
{
lean_object* v_one_402_; lean_object* v_n_403_; uint8_t v_s_404_; uint8_t v___x_405_; 
v_one_402_ = lean_unsigned_to_nat(1u);
v_n_403_ = lean_nat_sub(v_x_398_, v_one_402_);
lean_dec(v_x_398_);
v_s_404_ = lean_uint8_of_nat(v_n_403_);
v___x_405_ = l_Lean_Fmt_textFails(v_isZero_401_, v_s_404_);
if (v___x_405_ == 0)
{
v_x_398_ = v_n_403_;
goto _start;
}
else
{
uint16_t v___x_407_; uint16_t v___x_408_; uint16_t v___x_409_; uint16_t v___x_410_; 
v___x_407_ = 1;
v___x_408_ = lean_uint16_of_nat(v_n_403_);
v___x_409_ = lean_uint16_shift_left(v___x_407_, v___x_408_);
v___x_410_ = lean_uint16_lor(v_x_399_, v___x_409_);
v_x_398_ = v_n_403_;
v_x_399_ = v___x_410_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet_spec__0___boxed(lean_object* v_x_412_, lean_object* v_x_413_){
_start:
{
uint16_t v_x_30__boxed_414_; uint16_t v_res_415_; lean_object* v_r_416_; 
v_x_30__boxed_414_ = lean_unbox(v_x_413_);
v_res_415_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet_spec__0(v_x_412_, v_x_30__boxed_414_);
v_r_416_ = lean_box(v_res_415_);
return v_r_416_;
}
}
static uint16_t _init_l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet___closed__0(void){
_start:
{
uint16_t v___x_417_; lean_object* v___x_418_; uint16_t v___x_419_; 
v___x_417_ = 0;
v___x_418_ = lean_unsigned_to_nat(16u);
v___x_419_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet_spec__0(v___x_418_, v___x_417_);
return v___x_419_;
}
}
static uint16_t _init_l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet(void){
_start:
{
uint16_t v___x_420_; 
v___x_420_ = lean_uint16_once(&l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet___closed__0, &l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet___closed__0_once, _init_l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet___closed__0);
return v___x_420_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_textFailureSet(uint8_t v_isEmpty_421_){
_start:
{
if (v_isEmpty_421_ == 0)
{
uint16_t v___x_422_; 
v___x_422_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet;
return v___x_422_;
}
else
{
uint16_t v___x_423_; 
v___x_423_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet;
return v___x_423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_textFailureSet___boxed(lean_object* v_isEmpty_424_){
_start:
{
uint8_t v_isEmpty_boxed_425_; uint16_t v_res_426_; lean_object* v_r_427_; 
v_isEmpty_boxed_425_ = lean_unbox(v_isEmpty_424_);
v_res_426_ = l_Lean_Fmt_textFailureSet(v_isEmpty_boxed_425_);
v_r_427_ = lean_box(v_res_426_);
return v_r_427_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTagId___aux__1(void){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = lean_unsigned_to_nat(0u);
return v___x_428_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTagId(void){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = lean_unsigned_to_nat(0u);
return v___x_429_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqTagId___aux__1(lean_object* v_a_430_, lean_object* v_b_431_){
_start:
{
uint8_t v___x_432_; 
v___x_432_ = lean_nat_dec_eq(v_a_430_, v_b_431_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqTagId___aux__1___boxed(lean_object* v_a_433_, lean_object* v_b_434_){
_start:
{
uint8_t v_res_435_; lean_object* v_r_436_; 
v_res_435_ = l_Lean_Fmt_instBEqTagId___aux__1(v_a_433_, v_b_434_);
lean_dec(v_b_434_);
lean_dec(v_a_433_);
v_r_436_ = lean_box(v_res_435_);
return v_r_436_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableTagId___aux__1(lean_object* v_n_439_){
_start:
{
uint64_t v___x_440_; 
v___x_440_ = lean_uint64_of_nat(v_n_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableTagId___aux__1___boxed(lean_object* v_n_441_){
_start:
{
uint64_t v_res_442_; lean_object* v_r_443_; 
v_res_442_ = l_Lean_Fmt_instHashableTagId___aux__1(v_n_441_);
lean_dec(v_n_441_);
v_r_443_ = lean_box_uint64(v_res_442_);
return v_r_443_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instOrdTagId___aux__1(lean_object* v_x_446_, lean_object* v_y_447_){
_start:
{
uint8_t v___x_448_; 
v___x_448_ = lean_nat_dec_lt(v_x_446_, v_y_447_);
if (v___x_448_ == 0)
{
uint8_t v___x_449_; 
v___x_449_ = lean_nat_dec_eq(v_x_446_, v_y_447_);
if (v___x_449_ == 0)
{
uint8_t v___x_450_; 
v___x_450_ = 2;
return v___x_450_;
}
else
{
uint8_t v___x_451_; 
v___x_451_ = 1;
return v___x_451_;
}
}
else
{
uint8_t v___x_452_; 
v___x_452_ = 0;
return v___x_452_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instOrdTagId___aux__1___boxed(lean_object* v_x_453_, lean_object* v_y_454_){
_start:
{
uint8_t v_res_455_; lean_object* v_r_456_; 
v_res_455_ = l_Lean_Fmt_instOrdTagId___aux__1(v_x_453_, v_y_454_);
lean_dec(v_y_454_);
lean_dec(v_x_453_);
v_r_456_ = lean_box(v_res_455_);
return v_r_456_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instOrdTagId___lam__0(lean_object* v___y_457_, lean_object* v___y_458_){
_start:
{
uint8_t v___x_459_; 
v___x_459_ = lean_nat_dec_lt(v___y_457_, v___y_458_);
if (v___x_459_ == 0)
{
uint8_t v___x_460_; 
v___x_460_ = lean_nat_dec_eq(v___y_457_, v___y_458_);
if (v___x_460_ == 0)
{
uint8_t v___x_461_; 
v___x_461_ = 2;
return v___x_461_;
}
else
{
uint8_t v___x_462_; 
v___x_462_ = 1;
return v___x_462_;
}
}
else
{
uint8_t v___x_463_; 
v___x_463_ = 0;
return v___x_463_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instOrdTagId___lam__0___boxed(lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
uint8_t v_res_466_; lean_object* v_r_467_; 
v_res_466_ = l_Lean_Fmt_instOrdTagId___lam__0(v___y_464_, v___y_465_);
lean_dec(v___y_465_);
lean_dec(v___y_464_);
v_r_467_ = lean_box(v_res_466_);
return v_r_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___aux__1___redArg(lean_object* v_n_470_){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = l_Nat_reprFast(v_n_470_);
v___x_472_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___aux__1___redArg___boxed(lean_object* v_n_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l_Lean_Fmt_instReprTagId___aux__1___redArg(v_n_473_);
lean_dec(v_n_473_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___aux__1(lean_object* v_n_475_, lean_object* v_x_476_){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = l_Nat_reprFast(v_n_475_);
v___x_478_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_478_, 0, v___x_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___aux__1___boxed(lean_object* v_n_479_, lean_object* v_x_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l_Lean_Fmt_instReprTagId___aux__1(v_n_479_, v_x_480_);
lean_dec(v_x_480_);
lean_dec(v_n_479_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___lam__0(lean_object* v___y_482_, lean_object* v___y_483_){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_484_ = l_Nat_reprFast(v___y_482_);
v___x_485_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_485_, 0, v___x_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprTagId___lam__0___boxed(lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_Lean_Fmt_instReprTagId___lam__0(v___y_486_, v___y_487_);
lean_dec(v___y_487_);
lean_dec(v___y_486_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instToStringTagId___aux__1(lean_object* v_n_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Nat_reprFast(v_n_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instToStringTagId___aux__1___boxed(lean_object* v_n_493_){
_start:
{
lean_object* v_res_494_; 
v_res_494_ = l_Lean_Fmt_instToStringTagId___aux__1(v_n_493_);
lean_dec(v_n_493_);
return v_res_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHAddTagIdNat___aux__1(lean_object* v_a_497_, lean_object* v_b_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = lean_nat_add(v_a_497_, v_b_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHAddTagIdNat___aux__1___boxed(lean_object* v_a_500_, lean_object* v_b_501_){
_start:
{
lean_object* v_res_502_; 
v_res_502_ = l_Lean_Fmt_instHAddTagIdNat___aux__1(v_a_500_, v_b_501_);
lean_dec(v_b_501_);
lean_dec(v_a_500_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorIdx___impl(uint8_t v_x_505_){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_box(v_x_505_);
v___x_507_ = lean_obj_tag_nat(v___x_506_);
lean_dec(v___x_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorIdx___impl___boxed(lean_object* v_x_508_){
_start:
{
uint8_t v_x_4__boxed_509_; lean_object* v_res_510_; 
v_x_4__boxed_509_ = lean_unbox(v_x_508_);
v_res_510_ = l_Lean_Fmt_Doc_AlwaysEmptiness_ctorIdx___impl(v_x_4__boxed_509_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim___redArg(lean_object* v_k_511_){
_start:
{
lean_inc(v_k_511_);
return v_k_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim___redArg___boxed(lean_object* v_k_512_){
_start:
{
lean_object* v_res_513_; 
v_res_513_ = l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim___redArg(v_k_512_);
lean_dec(v_k_512_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim(lean_object* v_motive_514_, lean_object* v_ctorIdx_515_, uint8_t v_t_516_, lean_object* v_h_517_, lean_object* v_k_518_){
_start:
{
lean_inc(v_k_518_);
return v_k_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim___boxed(lean_object* v_motive_519_, lean_object* v_ctorIdx_520_, lean_object* v_t_521_, lean_object* v_h_522_, lean_object* v_k_523_){
_start:
{
uint8_t v_t_boxed_524_; lean_object* v_res_525_; 
v_t_boxed_524_ = lean_unbox(v_t_521_);
v_res_525_ = l_Lean_Fmt_Doc_AlwaysEmptiness_ctorElim(v_motive_519_, v_ctorIdx_520_, v_t_boxed_524_, v_h_522_, v_k_523_);
lean_dec(v_k_523_);
lean_dec(v_ctorIdx_520_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim___redArg(lean_object* v_alwaysEmpty_526_){
_start:
{
lean_inc(v_alwaysEmpty_526_);
return v_alwaysEmpty_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim___redArg___boxed(lean_object* v_alwaysEmpty_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim___redArg(v_alwaysEmpty_527_);
lean_dec(v_alwaysEmpty_527_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim(lean_object* v_motive_529_, uint8_t v_t_530_, lean_object* v_h_531_, lean_object* v_alwaysEmpty_532_){
_start:
{
lean_inc(v_alwaysEmpty_532_);
return v_alwaysEmpty_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim___boxed(lean_object* v_motive_533_, lean_object* v_t_534_, lean_object* v_h_535_, lean_object* v_alwaysEmpty_536_){
_start:
{
uint8_t v_t_boxed_537_; lean_object* v_res_538_; 
v_t_boxed_537_ = lean_unbox(v_t_534_);
v_res_538_ = l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmpty_elim(v_motive_533_, v_t_boxed_537_, v_h_535_, v_alwaysEmpty_536_);
lean_dec(v_alwaysEmpty_536_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim___redArg(lean_object* v_alwaysEmptyIfFlattened_539_){
_start:
{
lean_inc(v_alwaysEmptyIfFlattened_539_);
return v_alwaysEmptyIfFlattened_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim___redArg___boxed(lean_object* v_alwaysEmptyIfFlattened_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim___redArg(v_alwaysEmptyIfFlattened_540_);
lean_dec(v_alwaysEmptyIfFlattened_540_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim(lean_object* v_motive_542_, uint8_t v_t_543_, lean_object* v_h_544_, lean_object* v_alwaysEmptyIfFlattened_545_){
_start:
{
lean_inc(v_alwaysEmptyIfFlattened_545_);
return v_alwaysEmptyIfFlattened_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim___boxed(lean_object* v_motive_546_, lean_object* v_t_547_, lean_object* v_h_548_, lean_object* v_alwaysEmptyIfFlattened_549_){
_start:
{
uint8_t v_t_boxed_550_; lean_object* v_res_551_; 
v_t_boxed_550_ = lean_unbox(v_t_547_);
v_res_551_ = l_Lean_Fmt_Doc_AlwaysEmptiness_alwaysEmptyIfFlattened_elim(v_motive_546_, v_t_boxed_550_, v_h_548_, v_alwaysEmptyIfFlattened_549_);
lean_dec(v_alwaysEmptyIfFlattened_549_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim___redArg(lean_object* v_sometimesNonEmpty_552_){
_start:
{
lean_inc(v_sometimesNonEmpty_552_);
return v_sometimesNonEmpty_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim___redArg___boxed(lean_object* v_sometimesNonEmpty_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim___redArg(v_sometimesNonEmpty_553_);
lean_dec(v_sometimesNonEmpty_553_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim(lean_object* v_motive_555_, uint8_t v_t_556_, lean_object* v_h_557_, lean_object* v_sometimesNonEmpty_558_){
_start:
{
lean_inc(v_sometimesNonEmpty_558_);
return v_sometimesNonEmpty_558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim___boxed(lean_object* v_motive_559_, lean_object* v_t_560_, lean_object* v_h_561_, lean_object* v_sometimesNonEmpty_562_){
_start:
{
uint8_t v_t_boxed_563_; lean_object* v_res_564_; 
v_t_boxed_563_ = lean_unbox(v_t_560_);
v_res_564_ = l_Lean_Fmt_Doc_AlwaysEmptiness_sometimesNonEmpty_elim(v_motive_559_, v_t_boxed_563_, v_h_561_, v_sometimesNonEmpty_562_);
lean_dec(v_sometimesNonEmpty_562_);
return v_res_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_max___lam__0(uint8_t v_x_565_){
_start:
{
switch(v_x_565_)
{
case 0:
{
lean_object* v___x_566_; 
v___x_566_ = lean_unsigned_to_nat(0u);
return v___x_566_;
}
case 1:
{
lean_object* v___x_567_; 
v___x_567_ = lean_unsigned_to_nat(1u);
return v___x_567_;
}
default: 
{
lean_object* v___x_568_; 
v___x_568_ = lean_unsigned_to_nat(2u);
return v___x_568_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_max___lam__0___boxed(lean_object* v_x_569_){
_start:
{
uint8_t v_x_68__boxed_570_; lean_object* v_res_571_; 
v_x_68__boxed_570_ = lean_unbox(v_x_569_);
v_res_571_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max___lam__0(v_x_68__boxed_570_);
return v_res_571_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_AlwaysEmptiness_max(uint8_t v_e1_572_, uint8_t v_e2_573_){
_start:
{
lean_object* v___x_574_; lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_574_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max___lam__0(v_e2_573_);
v___x_575_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max___lam__0(v_e1_572_);
v___x_576_ = lean_nat_dec_le(v___x_574_, v___x_575_);
lean_dec(v___x_575_);
lean_dec(v___x_574_);
if (v___x_576_ == 0)
{
return v_e2_573_;
}
else
{
return v_e1_572_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysEmptiness_max___boxed(lean_object* v_e1_577_, lean_object* v_e2_578_){
_start:
{
uint8_t v_e1_boxed_579_; uint8_t v_e2_boxed_580_; uint8_t v_res_581_; lean_object* v_r_582_; 
v_e1_boxed_579_ = lean_unbox(v_e1_577_);
v_e2_boxed_580_ = lean_unbox(v_e2_578_);
v_res_581_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max(v_e1_boxed_579_, v_e2_boxed_580_);
v_r_582_ = lean_box(v_res_581_);
return v_r_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorIdx___impl(uint8_t v_x_583_){
_start:
{
lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_584_ = lean_box(v_x_583_);
v___x_585_ = lean_obj_tag_nat(v___x_584_);
lean_dec(v___x_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorIdx___impl___boxed(lean_object* v_x_586_){
_start:
{
uint8_t v_x_4__boxed_587_; lean_object* v_res_588_; 
v_x_4__boxed_587_ = lean_unbox(v_x_586_);
v_res_588_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorIdx___impl(v_x_4__boxed_587_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim___redArg(lean_object* v_k_589_){
_start:
{
lean_inc(v_k_589_);
return v_k_589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim___redArg___boxed(lean_object* v_k_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim___redArg(v_k_590_);
lean_dec(v_k_590_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim(lean_object* v_motive_592_, lean_object* v_ctorIdx_593_, uint8_t v_t_594_, lean_object* v_h_595_, lean_object* v_k_596_){
_start:
{
lean_inc(v_k_596_);
return v_k_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim___boxed(lean_object* v_motive_597_, lean_object* v_ctorIdx_598_, lean_object* v_t_599_, lean_object* v_h_600_, lean_object* v_k_601_){
_start:
{
uint8_t v_t_boxed_602_; lean_object* v_res_603_; 
v_t_boxed_602_ = lean_unbox(v_t_599_);
v_res_603_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_ctorElim(v_motive_597_, v_ctorIdx_598_, v_t_boxed_602_, v_h_600_, v_k_601_);
lean_dec(v_k_601_);
lean_dec(v_ctorIdx_598_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim___redArg(lean_object* v_alwaysNonEmpty_604_){
_start:
{
lean_inc(v_alwaysNonEmpty_604_);
return v_alwaysNonEmpty_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim___redArg___boxed(lean_object* v_alwaysNonEmpty_605_){
_start:
{
lean_object* v_res_606_; 
v_res_606_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim___redArg(v_alwaysNonEmpty_605_);
lean_dec(v_alwaysNonEmpty_605_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim(lean_object* v_motive_607_, uint8_t v_t_608_, lean_object* v_h_609_, lean_object* v_alwaysNonEmpty_610_){
_start:
{
lean_inc(v_alwaysNonEmpty_610_);
return v_alwaysNonEmpty_610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim___boxed(lean_object* v_motive_611_, lean_object* v_t_612_, lean_object* v_h_613_, lean_object* v_alwaysNonEmpty_614_){
_start:
{
uint8_t v_t_boxed_615_; lean_object* v_res_616_; 
v_t_boxed_615_ = lean_unbox(v_t_612_);
v_res_616_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_alwaysNonEmpty_elim(v_motive_611_, v_t_boxed_615_, v_h_613_, v_alwaysNonEmpty_614_);
lean_dec(v_alwaysNonEmpty_614_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim___redArg(lean_object* v_sometimesEmpty_617_){
_start:
{
lean_inc(v_sometimesEmpty_617_);
return v_sometimesEmpty_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim___redArg___boxed(lean_object* v_sometimesEmpty_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim___redArg(v_sometimesEmpty_618_);
lean_dec(v_sometimesEmpty_618_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim(lean_object* v_motive_620_, uint8_t v_t_621_, lean_object* v_h_622_, lean_object* v_sometimesEmpty_623_){
_start:
{
lean_inc(v_sometimesEmpty_623_);
return v_sometimesEmpty_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim___boxed(lean_object* v_motive_624_, lean_object* v_t_625_, lean_object* v_h_626_, lean_object* v_sometimesEmpty_627_){
_start:
{
uint8_t v_t_boxed_628_; lean_object* v_res_629_; 
v_t_boxed_628_ = lean_unbox(v_t_625_);
v_res_629_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_sometimesEmpty_elim(v_motive_624_, v_t_boxed_628_, v_h_626_, v_sometimesEmpty_627_);
lean_dec(v_sometimesEmpty_627_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___lam__0(uint8_t v_x_630_){
_start:
{
if (v_x_630_ == 0)
{
lean_object* v___x_631_; 
v___x_631_ = lean_unsigned_to_nat(0u);
return v___x_631_;
}
else
{
lean_object* v___x_632_; 
v___x_632_ = lean_unsigned_to_nat(1u);
return v___x_632_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___lam__0___boxed(lean_object* v_x_633_){
_start:
{
uint8_t v_x_50__boxed_634_; lean_object* v_res_635_; 
v_x_50__boxed_634_ = lean_unbox(v_x_633_);
v_res_635_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___lam__0(v_x_50__boxed_634_);
return v_res_635_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(uint8_t v_e1_636_, uint8_t v_e2_637_){
_start:
{
lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v___x_640_; 
v___x_638_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___lam__0(v_e2_637_);
v___x_639_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___lam__0(v_e1_636_);
v___x_640_ = lean_nat_dec_le(v___x_638_, v___x_639_);
lean_dec(v___x_639_);
lean_dec(v___x_638_);
if (v___x_640_ == 0)
{
return v_e2_637_;
}
else
{
return v_e1_636_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_AlwaysNonEmptiness_max___boxed(lean_object* v_e1_641_, lean_object* v_e2_642_){
_start:
{
uint8_t v_e1_boxed_643_; uint8_t v_e2_boxed_644_; uint8_t v_res_645_; lean_object* v_r_646_; 
v_e1_boxed_643_ = lean_unbox(v_e1_641_);
v_e2_boxed_644_ = lean_unbox(v_e2_642_);
v_res_645_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(v_e1_boxed_643_, v_e2_boxed_644_);
v_r_646_ = lean_box(v_res_645_);
return v_r_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorIdx___impl(uint8_t v_x_647_){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_648_ = lean_box(v_x_647_);
v___x_649_ = lean_obj_tag_nat(v___x_648_);
lean_dec(v___x_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorIdx___impl___boxed(lean_object* v_x_650_){
_start:
{
uint8_t v_x_4__boxed_651_; lean_object* v_res_652_; 
v_x_4__boxed_651_ = lean_unbox(v_x_650_);
v_res_652_ = l_Lean_Fmt_Doc_Atomicness_ctorIdx___impl(v_x_4__boxed_651_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorElim___redArg(lean_object* v_k_653_){
_start:
{
lean_inc(v_k_653_);
return v_k_653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorElim___redArg___boxed(lean_object* v_k_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = l_Lean_Fmt_Doc_Atomicness_ctorElim___redArg(v_k_654_);
lean_dec(v_k_654_);
return v_res_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorElim(lean_object* v_motive_656_, lean_object* v_ctorIdx_657_, uint8_t v_t_658_, lean_object* v_h_659_, lean_object* v_k_660_){
_start:
{
lean_inc(v_k_660_);
return v_k_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_ctorElim___boxed(lean_object* v_motive_661_, lean_object* v_ctorIdx_662_, lean_object* v_t_663_, lean_object* v_h_664_, lean_object* v_k_665_){
_start:
{
uint8_t v_t_boxed_666_; lean_object* v_res_667_; 
v_t_boxed_666_ = lean_unbox(v_t_663_);
v_res_667_ = l_Lean_Fmt_Doc_Atomicness_ctorElim(v_motive_661_, v_ctorIdx_662_, v_t_boxed_666_, v_h_664_, v_k_665_);
lean_dec(v_k_665_);
lean_dec(v_ctorIdx_662_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomic_elim___redArg(lean_object* v_atomic_668_){
_start:
{
lean_inc(v_atomic_668_);
return v_atomic_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomic_elim___redArg___boxed(lean_object* v_atomic_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l_Lean_Fmt_Doc_Atomicness_atomic_elim___redArg(v_atomic_669_);
lean_dec(v_atomic_669_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomic_elim(lean_object* v_motive_671_, uint8_t v_t_672_, lean_object* v_h_673_, lean_object* v_atomic_674_){
_start:
{
lean_inc(v_atomic_674_);
return v_atomic_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomic_elim___boxed(lean_object* v_motive_675_, lean_object* v_t_676_, lean_object* v_h_677_, lean_object* v_atomic_678_){
_start:
{
uint8_t v_t_boxed_679_; lean_object* v_res_680_; 
v_t_boxed_679_ = lean_unbox(v_t_676_);
v_res_680_ = l_Lean_Fmt_Doc_Atomicness_atomic_elim(v_motive_675_, v_t_boxed_679_, v_h_677_, v_atomic_678_);
lean_dec(v_atomic_678_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim___redArg(lean_object* v_atomicIfFlattened_681_){
_start:
{
lean_inc(v_atomicIfFlattened_681_);
return v_atomicIfFlattened_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim___redArg___boxed(lean_object* v_atomicIfFlattened_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim___redArg(v_atomicIfFlattened_682_);
lean_dec(v_atomicIfFlattened_682_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim(lean_object* v_motive_684_, uint8_t v_t_685_, lean_object* v_h_686_, lean_object* v_atomicIfFlattened_687_){
_start:
{
lean_inc(v_atomicIfFlattened_687_);
return v_atomicIfFlattened_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim___boxed(lean_object* v_motive_688_, lean_object* v_t_689_, lean_object* v_h_690_, lean_object* v_atomicIfFlattened_691_){
_start:
{
uint8_t v_t_boxed_692_; lean_object* v_res_693_; 
v_t_boxed_692_ = lean_unbox(v_t_689_);
v_res_693_ = l_Lean_Fmt_Doc_Atomicness_atomicIfFlattened_elim(v_motive_688_, v_t_boxed_692_, v_h_690_, v_atomicIfFlattened_691_);
lean_dec(v_atomicIfFlattened_691_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim___redArg(lean_object* v_compoundAtomic_694_){
_start:
{
lean_inc(v_compoundAtomic_694_);
return v_compoundAtomic_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim___redArg___boxed(lean_object* v_compoundAtomic_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim___redArg(v_compoundAtomic_695_);
lean_dec(v_compoundAtomic_695_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim(lean_object* v_motive_697_, uint8_t v_t_698_, lean_object* v_h_699_, lean_object* v_compoundAtomic_700_){
_start:
{
lean_inc(v_compoundAtomic_700_);
return v_compoundAtomic_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim___boxed(lean_object* v_motive_701_, lean_object* v_t_702_, lean_object* v_h_703_, lean_object* v_compoundAtomic_704_){
_start:
{
uint8_t v_t_boxed_705_; lean_object* v_res_706_; 
v_t_boxed_705_ = lean_unbox(v_t_702_);
v_res_706_ = l_Lean_Fmt_Doc_Atomicness_compoundAtomic_elim(v_motive_701_, v_t_boxed_705_, v_h_703_, v_compoundAtomic_704_);
lean_dec(v_compoundAtomic_704_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim___redArg(lean_object* v_compoundAtomicIfFlattened_707_){
_start:
{
lean_inc(v_compoundAtomicIfFlattened_707_);
return v_compoundAtomicIfFlattened_707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim___redArg___boxed(lean_object* v_compoundAtomicIfFlattened_708_){
_start:
{
lean_object* v_res_709_; 
v_res_709_ = l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim___redArg(v_compoundAtomicIfFlattened_708_);
lean_dec(v_compoundAtomicIfFlattened_708_);
return v_res_709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim(lean_object* v_motive_710_, uint8_t v_t_711_, lean_object* v_h_712_, lean_object* v_compoundAtomicIfFlattened_713_){
_start:
{
lean_inc(v_compoundAtomicIfFlattened_713_);
return v_compoundAtomicIfFlattened_713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim___boxed(lean_object* v_motive_714_, lean_object* v_t_715_, lean_object* v_h_716_, lean_object* v_compoundAtomicIfFlattened_717_){
_start:
{
uint8_t v_t_boxed_718_; lean_object* v_res_719_; 
v_t_boxed_718_ = lean_unbox(v_t_715_);
v_res_719_ = l_Lean_Fmt_Doc_Atomicness_compoundAtomicIfFlattened_elim(v_motive_714_, v_t_boxed_718_, v_h_716_, v_compoundAtomicIfFlattened_717_);
lean_dec(v_compoundAtomicIfFlattened_717_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim___redArg(lean_object* v_nonAtomic_720_){
_start:
{
lean_inc(v_nonAtomic_720_);
return v_nonAtomic_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim___redArg___boxed(lean_object* v_nonAtomic_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim___redArg(v_nonAtomic_721_);
lean_dec(v_nonAtomic_721_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim(lean_object* v_motive_723_, uint8_t v_t_724_, lean_object* v_h_725_, lean_object* v_nonAtomic_726_){
_start:
{
lean_inc(v_nonAtomic_726_);
return v_nonAtomic_726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim___boxed(lean_object* v_motive_727_, lean_object* v_t_728_, lean_object* v_h_729_, lean_object* v_nonAtomic_730_){
_start:
{
uint8_t v_t_boxed_731_; lean_object* v_res_732_; 
v_t_boxed_731_ = lean_unbox(v_t_728_);
v_res_732_ = l_Lean_Fmt_Doc_Atomicness_nonAtomic_elim(v_motive_727_, v_t_boxed_731_, v_h_729_, v_nonAtomic_730_);
lean_dec(v_nonAtomic_730_);
return v_res_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_max___lam__0(uint8_t v_x_733_){
_start:
{
switch(v_x_733_)
{
case 0:
{
lean_object* v___x_734_; 
v___x_734_ = lean_unsigned_to_nat(0u);
return v___x_734_;
}
case 1:
{
lean_object* v___x_735_; 
v___x_735_ = lean_unsigned_to_nat(1u);
return v___x_735_;
}
case 2:
{
lean_object* v___x_736_; 
v___x_736_ = lean_unsigned_to_nat(2u);
return v___x_736_;
}
case 3:
{
lean_object* v___x_737_; 
v___x_737_ = lean_unsigned_to_nat(3u);
return v___x_737_;
}
default: 
{
lean_object* v___x_738_; 
v___x_738_ = lean_unsigned_to_nat(4u);
return v___x_738_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_max___lam__0___boxed(lean_object* v_x_739_){
_start:
{
uint8_t v_x_104__boxed_740_; lean_object* v_res_741_; 
v_x_104__boxed_740_ = lean_unbox(v_x_739_);
v_res_741_ = l_Lean_Fmt_Doc_Atomicness_max___lam__0(v_x_104__boxed_740_);
return v_res_741_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_Atomicness_max(uint8_t v_e1_742_, uint8_t v_e2_743_){
_start:
{
lean_object* v___x_744_; lean_object* v___x_745_; uint8_t v___x_746_; 
v___x_744_ = l_Lean_Fmt_Doc_Atomicness_max___lam__0(v_e2_743_);
v___x_745_ = l_Lean_Fmt_Doc_Atomicness_max___lam__0(v_e1_742_);
v___x_746_ = lean_nat_dec_le(v___x_744_, v___x_745_);
lean_dec(v___x_745_);
lean_dec(v___x_744_);
if (v___x_746_ == 0)
{
return v_e2_743_;
}
else
{
return v_e1_742_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_Atomicness_max___boxed(lean_object* v_e1_747_, lean_object* v_e2_748_){
_start:
{
uint8_t v_e1_boxed_749_; uint8_t v_e2_boxed_750_; uint8_t v_res_751_; lean_object* v_r_752_; 
v_e1_boxed_749_ = lean_unbox(v_e1_747_);
v_e2_boxed_750_ = lean_unbox(v_e2_748_);
v_res_751_ = l_Lean_Fmt_Doc_Atomicness_max(v_e1_boxed_749_, v_e2_boxed_750_);
v_r_752_ = lean_box(v_res_751_);
return v_r_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprAssertion___lam__0(lean_object* v_x_756_, lean_object* v_x_757_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = ((lean_object*)(l_Lean_Fmt_instReprAssertion___lam__0___closed__1));
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprAssertion___lam__0___boxed(lean_object* v_x_759_, lean_object* v_x_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Lean_Fmt_instReprAssertion___lam__0(v_x_759_, v_x_760_);
lean_dec(v_x_760_);
lean_dec_ref(v_x_759_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorIdx___impl___redArg(lean_object* v_x_764_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = lean_obj_tag_nat(v_x_764_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorIdx___impl___redArg___boxed(lean_object* v_x_766_){
_start:
{
lean_object* v_res_767_; 
v_res_767_ = l_Lean_Fmt_Doc_ctorIdx___impl___redArg(v_x_766_);
lean_dec(v_x_766_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorIdx___impl(lean_object* v_00_u03c4_768_, lean_object* v_x_769_){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = lean_obj_tag_nat(v_x_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorIdx___impl___boxed(lean_object* v_00_u03c4_771_, lean_object* v_x_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_Lean_Fmt_Doc_ctorIdx___impl(v_00_u03c4_771_, v_x_772_);
lean_dec(v_x_772_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorElim___redArg(lean_object* v_t_774_, lean_object* v_k_775_){
_start:
{
switch(lean_obj_tag(v_t_774_))
{
case 0:
{
return v_k_775_;
}
case 1:
{
lean_object* v_f_776_; lean_object* v___x_777_; 
v_f_776_ = lean_ctor_get(v_t_774_, 0);
lean_inc_ref(v_f_776_);
lean_dec_ref_known(v_t_774_, 1);
v___x_777_ = lean_apply_1(v_k_775_, v_f_776_);
return v___x_777_;
}
case 2:
{
lean_object* v_s_778_; lean_object* v___x_779_; 
v_s_778_ = lean_ctor_get(v_t_774_, 0);
lean_inc_ref(v_s_778_);
lean_dec_ref_known(v_t_774_, 1);
v___x_779_ = lean_apply_1(v_k_775_, v_s_778_);
return v___x_779_;
}
case 3:
{
lean_object* v_id_780_; lean_object* v_d_781_; lean_object* v___x_782_; 
v_id_780_ = lean_ctor_get(v_t_774_, 0);
lean_inc(v_id_780_);
v_d_781_ = lean_ctor_get(v_t_774_, 1);
lean_inc(v_d_781_);
lean_dec_ref_known(v_t_774_, 2);
v___x_782_ = lean_apply_2(v_k_775_, v_id_780_, v_d_781_);
return v___x_782_;
}
case 6:
{
lean_object* v_n_783_; uint8_t v_isCumulative_784_; lean_object* v_d_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v_n_783_ = lean_ctor_get(v_t_774_, 0);
lean_inc(v_n_783_);
v_isCumulative_784_ = lean_ctor_get_uint8(v_t_774_, sizeof(void*)*2);
v_d_785_ = lean_ctor_get(v_t_774_, 1);
lean_inc(v_d_785_);
lean_dec_ref_known(v_t_774_, 2);
v___x_786_ = lean_box(v_isCumulative_784_);
v___x_787_ = lean_apply_3(v_k_775_, v_n_783_, v___x_786_, v_d_785_);
return v___x_787_;
}
case 8:
{
uint8_t v_onlyNonCumulative_788_; lean_object* v_d_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v_onlyNonCumulative_788_ = lean_ctor_get_uint8(v_t_774_, sizeof(void*)*1);
v_d_789_ = lean_ctor_get(v_t_774_, 0);
lean_inc(v_d_789_);
lean_dec_ref_known(v_t_774_, 1);
v___x_790_ = lean_box(v_onlyNonCumulative_788_);
v___x_791_ = lean_apply_2(v_k_775_, v___x_790_, v_d_789_);
return v___x_791_;
}
case 12:
{
lean_object* v_p_792_; lean_object* v_d_793_; lean_object* v___x_794_; 
v_p_792_ = lean_ctor_get(v_t_774_, 0);
lean_inc_ref(v_p_792_);
v_d_793_ = lean_ctor_get(v_t_774_, 1);
lean_inc(v_d_793_);
lean_dec_ref_known(v_t_774_, 2);
v___x_794_ = lean_apply_2(v_k_775_, v_p_792_, v_d_793_);
return v___x_794_;
}
case 13:
{
lean_object* v_cost_795_; lean_object* v_d_796_; lean_object* v___x_797_; 
v_cost_795_ = lean_ctor_get(v_t_774_, 0);
lean_inc(v_cost_795_);
v_d_796_ = lean_ctor_get(v_t_774_, 1);
lean_inc(v_d_796_);
lean_dec_ref_known(v_t_774_, 2);
v___x_797_ = lean_apply_2(v_k_775_, v_cost_795_, v_d_796_);
return v___x_797_;
}
case 14:
{
lean_object* v_a_798_; lean_object* v_b_799_; lean_object* v___x_800_; 
v_a_798_ = lean_ctor_get(v_t_774_, 0);
lean_inc(v_a_798_);
v_b_799_ = lean_ctor_get(v_t_774_, 1);
lean_inc(v_b_799_);
lean_dec_ref_known(v_t_774_, 2);
v___x_800_ = lean_apply_2(v_k_775_, v_a_798_, v_b_799_);
return v___x_800_;
}
case 15:
{
lean_object* v_a_801_; lean_object* v_b_802_; lean_object* v___x_803_; 
v_a_801_ = lean_ctor_get(v_t_774_, 0);
lean_inc(v_a_801_);
v_b_802_ = lean_ctor_get(v_t_774_, 1);
lean_inc(v_b_802_);
lean_dec_ref_known(v_t_774_, 2);
v___x_803_ = lean_apply_2(v_k_775_, v_a_801_, v_b_802_);
return v___x_803_;
}
default: 
{
lean_object* v_d_804_; lean_object* v___x_805_; 
v_d_804_ = lean_ctor_get(v_t_774_, 0);
lean_inc(v_d_804_);
lean_dec(v_t_774_);
v___x_805_ = lean_apply_1(v_k_775_, v_d_804_);
return v___x_805_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorElim(lean_object* v_00_u03c4_806_, lean_object* v_motive_807_, lean_object* v_ctorIdx_808_, lean_object* v_t_809_, lean_object* v_h_810_, lean_object* v_k_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_809_, v_k_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_ctorElim___boxed(lean_object* v_00_u03c4_813_, lean_object* v_motive_814_, lean_object* v_ctorIdx_815_, lean_object* v_t_816_, lean_object* v_h_817_, lean_object* v_k_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_Lean_Fmt_Doc_ctorElim(v_00_u03c4_813_, v_motive_814_, v_ctorIdx_815_, v_t_816_, v_h_817_, v_k_818_);
lean_dec(v_ctorIdx_815_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure_elim___redArg(lean_object* v_t_820_, lean_object* v_failure_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_820_, v_failure_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure_elim(lean_object* v_00_u03c4_823_, lean_object* v_motive_824_, lean_object* v_t_825_, lean_object* v_h_826_, lean_object* v_failure_827_){
_start:
{
lean_object* v___x_828_; 
v___x_828_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_825_, v_failure_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline_elim___redArg(lean_object* v_t_829_, lean_object* v_newline_830_){
_start:
{
lean_object* v___x_831_; 
v___x_831_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_829_, v_newline_830_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline_elim(lean_object* v_00_u03c4_832_, lean_object* v_motive_833_, lean_object* v_t_834_, lean_object* v_h_835_, lean_object* v_newline_836_){
_start:
{
lean_object* v___x_837_; 
v___x_837_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_834_, v_newline_836_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text_elim___redArg(lean_object* v_t_838_, lean_object* v_text_839_){
_start:
{
lean_object* v___x_840_; 
v___x_840_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_838_, v_text_839_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text_elim(lean_object* v_00_u03c4_841_, lean_object* v_motive_842_, lean_object* v_t_843_, lean_object* v_h_844_, lean_object* v_text_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_843_, v_text_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged_elim___redArg(lean_object* v_t_847_, lean_object* v_tagged_848_){
_start:
{
lean_object* v___x_849_; 
v___x_849_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_847_, v_tagged_848_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged_elim(lean_object* v_00_u03c4_850_, lean_object* v_motive_851_, lean_object* v_t_852_, lean_object* v_h_853_, lean_object* v_tagged_854_){
_start:
{
lean_object* v___x_855_; 
v___x_855_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_852_, v_tagged_854_);
return v___x_855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened_elim___redArg(lean_object* v_t_856_, lean_object* v_flattened_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_856_, v_flattened_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened_elim(lean_object* v_00_u03c4_859_, lean_object* v_motive_860_, lean_object* v_t_861_, lean_object* v_h_862_, lean_object* v_flattened_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_861_, v_flattened_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable_elim___redArg(lean_object* v_t_865_, lean_object* v_unflattenable_866_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_865_, v_unflattenable_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable_elim(lean_object* v_00_u03c4_868_, lean_object* v_motive_869_, lean_object* v_t_870_, lean_object* v_h_871_, lean_object* v_unflattenable_872_){
_start:
{
lean_object* v___x_873_; 
v___x_873_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_870_, v_unflattenable_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented_elim___redArg(lean_object* v_t_874_, lean_object* v_indented_875_){
_start:
{
lean_object* v___x_876_; 
v___x_876_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_874_, v_indented_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented_elim(lean_object* v_00_u03c4_877_, lean_object* v_motive_878_, lean_object* v_t_879_, lean_object* v_h_880_, lean_object* v_indented_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_879_, v_indented_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned_elim___redArg(lean_object* v_t_883_, lean_object* v_aligned_884_){
_start:
{
lean_object* v___x_885_; 
v___x_885_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_883_, v_aligned_884_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned_elim(lean_object* v_00_u03c4_886_, lean_object* v_motive_887_, lean_object* v_t_888_, lean_object* v_h_889_, lean_object* v_aligned_890_){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_888_, v_aligned_890_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented_elim___redArg(lean_object* v_t_892_, lean_object* v_unindented_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_892_, v_unindented_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented_elim(lean_object* v_00_u03c4_895_, lean_object* v_motive_896_, lean_object* v_t_897_, lean_object* v_h_898_, lean_object* v_unindented_899_){
_start:
{
lean_object* v___x_900_; 
v___x_900_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_897_, v_unindented_899_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final_elim___redArg(lean_object* v_t_901_, lean_object* v_final_902_){
_start:
{
lean_object* v___x_903_; 
v___x_903_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_901_, v_final_902_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final_elim(lean_object* v_00_u03c4_904_, lean_object* v_motive_905_, lean_object* v_t_906_, lean_object* v_h_907_, lean_object* v_final_908_){
_start:
{
lean_object* v___x_909_; 
v___x_909_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_906_, v_final_908_);
return v___x_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial_elim___redArg(lean_object* v_t_910_, lean_object* v_initial_911_){
_start:
{
lean_object* v___x_912_; 
v___x_912_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_910_, v_initial_911_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial_elim(lean_object* v_00_u03c4_913_, lean_object* v_motive_914_, lean_object* v_t_915_, lean_object* v_h_916_, lean_object* v_initial_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_915_, v_initial_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free_elim___redArg(lean_object* v_t_919_, lean_object* v_free_920_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_919_, v_free_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free_elim(lean_object* v_00_u03c4_922_, lean_object* v_motive_923_, lean_object* v_t_924_, lean_object* v_h_925_, lean_object* v_free_926_){
_start:
{
lean_object* v___x_927_; 
v___x_927_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_924_, v_free_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded_elim___redArg(lean_object* v_t_928_, lean_object* v_guarded_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_928_, v_guarded_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded_elim(lean_object* v_00_u03c4_931_, lean_object* v_motive_932_, lean_object* v_t_933_, lean_object* v_h_934_, lean_object* v_guarded_935_){
_start:
{
lean_object* v___x_936_; 
v___x_936_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_933_, v_guarded_935_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing_elim___redArg(lean_object* v_t_937_, lean_object* v_costing_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_937_, v_costing_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing_elim(lean_object* v_00_u03c4_940_, lean_object* v_motive_941_, lean_object* v_t_942_, lean_object* v_h_943_, lean_object* v_costing_944_){
_start:
{
lean_object* v___x_945_; 
v___x_945_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_942_, v_costing_944_);
return v___x_945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either_elim___redArg(lean_object* v_t_946_, lean_object* v_either_947_){
_start:
{
lean_object* v___x_948_; 
v___x_948_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_946_, v_either_947_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either_elim(lean_object* v_00_u03c4_949_, lean_object* v_motive_950_, lean_object* v_t_951_, lean_object* v_h_952_, lean_object* v_either_953_){
_start:
{
lean_object* v___x_954_; 
v___x_954_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_951_, v_either_953_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append_elim___redArg(lean_object* v_t_955_, lean_object* v_append_956_){
_start:
{
lean_object* v___x_957_; 
v___x_957_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_955_, v_append_956_);
return v___x_957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append_elim(lean_object* v_00_u03c4_958_, lean_object* v_motive_959_, lean_object* v_t_960_, lean_object* v_h_961_, lean_object* v_append_962_){
_start:
{
lean_object* v___x_963_; 
v___x_963_ = l_Lean_Fmt_Doc_ctorElim___redArg(v_t_960_, v_append_962_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___redArg(lean_object* v_x_964_, lean_object* v_h__1_965_, lean_object* v_h__2_966_, lean_object* v_h__3_967_, lean_object* v_h__4_968_, lean_object* v_h__5_969_, lean_object* v_h__6_970_, lean_object* v_h__7_971_, lean_object* v_h__8_972_, lean_object* v_h__9_973_, lean_object* v_h__10_974_, lean_object* v_h__11_975_, lean_object* v_h__12_976_, lean_object* v_h__13_977_, lean_object* v_h__14_978_, lean_object* v_h__15_979_, lean_object* v_h__16_980_){
_start:
{
switch(lean_obj_tag(v_x_964_))
{
case 0:
{
lean_object* v___x_981_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
v___x_981_ = lean_apply_1(v_h__1_965_, lean_box(0));
return v___x_981_;
}
case 1:
{
lean_object* v_f_982_; lean_object* v___x_983_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__1_965_);
v_f_982_ = lean_ctor_get(v_x_964_, 0);
lean_inc_ref(v_f_982_);
lean_dec_ref_known(v_x_964_, 1);
v___x_983_ = lean_apply_2(v_h__2_966_, lean_box(0), v_f_982_);
return v___x_983_;
}
case 2:
{
lean_object* v_s_984_; lean_object* v___x_985_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_s_984_ = lean_ctor_get(v_x_964_, 0);
lean_inc_ref(v_s_984_);
lean_dec_ref_known(v_x_964_, 1);
v___x_985_ = lean_apply_2(v_h__3_967_, lean_box(0), v_s_984_);
return v___x_985_;
}
case 3:
{
lean_object* v_id_986_; lean_object* v_d_987_; lean_object* v___x_988_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_id_986_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_id_986_);
v_d_987_ = lean_ctor_get(v_x_964_, 1);
lean_inc(v_d_987_);
lean_dec_ref_known(v_x_964_, 2);
v___x_988_ = lean_apply_3(v_h__7_971_, lean_box(0), v_id_986_, v_d_987_);
return v___x_988_;
}
case 4:
{
lean_object* v_d_989_; lean_object* v___x_990_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_d_989_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_d_989_);
lean_dec_ref_known(v_x_964_, 1);
v___x_990_ = lean_apply_2(v_h__4_968_, lean_box(0), v_d_989_);
return v___x_990_;
}
case 5:
{
lean_object* v_d_991_; lean_object* v___x_992_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_d_991_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_d_991_);
lean_dec_ref_known(v_x_964_, 1);
v___x_992_ = lean_apply_2(v_h__5_969_, lean_box(0), v_d_991_);
return v___x_992_;
}
case 6:
{
lean_object* v_n_993_; uint8_t v_isCumulative_994_; lean_object* v_d_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_n_993_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_n_993_);
v_isCumulative_994_ = lean_ctor_get_uint8(v_x_964_, sizeof(void*)*2);
v_d_995_ = lean_ctor_get(v_x_964_, 1);
lean_inc(v_d_995_);
lean_dec_ref_known(v_x_964_, 2);
v___x_996_ = lean_box(v_isCumulative_994_);
v___x_997_ = lean_apply_4(v_h__8_972_, lean_box(0), v_n_993_, v___x_996_, v_d_995_);
return v___x_997_;
}
case 7:
{
lean_object* v_d_998_; lean_object* v___x_999_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_d_998_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_d_998_);
lean_dec_ref_known(v_x_964_, 1);
v___x_999_ = lean_apply_2(v_h__9_973_, lean_box(0), v_d_998_);
return v___x_999_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1000_; lean_object* v_d_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_onlyNonCumulative_1000_ = lean_ctor_get_uint8(v_x_964_, sizeof(void*)*1);
v_d_1001_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_d_1001_);
lean_dec_ref_known(v_x_964_, 1);
v___x_1002_ = lean_box(v_onlyNonCumulative_1000_);
v___x_1003_ = lean_apply_3(v_h__10_974_, lean_box(0), v___x_1002_, v_d_1001_);
return v___x_1003_;
}
case 9:
{
lean_object* v_d_1004_; lean_object* v___x_1005_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_d_1004_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_d_1004_);
lean_dec_ref_known(v_x_964_, 1);
v___x_1005_ = lean_apply_2(v_h__13_977_, lean_box(0), v_d_1004_);
return v___x_1005_;
}
case 10:
{
lean_object* v_d_1006_; lean_object* v___x_1007_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_d_1006_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_d_1006_);
lean_dec_ref_known(v_x_964_, 1);
v___x_1007_ = lean_apply_2(v_h__14_978_, lean_box(0), v_d_1006_);
return v___x_1007_;
}
case 11:
{
lean_object* v_d_1008_; lean_object* v___x_1009_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_d_1008_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_d_1008_);
lean_dec_ref_known(v_x_964_, 1);
v___x_1009_ = lean_apply_2(v_h__11_975_, lean_box(0), v_d_1008_);
return v___x_1009_;
}
case 12:
{
lean_object* v_p_1010_; lean_object* v_d_1011_; lean_object* v___x_1012_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_p_1010_ = lean_ctor_get(v_x_964_, 0);
lean_inc_ref(v_p_1010_);
v_d_1011_ = lean_ctor_get(v_x_964_, 1);
lean_inc(v_d_1011_);
lean_dec_ref_known(v_x_964_, 2);
v___x_1012_ = lean_apply_3(v_h__6_970_, lean_box(0), v_p_1010_, v_d_1011_);
return v___x_1012_;
}
case 13:
{
lean_object* v_cost_1013_; lean_object* v_d_1014_; lean_object* v___x_1015_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_cost_1013_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_cost_1013_);
v_d_1014_ = lean_ctor_get(v_x_964_, 1);
lean_inc(v_d_1014_);
lean_dec_ref_known(v_x_964_, 2);
v___x_1015_ = lean_apply_3(v_h__12_976_, lean_box(0), v_cost_1013_, v_d_1014_);
return v___x_1015_;
}
case 14:
{
lean_object* v_a_1016_; lean_object* v_b_1017_; lean_object* v___x_1018_; 
lean_dec(v_h__16_980_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_a_1016_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_a_1016_);
v_b_1017_ = lean_ctor_get(v_x_964_, 1);
lean_inc(v_b_1017_);
lean_dec_ref_known(v_x_964_, 2);
v___x_1018_ = lean_apply_3(v_h__15_979_, lean_box(0), v_a_1016_, v_b_1017_);
return v___x_1018_;
}
default: 
{
lean_object* v_a_1019_; lean_object* v_b_1020_; lean_object* v___x_1021_; 
lean_dec(v_h__15_979_);
lean_dec(v_h__14_978_);
lean_dec(v_h__13_977_);
lean_dec(v_h__12_976_);
lean_dec(v_h__11_975_);
lean_dec(v_h__10_974_);
lean_dec(v_h__9_973_);
lean_dec(v_h__8_972_);
lean_dec(v_h__7_971_);
lean_dec(v_h__6_970_);
lean_dec(v_h__5_969_);
lean_dec(v_h__4_968_);
lean_dec(v_h__3_967_);
lean_dec(v_h__2_966_);
lean_dec(v_h__1_965_);
v_a_1019_ = lean_ctor_get(v_x_964_, 0);
lean_inc(v_a_1019_);
v_b_1020_ = lean_ctor_get(v_x_964_, 1);
lean_inc(v_b_1020_);
lean_dec_ref_known(v_x_964_, 2);
v___x_1021_ = lean_apply_3(v_h__16_980_, lean_box(0), v_a_1019_, v_b_1020_);
return v___x_1021_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___redArg___boxed(lean_object** _args){
lean_object* v_x_1022_ = _args[0];
lean_object* v_h__1_1023_ = _args[1];
lean_object* v_h__2_1024_ = _args[2];
lean_object* v_h__3_1025_ = _args[3];
lean_object* v_h__4_1026_ = _args[4];
lean_object* v_h__5_1027_ = _args[5];
lean_object* v_h__6_1028_ = _args[6];
lean_object* v_h__7_1029_ = _args[7];
lean_object* v_h__8_1030_ = _args[8];
lean_object* v_h__9_1031_ = _args[9];
lean_object* v_h__10_1032_ = _args[10];
lean_object* v_h__11_1033_ = _args[11];
lean_object* v_h__12_1034_ = _args[12];
lean_object* v_h__13_1035_ = _args[13];
lean_object* v_h__14_1036_ = _args[14];
lean_object* v_h__15_1037_ = _args[15];
lean_object* v_h__16_1038_ = _args[16];
_start:
{
lean_object* v_res_1039_; 
v_res_1039_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___redArg(v_x_1022_, v_h__1_1023_, v_h__2_1024_, v_h__3_1025_, v_h__4_1026_, v_h__5_1027_, v_h__6_1028_, v_h__7_1029_, v_h__8_1030_, v_h__9_1031_, v_h__10_1032_, v_h__11_1033_, v_h__12_1034_, v_h__13_1035_, v_h__14_1036_, v_h__15_1037_, v_h__16_1038_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter(lean_object* v_motive_1040_, lean_object* v_x_1041_, lean_object* v_x_1042_, lean_object* v_h__1_1043_, lean_object* v_h__2_1044_, lean_object* v_h__3_1045_, lean_object* v_h__4_1046_, lean_object* v_h__5_1047_, lean_object* v_h__6_1048_, lean_object* v_h__7_1049_, lean_object* v_h__8_1050_, lean_object* v_h__9_1051_, lean_object* v_h__10_1052_, lean_object* v_h__11_1053_, lean_object* v_h__12_1054_, lean_object* v_h__13_1055_, lean_object* v_h__14_1056_, lean_object* v_h__15_1057_, lean_object* v_h__16_1058_){
_start:
{
switch(lean_obj_tag(v_x_1042_))
{
case 0:
{
lean_object* v___x_1059_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
v___x_1059_ = lean_apply_1(v_h__1_1043_, lean_box(0));
return v___x_1059_;
}
case 1:
{
lean_object* v_f_1060_; lean_object* v___x_1061_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__1_1043_);
v_f_1060_ = lean_ctor_get(v_x_1042_, 0);
lean_inc_ref(v_f_1060_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1061_ = lean_apply_2(v_h__2_1044_, lean_box(0), v_f_1060_);
return v___x_1061_;
}
case 2:
{
lean_object* v_s_1062_; lean_object* v___x_1063_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_s_1062_ = lean_ctor_get(v_x_1042_, 0);
lean_inc_ref(v_s_1062_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1063_ = lean_apply_2(v_h__3_1045_, lean_box(0), v_s_1062_);
return v___x_1063_;
}
case 3:
{
lean_object* v_id_1064_; lean_object* v_d_1065_; lean_object* v___x_1066_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_id_1064_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_id_1064_);
v_d_1065_ = lean_ctor_get(v_x_1042_, 1);
lean_inc(v_d_1065_);
lean_dec_ref_known(v_x_1042_, 2);
v___x_1066_ = lean_apply_3(v_h__7_1049_, lean_box(0), v_id_1064_, v_d_1065_);
return v___x_1066_;
}
case 4:
{
lean_object* v_d_1067_; lean_object* v___x_1068_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_d_1067_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_d_1067_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1068_ = lean_apply_2(v_h__4_1046_, lean_box(0), v_d_1067_);
return v___x_1068_;
}
case 5:
{
lean_object* v_d_1069_; lean_object* v___x_1070_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_d_1069_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_d_1069_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1070_ = lean_apply_2(v_h__5_1047_, lean_box(0), v_d_1069_);
return v___x_1070_;
}
case 6:
{
lean_object* v_n_1071_; uint8_t v_isCumulative_1072_; lean_object* v_d_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_n_1071_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_n_1071_);
v_isCumulative_1072_ = lean_ctor_get_uint8(v_x_1042_, sizeof(void*)*2);
v_d_1073_ = lean_ctor_get(v_x_1042_, 1);
lean_inc(v_d_1073_);
lean_dec_ref_known(v_x_1042_, 2);
v___x_1074_ = lean_box(v_isCumulative_1072_);
v___x_1075_ = lean_apply_4(v_h__8_1050_, lean_box(0), v_n_1071_, v___x_1074_, v_d_1073_);
return v___x_1075_;
}
case 7:
{
lean_object* v_d_1076_; lean_object* v___x_1077_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_d_1076_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_d_1076_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1077_ = lean_apply_2(v_h__9_1051_, lean_box(0), v_d_1076_);
return v___x_1077_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1078_; lean_object* v_d_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_onlyNonCumulative_1078_ = lean_ctor_get_uint8(v_x_1042_, sizeof(void*)*1);
v_d_1079_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_d_1079_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1080_ = lean_box(v_onlyNonCumulative_1078_);
v___x_1081_ = lean_apply_3(v_h__10_1052_, lean_box(0), v___x_1080_, v_d_1079_);
return v___x_1081_;
}
case 9:
{
lean_object* v_d_1082_; lean_object* v___x_1083_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_d_1082_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_d_1082_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1083_ = lean_apply_2(v_h__13_1055_, lean_box(0), v_d_1082_);
return v___x_1083_;
}
case 10:
{
lean_object* v_d_1084_; lean_object* v___x_1085_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_d_1084_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_d_1084_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1085_ = lean_apply_2(v_h__14_1056_, lean_box(0), v_d_1084_);
return v___x_1085_;
}
case 11:
{
lean_object* v_d_1086_; lean_object* v___x_1087_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_d_1086_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_d_1086_);
lean_dec_ref_known(v_x_1042_, 1);
v___x_1087_ = lean_apply_2(v_h__11_1053_, lean_box(0), v_d_1086_);
return v___x_1087_;
}
case 12:
{
lean_object* v_p_1088_; lean_object* v_d_1089_; lean_object* v___x_1090_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_p_1088_ = lean_ctor_get(v_x_1042_, 0);
lean_inc_ref(v_p_1088_);
v_d_1089_ = lean_ctor_get(v_x_1042_, 1);
lean_inc(v_d_1089_);
lean_dec_ref_known(v_x_1042_, 2);
v___x_1090_ = lean_apply_3(v_h__6_1048_, lean_box(0), v_p_1088_, v_d_1089_);
return v___x_1090_;
}
case 13:
{
lean_object* v_cost_1091_; lean_object* v_d_1092_; lean_object* v___x_1093_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_cost_1091_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_cost_1091_);
v_d_1092_ = lean_ctor_get(v_x_1042_, 1);
lean_inc(v_d_1092_);
lean_dec_ref_known(v_x_1042_, 2);
v___x_1093_ = lean_apply_3(v_h__12_1054_, lean_box(0), v_cost_1091_, v_d_1092_);
return v___x_1093_;
}
case 14:
{
lean_object* v_a_1094_; lean_object* v_b_1095_; lean_object* v___x_1096_; 
lean_dec(v_h__16_1058_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_a_1094_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_a_1094_);
v_b_1095_ = lean_ctor_get(v_x_1042_, 1);
lean_inc(v_b_1095_);
lean_dec_ref_known(v_x_1042_, 2);
v___x_1096_ = lean_apply_3(v_h__15_1057_, lean_box(0), v_a_1094_, v_b_1095_);
return v___x_1096_;
}
default: 
{
lean_object* v_a_1097_; lean_object* v_b_1098_; lean_object* v___x_1099_; 
lean_dec(v_h__15_1057_);
lean_dec(v_h__14_1056_);
lean_dec(v_h__13_1055_);
lean_dec(v_h__12_1054_);
lean_dec(v_h__11_1053_);
lean_dec(v_h__10_1052_);
lean_dec(v_h__9_1051_);
lean_dec(v_h__8_1050_);
lean_dec(v_h__7_1049_);
lean_dec(v_h__6_1048_);
lean_dec(v_h__5_1047_);
lean_dec(v_h__4_1046_);
lean_dec(v_h__3_1045_);
lean_dec(v_h__2_1044_);
lean_dec(v_h__1_1043_);
v_a_1097_ = lean_ctor_get(v_x_1042_, 0);
lean_inc(v_a_1097_);
v_b_1098_ = lean_ctor_get(v_x_1042_, 1);
lean_inc(v_b_1098_);
lean_dec_ref_known(v_x_1042_, 2);
v___x_1099_ = lean_apply_3(v_h__16_1058_, lean_box(0), v_a_1097_, v_b_1098_);
return v___x_1099_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___boxed(lean_object** _args){
lean_object* v_motive_1100_ = _args[0];
lean_object* v_x_1101_ = _args[1];
lean_object* v_x_1102_ = _args[2];
lean_object* v_h__1_1103_ = _args[3];
lean_object* v_h__2_1104_ = _args[4];
lean_object* v_h__3_1105_ = _args[5];
lean_object* v_h__4_1106_ = _args[6];
lean_object* v_h__5_1107_ = _args[7];
lean_object* v_h__6_1108_ = _args[8];
lean_object* v_h__7_1109_ = _args[9];
lean_object* v_h__8_1110_ = _args[10];
lean_object* v_h__9_1111_ = _args[11];
lean_object* v_h__10_1112_ = _args[12];
lean_object* v_h__11_1113_ = _args[13];
lean_object* v_h__12_1114_ = _args[14];
lean_object* v_h__13_1115_ = _args[15];
lean_object* v_h__14_1116_ = _args[16];
lean_object* v_h__15_1117_ = _args[17];
lean_object* v_h__16_1118_ = _args[18];
_start:
{
lean_object* v_res_1119_; 
v_res_1119_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter(v_motive_1100_, v_x_1101_, v_x_1102_, v_h__1_1103_, v_h__2_1104_, v_h__3_1105_, v_h__4_1106_, v_h__5_1107_, v_h__6_1108_, v_h__7_1109_, v_h__8_1110_, v_h__9_1111_, v_h__10_1112_, v_h__11_1113_, v_h__12_1114_, v_h__13_1115_, v_h__14_1116_, v_h__15_1117_, v_h__16_1118_);
return v_res_1119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___redArg(lean_object* v_x_1120_, lean_object* v_h__1_1121_, lean_object* v_h__2_1122_, lean_object* v_h__3_1123_, lean_object* v_h__4_1124_, lean_object* v_h__5_1125_, lean_object* v_h__6_1126_, lean_object* v_h__7_1127_, lean_object* v_h__8_1128_, lean_object* v_h__9_1129_, lean_object* v_h__10_1130_, lean_object* v_h__11_1131_, lean_object* v_h__12_1132_, lean_object* v_h__13_1133_, lean_object* v_h__14_1134_, lean_object* v_h__15_1135_, lean_object* v_h__16_1136_){
_start:
{
switch(lean_obj_tag(v_x_1120_))
{
case 0:
{
lean_object* v___x_1137_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
v___x_1137_ = lean_apply_1(v_h__1_1121_, lean_box(0));
return v___x_1137_;
}
case 1:
{
lean_object* v_f_1138_; lean_object* v___x_1139_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__1_1121_);
v_f_1138_ = lean_ctor_get(v_x_1120_, 0);
lean_inc_ref(v_f_1138_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1139_ = lean_apply_2(v_h__2_1122_, lean_box(0), v_f_1138_);
return v___x_1139_;
}
case 2:
{
lean_object* v_s_1140_; lean_object* v___x_1141_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_s_1140_ = lean_ctor_get(v_x_1120_, 0);
lean_inc_ref(v_s_1140_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1141_ = lean_apply_2(v_h__3_1123_, lean_box(0), v_s_1140_);
return v___x_1141_;
}
case 3:
{
lean_object* v_id_1142_; lean_object* v_d_1143_; lean_object* v___x_1144_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_id_1142_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_id_1142_);
v_d_1143_ = lean_ctor_get(v_x_1120_, 1);
lean_inc(v_d_1143_);
lean_dec_ref_known(v_x_1120_, 2);
v___x_1144_ = lean_apply_3(v_h__6_1126_, lean_box(0), v_id_1142_, v_d_1143_);
return v___x_1144_;
}
case 4:
{
lean_object* v_d_1145_; lean_object* v___x_1146_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_d_1145_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_d_1145_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1146_ = lean_apply_2(v_h__4_1124_, lean_box(0), v_d_1145_);
return v___x_1146_;
}
case 5:
{
lean_object* v_d_1147_; lean_object* v___x_1148_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_d_1147_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_d_1147_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1148_ = lean_apply_2(v_h__5_1125_, lean_box(0), v_d_1147_);
return v___x_1148_;
}
case 6:
{
lean_object* v_n_1149_; uint8_t v_isCumulative_1150_; lean_object* v_d_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_n_1149_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_n_1149_);
v_isCumulative_1150_ = lean_ctor_get_uint8(v_x_1120_, sizeof(void*)*2);
v_d_1151_ = lean_ctor_get(v_x_1120_, 1);
lean_inc(v_d_1151_);
lean_dec_ref_known(v_x_1120_, 2);
v___x_1152_ = lean_box(v_isCumulative_1150_);
v___x_1153_ = lean_apply_4(v_h__7_1127_, lean_box(0), v_n_1149_, v___x_1152_, v_d_1151_);
return v___x_1153_;
}
case 7:
{
lean_object* v_d_1154_; lean_object* v___x_1155_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_d_1154_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_d_1154_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1155_ = lean_apply_2(v_h__8_1128_, lean_box(0), v_d_1154_);
return v___x_1155_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1156_; lean_object* v_d_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_onlyNonCumulative_1156_ = lean_ctor_get_uint8(v_x_1120_, sizeof(void*)*1);
v_d_1157_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_d_1157_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1158_ = lean_box(v_onlyNonCumulative_1156_);
v___x_1159_ = lean_apply_3(v_h__9_1129_, lean_box(0), v___x_1158_, v_d_1157_);
return v___x_1159_;
}
case 9:
{
lean_object* v_d_1160_; lean_object* v___x_1161_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_d_1160_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_d_1160_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1161_ = lean_apply_2(v_h__10_1130_, lean_box(0), v_d_1160_);
return v___x_1161_;
}
case 10:
{
lean_object* v_d_1162_; lean_object* v___x_1163_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_d_1162_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_d_1162_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1163_ = lean_apply_2(v_h__11_1131_, lean_box(0), v_d_1162_);
return v___x_1163_;
}
case 11:
{
lean_object* v_d_1164_; lean_object* v___x_1165_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_d_1164_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_d_1164_);
lean_dec_ref_known(v_x_1120_, 1);
v___x_1165_ = lean_apply_2(v_h__12_1132_, lean_box(0), v_d_1164_);
return v___x_1165_;
}
case 12:
{
lean_object* v_p_1166_; lean_object* v_d_1167_; lean_object* v___x_1168_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_p_1166_ = lean_ctor_get(v_x_1120_, 0);
lean_inc_ref(v_p_1166_);
v_d_1167_ = lean_ctor_get(v_x_1120_, 1);
lean_inc(v_d_1167_);
lean_dec_ref_known(v_x_1120_, 2);
v___x_1168_ = lean_apply_3(v_h__13_1133_, lean_box(0), v_p_1166_, v_d_1167_);
return v___x_1168_;
}
case 13:
{
lean_object* v_cost_1169_; lean_object* v_d_1170_; lean_object* v___x_1171_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__15_1135_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_cost_1169_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_cost_1169_);
v_d_1170_ = lean_ctor_get(v_x_1120_, 1);
lean_inc(v_d_1170_);
lean_dec_ref_known(v_x_1120_, 2);
v___x_1171_ = lean_apply_3(v_h__14_1134_, lean_box(0), v_cost_1169_, v_d_1170_);
return v___x_1171_;
}
case 14:
{
lean_object* v_a_1172_; lean_object* v_b_1173_; lean_object* v___x_1174_; 
lean_dec(v_h__16_1136_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_a_1172_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_a_1172_);
v_b_1173_ = lean_ctor_get(v_x_1120_, 1);
lean_inc(v_b_1173_);
lean_dec_ref_known(v_x_1120_, 2);
v___x_1174_ = lean_apply_3(v_h__15_1135_, lean_box(0), v_a_1172_, v_b_1173_);
return v___x_1174_;
}
default: 
{
lean_object* v_a_1175_; lean_object* v_b_1176_; lean_object* v___x_1177_; 
lean_dec(v_h__15_1135_);
lean_dec(v_h__14_1134_);
lean_dec(v_h__13_1133_);
lean_dec(v_h__12_1132_);
lean_dec(v_h__11_1131_);
lean_dec(v_h__10_1130_);
lean_dec(v_h__9_1129_);
lean_dec(v_h__8_1128_);
lean_dec(v_h__7_1127_);
lean_dec(v_h__6_1126_);
lean_dec(v_h__5_1125_);
lean_dec(v_h__4_1124_);
lean_dec(v_h__3_1123_);
lean_dec(v_h__2_1122_);
lean_dec(v_h__1_1121_);
v_a_1175_ = lean_ctor_get(v_x_1120_, 0);
lean_inc(v_a_1175_);
v_b_1176_ = lean_ctor_get(v_x_1120_, 1);
lean_inc(v_b_1176_);
lean_dec_ref_known(v_x_1120_, 2);
v___x_1177_ = lean_apply_3(v_h__16_1136_, lean_box(0), v_a_1175_, v_b_1176_);
return v___x_1177_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___redArg___boxed(lean_object** _args){
lean_object* v_x_1178_ = _args[0];
lean_object* v_h__1_1179_ = _args[1];
lean_object* v_h__2_1180_ = _args[2];
lean_object* v_h__3_1181_ = _args[3];
lean_object* v_h__4_1182_ = _args[4];
lean_object* v_h__5_1183_ = _args[5];
lean_object* v_h__6_1184_ = _args[6];
lean_object* v_h__7_1185_ = _args[7];
lean_object* v_h__8_1186_ = _args[8];
lean_object* v_h__9_1187_ = _args[9];
lean_object* v_h__10_1188_ = _args[10];
lean_object* v_h__11_1189_ = _args[11];
lean_object* v_h__12_1190_ = _args[12];
lean_object* v_h__13_1191_ = _args[13];
lean_object* v_h__14_1192_ = _args[14];
lean_object* v_h__15_1193_ = _args[15];
lean_object* v_h__16_1194_ = _args[16];
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___redArg(v_x_1178_, v_h__1_1179_, v_h__2_1180_, v_h__3_1181_, v_h__4_1182_, v_h__5_1183_, v_h__6_1184_, v_h__7_1185_, v_h__8_1186_, v_h__9_1187_, v_h__10_1188_, v_h__11_1189_, v_h__12_1190_, v_h__13_1191_, v_h__14_1192_, v_h__15_1193_, v_h__16_1194_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter(lean_object* v_motive_1196_, lean_object* v_x_1197_, lean_object* v_x_1198_, lean_object* v_h__1_1199_, lean_object* v_h__2_1200_, lean_object* v_h__3_1201_, lean_object* v_h__4_1202_, lean_object* v_h__5_1203_, lean_object* v_h__6_1204_, lean_object* v_h__7_1205_, lean_object* v_h__8_1206_, lean_object* v_h__9_1207_, lean_object* v_h__10_1208_, lean_object* v_h__11_1209_, lean_object* v_h__12_1210_, lean_object* v_h__13_1211_, lean_object* v_h__14_1212_, lean_object* v_h__15_1213_, lean_object* v_h__16_1214_){
_start:
{
switch(lean_obj_tag(v_x_1198_))
{
case 0:
{
lean_object* v___x_1215_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
v___x_1215_ = lean_apply_1(v_h__1_1199_, lean_box(0));
return v___x_1215_;
}
case 1:
{
lean_object* v_f_1216_; lean_object* v___x_1217_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__1_1199_);
v_f_1216_ = lean_ctor_get(v_x_1198_, 0);
lean_inc_ref(v_f_1216_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1217_ = lean_apply_2(v_h__2_1200_, lean_box(0), v_f_1216_);
return v___x_1217_;
}
case 2:
{
lean_object* v_s_1218_; lean_object* v___x_1219_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_s_1218_ = lean_ctor_get(v_x_1198_, 0);
lean_inc_ref(v_s_1218_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1219_ = lean_apply_2(v_h__3_1201_, lean_box(0), v_s_1218_);
return v___x_1219_;
}
case 3:
{
lean_object* v_id_1220_; lean_object* v_d_1221_; lean_object* v___x_1222_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_id_1220_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_id_1220_);
v_d_1221_ = lean_ctor_get(v_x_1198_, 1);
lean_inc(v_d_1221_);
lean_dec_ref_known(v_x_1198_, 2);
v___x_1222_ = lean_apply_3(v_h__6_1204_, lean_box(0), v_id_1220_, v_d_1221_);
return v___x_1222_;
}
case 4:
{
lean_object* v_d_1223_; lean_object* v___x_1224_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_d_1223_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_d_1223_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1224_ = lean_apply_2(v_h__4_1202_, lean_box(0), v_d_1223_);
return v___x_1224_;
}
case 5:
{
lean_object* v_d_1225_; lean_object* v___x_1226_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_d_1225_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_d_1225_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1226_ = lean_apply_2(v_h__5_1203_, lean_box(0), v_d_1225_);
return v___x_1226_;
}
case 6:
{
lean_object* v_n_1227_; uint8_t v_isCumulative_1228_; lean_object* v_d_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_n_1227_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_n_1227_);
v_isCumulative_1228_ = lean_ctor_get_uint8(v_x_1198_, sizeof(void*)*2);
v_d_1229_ = lean_ctor_get(v_x_1198_, 1);
lean_inc(v_d_1229_);
lean_dec_ref_known(v_x_1198_, 2);
v___x_1230_ = lean_box(v_isCumulative_1228_);
v___x_1231_ = lean_apply_4(v_h__7_1205_, lean_box(0), v_n_1227_, v___x_1230_, v_d_1229_);
return v___x_1231_;
}
case 7:
{
lean_object* v_d_1232_; lean_object* v___x_1233_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_d_1232_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_d_1232_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1233_ = lean_apply_2(v_h__8_1206_, lean_box(0), v_d_1232_);
return v___x_1233_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1234_; lean_object* v_d_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_onlyNonCumulative_1234_ = lean_ctor_get_uint8(v_x_1198_, sizeof(void*)*1);
v_d_1235_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_d_1235_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1236_ = lean_box(v_onlyNonCumulative_1234_);
v___x_1237_ = lean_apply_3(v_h__9_1207_, lean_box(0), v___x_1236_, v_d_1235_);
return v___x_1237_;
}
case 9:
{
lean_object* v_d_1238_; lean_object* v___x_1239_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_d_1238_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_d_1238_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1239_ = lean_apply_2(v_h__10_1208_, lean_box(0), v_d_1238_);
return v___x_1239_;
}
case 10:
{
lean_object* v_d_1240_; lean_object* v___x_1241_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_d_1240_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_d_1240_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1241_ = lean_apply_2(v_h__11_1209_, lean_box(0), v_d_1240_);
return v___x_1241_;
}
case 11:
{
lean_object* v_d_1242_; lean_object* v___x_1243_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_d_1242_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_d_1242_);
lean_dec_ref_known(v_x_1198_, 1);
v___x_1243_ = lean_apply_2(v_h__12_1210_, lean_box(0), v_d_1242_);
return v___x_1243_;
}
case 12:
{
lean_object* v_p_1244_; lean_object* v_d_1245_; lean_object* v___x_1246_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_p_1244_ = lean_ctor_get(v_x_1198_, 0);
lean_inc_ref(v_p_1244_);
v_d_1245_ = lean_ctor_get(v_x_1198_, 1);
lean_inc(v_d_1245_);
lean_dec_ref_known(v_x_1198_, 2);
v___x_1246_ = lean_apply_3(v_h__13_1211_, lean_box(0), v_p_1244_, v_d_1245_);
return v___x_1246_;
}
case 13:
{
lean_object* v_cost_1247_; lean_object* v_d_1248_; lean_object* v___x_1249_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__15_1213_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_cost_1247_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_cost_1247_);
v_d_1248_ = lean_ctor_get(v_x_1198_, 1);
lean_inc(v_d_1248_);
lean_dec_ref_known(v_x_1198_, 2);
v___x_1249_ = lean_apply_3(v_h__14_1212_, lean_box(0), v_cost_1247_, v_d_1248_);
return v___x_1249_;
}
case 14:
{
lean_object* v_a_1250_; lean_object* v_b_1251_; lean_object* v___x_1252_; 
lean_dec(v_h__16_1214_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_a_1250_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_a_1250_);
v_b_1251_ = lean_ctor_get(v_x_1198_, 1);
lean_inc(v_b_1251_);
lean_dec_ref_known(v_x_1198_, 2);
v___x_1252_ = lean_apply_3(v_h__15_1213_, lean_box(0), v_a_1250_, v_b_1251_);
return v___x_1252_;
}
default: 
{
lean_object* v_a_1253_; lean_object* v_b_1254_; lean_object* v___x_1255_; 
lean_dec(v_h__15_1213_);
lean_dec(v_h__14_1212_);
lean_dec(v_h__13_1211_);
lean_dec(v_h__12_1210_);
lean_dec(v_h__11_1209_);
lean_dec(v_h__10_1208_);
lean_dec(v_h__9_1207_);
lean_dec(v_h__8_1206_);
lean_dec(v_h__7_1205_);
lean_dec(v_h__6_1204_);
lean_dec(v_h__5_1203_);
lean_dec(v_h__4_1202_);
lean_dec(v_h__3_1201_);
lean_dec(v_h__2_1200_);
lean_dec(v_h__1_1199_);
v_a_1253_ = lean_ctor_get(v_x_1198_, 0);
lean_inc(v_a_1253_);
v_b_1254_ = lean_ctor_get(v_x_1198_, 1);
lean_inc(v_b_1254_);
lean_dec_ref_known(v_x_1198_, 2);
v___x_1255_ = lean_apply_3(v_h__16_1214_, lean_box(0), v_a_1253_, v_b_1254_);
return v___x_1255_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___boxed(lean_object** _args){
lean_object* v_motive_1256_ = _args[0];
lean_object* v_x_1257_ = _args[1];
lean_object* v_x_1258_ = _args[2];
lean_object* v_h__1_1259_ = _args[3];
lean_object* v_h__2_1260_ = _args[4];
lean_object* v_h__3_1261_ = _args[5];
lean_object* v_h__4_1262_ = _args[6];
lean_object* v_h__5_1263_ = _args[7];
lean_object* v_h__6_1264_ = _args[8];
lean_object* v_h__7_1265_ = _args[9];
lean_object* v_h__8_1266_ = _args[10];
lean_object* v_h__9_1267_ = _args[11];
lean_object* v_h__10_1268_ = _args[12];
lean_object* v_h__11_1269_ = _args[13];
lean_object* v_h__12_1270_ = _args[14];
lean_object* v_h__13_1271_ = _args[15];
lean_object* v_h__14_1272_ = _args[16];
lean_object* v_h__15_1273_ = _args[17];
lean_object* v_h__16_1274_ = _args[18];
_start:
{
lean_object* v_res_1275_; 
v_res_1275_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter(v_motive_1256_, v_x_1257_, v_x_1258_, v_h__1_1259_, v_h__2_1260_, v_h__3_1261_, v_h__4_1262_, v_h__5_1263_, v_h__6_1264_, v_h__7_1265_, v_h__8_1266_, v_h__9_1267_, v_h__10_1268_, v_h__11_1269_, v_h__12_1270_, v_h__13_1271_, v_h__14_1272_, v_h__15_1273_, v_h__16_1274_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter___redArg(uint8_t v_x_1276_, lean_object* v_h__1_1277_, lean_object* v_h__2_1278_, lean_object* v_h__3_1279_){
_start:
{
switch(v_x_1276_)
{
case 0:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; 
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
v___x_1280_ = lean_box(0);
v___x_1281_ = lean_apply_1(v_h__1_1277_, v___x_1280_);
return v___x_1281_;
}
case 1:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
lean_dec(v_h__3_1279_);
lean_dec(v_h__1_1277_);
v___x_1282_ = lean_box(0);
v___x_1283_ = lean_apply_1(v_h__2_1278_, v___x_1282_);
return v___x_1283_;
}
default: 
{
lean_object* v___x_1284_; lean_object* v___x_1285_; 
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v___x_1284_ = lean_box(0);
v___x_1285_ = lean_apply_1(v_h__3_1279_, v___x_1284_);
return v___x_1285_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter___redArg___boxed(lean_object* v_x_1286_, lean_object* v_h__1_1287_, lean_object* v_h__2_1288_, lean_object* v_h__3_1289_){
_start:
{
uint8_t v_x_33__boxed_1290_; lean_object* v_res_1291_; 
v_x_33__boxed_1290_ = lean_unbox(v_x_1286_);
v_res_1291_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter___redArg(v_x_33__boxed_1290_, v_h__1_1287_, v_h__2_1288_, v_h__3_1289_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter(lean_object* v_motive_1292_, uint8_t v_x_1293_, lean_object* v_h__1_1294_, lean_object* v_h__2_1295_, lean_object* v_h__3_1296_){
_start:
{
switch(v_x_1293_)
{
case 0:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; 
lean_dec(v_h__3_1296_);
lean_dec(v_h__2_1295_);
v___x_1297_ = lean_box(0);
v___x_1298_ = lean_apply_1(v_h__1_1294_, v___x_1297_);
return v___x_1298_;
}
case 1:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; 
lean_dec(v_h__3_1296_);
lean_dec(v_h__1_1294_);
v___x_1299_ = lean_box(0);
v___x_1300_ = lean_apply_1(v_h__2_1295_, v___x_1299_);
return v___x_1300_;
}
default: 
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
lean_dec(v_h__2_1295_);
lean_dec(v_h__1_1294_);
v___x_1301_ = lean_box(0);
v___x_1302_ = lean_apply_1(v_h__3_1296_, v___x_1301_);
return v___x_1302_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter___boxed(lean_object* v_motive_1303_, lean_object* v_x_1304_, lean_object* v_h__1_1305_, lean_object* v_h__2_1306_, lean_object* v_h__3_1307_){
_start:
{
uint8_t v_x_48__boxed_1308_; lean_object* v_res_1309_; 
v_x_48__boxed_1308_ = lean_unbox(v_x_1304_);
v_res_1309_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_alwaysEmptiness_match__1_splitter(v_motive_1303_, v_x_48__boxed_1308_, v_h__1_1305_, v_h__2_1306_, v_h__3_1307_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter___redArg(lean_object* v_x_1310_, lean_object* v_h__1_1311_, lean_object* v_h__2_1312_, lean_object* v_h__3_1313_, lean_object* v_h__4_1314_, lean_object* v_h__5_1315_, lean_object* v_h__6_1316_, lean_object* v_h__7_1317_, lean_object* v_h__8_1318_, lean_object* v_h__9_1319_, lean_object* v_h__10_1320_, lean_object* v_h__11_1321_, lean_object* v_h__12_1322_, lean_object* v_h__13_1323_, lean_object* v_h__14_1324_, lean_object* v_h__15_1325_, lean_object* v_h__16_1326_){
_start:
{
switch(lean_obj_tag(v_x_1310_))
{
case 0:
{
lean_object* v___x_1327_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
v___x_1327_ = lean_apply_1(v_h__1_1311_, lean_box(0));
return v___x_1327_;
}
case 1:
{
lean_object* v_f_1328_; lean_object* v___x_1329_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_f_1328_ = lean_ctor_get(v_x_1310_, 0);
lean_inc_ref(v_f_1328_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1329_ = lean_apply_2(v_h__3_1313_, lean_box(0), v_f_1328_);
return v___x_1329_;
}
case 2:
{
lean_object* v_s_1330_; lean_object* v___x_1331_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__1_1311_);
v_s_1330_ = lean_ctor_get(v_x_1310_, 0);
lean_inc_ref(v_s_1330_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1331_ = lean_apply_2(v_h__2_1312_, lean_box(0), v_s_1330_);
return v___x_1331_;
}
case 3:
{
lean_object* v_id_1332_; lean_object* v_d_1333_; lean_object* v___x_1334_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_id_1332_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_id_1332_);
v_d_1333_ = lean_ctor_get(v_x_1310_, 1);
lean_inc(v_d_1333_);
lean_dec_ref_known(v_x_1310_, 2);
v___x_1334_ = lean_apply_3(v_h__6_1316_, lean_box(0), v_id_1332_, v_d_1333_);
return v___x_1334_;
}
case 4:
{
lean_object* v_d_1335_; lean_object* v___x_1336_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_d_1335_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_d_1335_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1336_ = lean_apply_2(v_h__4_1314_, lean_box(0), v_d_1335_);
return v___x_1336_;
}
case 5:
{
lean_object* v_d_1337_; lean_object* v___x_1338_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_d_1337_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_d_1337_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1338_ = lean_apply_2(v_h__5_1315_, lean_box(0), v_d_1337_);
return v___x_1338_;
}
case 6:
{
lean_object* v_n_1339_; uint8_t v_isCumulative_1340_; lean_object* v_d_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_n_1339_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_n_1339_);
v_isCumulative_1340_ = lean_ctor_get_uint8(v_x_1310_, sizeof(void*)*2);
v_d_1341_ = lean_ctor_get(v_x_1310_, 1);
lean_inc(v_d_1341_);
lean_dec_ref_known(v_x_1310_, 2);
v___x_1342_ = lean_box(v_isCumulative_1340_);
v___x_1343_ = lean_apply_4(v_h__7_1317_, lean_box(0), v_n_1339_, v___x_1342_, v_d_1341_);
return v___x_1343_;
}
case 7:
{
lean_object* v_d_1344_; lean_object* v___x_1345_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_d_1344_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_d_1344_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1345_ = lean_apply_2(v_h__8_1318_, lean_box(0), v_d_1344_);
return v___x_1345_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1346_; lean_object* v_d_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_onlyNonCumulative_1346_ = lean_ctor_get_uint8(v_x_1310_, sizeof(void*)*1);
v_d_1347_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_d_1347_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1348_ = lean_box(v_onlyNonCumulative_1346_);
v___x_1349_ = lean_apply_3(v_h__9_1319_, lean_box(0), v___x_1348_, v_d_1347_);
return v___x_1349_;
}
case 9:
{
lean_object* v_d_1350_; lean_object* v___x_1351_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_d_1350_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_d_1350_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1351_ = lean_apply_2(v_h__10_1320_, lean_box(0), v_d_1350_);
return v___x_1351_;
}
case 10:
{
lean_object* v_d_1352_; lean_object* v___x_1353_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_d_1352_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_d_1352_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1353_ = lean_apply_2(v_h__11_1321_, lean_box(0), v_d_1352_);
return v___x_1353_;
}
case 11:
{
lean_object* v_d_1354_; lean_object* v___x_1355_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_d_1354_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_d_1354_);
lean_dec_ref_known(v_x_1310_, 1);
v___x_1355_ = lean_apply_2(v_h__12_1322_, lean_box(0), v_d_1354_);
return v___x_1355_;
}
case 12:
{
lean_object* v_p_1356_; lean_object* v_d_1357_; lean_object* v___x_1358_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_p_1356_ = lean_ctor_get(v_x_1310_, 0);
lean_inc_ref(v_p_1356_);
v_d_1357_ = lean_ctor_get(v_x_1310_, 1);
lean_inc(v_d_1357_);
lean_dec_ref_known(v_x_1310_, 2);
v___x_1358_ = lean_apply_3(v_h__13_1323_, lean_box(0), v_p_1356_, v_d_1357_);
return v___x_1358_;
}
case 13:
{
lean_object* v_cost_1359_; lean_object* v_d_1360_; lean_object* v___x_1361_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__15_1325_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_cost_1359_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_cost_1359_);
v_d_1360_ = lean_ctor_get(v_x_1310_, 1);
lean_inc(v_d_1360_);
lean_dec_ref_known(v_x_1310_, 2);
v___x_1361_ = lean_apply_3(v_h__14_1324_, lean_box(0), v_cost_1359_, v_d_1360_);
return v___x_1361_;
}
case 14:
{
lean_object* v_a_1362_; lean_object* v_b_1363_; lean_object* v___x_1364_; 
lean_dec(v_h__16_1326_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_a_1362_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_a_1362_);
v_b_1363_ = lean_ctor_get(v_x_1310_, 1);
lean_inc(v_b_1363_);
lean_dec_ref_known(v_x_1310_, 2);
v___x_1364_ = lean_apply_3(v_h__15_1325_, lean_box(0), v_a_1362_, v_b_1363_);
return v___x_1364_;
}
default: 
{
lean_object* v_a_1365_; lean_object* v_b_1366_; lean_object* v___x_1367_; 
lean_dec(v_h__15_1325_);
lean_dec(v_h__14_1324_);
lean_dec(v_h__13_1323_);
lean_dec(v_h__12_1322_);
lean_dec(v_h__11_1321_);
lean_dec(v_h__10_1320_);
lean_dec(v_h__9_1319_);
lean_dec(v_h__8_1318_);
lean_dec(v_h__7_1317_);
lean_dec(v_h__6_1316_);
lean_dec(v_h__5_1315_);
lean_dec(v_h__4_1314_);
lean_dec(v_h__3_1313_);
lean_dec(v_h__2_1312_);
lean_dec(v_h__1_1311_);
v_a_1365_ = lean_ctor_get(v_x_1310_, 0);
lean_inc(v_a_1365_);
v_b_1366_ = lean_ctor_get(v_x_1310_, 1);
lean_inc(v_b_1366_);
lean_dec_ref_known(v_x_1310_, 2);
v___x_1367_ = lean_apply_3(v_h__16_1326_, lean_box(0), v_a_1365_, v_b_1366_);
return v___x_1367_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter___redArg___boxed(lean_object** _args){
lean_object* v_x_1368_ = _args[0];
lean_object* v_h__1_1369_ = _args[1];
lean_object* v_h__2_1370_ = _args[2];
lean_object* v_h__3_1371_ = _args[3];
lean_object* v_h__4_1372_ = _args[4];
lean_object* v_h__5_1373_ = _args[5];
lean_object* v_h__6_1374_ = _args[6];
lean_object* v_h__7_1375_ = _args[7];
lean_object* v_h__8_1376_ = _args[8];
lean_object* v_h__9_1377_ = _args[9];
lean_object* v_h__10_1378_ = _args[10];
lean_object* v_h__11_1379_ = _args[11];
lean_object* v_h__12_1380_ = _args[12];
lean_object* v_h__13_1381_ = _args[13];
lean_object* v_h__14_1382_ = _args[14];
lean_object* v_h__15_1383_ = _args[15];
lean_object* v_h__16_1384_ = _args[16];
_start:
{
lean_object* v_res_1385_; 
v_res_1385_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter___redArg(v_x_1368_, v_h__1_1369_, v_h__2_1370_, v_h__3_1371_, v_h__4_1372_, v_h__5_1373_, v_h__6_1374_, v_h__7_1375_, v_h__8_1376_, v_h__9_1377_, v_h__10_1378_, v_h__11_1379_, v_h__12_1380_, v_h__13_1381_, v_h__14_1382_, v_h__15_1383_, v_h__16_1384_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter(lean_object* v_motive_1386_, lean_object* v_x_1387_, lean_object* v_x_1388_, lean_object* v_h__1_1389_, lean_object* v_h__2_1390_, lean_object* v_h__3_1391_, lean_object* v_h__4_1392_, lean_object* v_h__5_1393_, lean_object* v_h__6_1394_, lean_object* v_h__7_1395_, lean_object* v_h__8_1396_, lean_object* v_h__9_1397_, lean_object* v_h__10_1398_, lean_object* v_h__11_1399_, lean_object* v_h__12_1400_, lean_object* v_h__13_1401_, lean_object* v_h__14_1402_, lean_object* v_h__15_1403_, lean_object* v_h__16_1404_){
_start:
{
switch(lean_obj_tag(v_x_1388_))
{
case 0:
{
lean_object* v___x_1405_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
v___x_1405_ = lean_apply_1(v_h__1_1389_, lean_box(0));
return v___x_1405_;
}
case 1:
{
lean_object* v_f_1406_; lean_object* v___x_1407_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_f_1406_ = lean_ctor_get(v_x_1388_, 0);
lean_inc_ref(v_f_1406_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1407_ = lean_apply_2(v_h__3_1391_, lean_box(0), v_f_1406_);
return v___x_1407_;
}
case 2:
{
lean_object* v_s_1408_; lean_object* v___x_1409_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__1_1389_);
v_s_1408_ = lean_ctor_get(v_x_1388_, 0);
lean_inc_ref(v_s_1408_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1409_ = lean_apply_2(v_h__2_1390_, lean_box(0), v_s_1408_);
return v___x_1409_;
}
case 3:
{
lean_object* v_id_1410_; lean_object* v_d_1411_; lean_object* v___x_1412_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_id_1410_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_id_1410_);
v_d_1411_ = lean_ctor_get(v_x_1388_, 1);
lean_inc(v_d_1411_);
lean_dec_ref_known(v_x_1388_, 2);
v___x_1412_ = lean_apply_3(v_h__6_1394_, lean_box(0), v_id_1410_, v_d_1411_);
return v___x_1412_;
}
case 4:
{
lean_object* v_d_1413_; lean_object* v___x_1414_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_d_1413_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_d_1413_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1414_ = lean_apply_2(v_h__4_1392_, lean_box(0), v_d_1413_);
return v___x_1414_;
}
case 5:
{
lean_object* v_d_1415_; lean_object* v___x_1416_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_d_1415_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_d_1415_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1416_ = lean_apply_2(v_h__5_1393_, lean_box(0), v_d_1415_);
return v___x_1416_;
}
case 6:
{
lean_object* v_n_1417_; uint8_t v_isCumulative_1418_; lean_object* v_d_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_n_1417_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_n_1417_);
v_isCumulative_1418_ = lean_ctor_get_uint8(v_x_1388_, sizeof(void*)*2);
v_d_1419_ = lean_ctor_get(v_x_1388_, 1);
lean_inc(v_d_1419_);
lean_dec_ref_known(v_x_1388_, 2);
v___x_1420_ = lean_box(v_isCumulative_1418_);
v___x_1421_ = lean_apply_4(v_h__7_1395_, lean_box(0), v_n_1417_, v___x_1420_, v_d_1419_);
return v___x_1421_;
}
case 7:
{
lean_object* v_d_1422_; lean_object* v___x_1423_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_d_1422_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_d_1422_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1423_ = lean_apply_2(v_h__8_1396_, lean_box(0), v_d_1422_);
return v___x_1423_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1424_; lean_object* v_d_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_onlyNonCumulative_1424_ = lean_ctor_get_uint8(v_x_1388_, sizeof(void*)*1);
v_d_1425_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_d_1425_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1426_ = lean_box(v_onlyNonCumulative_1424_);
v___x_1427_ = lean_apply_3(v_h__9_1397_, lean_box(0), v___x_1426_, v_d_1425_);
return v___x_1427_;
}
case 9:
{
lean_object* v_d_1428_; lean_object* v___x_1429_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_d_1428_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_d_1428_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1429_ = lean_apply_2(v_h__10_1398_, lean_box(0), v_d_1428_);
return v___x_1429_;
}
case 10:
{
lean_object* v_d_1430_; lean_object* v___x_1431_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_d_1430_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_d_1430_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1431_ = lean_apply_2(v_h__11_1399_, lean_box(0), v_d_1430_);
return v___x_1431_;
}
case 11:
{
lean_object* v_d_1432_; lean_object* v___x_1433_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_d_1432_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_d_1432_);
lean_dec_ref_known(v_x_1388_, 1);
v___x_1433_ = lean_apply_2(v_h__12_1400_, lean_box(0), v_d_1432_);
return v___x_1433_;
}
case 12:
{
lean_object* v_p_1434_; lean_object* v_d_1435_; lean_object* v___x_1436_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_p_1434_ = lean_ctor_get(v_x_1388_, 0);
lean_inc_ref(v_p_1434_);
v_d_1435_ = lean_ctor_get(v_x_1388_, 1);
lean_inc(v_d_1435_);
lean_dec_ref_known(v_x_1388_, 2);
v___x_1436_ = lean_apply_3(v_h__13_1401_, lean_box(0), v_p_1434_, v_d_1435_);
return v___x_1436_;
}
case 13:
{
lean_object* v_cost_1437_; lean_object* v_d_1438_; lean_object* v___x_1439_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__15_1403_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_cost_1437_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_cost_1437_);
v_d_1438_ = lean_ctor_get(v_x_1388_, 1);
lean_inc(v_d_1438_);
lean_dec_ref_known(v_x_1388_, 2);
v___x_1439_ = lean_apply_3(v_h__14_1402_, lean_box(0), v_cost_1437_, v_d_1438_);
return v___x_1439_;
}
case 14:
{
lean_object* v_a_1440_; lean_object* v_b_1441_; lean_object* v___x_1442_; 
lean_dec(v_h__16_1404_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_a_1440_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_a_1440_);
v_b_1441_ = lean_ctor_get(v_x_1388_, 1);
lean_inc(v_b_1441_);
lean_dec_ref_known(v_x_1388_, 2);
v___x_1442_ = lean_apply_3(v_h__15_1403_, lean_box(0), v_a_1440_, v_b_1441_);
return v___x_1442_;
}
default: 
{
lean_object* v_a_1443_; lean_object* v_b_1444_; lean_object* v___x_1445_; 
lean_dec(v_h__15_1403_);
lean_dec(v_h__14_1402_);
lean_dec(v_h__13_1401_);
lean_dec(v_h__12_1400_);
lean_dec(v_h__11_1399_);
lean_dec(v_h__10_1398_);
lean_dec(v_h__9_1397_);
lean_dec(v_h__8_1396_);
lean_dec(v_h__7_1395_);
lean_dec(v_h__6_1394_);
lean_dec(v_h__5_1393_);
lean_dec(v_h__4_1392_);
lean_dec(v_h__3_1391_);
lean_dec(v_h__2_1390_);
lean_dec(v_h__1_1389_);
v_a_1443_ = lean_ctor_get(v_x_1388_, 0);
lean_inc(v_a_1443_);
v_b_1444_ = lean_ctor_get(v_x_1388_, 1);
lean_inc(v_b_1444_);
lean_dec_ref_known(v_x_1388_, 2);
v___x_1445_ = lean_apply_3(v_h__16_1404_, lean_box(0), v_a_1443_, v_b_1444_);
return v___x_1445_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter___boxed(lean_object** _args){
lean_object* v_motive_1446_ = _args[0];
lean_object* v_x_1447_ = _args[1];
lean_object* v_x_1448_ = _args[2];
lean_object* v_h__1_1449_ = _args[3];
lean_object* v_h__2_1450_ = _args[4];
lean_object* v_h__3_1451_ = _args[5];
lean_object* v_h__4_1452_ = _args[6];
lean_object* v_h__5_1453_ = _args[7];
lean_object* v_h__6_1454_ = _args[8];
lean_object* v_h__7_1455_ = _args[9];
lean_object* v_h__8_1456_ = _args[10];
lean_object* v_h__9_1457_ = _args[11];
lean_object* v_h__10_1458_ = _args[12];
lean_object* v_h__11_1459_ = _args[13];
lean_object* v_h__12_1460_ = _args[14];
lean_object* v_h__13_1461_ = _args[15];
lean_object* v_h__14_1462_ = _args[16];
lean_object* v_h__15_1463_ = _args[17];
lean_object* v_h__16_1464_ = _args[18];
_start:
{
lean_object* v_res_1465_; 
v_res_1465_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__3_splitter(v_motive_1446_, v_x_1447_, v_x_1448_, v_h__1_1449_, v_h__2_1450_, v_h__3_1451_, v_h__4_1452_, v_h__5_1453_, v_h__6_1454_, v_h__7_1455_, v_h__8_1456_, v_h__9_1457_, v_h__10_1458_, v_h__11_1459_, v_h__12_1460_, v_h__13_1461_, v_h__14_1462_, v_h__15_1463_, v_h__16_1464_);
return v_res_1465_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter___redArg(uint8_t v_x_1466_, lean_object* v_h__1_1467_, lean_object* v_h__2_1468_, lean_object* v_h__3_1469_, lean_object* v_h__4_1470_, lean_object* v_h__5_1471_){
_start:
{
switch(v_x_1466_)
{
case 0:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
lean_dec(v_h__5_1471_);
lean_dec(v_h__4_1470_);
lean_dec(v_h__3_1469_);
lean_dec(v_h__2_1468_);
v___x_1472_ = lean_box(0);
v___x_1473_ = lean_apply_1(v_h__1_1467_, v___x_1472_);
return v___x_1473_;
}
case 1:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; 
lean_dec(v_h__5_1471_);
lean_dec(v_h__4_1470_);
lean_dec(v_h__3_1469_);
lean_dec(v_h__1_1467_);
v___x_1474_ = lean_box(0);
v___x_1475_ = lean_apply_1(v_h__2_1468_, v___x_1474_);
return v___x_1475_;
}
case 2:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
lean_dec(v_h__5_1471_);
lean_dec(v_h__4_1470_);
lean_dec(v_h__2_1468_);
lean_dec(v_h__1_1467_);
v___x_1476_ = lean_box(0);
v___x_1477_ = lean_apply_1(v_h__3_1469_, v___x_1476_);
return v___x_1477_;
}
case 3:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
lean_dec(v_h__5_1471_);
lean_dec(v_h__3_1469_);
lean_dec(v_h__2_1468_);
lean_dec(v_h__1_1467_);
v___x_1478_ = lean_box(0);
v___x_1479_ = lean_apply_1(v_h__4_1470_, v___x_1478_);
return v___x_1479_;
}
default: 
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
lean_dec(v_h__4_1470_);
lean_dec(v_h__3_1469_);
lean_dec(v_h__2_1468_);
lean_dec(v_h__1_1467_);
v___x_1480_ = lean_box(0);
v___x_1481_ = lean_apply_1(v_h__5_1471_, v___x_1480_);
return v___x_1481_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter___redArg___boxed(lean_object* v_x_1482_, lean_object* v_h__1_1483_, lean_object* v_h__2_1484_, lean_object* v_h__3_1485_, lean_object* v_h__4_1486_, lean_object* v_h__5_1487_){
_start:
{
uint8_t v_x_51__boxed_1488_; lean_object* v_res_1489_; 
v_x_51__boxed_1488_ = lean_unbox(v_x_1482_);
v_res_1489_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter___redArg(v_x_51__boxed_1488_, v_h__1_1483_, v_h__2_1484_, v_h__3_1485_, v_h__4_1486_, v_h__5_1487_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter(lean_object* v_motive_1490_, uint8_t v_x_1491_, lean_object* v_h__1_1492_, lean_object* v_h__2_1493_, lean_object* v_h__3_1494_, lean_object* v_h__4_1495_, lean_object* v_h__5_1496_){
_start:
{
switch(v_x_1491_)
{
case 0:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; 
lean_dec(v_h__5_1496_);
lean_dec(v_h__4_1495_);
lean_dec(v_h__3_1494_);
lean_dec(v_h__2_1493_);
v___x_1497_ = lean_box(0);
v___x_1498_ = lean_apply_1(v_h__1_1492_, v___x_1497_);
return v___x_1498_;
}
case 1:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; 
lean_dec(v_h__5_1496_);
lean_dec(v_h__4_1495_);
lean_dec(v_h__3_1494_);
lean_dec(v_h__1_1492_);
v___x_1499_ = lean_box(0);
v___x_1500_ = lean_apply_1(v_h__2_1493_, v___x_1499_);
return v___x_1500_;
}
case 2:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
lean_dec(v_h__5_1496_);
lean_dec(v_h__4_1495_);
lean_dec(v_h__2_1493_);
lean_dec(v_h__1_1492_);
v___x_1501_ = lean_box(0);
v___x_1502_ = lean_apply_1(v_h__3_1494_, v___x_1501_);
return v___x_1502_;
}
case 3:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; 
lean_dec(v_h__5_1496_);
lean_dec(v_h__3_1494_);
lean_dec(v_h__2_1493_);
lean_dec(v_h__1_1492_);
v___x_1503_ = lean_box(0);
v___x_1504_ = lean_apply_1(v_h__4_1495_, v___x_1503_);
return v___x_1504_;
}
default: 
{
lean_object* v___x_1505_; lean_object* v___x_1506_; 
lean_dec(v_h__4_1495_);
lean_dec(v_h__3_1494_);
lean_dec(v_h__2_1493_);
lean_dec(v_h__1_1492_);
v___x_1505_ = lean_box(0);
v___x_1506_ = lean_apply_1(v_h__5_1496_, v___x_1505_);
return v___x_1506_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter___boxed(lean_object* v_motive_1507_, lean_object* v_x_1508_, lean_object* v_h__1_1509_, lean_object* v_h__2_1510_, lean_object* v_h__3_1511_, lean_object* v_h__4_1512_, lean_object* v_h__5_1513_){
_start:
{
uint8_t v_x_74__boxed_1514_; lean_object* v_res_1515_; 
v_x_74__boxed_1514_ = lean_unbox(v_x_1508_);
v_res_1515_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__1_splitter(v_motive_1507_, v_x_74__boxed_1514_, v_h__1_1509_, v_h__2_1510_, v_h__3_1511_, v_h__4_1512_, v_h__5_1513_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___redArg(lean_object* v_x_1516_, lean_object* v_h__1_1517_, lean_object* v_h__2_1518_, lean_object* v_h__3_1519_, lean_object* v_h__4_1520_, lean_object* v_h__5_1521_, lean_object* v_h__6_1522_, lean_object* v_h__7_1523_, lean_object* v_h__8_1524_, lean_object* v_h__9_1525_, lean_object* v_h__10_1526_, lean_object* v_h__11_1527_, lean_object* v_h__12_1528_, lean_object* v_h__13_1529_, lean_object* v_h__14_1530_, lean_object* v_h__15_1531_, lean_object* v_h__16_1532_){
_start:
{
switch(lean_obj_tag(v_x_1516_))
{
case 0:
{
lean_object* v___x_1533_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__1_1517_);
v___x_1533_ = lean_apply_1(v_h__2_1518_, lean_box(0));
return v___x_1533_;
}
case 1:
{
lean_object* v_f_1534_; lean_object* v___x_1535_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_f_1534_ = lean_ctor_get(v_x_1516_, 0);
lean_inc_ref(v_f_1534_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1535_ = lean_apply_2(v_h__3_1519_, lean_box(0), v_f_1534_);
return v___x_1535_;
}
case 2:
{
lean_object* v_s_1536_; lean_object* v___x_1537_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_s_1536_ = lean_ctor_get(v_x_1516_, 0);
lean_inc_ref(v_s_1536_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1537_ = lean_apply_2(v_h__4_1520_, lean_box(0), v_s_1536_);
return v___x_1537_;
}
case 3:
{
lean_object* v_id_1538_; lean_object* v_d_1539_; lean_object* v___x_1540_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_id_1538_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_id_1538_);
v_d_1539_ = lean_ctor_get(v_x_1516_, 1);
lean_inc(v_d_1539_);
lean_dec_ref_known(v_x_1516_, 2);
v___x_1540_ = lean_apply_3(v_h__5_1521_, lean_box(0), v_id_1538_, v_d_1539_);
return v___x_1540_;
}
case 4:
{
lean_object* v_d_1541_; lean_object* v___x_1542_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_d_1541_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_d_1541_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1542_ = lean_apply_2(v_h__6_1522_, lean_box(0), v_d_1541_);
return v___x_1542_;
}
case 5:
{
lean_object* v_d_1543_; lean_object* v___x_1544_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_d_1543_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_d_1543_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1544_ = lean_apply_2(v_h__7_1523_, lean_box(0), v_d_1543_);
return v___x_1544_;
}
case 6:
{
lean_object* v_n_1545_; uint8_t v_isCumulative_1546_; lean_object* v_d_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_n_1545_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_n_1545_);
v_isCumulative_1546_ = lean_ctor_get_uint8(v_x_1516_, sizeof(void*)*2);
v_d_1547_ = lean_ctor_get(v_x_1516_, 1);
lean_inc(v_d_1547_);
lean_dec_ref_known(v_x_1516_, 2);
v___x_1548_ = lean_box(v_isCumulative_1546_);
v___x_1549_ = lean_apply_4(v_h__8_1524_, lean_box(0), v_n_1545_, v___x_1548_, v_d_1547_);
return v___x_1549_;
}
case 7:
{
lean_object* v_d_1550_; lean_object* v___x_1551_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_d_1550_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_d_1550_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1551_ = lean_apply_2(v_h__9_1525_, lean_box(0), v_d_1550_);
return v___x_1551_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1552_; lean_object* v_d_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_onlyNonCumulative_1552_ = lean_ctor_get_uint8(v_x_1516_, sizeof(void*)*1);
v_d_1553_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_d_1553_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1554_ = lean_box(v_onlyNonCumulative_1552_);
v___x_1555_ = lean_apply_3(v_h__10_1526_, lean_box(0), v___x_1554_, v_d_1553_);
return v___x_1555_;
}
case 9:
{
lean_object* v_d_1556_; lean_object* v___x_1557_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_d_1556_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_d_1556_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1557_ = lean_apply_2(v_h__11_1527_, lean_box(0), v_d_1556_);
return v___x_1557_;
}
case 10:
{
lean_object* v_d_1558_; lean_object* v___x_1559_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_d_1558_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_d_1558_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1559_ = lean_apply_2(v_h__12_1528_, lean_box(0), v_d_1558_);
return v___x_1559_;
}
case 11:
{
lean_object* v_d_1560_; lean_object* v___x_1561_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_d_1560_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_d_1560_);
lean_dec_ref_known(v_x_1516_, 1);
v___x_1561_ = lean_apply_2(v_h__13_1529_, lean_box(0), v_d_1560_);
return v___x_1561_;
}
case 12:
{
lean_object* v_p_1562_; lean_object* v_d_1563_; lean_object* v___x_1564_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
v_p_1562_ = lean_ctor_get(v_x_1516_, 0);
lean_inc_ref(v_p_1562_);
v_d_1563_ = lean_ctor_get(v_x_1516_, 1);
lean_inc(v_d_1563_);
lean_dec_ref_known(v_x_1516_, 2);
v___x_1564_ = lean_apply_3(v_h__1_1517_, lean_box(0), v_p_1562_, v_d_1563_);
return v___x_1564_;
}
case 13:
{
lean_object* v_cost_1565_; lean_object* v_d_1566_; lean_object* v___x_1567_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__15_1531_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_cost_1565_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_cost_1565_);
v_d_1566_ = lean_ctor_get(v_x_1516_, 1);
lean_inc(v_d_1566_);
lean_dec_ref_known(v_x_1516_, 2);
v___x_1567_ = lean_apply_3(v_h__14_1530_, lean_box(0), v_cost_1565_, v_d_1566_);
return v___x_1567_;
}
case 14:
{
lean_object* v_a_1568_; lean_object* v_b_1569_; lean_object* v___x_1570_; 
lean_dec(v_h__16_1532_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_a_1568_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_a_1568_);
v_b_1569_ = lean_ctor_get(v_x_1516_, 1);
lean_inc(v_b_1569_);
lean_dec_ref_known(v_x_1516_, 2);
v___x_1570_ = lean_apply_3(v_h__15_1531_, lean_box(0), v_a_1568_, v_b_1569_);
return v___x_1570_;
}
default: 
{
lean_object* v_a_1571_; lean_object* v_b_1572_; lean_object* v___x_1573_; 
lean_dec(v_h__15_1531_);
lean_dec(v_h__14_1530_);
lean_dec(v_h__13_1529_);
lean_dec(v_h__12_1528_);
lean_dec(v_h__11_1527_);
lean_dec(v_h__10_1526_);
lean_dec(v_h__9_1525_);
lean_dec(v_h__8_1524_);
lean_dec(v_h__7_1523_);
lean_dec(v_h__6_1522_);
lean_dec(v_h__5_1521_);
lean_dec(v_h__4_1520_);
lean_dec(v_h__3_1519_);
lean_dec(v_h__2_1518_);
lean_dec(v_h__1_1517_);
v_a_1571_ = lean_ctor_get(v_x_1516_, 0);
lean_inc(v_a_1571_);
v_b_1572_ = lean_ctor_get(v_x_1516_, 1);
lean_inc(v_b_1572_);
lean_dec_ref_known(v_x_1516_, 2);
v___x_1573_ = lean_apply_3(v_h__16_1532_, lean_box(0), v_a_1571_, v_b_1572_);
return v___x_1573_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___redArg___boxed(lean_object** _args){
lean_object* v_x_1574_ = _args[0];
lean_object* v_h__1_1575_ = _args[1];
lean_object* v_h__2_1576_ = _args[2];
lean_object* v_h__3_1577_ = _args[3];
lean_object* v_h__4_1578_ = _args[4];
lean_object* v_h__5_1579_ = _args[5];
lean_object* v_h__6_1580_ = _args[6];
lean_object* v_h__7_1581_ = _args[7];
lean_object* v_h__8_1582_ = _args[8];
lean_object* v_h__9_1583_ = _args[9];
lean_object* v_h__10_1584_ = _args[10];
lean_object* v_h__11_1585_ = _args[11];
lean_object* v_h__12_1586_ = _args[12];
lean_object* v_h__13_1587_ = _args[13];
lean_object* v_h__14_1588_ = _args[14];
lean_object* v_h__15_1589_ = _args[15];
lean_object* v_h__16_1590_ = _args[16];
_start:
{
lean_object* v_res_1591_; 
v_res_1591_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___redArg(v_x_1574_, v_h__1_1575_, v_h__2_1576_, v_h__3_1577_, v_h__4_1578_, v_h__5_1579_, v_h__6_1580_, v_h__7_1581_, v_h__8_1582_, v_h__9_1583_, v_h__10_1584_, v_h__11_1585_, v_h__12_1586_, v_h__13_1587_, v_h__14_1588_, v_h__15_1589_, v_h__16_1590_);
return v_res_1591_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter(lean_object* v_motive_1592_, lean_object* v_x_1593_, lean_object* v_x_1594_, lean_object* v_h__1_1595_, lean_object* v_h__2_1596_, lean_object* v_h__3_1597_, lean_object* v_h__4_1598_, lean_object* v_h__5_1599_, lean_object* v_h__6_1600_, lean_object* v_h__7_1601_, lean_object* v_h__8_1602_, lean_object* v_h__9_1603_, lean_object* v_h__10_1604_, lean_object* v_h__11_1605_, lean_object* v_h__12_1606_, lean_object* v_h__13_1607_, lean_object* v_h__14_1608_, lean_object* v_h__15_1609_, lean_object* v_h__16_1610_){
_start:
{
switch(lean_obj_tag(v_x_1594_))
{
case 0:
{
lean_object* v___x_1611_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__1_1595_);
v___x_1611_ = lean_apply_1(v_h__2_1596_, lean_box(0));
return v___x_1611_;
}
case 1:
{
lean_object* v_f_1612_; lean_object* v___x_1613_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_f_1612_ = lean_ctor_get(v_x_1594_, 0);
lean_inc_ref(v_f_1612_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1613_ = lean_apply_2(v_h__3_1597_, lean_box(0), v_f_1612_);
return v___x_1613_;
}
case 2:
{
lean_object* v_s_1614_; lean_object* v___x_1615_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_s_1614_ = lean_ctor_get(v_x_1594_, 0);
lean_inc_ref(v_s_1614_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1615_ = lean_apply_2(v_h__4_1598_, lean_box(0), v_s_1614_);
return v___x_1615_;
}
case 3:
{
lean_object* v_id_1616_; lean_object* v_d_1617_; lean_object* v___x_1618_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_id_1616_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_id_1616_);
v_d_1617_ = lean_ctor_get(v_x_1594_, 1);
lean_inc(v_d_1617_);
lean_dec_ref_known(v_x_1594_, 2);
v___x_1618_ = lean_apply_3(v_h__5_1599_, lean_box(0), v_id_1616_, v_d_1617_);
return v___x_1618_;
}
case 4:
{
lean_object* v_d_1619_; lean_object* v___x_1620_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_d_1619_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_d_1619_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1620_ = lean_apply_2(v_h__6_1600_, lean_box(0), v_d_1619_);
return v___x_1620_;
}
case 5:
{
lean_object* v_d_1621_; lean_object* v___x_1622_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_d_1621_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_d_1621_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1622_ = lean_apply_2(v_h__7_1601_, lean_box(0), v_d_1621_);
return v___x_1622_;
}
case 6:
{
lean_object* v_n_1623_; uint8_t v_isCumulative_1624_; lean_object* v_d_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_n_1623_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_n_1623_);
v_isCumulative_1624_ = lean_ctor_get_uint8(v_x_1594_, sizeof(void*)*2);
v_d_1625_ = lean_ctor_get(v_x_1594_, 1);
lean_inc(v_d_1625_);
lean_dec_ref_known(v_x_1594_, 2);
v___x_1626_ = lean_box(v_isCumulative_1624_);
v___x_1627_ = lean_apply_4(v_h__8_1602_, lean_box(0), v_n_1623_, v___x_1626_, v_d_1625_);
return v___x_1627_;
}
case 7:
{
lean_object* v_d_1628_; lean_object* v___x_1629_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_d_1628_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_d_1628_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1629_ = lean_apply_2(v_h__9_1603_, lean_box(0), v_d_1628_);
return v___x_1629_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1630_; lean_object* v_d_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_onlyNonCumulative_1630_ = lean_ctor_get_uint8(v_x_1594_, sizeof(void*)*1);
v_d_1631_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_d_1631_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1632_ = lean_box(v_onlyNonCumulative_1630_);
v___x_1633_ = lean_apply_3(v_h__10_1604_, lean_box(0), v___x_1632_, v_d_1631_);
return v___x_1633_;
}
case 9:
{
lean_object* v_d_1634_; lean_object* v___x_1635_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_d_1634_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_d_1634_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1635_ = lean_apply_2(v_h__11_1605_, lean_box(0), v_d_1634_);
return v___x_1635_;
}
case 10:
{
lean_object* v_d_1636_; lean_object* v___x_1637_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_d_1636_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_d_1636_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1637_ = lean_apply_2(v_h__12_1606_, lean_box(0), v_d_1636_);
return v___x_1637_;
}
case 11:
{
lean_object* v_d_1638_; lean_object* v___x_1639_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_d_1638_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_d_1638_);
lean_dec_ref_known(v_x_1594_, 1);
v___x_1639_ = lean_apply_2(v_h__13_1607_, lean_box(0), v_d_1638_);
return v___x_1639_;
}
case 12:
{
lean_object* v_p_1640_; lean_object* v_d_1641_; lean_object* v___x_1642_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
v_p_1640_ = lean_ctor_get(v_x_1594_, 0);
lean_inc_ref(v_p_1640_);
v_d_1641_ = lean_ctor_get(v_x_1594_, 1);
lean_inc(v_d_1641_);
lean_dec_ref_known(v_x_1594_, 2);
v___x_1642_ = lean_apply_3(v_h__1_1595_, lean_box(0), v_p_1640_, v_d_1641_);
return v___x_1642_;
}
case 13:
{
lean_object* v_cost_1643_; lean_object* v_d_1644_; lean_object* v___x_1645_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__15_1609_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_cost_1643_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_cost_1643_);
v_d_1644_ = lean_ctor_get(v_x_1594_, 1);
lean_inc(v_d_1644_);
lean_dec_ref_known(v_x_1594_, 2);
v___x_1645_ = lean_apply_3(v_h__14_1608_, lean_box(0), v_cost_1643_, v_d_1644_);
return v___x_1645_;
}
case 14:
{
lean_object* v_a_1646_; lean_object* v_b_1647_; lean_object* v___x_1648_; 
lean_dec(v_h__16_1610_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_a_1646_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_a_1646_);
v_b_1647_ = lean_ctor_get(v_x_1594_, 1);
lean_inc(v_b_1647_);
lean_dec_ref_known(v_x_1594_, 2);
v___x_1648_ = lean_apply_3(v_h__15_1609_, lean_box(0), v_a_1646_, v_b_1647_);
return v___x_1648_;
}
default: 
{
lean_object* v_a_1649_; lean_object* v_b_1650_; lean_object* v___x_1651_; 
lean_dec(v_h__15_1609_);
lean_dec(v_h__14_1608_);
lean_dec(v_h__13_1607_);
lean_dec(v_h__12_1606_);
lean_dec(v_h__11_1605_);
lean_dec(v_h__10_1604_);
lean_dec(v_h__9_1603_);
lean_dec(v_h__8_1602_);
lean_dec(v_h__7_1601_);
lean_dec(v_h__6_1600_);
lean_dec(v_h__5_1599_);
lean_dec(v_h__4_1598_);
lean_dec(v_h__3_1597_);
lean_dec(v_h__2_1596_);
lean_dec(v_h__1_1595_);
v_a_1649_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_a_1649_);
v_b_1650_ = lean_ctor_get(v_x_1594_, 1);
lean_inc(v_b_1650_);
lean_dec_ref_known(v_x_1594_, 2);
v___x_1651_ = lean_apply_3(v_h__16_1610_, lean_box(0), v_a_1649_, v_b_1650_);
return v___x_1651_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___boxed(lean_object** _args){
lean_object* v_motive_1652_ = _args[0];
lean_object* v_x_1653_ = _args[1];
lean_object* v_x_1654_ = _args[2];
lean_object* v_h__1_1655_ = _args[3];
lean_object* v_h__2_1656_ = _args[4];
lean_object* v_h__3_1657_ = _args[5];
lean_object* v_h__4_1658_ = _args[6];
lean_object* v_h__5_1659_ = _args[7];
lean_object* v_h__6_1660_ = _args[8];
lean_object* v_h__7_1661_ = _args[9];
lean_object* v_h__8_1662_ = _args[10];
lean_object* v_h__9_1663_ = _args[11];
lean_object* v_h__10_1664_ = _args[12];
lean_object* v_h__11_1665_ = _args[13];
lean_object* v_h__12_1666_ = _args[14];
lean_object* v_h__13_1667_ = _args[15];
lean_object* v_h__14_1668_ = _args[16];
lean_object* v_h__15_1669_ = _args[17];
lean_object* v_h__16_1670_ = _args[18];
_start:
{
lean_object* v_res_1671_; 
v_res_1671_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter(v_motive_1652_, v_x_1653_, v_x_1654_, v_h__1_1655_, v_h__2_1656_, v_h__3_1657_, v_h__4_1658_, v_h__5_1659_, v_h__6_1660_, v_h__7_1661_, v_h__8_1662_, v_h__9_1663_, v_h__10_1664_, v_h__11_1665_, v_h__12_1666_, v_h__13_1667_, v_h__14_1668_, v_h__15_1669_, v_h__16_1670_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___redArg(lean_object* v_t_1672_, lean_object* v_failure_1673_, lean_object* v_newline_1674_, lean_object* v_text_1675_, lean_object* v_tagged_1676_, lean_object* v_flattened_1677_, lean_object* v_unflattenable_1678_, lean_object* v_indented_1679_, lean_object* v_aligned_1680_, lean_object* v_unindented_1681_, lean_object* v_final_1682_, lean_object* v_initial_1683_, lean_object* v_free_1684_, lean_object* v_guarded_1685_, lean_object* v_costing_1686_, lean_object* v_either_1687_, lean_object* v_append_1688_){
_start:
{
switch(lean_obj_tag(v_t_1672_))
{
case 0:
{
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
lean_inc(v_failure_1673_);
return v_failure_1673_;
}
case 1:
{
lean_object* v_f_1689_; lean_object* v___x_1690_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
v_f_1689_ = lean_ctor_get(v_t_1672_, 1);
lean_inc_ref(v_f_1689_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1690_ = lean_apply_1(v_newline_1674_, v_f_1689_);
return v___x_1690_;
}
case 2:
{
lean_object* v_s_1691_; lean_object* v___x_1692_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_newline_1674_);
v_s_1691_ = lean_ctor_get(v_t_1672_, 1);
lean_inc_ref(v_s_1691_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1692_ = lean_apply_1(v_text_1675_, v_s_1691_);
return v___x_1692_;
}
case 3:
{
lean_object* v_id_1693_; lean_object* v_d_1694_; lean_object* v___x_1695_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_id_1693_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_id_1693_);
v_d_1694_ = lean_ctor_get(v_t_1672_, 2);
lean_inc(v_d_1694_);
lean_dec_ref_known(v_t_1672_, 3);
v___x_1695_ = lean_apply_2(v_tagged_1676_, v_id_1693_, v_d_1694_);
return v___x_1695_;
}
case 4:
{
lean_object* v_d_1696_; lean_object* v___x_1697_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_d_1696_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_d_1696_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1697_ = lean_apply_1(v_flattened_1677_, v_d_1696_);
return v___x_1697_;
}
case 5:
{
lean_object* v_d_1698_; lean_object* v___x_1699_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_d_1698_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_d_1698_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1699_ = lean_apply_1(v_unflattenable_1678_, v_d_1698_);
return v___x_1699_;
}
case 6:
{
lean_object* v_n_1700_; uint8_t v_isCumulative_1701_; lean_object* v_d_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_n_1700_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_n_1700_);
v_isCumulative_1701_ = lean_ctor_get_uint8(v_t_1672_, sizeof(void*)*3 + 8);
v_d_1702_ = lean_ctor_get(v_t_1672_, 2);
lean_inc(v_d_1702_);
lean_dec_ref_known(v_t_1672_, 3);
v___x_1703_ = lean_box(v_isCumulative_1701_);
v___x_1704_ = lean_apply_3(v_indented_1679_, v_n_1700_, v___x_1703_, v_d_1702_);
return v___x_1704_;
}
case 7:
{
lean_object* v_d_1705_; lean_object* v___x_1706_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_d_1705_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_d_1705_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1706_ = lean_apply_1(v_aligned_1680_, v_d_1705_);
return v___x_1706_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1707_; lean_object* v_d_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_onlyNonCumulative_1707_ = lean_ctor_get_uint8(v_t_1672_, sizeof(void*)*2 + 8);
v_d_1708_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_d_1708_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1709_ = lean_box(v_onlyNonCumulative_1707_);
v___x_1710_ = lean_apply_2(v_unindented_1681_, v___x_1709_, v_d_1708_);
return v___x_1710_;
}
case 9:
{
lean_object* v_d_1711_; lean_object* v___x_1712_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_d_1711_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_d_1711_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1712_ = lean_apply_1(v_final_1682_, v_d_1711_);
return v___x_1712_;
}
case 10:
{
lean_object* v_d_1713_; lean_object* v___x_1714_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_d_1713_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_d_1713_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1714_ = lean_apply_1(v_initial_1683_, v_d_1713_);
return v___x_1714_;
}
case 11:
{
lean_object* v_d_1715_; lean_object* v___x_1716_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_d_1715_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_d_1715_);
lean_dec_ref_known(v_t_1672_, 2);
v___x_1716_ = lean_apply_1(v_free_1684_, v_d_1715_);
return v___x_1716_;
}
case 12:
{
lean_object* v_p_1717_; lean_object* v_d_1718_; lean_object* v___x_1719_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_p_1717_ = lean_ctor_get(v_t_1672_, 1);
lean_inc_ref(v_p_1717_);
v_d_1718_ = lean_ctor_get(v_t_1672_, 2);
lean_inc(v_d_1718_);
lean_dec_ref_known(v_t_1672_, 3);
v___x_1719_ = lean_apply_2(v_guarded_1685_, v_p_1717_, v_d_1718_);
return v___x_1719_;
}
case 13:
{
lean_object* v_cost_1720_; lean_object* v_d_1721_; lean_object* v___x_1722_; 
lean_dec(v_append_1688_);
lean_dec(v_either_1687_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_cost_1720_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_cost_1720_);
v_d_1721_ = lean_ctor_get(v_t_1672_, 2);
lean_inc(v_d_1721_);
lean_dec_ref_known(v_t_1672_, 3);
v___x_1722_ = lean_apply_2(v_costing_1686_, v_cost_1720_, v_d_1721_);
return v___x_1722_;
}
case 14:
{
lean_object* v_a_1723_; lean_object* v_b_1724_; lean_object* v___x_1725_; 
lean_dec(v_append_1688_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_a_1723_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_a_1723_);
v_b_1724_ = lean_ctor_get(v_t_1672_, 2);
lean_inc(v_b_1724_);
lean_dec_ref_known(v_t_1672_, 3);
v___x_1725_ = lean_apply_2(v_either_1687_, v_a_1723_, v_b_1724_);
return v___x_1725_;
}
default: 
{
lean_object* v_a_1726_; lean_object* v_b_1727_; lean_object* v___x_1728_; 
lean_dec(v_either_1687_);
lean_dec(v_costing_1686_);
lean_dec(v_guarded_1685_);
lean_dec(v_free_1684_);
lean_dec(v_initial_1683_);
lean_dec(v_final_1682_);
lean_dec(v_unindented_1681_);
lean_dec(v_aligned_1680_);
lean_dec(v_indented_1679_);
lean_dec(v_unflattenable_1678_);
lean_dec(v_flattened_1677_);
lean_dec(v_tagged_1676_);
lean_dec(v_text_1675_);
lean_dec(v_newline_1674_);
v_a_1726_ = lean_ctor_get(v_t_1672_, 1);
lean_inc(v_a_1726_);
v_b_1727_ = lean_ctor_get(v_t_1672_, 2);
lean_inc(v_b_1727_);
lean_dec_ref_known(v_t_1672_, 3);
v___x_1728_ = lean_apply_2(v_append_1688_, v_a_1726_, v_b_1727_);
return v___x_1728_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___redArg___boxed(lean_object** _args){
lean_object* v_t_1729_ = _args[0];
lean_object* v_failure_1730_ = _args[1];
lean_object* v_newline_1731_ = _args[2];
lean_object* v_text_1732_ = _args[3];
lean_object* v_tagged_1733_ = _args[4];
lean_object* v_flattened_1734_ = _args[5];
lean_object* v_unflattenable_1735_ = _args[6];
lean_object* v_indented_1736_ = _args[7];
lean_object* v_aligned_1737_ = _args[8];
lean_object* v_unindented_1738_ = _args[9];
lean_object* v_final_1739_ = _args[10];
lean_object* v_initial_1740_ = _args[11];
lean_object* v_free_1741_ = _args[12];
lean_object* v_guarded_1742_ = _args[13];
lean_object* v_costing_1743_ = _args[14];
lean_object* v_either_1744_ = _args[15];
lean_object* v_append_1745_ = _args[16];
_start:
{
lean_object* v_res_1746_; 
v_res_1746_ = l_Lean_Fmt_Doc_casesOn___override___redArg(v_t_1729_, v_failure_1730_, v_newline_1731_, v_text_1732_, v_tagged_1733_, v_flattened_1734_, v_unflattenable_1735_, v_indented_1736_, v_aligned_1737_, v_unindented_1738_, v_final_1739_, v_initial_1740_, v_free_1741_, v_guarded_1742_, v_costing_1743_, v_either_1744_, v_append_1745_);
lean_dec(v_failure_1730_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override(lean_object* v_00_u03c4_1747_, lean_object* v_motive_1748_, lean_object* v_t_1749_, lean_object* v_failure_1750_, lean_object* v_newline_1751_, lean_object* v_text_1752_, lean_object* v_tagged_1753_, lean_object* v_flattened_1754_, lean_object* v_unflattenable_1755_, lean_object* v_indented_1756_, lean_object* v_aligned_1757_, lean_object* v_unindented_1758_, lean_object* v_final_1759_, lean_object* v_initial_1760_, lean_object* v_free_1761_, lean_object* v_guarded_1762_, lean_object* v_costing_1763_, lean_object* v_either_1764_, lean_object* v_append_1765_){
_start:
{
switch(lean_obj_tag(v_t_1749_))
{
case 0:
{
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
lean_inc(v_failure_1750_);
return v_failure_1750_;
}
case 1:
{
lean_object* v_f_1766_; lean_object* v___x_1767_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
v_f_1766_ = lean_ctor_get(v_t_1749_, 1);
lean_inc_ref(v_f_1766_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1767_ = lean_apply_1(v_newline_1751_, v_f_1766_);
return v___x_1767_;
}
case 2:
{
lean_object* v_s_1768_; lean_object* v___x_1769_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_newline_1751_);
v_s_1768_ = lean_ctor_get(v_t_1749_, 1);
lean_inc_ref(v_s_1768_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1769_ = lean_apply_1(v_text_1752_, v_s_1768_);
return v___x_1769_;
}
case 3:
{
lean_object* v_id_1770_; lean_object* v_d_1771_; lean_object* v___x_1772_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_id_1770_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_id_1770_);
v_d_1771_ = lean_ctor_get(v_t_1749_, 2);
lean_inc(v_d_1771_);
lean_dec_ref_known(v_t_1749_, 3);
v___x_1772_ = lean_apply_2(v_tagged_1753_, v_id_1770_, v_d_1771_);
return v___x_1772_;
}
case 4:
{
lean_object* v_d_1773_; lean_object* v___x_1774_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_d_1773_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_d_1773_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1774_ = lean_apply_1(v_flattened_1754_, v_d_1773_);
return v___x_1774_;
}
case 5:
{
lean_object* v_d_1775_; lean_object* v___x_1776_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_d_1775_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_d_1775_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1776_ = lean_apply_1(v_unflattenable_1755_, v_d_1775_);
return v___x_1776_;
}
case 6:
{
lean_object* v_n_1777_; uint8_t v_isCumulative_1778_; lean_object* v_d_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_n_1777_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_n_1777_);
v_isCumulative_1778_ = lean_ctor_get_uint8(v_t_1749_, sizeof(void*)*3 + 8);
v_d_1779_ = lean_ctor_get(v_t_1749_, 2);
lean_inc(v_d_1779_);
lean_dec_ref_known(v_t_1749_, 3);
v___x_1780_ = lean_box(v_isCumulative_1778_);
v___x_1781_ = lean_apply_3(v_indented_1756_, v_n_1777_, v___x_1780_, v_d_1779_);
return v___x_1781_;
}
case 7:
{
lean_object* v_d_1782_; lean_object* v___x_1783_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_d_1782_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_d_1782_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1783_ = lean_apply_1(v_aligned_1757_, v_d_1782_);
return v___x_1783_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1784_; lean_object* v_d_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_onlyNonCumulative_1784_ = lean_ctor_get_uint8(v_t_1749_, sizeof(void*)*2 + 8);
v_d_1785_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_d_1785_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1786_ = lean_box(v_onlyNonCumulative_1784_);
v___x_1787_ = lean_apply_2(v_unindented_1758_, v___x_1786_, v_d_1785_);
return v___x_1787_;
}
case 9:
{
lean_object* v_d_1788_; lean_object* v___x_1789_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_d_1788_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_d_1788_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1789_ = lean_apply_1(v_final_1759_, v_d_1788_);
return v___x_1789_;
}
case 10:
{
lean_object* v_d_1790_; lean_object* v___x_1791_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_d_1790_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_d_1790_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1791_ = lean_apply_1(v_initial_1760_, v_d_1790_);
return v___x_1791_;
}
case 11:
{
lean_object* v_d_1792_; lean_object* v___x_1793_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_d_1792_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_d_1792_);
lean_dec_ref_known(v_t_1749_, 2);
v___x_1793_ = lean_apply_1(v_free_1761_, v_d_1792_);
return v___x_1793_;
}
case 12:
{
lean_object* v_p_1794_; lean_object* v_d_1795_; lean_object* v___x_1796_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_p_1794_ = lean_ctor_get(v_t_1749_, 1);
lean_inc_ref(v_p_1794_);
v_d_1795_ = lean_ctor_get(v_t_1749_, 2);
lean_inc(v_d_1795_);
lean_dec_ref_known(v_t_1749_, 3);
v___x_1796_ = lean_apply_2(v_guarded_1762_, v_p_1794_, v_d_1795_);
return v___x_1796_;
}
case 13:
{
lean_object* v_cost_1797_; lean_object* v_d_1798_; lean_object* v___x_1799_; 
lean_dec(v_append_1765_);
lean_dec(v_either_1764_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_cost_1797_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_cost_1797_);
v_d_1798_ = lean_ctor_get(v_t_1749_, 2);
lean_inc(v_d_1798_);
lean_dec_ref_known(v_t_1749_, 3);
v___x_1799_ = lean_apply_2(v_costing_1763_, v_cost_1797_, v_d_1798_);
return v___x_1799_;
}
case 14:
{
lean_object* v_a_1800_; lean_object* v_b_1801_; lean_object* v___x_1802_; 
lean_dec(v_append_1765_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_a_1800_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_a_1800_);
v_b_1801_ = lean_ctor_get(v_t_1749_, 2);
lean_inc(v_b_1801_);
lean_dec_ref_known(v_t_1749_, 3);
v___x_1802_ = lean_apply_2(v_either_1764_, v_a_1800_, v_b_1801_);
return v___x_1802_;
}
default: 
{
lean_object* v_a_1803_; lean_object* v_b_1804_; lean_object* v___x_1805_; 
lean_dec(v_either_1764_);
lean_dec(v_costing_1763_);
lean_dec(v_guarded_1762_);
lean_dec(v_free_1761_);
lean_dec(v_initial_1760_);
lean_dec(v_final_1759_);
lean_dec(v_unindented_1758_);
lean_dec(v_aligned_1757_);
lean_dec(v_indented_1756_);
lean_dec(v_unflattenable_1755_);
lean_dec(v_flattened_1754_);
lean_dec(v_tagged_1753_);
lean_dec(v_text_1752_);
lean_dec(v_newline_1751_);
v_a_1803_ = lean_ctor_get(v_t_1749_, 1);
lean_inc(v_a_1803_);
v_b_1804_ = lean_ctor_get(v_t_1749_, 2);
lean_inc(v_b_1804_);
lean_dec_ref_known(v_t_1749_, 3);
v___x_1805_ = lean_apply_2(v_append_1765_, v_a_1803_, v_b_1804_);
return v___x_1805_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___boxed(lean_object** _args){
lean_object* v_00_u03c4_1806_ = _args[0];
lean_object* v_motive_1807_ = _args[1];
lean_object* v_t_1808_ = _args[2];
lean_object* v_failure_1809_ = _args[3];
lean_object* v_newline_1810_ = _args[4];
lean_object* v_text_1811_ = _args[5];
lean_object* v_tagged_1812_ = _args[6];
lean_object* v_flattened_1813_ = _args[7];
lean_object* v_unflattenable_1814_ = _args[8];
lean_object* v_indented_1815_ = _args[9];
lean_object* v_aligned_1816_ = _args[10];
lean_object* v_unindented_1817_ = _args[11];
lean_object* v_final_1818_ = _args[12];
lean_object* v_initial_1819_ = _args[13];
lean_object* v_free_1820_ = _args[14];
lean_object* v_guarded_1821_ = _args[15];
lean_object* v_costing_1822_ = _args[16];
lean_object* v_either_1823_ = _args[17];
lean_object* v_append_1824_ = _args[18];
_start:
{
lean_object* v_res_1825_; 
v_res_1825_ = l_Lean_Fmt_Doc_casesOn___override(v_00_u03c4_1806_, v_motive_1807_, v_t_1808_, v_failure_1809_, v_newline_1810_, v_text_1811_, v_tagged_1812_, v_flattened_1813_, v_unflattenable_1814_, v_indented_1815_, v_aligned_1816_, v_unindented_1817_, v_final_1818_, v_initial_1819_, v_free_1820_, v_guarded_1821_, v_costing_1822_, v_either_1823_, v_append_1824_);
lean_dec(v_failure_1809_);
return v_res_1825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override___redArg(){
_start:
{
lean_object* v___x_1827_; 
v___x_1827_ = lean_box(0);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override___redArg___boxed(lean_object* v___dummy_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l_Lean_Fmt_Doc_failure___override___redArg();
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override(lean_object* v_00_u03c4_1830_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = lean_box(0);
return v___x_1831_;
}
}
static uint16_t _init_l_Lean_Fmt_Doc_newline___override___redArg___closed__1(void){
_start:
{
uint16_t v___x_1834_; uint16_t v___x_1835_; 
v___x_1834_ = l_Lean_Fmt_newlineFailureSet;
v___x_1835_ = lean_uint16_complement(v___x_1834_);
return v___x_1835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline___override___redArg(lean_object* v_f_1836_){
_start:
{
uint16_t v___x_1837_; lean_object* v___x_1838_; uint8_t v___y_1840_; uint8_t v___y_1841_; lean_object* v___x_1846_; lean_object* v___x_1847_; uint8_t v___x_1848_; uint8_t v___y_1850_; 
v___x_1837_ = l_Lean_Fmt_newlineFailureSet;
v___x_1838_ = ((lean_object*)(l_Lean_Fmt_Doc_newline___override___redArg___closed__0));
v___x_1846_ = lean_string_utf8_byte_size(v_f_1836_);
v___x_1847_ = lean_unsigned_to_nat(0u);
v___x_1848_ = lean_nat_dec_eq(v___x_1846_, v___x_1847_);
if (v___x_1848_ == 0)
{
uint8_t v___x_1853_; 
v___x_1853_ = 2;
v___y_1850_ = v___x_1853_;
goto v___jp_1849_;
}
else
{
uint8_t v___x_1854_; 
v___x_1854_ = 1;
v___y_1850_ = v___x_1854_;
goto v___jp_1849_;
}
v___jp_1839_:
{
uint8_t v___x_1842_; uint16_t v___x_1843_; uint8_t v___x_1844_; lean_object* v___x_1845_; 
v___x_1842_ = 1;
v___x_1843_ = lean_uint16_once(&l_Lean_Fmt_Doc_newline___override___redArg___closed__1, &l_Lean_Fmt_Doc_newline___override___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_newline___override___redArg___closed__1);
v___x_1844_ = 0;
v___x_1845_ = lean_alloc_ctor(1, 2, 8);
lean_ctor_set(v___x_1845_, 0, v___x_1838_);
lean_ctor_set(v___x_1845_, 1, v_f_1836_);
lean_ctor_set_uint16(v___x_1845_, sizeof(void*)*2, v___x_1837_);
lean_ctor_set_uint8(v___x_1845_, sizeof(void*)*2 + 4, v___y_1840_);
lean_ctor_set_uint8(v___x_1845_, sizeof(void*)*2 + 5, v___y_1841_);
lean_ctor_set_uint8(v___x_1845_, sizeof(void*)*2 + 6, v___x_1842_);
lean_ctor_set_uint16(v___x_1845_, sizeof(void*)*2 + 2, v___x_1843_);
lean_ctor_set_uint8(v___x_1845_, sizeof(void*)*2 + 7, v___x_1844_);
return v___x_1845_;
}
v___jp_1849_:
{
if (v___x_1848_ == 0)
{
uint8_t v___x_1851_; 
v___x_1851_ = 0;
v___y_1840_ = v___y_1850_;
v___y_1841_ = v___x_1851_;
goto v___jp_1839_;
}
else
{
uint8_t v___x_1852_; 
v___x_1852_ = 1;
v___y_1840_ = v___y_1850_;
v___y_1841_ = v___x_1852_;
goto v___jp_1839_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline___override(lean_object* v_00_u03c4_1855_, lean_object* v_f_1856_){
_start:
{
lean_object* v___x_1857_; 
v___x_1857_ = l_Lean_Fmt_Doc_newline___override___redArg(v_f_1856_);
return v___x_1857_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_atomicness___override___redArg(lean_object* v_x_1858_){
_start:
{
switch(lean_obj_tag(v_x_1858_))
{
case 0:
{
uint8_t v___x_1859_; 
v___x_1859_ = 0;
return v___x_1859_;
}
case 3:
{
uint8_t v_atomicness_1860_; 
v_atomicness_1860_ = lean_ctor_get_uint8(v_x_1858_, sizeof(void*)*3 + 6);
return v_atomicness_1860_;
}
case 6:
{
uint8_t v_atomicness_1861_; 
v_atomicness_1861_ = lean_ctor_get_uint8(v_x_1858_, sizeof(void*)*3 + 6);
return v_atomicness_1861_;
}
case 12:
{
uint8_t v_atomicness_1862_; 
v_atomicness_1862_ = lean_ctor_get_uint8(v_x_1858_, sizeof(void*)*3 + 6);
return v_atomicness_1862_;
}
case 13:
{
uint8_t v_atomicness_1863_; 
v_atomicness_1863_ = lean_ctor_get_uint8(v_x_1858_, sizeof(void*)*3 + 6);
return v_atomicness_1863_;
}
case 14:
{
uint8_t v_atomicness_1864_; 
v_atomicness_1864_ = lean_ctor_get_uint8(v_x_1858_, sizeof(void*)*3 + 6);
return v_atomicness_1864_;
}
case 15:
{
uint8_t v_atomicness_1865_; 
v_atomicness_1865_ = lean_ctor_get_uint8(v_x_1858_, sizeof(void*)*3 + 6);
return v_atomicness_1865_;
}
default: 
{
uint8_t v_atomicness_1866_; 
v_atomicness_1866_ = lean_ctor_get_uint8(v_x_1858_, sizeof(void*)*2 + 6);
return v_atomicness_1866_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_atomicness___override___redArg___boxed(lean_object* v_x_1867_){
_start:
{
uint8_t v_res_1868_; lean_object* v_r_1869_; 
v_res_1868_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_x_1867_);
lean_dec(v_x_1867_);
v_r_1869_ = lean_box(v_res_1868_);
return v_r_1869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(lean_object* v_x_1870_){
_start:
{
if (lean_obj_tag(v_x_1870_) == 0)
{
lean_object* v___x_1871_; 
v___x_1871_ = lean_box(0);
return v___x_1871_;
}
else
{
lean_object* v_maxNewlineCount_x3f_1872_; 
v_maxNewlineCount_x3f_1872_ = lean_ctor_get(v_x_1870_, 0);
lean_inc(v_maxNewlineCount_x3f_1872_);
return v_maxNewlineCount_x3f_1872_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg___boxed(lean_object* v_x_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_x_1873_);
lean_dec(v_x_1873_);
return v_res_1874_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(lean_object* v_x_1875_){
_start:
{
switch(lean_obj_tag(v_x_1875_))
{
case 0:
{
uint8_t v___x_1876_; 
v___x_1876_ = 1;
return v___x_1876_;
}
case 3:
{
uint8_t v_alwaysNonEmptiness_1877_; 
v_alwaysNonEmptiness_1877_ = lean_ctor_get_uint8(v_x_1875_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1877_;
}
case 6:
{
uint8_t v_alwaysNonEmptiness_1878_; 
v_alwaysNonEmptiness_1878_ = lean_ctor_get_uint8(v_x_1875_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1878_;
}
case 12:
{
uint8_t v_alwaysNonEmptiness_1879_; 
v_alwaysNonEmptiness_1879_ = lean_ctor_get_uint8(v_x_1875_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1879_;
}
case 13:
{
uint8_t v_alwaysNonEmptiness_1880_; 
v_alwaysNonEmptiness_1880_ = lean_ctor_get_uint8(v_x_1875_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1880_;
}
case 14:
{
uint8_t v_alwaysNonEmptiness_1881_; 
v_alwaysNonEmptiness_1881_ = lean_ctor_get_uint8(v_x_1875_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1881_;
}
case 15:
{
uint8_t v_alwaysNonEmptiness_1882_; 
v_alwaysNonEmptiness_1882_ = lean_ctor_get_uint8(v_x_1875_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1882_;
}
default: 
{
uint8_t v_alwaysNonEmptiness_1883_; 
v_alwaysNonEmptiness_1883_ = lean_ctor_get_uint8(v_x_1875_, sizeof(void*)*2 + 5);
return v_alwaysNonEmptiness_1883_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg___boxed(lean_object* v_x_1884_){
_start:
{
uint8_t v_res_1885_; lean_object* v_r_1886_; 
v_res_1885_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_x_1884_);
lean_dec(v_x_1884_);
v_r_1886_ = lean_box(v_res_1885_);
return v_r_1886_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_neverFailsSet___override___redArg(lean_object* v_x_1887_){
_start:
{
switch(lean_obj_tag(v_x_1887_))
{
case 0:
{
uint16_t v___x_1888_; 
v___x_1888_ = 0;
return v___x_1888_;
}
case 3:
{
uint16_t v_neverFailsSet_1889_; 
v_neverFailsSet_1889_ = lean_ctor_get_uint16(v_x_1887_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1889_;
}
case 6:
{
uint16_t v_neverFailsSet_1890_; 
v_neverFailsSet_1890_ = lean_ctor_get_uint16(v_x_1887_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1890_;
}
case 12:
{
uint16_t v_neverFailsSet_1891_; 
v_neverFailsSet_1891_ = lean_ctor_get_uint16(v_x_1887_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1891_;
}
case 13:
{
uint16_t v_neverFailsSet_1892_; 
v_neverFailsSet_1892_ = lean_ctor_get_uint16(v_x_1887_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1892_;
}
case 14:
{
uint16_t v_neverFailsSet_1893_; 
v_neverFailsSet_1893_ = lean_ctor_get_uint16(v_x_1887_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1893_;
}
case 15:
{
uint16_t v_neverFailsSet_1894_; 
v_neverFailsSet_1894_ = lean_ctor_get_uint16(v_x_1887_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1894_;
}
default: 
{
uint16_t v_neverFailsSet_1895_; 
v_neverFailsSet_1895_ = lean_ctor_get_uint16(v_x_1887_, sizeof(void*)*2 + 2);
return v_neverFailsSet_1895_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFailsSet___override___redArg___boxed(lean_object* v_x_1896_){
_start:
{
uint16_t v_res_1897_; lean_object* v_r_1898_; 
v_res_1897_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_x_1896_);
lean_dec(v_x_1896_);
v_r_1898_ = lean_box(v_res_1897_);
return v_r_1898_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_containsGuarded___override___redArg(lean_object* v_x_1899_){
_start:
{
switch(lean_obj_tag(v_x_1899_))
{
case 0:
{
uint8_t v___x_1900_; 
v___x_1900_ = 0;
return v___x_1900_;
}
case 3:
{
uint8_t v_containsGuarded_1901_; 
v_containsGuarded_1901_ = lean_ctor_get_uint8(v_x_1899_, sizeof(void*)*3 + 7);
return v_containsGuarded_1901_;
}
case 6:
{
uint8_t v_containsGuarded_1902_; 
v_containsGuarded_1902_ = lean_ctor_get_uint8(v_x_1899_, sizeof(void*)*3 + 7);
return v_containsGuarded_1902_;
}
case 12:
{
uint8_t v_containsGuarded_1903_; 
v_containsGuarded_1903_ = lean_ctor_get_uint8(v_x_1899_, sizeof(void*)*3 + 7);
return v_containsGuarded_1903_;
}
case 13:
{
uint8_t v_containsGuarded_1904_; 
v_containsGuarded_1904_ = lean_ctor_get_uint8(v_x_1899_, sizeof(void*)*3 + 7);
return v_containsGuarded_1904_;
}
case 14:
{
uint8_t v_containsGuarded_1905_; 
v_containsGuarded_1905_ = lean_ctor_get_uint8(v_x_1899_, sizeof(void*)*3 + 7);
return v_containsGuarded_1905_;
}
case 15:
{
uint8_t v_containsGuarded_1906_; 
v_containsGuarded_1906_ = lean_ctor_get_uint8(v_x_1899_, sizeof(void*)*3 + 7);
return v_containsGuarded_1906_;
}
default: 
{
uint8_t v_containsGuarded_1907_; 
v_containsGuarded_1907_ = lean_ctor_get_uint8(v_x_1899_, sizeof(void*)*2 + 7);
return v_containsGuarded_1907_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_containsGuarded___override___redArg___boxed(lean_object* v_x_1908_){
_start:
{
uint8_t v_res_1909_; lean_object* v_r_1910_; 
v_res_1909_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_x_1908_);
lean_dec(v_x_1908_);
v_r_1910_ = lean_box(v_res_1909_);
return v_r_1910_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(lean_object* v_x_1911_){
_start:
{
switch(lean_obj_tag(v_x_1911_))
{
case 0:
{
uint8_t v___x_1912_; 
v___x_1912_ = 2;
return v___x_1912_;
}
case 3:
{
uint8_t v_alwaysEmptiness_1913_; 
v_alwaysEmptiness_1913_ = lean_ctor_get_uint8(v_x_1911_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1913_;
}
case 6:
{
uint8_t v_alwaysEmptiness_1914_; 
v_alwaysEmptiness_1914_ = lean_ctor_get_uint8(v_x_1911_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1914_;
}
case 12:
{
uint8_t v_alwaysEmptiness_1915_; 
v_alwaysEmptiness_1915_ = lean_ctor_get_uint8(v_x_1911_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1915_;
}
case 13:
{
uint8_t v_alwaysEmptiness_1916_; 
v_alwaysEmptiness_1916_ = lean_ctor_get_uint8(v_x_1911_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1916_;
}
case 14:
{
uint8_t v_alwaysEmptiness_1917_; 
v_alwaysEmptiness_1917_ = lean_ctor_get_uint8(v_x_1911_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1917_;
}
case 15:
{
uint8_t v_alwaysEmptiness_1918_; 
v_alwaysEmptiness_1918_ = lean_ctor_get_uint8(v_x_1911_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1918_;
}
default: 
{
uint8_t v_alwaysEmptiness_1919_; 
v_alwaysEmptiness_1919_ = lean_ctor_get_uint8(v_x_1911_, sizeof(void*)*2 + 4);
return v_alwaysEmptiness_1919_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg___boxed(lean_object* v_x_1920_){
_start:
{
uint8_t v_res_1921_; lean_object* v_r_1922_; 
v_res_1921_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_x_1920_);
lean_dec(v_x_1920_);
v_r_1922_ = lean_box(v_res_1921_);
return v_r_1922_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_failureSet___override___redArg(lean_object* v_x_1923_){
_start:
{
switch(lean_obj_tag(v_x_1923_))
{
case 0:
{
uint16_t v___x_1924_; 
v___x_1924_ = 65535;
return v___x_1924_;
}
case 3:
{
uint16_t v_failureSet_1925_; 
v_failureSet_1925_ = lean_ctor_get_uint16(v_x_1923_, sizeof(void*)*3);
return v_failureSet_1925_;
}
case 6:
{
uint16_t v_failureSet_1926_; 
v_failureSet_1926_ = lean_ctor_get_uint16(v_x_1923_, sizeof(void*)*3);
return v_failureSet_1926_;
}
case 12:
{
uint16_t v_failureSet_1927_; 
v_failureSet_1927_ = lean_ctor_get_uint16(v_x_1923_, sizeof(void*)*3);
return v_failureSet_1927_;
}
case 13:
{
uint16_t v_failureSet_1928_; 
v_failureSet_1928_ = lean_ctor_get_uint16(v_x_1923_, sizeof(void*)*3);
return v_failureSet_1928_;
}
case 14:
{
uint16_t v_failureSet_1929_; 
v_failureSet_1929_ = lean_ctor_get_uint16(v_x_1923_, sizeof(void*)*3);
return v_failureSet_1929_;
}
case 15:
{
uint16_t v_failureSet_1930_; 
v_failureSet_1930_ = lean_ctor_get_uint16(v_x_1923_, sizeof(void*)*3);
return v_failureSet_1930_;
}
default: 
{
uint16_t v_failureSet_1931_; 
v_failureSet_1931_ = lean_ctor_get_uint16(v_x_1923_, sizeof(void*)*2);
return v_failureSet_1931_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failureSet___override___redArg___boxed(lean_object* v_x_1932_){
_start:
{
uint16_t v_res_1933_; lean_object* v_r_1934_; 
v_res_1933_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_x_1932_);
lean_dec(v_x_1932_);
v_r_1934_ = lean_box(v_res_1933_);
return v_r_1934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged___override___redArg(lean_object* v_id_1935_, lean_object* v_d_1936_){
_start:
{
uint16_t v___x_1937_; lean_object* v___x_1938_; uint8_t v___x_1939_; uint8_t v___x_1940_; uint8_t v___x_1941_; uint16_t v___x_1942_; uint8_t v___x_1943_; lean_object* v___x_1944_; 
v___x_1937_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1936_);
v___x_1938_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1936_);
v___x_1939_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1936_);
v___x_1940_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1936_);
v___x_1941_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1936_);
v___x_1942_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1936_);
v___x_1943_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1936_);
v___x_1944_ = lean_alloc_ctor(3, 3, 8);
lean_ctor_set(v___x_1944_, 0, v___x_1938_);
lean_ctor_set(v___x_1944_, 1, v_id_1935_);
lean_ctor_set(v___x_1944_, 2, v_d_1936_);
lean_ctor_set_uint16(v___x_1944_, sizeof(void*)*3, v___x_1937_);
lean_ctor_set_uint8(v___x_1944_, sizeof(void*)*3 + 4, v___x_1939_);
lean_ctor_set_uint8(v___x_1944_, sizeof(void*)*3 + 5, v___x_1940_);
lean_ctor_set_uint8(v___x_1944_, sizeof(void*)*3 + 6, v___x_1941_);
lean_ctor_set_uint16(v___x_1944_, sizeof(void*)*3 + 2, v___x_1942_);
lean_ctor_set_uint8(v___x_1944_, sizeof(void*)*3 + 7, v___x_1943_);
return v___x_1944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged___override(lean_object* v_00_u03c4_1945_, lean_object* v_id_1946_, lean_object* v_d_1947_){
_start:
{
lean_object* v___x_1948_; 
v___x_1948_ = l_Lean_Fmt_Doc_tagged___override___redArg(v_id_1946_, v_d_1947_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened___override___redArg(lean_object* v_d_1951_){
_start:
{
uint16_t v___x_1952_; lean_object* v___x_1953_; uint8_t v___y_1955_; uint8_t v___y_1956_; uint8_t v___y_1957_; uint8_t v___y_1961_; uint8_t v___x_1966_; 
v___x_1952_ = 0;
v___x_1953_ = ((lean_object*)(l_Lean_Fmt_Doc_flattened___override___redArg___closed__0));
v___x_1966_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1951_);
if (v___x_1966_ == 1)
{
uint8_t v___x_1967_; 
v___x_1967_ = 0;
v___y_1961_ = v___x_1967_;
goto v___jp_1960_;
}
else
{
v___y_1961_ = v___x_1966_;
goto v___jp_1960_;
}
v___jp_1954_:
{
uint8_t v___x_1958_; lean_object* v___x_1959_; 
v___x_1958_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1951_);
v___x_1959_ = lean_alloc_ctor(4, 2, 8);
lean_ctor_set(v___x_1959_, 0, v___x_1953_);
lean_ctor_set(v___x_1959_, 1, v_d_1951_);
lean_ctor_set_uint16(v___x_1959_, sizeof(void*)*2, v___x_1952_);
lean_ctor_set_uint8(v___x_1959_, sizeof(void*)*2 + 4, v___y_1955_);
lean_ctor_set_uint8(v___x_1959_, sizeof(void*)*2 + 5, v___y_1956_);
lean_ctor_set_uint8(v___x_1959_, sizeof(void*)*2 + 6, v___y_1957_);
lean_ctor_set_uint16(v___x_1959_, sizeof(void*)*2 + 2, v___x_1952_);
lean_ctor_set_uint8(v___x_1959_, sizeof(void*)*2 + 7, v___x_1958_);
return v___x_1959_;
}
v___jp_1960_:
{
uint8_t v___x_1962_; uint8_t v___x_1963_; 
v___x_1962_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1951_);
v___x_1963_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1951_);
switch(v___x_1963_)
{
case 1:
{
uint8_t v___x_1964_; 
v___x_1964_ = 0;
v___y_1955_ = v___y_1961_;
v___y_1956_ = v___x_1962_;
v___y_1957_ = v___x_1964_;
goto v___jp_1954_;
}
case 3:
{
uint8_t v___x_1965_; 
v___x_1965_ = 2;
v___y_1955_ = v___y_1961_;
v___y_1956_ = v___x_1962_;
v___y_1957_ = v___x_1965_;
goto v___jp_1954_;
}
default: 
{
v___y_1955_ = v___y_1961_;
v___y_1956_ = v___x_1962_;
v___y_1957_ = v___x_1963_;
goto v___jp_1954_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened___override(lean_object* v_00_u03c4_1968_, lean_object* v_d_1969_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_d_1969_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable___override___redArg(lean_object* v_d_1971_){
_start:
{
uint16_t v___x_1972_; lean_object* v___y_1974_; uint8_t v___y_1975_; uint8_t v___y_1976_; uint8_t v___y_1977_; lean_object* v___y_1981_; uint8_t v___y_1982_; lean_object* v___y_1988_; lean_object* v___y_1992_; lean_object* v___x_1994_; 
v___x_1972_ = 0;
v___x_1994_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1971_);
if (lean_obj_tag(v___x_1994_) == 0)
{
v___y_1988_ = v___x_1994_;
goto v___jp_1987_;
}
else
{
lean_object* v_val_1995_; lean_object* v___x_1996_; uint8_t v___x_1997_; 
v_val_1995_ = lean_ctor_get(v___x_1994_, 0);
lean_inc(v_val_1995_);
lean_dec_ref_known(v___x_1994_, 1);
v___x_1996_ = lean_unsigned_to_nat(1u);
v___x_1997_ = lean_nat_dec_le(v___x_1996_, v_val_1995_);
if (v___x_1997_ == 0)
{
lean_dec(v_val_1995_);
v___y_1992_ = v___x_1996_;
goto v___jp_1991_;
}
else
{
v___y_1992_ = v_val_1995_;
goto v___jp_1991_;
}
}
v___jp_1973_:
{
uint8_t v___x_1978_; lean_object* v___x_1979_; 
v___x_1978_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1971_);
v___x_1979_ = lean_alloc_ctor(5, 2, 8);
lean_ctor_set(v___x_1979_, 0, v___y_1974_);
lean_ctor_set(v___x_1979_, 1, v_d_1971_);
lean_ctor_set_uint16(v___x_1979_, sizeof(void*)*2, v___x_1972_);
lean_ctor_set_uint8(v___x_1979_, sizeof(void*)*2 + 4, v___y_1975_);
lean_ctor_set_uint8(v___x_1979_, sizeof(void*)*2 + 5, v___y_1976_);
lean_ctor_set_uint8(v___x_1979_, sizeof(void*)*2 + 6, v___y_1977_);
lean_ctor_set_uint16(v___x_1979_, sizeof(void*)*2 + 2, v___x_1972_);
lean_ctor_set_uint8(v___x_1979_, sizeof(void*)*2 + 7, v___x_1978_);
return v___x_1979_;
}
v___jp_1980_:
{
uint8_t v___x_1983_; uint8_t v___x_1984_; 
v___x_1983_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1971_);
v___x_1984_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1971_);
switch(v___x_1984_)
{
case 1:
{
uint8_t v___x_1985_; 
v___x_1985_ = 4;
v___y_1974_ = v___y_1981_;
v___y_1975_ = v___y_1982_;
v___y_1976_ = v___x_1983_;
v___y_1977_ = v___x_1985_;
goto v___jp_1973_;
}
case 3:
{
uint8_t v___x_1986_; 
v___x_1986_ = 4;
v___y_1974_ = v___y_1981_;
v___y_1975_ = v___y_1982_;
v___y_1976_ = v___x_1983_;
v___y_1977_ = v___x_1986_;
goto v___jp_1973_;
}
default: 
{
v___y_1974_ = v___y_1981_;
v___y_1975_ = v___y_1982_;
v___y_1976_ = v___x_1983_;
v___y_1977_ = v___x_1984_;
goto v___jp_1973_;
}
}
}
v___jp_1987_:
{
uint8_t v___x_1989_; 
v___x_1989_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1971_);
if (v___x_1989_ == 1)
{
uint8_t v___x_1990_; 
v___x_1990_ = 2;
v___y_1981_ = v___y_1988_;
v___y_1982_ = v___x_1990_;
goto v___jp_1980_;
}
else
{
v___y_1981_ = v___y_1988_;
v___y_1982_ = v___x_1989_;
goto v___jp_1980_;
}
}
v___jp_1991_:
{
lean_object* v___x_1993_; 
v___x_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1993_, 0, v___y_1992_);
v___y_1988_ = v___x_1993_;
goto v___jp_1987_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable___override(lean_object* v_00_u03c4_1998_, lean_object* v_d_1999_){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = l_Lean_Fmt_Doc_unflattenable___override___redArg(v_d_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___redArg(lean_object* v_n_2001_, uint8_t v_isCumulative_2002_, lean_object* v_d_2003_){
_start:
{
uint16_t v___x_2004_; lean_object* v___x_2005_; uint8_t v___x_2006_; uint8_t v___x_2007_; uint8_t v___x_2008_; uint16_t v___x_2009_; uint8_t v___x_2010_; lean_object* v___x_2011_; 
v___x_2004_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2003_);
v___x_2005_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2003_);
v___x_2006_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2003_);
v___x_2007_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2003_);
v___x_2008_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2003_);
v___x_2009_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2003_);
v___x_2010_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2003_);
v___x_2011_ = lean_alloc_ctor(6, 3, 9);
lean_ctor_set(v___x_2011_, 0, v___x_2005_);
lean_ctor_set(v___x_2011_, 1, v_n_2001_);
lean_ctor_set(v___x_2011_, 2, v_d_2003_);
lean_ctor_set_uint16(v___x_2011_, sizeof(void*)*3, v___x_2004_);
lean_ctor_set_uint8(v___x_2011_, sizeof(void*)*3 + 4, v___x_2006_);
lean_ctor_set_uint8(v___x_2011_, sizeof(void*)*3 + 5, v___x_2007_);
lean_ctor_set_uint8(v___x_2011_, sizeof(void*)*3 + 6, v___x_2008_);
lean_ctor_set_uint16(v___x_2011_, sizeof(void*)*3 + 2, v___x_2009_);
lean_ctor_set_uint8(v___x_2011_, sizeof(void*)*3 + 7, v___x_2010_);
lean_ctor_set_uint8(v___x_2011_, sizeof(void*)*3 + 8, v_isCumulative_2002_);
return v___x_2011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___redArg___boxed(lean_object* v_n_2012_, lean_object* v_isCumulative_2013_, lean_object* v_d_2014_){
_start:
{
uint8_t v_isCumulative_boxed_2015_; lean_object* v_res_2016_; 
v_isCumulative_boxed_2015_ = lean_unbox(v_isCumulative_2013_);
v_res_2016_ = l_Lean_Fmt_Doc_indented___override___redArg(v_n_2012_, v_isCumulative_boxed_2015_, v_d_2014_);
return v_res_2016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override(lean_object* v_00_u03c4_2017_, lean_object* v_n_2018_, uint8_t v_isCumulative_2019_, lean_object* v_d_2020_){
_start:
{
lean_object* v___x_2021_; 
v___x_2021_ = l_Lean_Fmt_Doc_indented___override___redArg(v_n_2018_, v_isCumulative_2019_, v_d_2020_);
return v___x_2021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___boxed(lean_object* v_00_u03c4_2022_, lean_object* v_n_2023_, lean_object* v_isCumulative_2024_, lean_object* v_d_2025_){
_start:
{
uint8_t v_isCumulative_boxed_2026_; lean_object* v_res_2027_; 
v_isCumulative_boxed_2026_ = lean_unbox(v_isCumulative_2024_);
v_res_2027_ = l_Lean_Fmt_Doc_indented___override(v_00_u03c4_2022_, v_n_2023_, v_isCumulative_boxed_2026_, v_d_2025_);
return v_res_2027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned___override___redArg(lean_object* v_d_2028_){
_start:
{
uint16_t v___x_2029_; lean_object* v___x_2030_; uint8_t v___x_2031_; uint8_t v___x_2032_; uint8_t v___x_2033_; uint16_t v___x_2034_; uint8_t v___x_2035_; lean_object* v___x_2036_; 
v___x_2029_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2028_);
v___x_2030_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2028_);
v___x_2031_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2028_);
v___x_2032_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2028_);
v___x_2033_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2028_);
v___x_2034_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2028_);
v___x_2035_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2028_);
v___x_2036_ = lean_alloc_ctor(7, 2, 8);
lean_ctor_set(v___x_2036_, 0, v___x_2030_);
lean_ctor_set(v___x_2036_, 1, v_d_2028_);
lean_ctor_set_uint16(v___x_2036_, sizeof(void*)*2, v___x_2029_);
lean_ctor_set_uint8(v___x_2036_, sizeof(void*)*2 + 4, v___x_2031_);
lean_ctor_set_uint8(v___x_2036_, sizeof(void*)*2 + 5, v___x_2032_);
lean_ctor_set_uint8(v___x_2036_, sizeof(void*)*2 + 6, v___x_2033_);
lean_ctor_set_uint16(v___x_2036_, sizeof(void*)*2 + 2, v___x_2034_);
lean_ctor_set_uint8(v___x_2036_, sizeof(void*)*2 + 7, v___x_2035_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned___override(lean_object* v_00_u03c4_2037_, lean_object* v_d_2038_){
_start:
{
lean_object* v___x_2039_; 
v___x_2039_ = l_Lean_Fmt_Doc_aligned___override___redArg(v_d_2038_);
return v___x_2039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___redArg(uint8_t v_onlyNonCumulative_2040_, lean_object* v_d_2041_){
_start:
{
uint16_t v___x_2042_; lean_object* v___x_2043_; uint8_t v___x_2044_; uint8_t v___x_2045_; uint8_t v___x_2046_; uint16_t v___x_2047_; uint8_t v___x_2048_; lean_object* v___x_2049_; 
v___x_2042_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2041_);
v___x_2043_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2041_);
v___x_2044_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2041_);
v___x_2045_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2041_);
v___x_2046_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2041_);
v___x_2047_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2041_);
v___x_2048_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2041_);
v___x_2049_ = lean_alloc_ctor(8, 2, 9);
lean_ctor_set(v___x_2049_, 0, v___x_2043_);
lean_ctor_set(v___x_2049_, 1, v_d_2041_);
lean_ctor_set_uint16(v___x_2049_, sizeof(void*)*2, v___x_2042_);
lean_ctor_set_uint8(v___x_2049_, sizeof(void*)*2 + 4, v___x_2044_);
lean_ctor_set_uint8(v___x_2049_, sizeof(void*)*2 + 5, v___x_2045_);
lean_ctor_set_uint8(v___x_2049_, sizeof(void*)*2 + 6, v___x_2046_);
lean_ctor_set_uint16(v___x_2049_, sizeof(void*)*2 + 2, v___x_2047_);
lean_ctor_set_uint8(v___x_2049_, sizeof(void*)*2 + 7, v___x_2048_);
lean_ctor_set_uint8(v___x_2049_, sizeof(void*)*2 + 8, v_onlyNonCumulative_2040_);
return v___x_2049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___redArg___boxed(lean_object* v_onlyNonCumulative_2050_, lean_object* v_d_2051_){
_start:
{
uint8_t v_onlyNonCumulative_boxed_2052_; lean_object* v_res_2053_; 
v_onlyNonCumulative_boxed_2052_ = lean_unbox(v_onlyNonCumulative_2050_);
v_res_2053_ = l_Lean_Fmt_Doc_unindented___override___redArg(v_onlyNonCumulative_boxed_2052_, v_d_2051_);
return v_res_2053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override(lean_object* v_00_u03c4_2054_, uint8_t v_onlyNonCumulative_2055_, lean_object* v_d_2056_){
_start:
{
lean_object* v___x_2057_; 
v___x_2057_ = l_Lean_Fmt_Doc_unindented___override___redArg(v_onlyNonCumulative_2055_, v_d_2056_);
return v___x_2057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___boxed(lean_object* v_00_u03c4_2058_, lean_object* v_onlyNonCumulative_2059_, lean_object* v_d_2060_){
_start:
{
uint8_t v_onlyNonCumulative_boxed_2061_; lean_object* v_res_2062_; 
v_onlyNonCumulative_boxed_2061_ = lean_unbox(v_onlyNonCumulative_2059_);
v_res_2062_ = l_Lean_Fmt_Doc_unindented___override(v_00_u03c4_2058_, v_onlyNonCumulative_boxed_2061_, v_d_2060_);
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final___override___redArg(lean_object* v_d_2063_){
_start:
{
uint16_t v___x_2064_; uint16_t v___x_2065_; uint16_t v___x_2066_; uint16_t v___x_2067_; uint16_t v___x_2068_; uint16_t v___x_2069_; uint16_t v___x_2070_; uint16_t v___x_2071_; lean_object* v___x_2072_; uint8_t v___x_2073_; uint8_t v___x_2074_; uint8_t v___x_2075_; uint16_t v___x_2076_; uint16_t v___x_2077_; uint16_t v___x_2078_; uint16_t v___x_2079_; uint8_t v___x_2080_; lean_object* v___x_2081_; 
v___x_2064_ = 21845;
v___x_2065_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2063_);
v___x_2066_ = 1;
v___x_2067_ = lean_uint16_shift_left(v___x_2065_, v___x_2066_);
v___x_2068_ = lean_uint16_land(v___x_2067_, v___x_2065_);
v___x_2069_ = 43690;
v___x_2070_ = lean_uint16_land(v___x_2068_, v___x_2069_);
v___x_2071_ = lean_uint16_lor(v___x_2064_, v___x_2070_);
v___x_2072_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2063_);
v___x_2073_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2063_);
v___x_2074_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2063_);
v___x_2075_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2063_);
v___x_2076_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2063_);
v___x_2077_ = lean_uint16_shift_left(v___x_2076_, v___x_2066_);
v___x_2078_ = lean_uint16_lor(v___x_2077_, v___x_2076_);
v___x_2079_ = lean_uint16_land(v___x_2078_, v___x_2069_);
v___x_2080_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2063_);
v___x_2081_ = lean_alloc_ctor(9, 2, 8);
lean_ctor_set(v___x_2081_, 0, v___x_2072_);
lean_ctor_set(v___x_2081_, 1, v_d_2063_);
lean_ctor_set_uint16(v___x_2081_, sizeof(void*)*2, v___x_2071_);
lean_ctor_set_uint8(v___x_2081_, sizeof(void*)*2 + 4, v___x_2073_);
lean_ctor_set_uint8(v___x_2081_, sizeof(void*)*2 + 5, v___x_2074_);
lean_ctor_set_uint8(v___x_2081_, sizeof(void*)*2 + 6, v___x_2075_);
lean_ctor_set_uint16(v___x_2081_, sizeof(void*)*2 + 2, v___x_2079_);
lean_ctor_set_uint8(v___x_2081_, sizeof(void*)*2 + 7, v___x_2080_);
return v___x_2081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final___override(lean_object* v_00_u03c4_2082_, lean_object* v_d_2083_){
_start:
{
lean_object* v___x_2084_; 
v___x_2084_ = l_Lean_Fmt_Doc_final___override___redArg(v_d_2083_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial___override___redArg(lean_object* v_d_2085_){
_start:
{
uint16_t v___x_2086_; uint16_t v___x_2087_; uint16_t v___x_2088_; uint16_t v___x_2089_; uint16_t v___x_2090_; uint16_t v___x_2091_; uint16_t v___x_2092_; uint16_t v___x_2093_; lean_object* v___x_2094_; uint8_t v___x_2095_; uint8_t v___x_2096_; uint8_t v___x_2097_; uint16_t v___x_2098_; uint16_t v___x_2099_; uint16_t v___x_2100_; uint16_t v___x_2101_; uint8_t v___x_2102_; lean_object* v___x_2103_; 
v___x_2086_ = 255;
v___x_2087_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2085_);
v___x_2088_ = 8;
v___x_2089_ = lean_uint16_shift_left(v___x_2087_, v___x_2088_);
v___x_2090_ = lean_uint16_land(v___x_2089_, v___x_2087_);
v___x_2091_ = 65280;
v___x_2092_ = lean_uint16_land(v___x_2090_, v___x_2091_);
v___x_2093_ = lean_uint16_lor(v___x_2086_, v___x_2092_);
v___x_2094_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2085_);
v___x_2095_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2085_);
v___x_2096_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2085_);
v___x_2097_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2085_);
v___x_2098_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2085_);
v___x_2099_ = lean_uint16_shift_left(v___x_2098_, v___x_2088_);
v___x_2100_ = lean_uint16_lor(v___x_2099_, v___x_2098_);
v___x_2101_ = lean_uint16_land(v___x_2100_, v___x_2091_);
v___x_2102_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2085_);
v___x_2103_ = lean_alloc_ctor(10, 2, 8);
lean_ctor_set(v___x_2103_, 0, v___x_2094_);
lean_ctor_set(v___x_2103_, 1, v_d_2085_);
lean_ctor_set_uint16(v___x_2103_, sizeof(void*)*2, v___x_2093_);
lean_ctor_set_uint8(v___x_2103_, sizeof(void*)*2 + 4, v___x_2095_);
lean_ctor_set_uint8(v___x_2103_, sizeof(void*)*2 + 5, v___x_2096_);
lean_ctor_set_uint8(v___x_2103_, sizeof(void*)*2 + 6, v___x_2097_);
lean_ctor_set_uint16(v___x_2103_, sizeof(void*)*2 + 2, v___x_2101_);
lean_ctor_set_uint8(v___x_2103_, sizeof(void*)*2 + 7, v___x_2102_);
return v___x_2103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial___override(lean_object* v_00_u03c4_2104_, lean_object* v_d_2105_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = l_Lean_Fmt_Doc_initial___override___redArg(v_d_2105_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free___override___redArg(lean_object* v_d_2107_){
_start:
{
uint16_t v___x_2108_; lean_object* v___x_2109_; uint8_t v___x_2110_; uint8_t v___x_2111_; uint8_t v___x_2112_; uint16_t v___x_2113_; uint8_t v___x_2114_; lean_object* v___x_2115_; 
v___x_2108_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2107_);
v___x_2109_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2107_);
v___x_2110_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2107_);
v___x_2111_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2107_);
v___x_2112_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2107_);
v___x_2113_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2107_);
v___x_2114_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2107_);
v___x_2115_ = lean_alloc_ctor(11, 2, 8);
lean_ctor_set(v___x_2115_, 0, v___x_2109_);
lean_ctor_set(v___x_2115_, 1, v_d_2107_);
lean_ctor_set_uint16(v___x_2115_, sizeof(void*)*2, v___x_2108_);
lean_ctor_set_uint8(v___x_2115_, sizeof(void*)*2 + 4, v___x_2110_);
lean_ctor_set_uint8(v___x_2115_, sizeof(void*)*2 + 5, v___x_2111_);
lean_ctor_set_uint8(v___x_2115_, sizeof(void*)*2 + 6, v___x_2112_);
lean_ctor_set_uint16(v___x_2115_, sizeof(void*)*2 + 2, v___x_2113_);
lean_ctor_set_uint8(v___x_2115_, sizeof(void*)*2 + 7, v___x_2114_);
return v___x_2115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free___override(lean_object* v_00_u03c4_2116_, lean_object* v_d_2117_){
_start:
{
lean_object* v___x_2118_; 
v___x_2118_ = l_Lean_Fmt_Doc_free___override___redArg(v_d_2117_);
return v___x_2118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded___override___redArg(lean_object* v_p_2119_, lean_object* v_d_2120_){
_start:
{
uint16_t v___x_2121_; lean_object* v___x_2122_; uint8_t v___x_2123_; uint8_t v___x_2124_; uint8_t v___x_2125_; uint16_t v___x_2126_; uint8_t v___x_2127_; lean_object* v___x_2128_; 
v___x_2121_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2120_);
v___x_2122_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2120_);
v___x_2123_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2120_);
v___x_2124_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2120_);
v___x_2125_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2120_);
v___x_2126_ = 0;
v___x_2127_ = 1;
v___x_2128_ = lean_alloc_ctor(12, 3, 8);
lean_ctor_set(v___x_2128_, 0, v___x_2122_);
lean_ctor_set(v___x_2128_, 1, v_p_2119_);
lean_ctor_set(v___x_2128_, 2, v_d_2120_);
lean_ctor_set_uint16(v___x_2128_, sizeof(void*)*3, v___x_2121_);
lean_ctor_set_uint8(v___x_2128_, sizeof(void*)*3 + 4, v___x_2123_);
lean_ctor_set_uint8(v___x_2128_, sizeof(void*)*3 + 5, v___x_2124_);
lean_ctor_set_uint8(v___x_2128_, sizeof(void*)*3 + 6, v___x_2125_);
lean_ctor_set_uint16(v___x_2128_, sizeof(void*)*3 + 2, v___x_2126_);
lean_ctor_set_uint8(v___x_2128_, sizeof(void*)*3 + 7, v___x_2127_);
return v___x_2128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded___override(lean_object* v_00_u03c4_2129_, lean_object* v_p_2130_, lean_object* v_d_2131_){
_start:
{
lean_object* v___x_2132_; 
v___x_2132_ = l_Lean_Fmt_Doc_guarded___override___redArg(v_p_2130_, v_d_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing___override___redArg(lean_object* v_cost_2133_, lean_object* v_d_2134_){
_start:
{
uint16_t v___x_2135_; lean_object* v___x_2136_; uint8_t v___x_2137_; uint8_t v___x_2138_; uint8_t v___x_2139_; uint16_t v___x_2140_; uint8_t v___x_2141_; lean_object* v___x_2142_; 
v___x_2135_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2134_);
v___x_2136_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2134_);
v___x_2137_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2134_);
v___x_2138_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2134_);
v___x_2139_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2134_);
v___x_2140_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2134_);
v___x_2141_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2134_);
v___x_2142_ = lean_alloc_ctor(13, 3, 8);
lean_ctor_set(v___x_2142_, 0, v___x_2136_);
lean_ctor_set(v___x_2142_, 1, v_cost_2133_);
lean_ctor_set(v___x_2142_, 2, v_d_2134_);
lean_ctor_set_uint16(v___x_2142_, sizeof(void*)*3, v___x_2135_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*3 + 4, v___x_2137_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*3 + 5, v___x_2138_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*3 + 6, v___x_2139_);
lean_ctor_set_uint16(v___x_2142_, sizeof(void*)*3 + 2, v___x_2140_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*3 + 7, v___x_2141_);
return v___x_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing___override(lean_object* v_00_u03c4_2143_, lean_object* v_cost_2144_, lean_object* v_d_2145_){
_start:
{
lean_object* v___x_2146_; 
v___x_2146_ = l_Lean_Fmt_Doc_costing___override___redArg(v_cost_2144_, v_d_2145_);
return v___x_2146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg___lam__0(lean_object* v_x1_2147_, lean_object* v_x2_2148_){
_start:
{
uint8_t v___x_2149_; 
v___x_2149_ = lean_nat_dec_le(v_x1_2147_, v_x2_2148_);
if (v___x_2149_ == 0)
{
lean_inc(v_x1_2147_);
return v_x1_2147_;
}
else
{
lean_inc(v_x2_2148_);
return v_x2_2148_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg___lam__0___boxed(lean_object* v_x1_2150_, lean_object* v_x2_2151_){
_start:
{
lean_object* v_res_2152_; 
v_res_2152_ = l_Lean_Fmt_Doc_either___override___redArg___lam__0(v_x1_2150_, v_x2_2151_);
lean_dec(v_x2_2151_);
lean_dec(v_x1_2150_);
return v_res_2152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg(lean_object* v_a_2154_, lean_object* v_b_2155_){
_start:
{
lean_object* v___f_2156_; uint16_t v___x_2157_; uint16_t v___x_2158_; uint16_t v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; uint8_t v___x_2163_; uint8_t v___x_2164_; uint8_t v___x_2165_; uint8_t v___x_2166_; uint8_t v___x_2167_; uint8_t v___x_2168_; uint8_t v___x_2169_; uint16_t v___x_2170_; uint16_t v___x_2171_; uint16_t v___x_2172_; uint8_t v___x_2173_; 
v___f_2156_ = ((lean_object*)(l_Lean_Fmt_Doc_either___override___redArg___closed__0));
v___x_2157_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_a_2154_);
v___x_2158_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_2155_);
v___x_2159_ = lean_uint16_land(v___x_2157_, v___x_2158_);
v___x_2160_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_a_2154_);
v___x_2161_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_b_2155_);
v___x_2162_ = l_Option_merge___redArg(v___f_2156_, v___x_2160_, v___x_2161_);
v___x_2163_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_a_2154_);
v___x_2164_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_b_2155_);
v___x_2165_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max(v___x_2163_, v___x_2164_);
v___x_2166_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_a_2154_);
v___x_2167_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_b_2155_);
v___x_2168_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(v___x_2166_, v___x_2167_);
v___x_2169_ = 4;
v___x_2170_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_a_2154_);
v___x_2171_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_2155_);
v___x_2172_ = lean_uint16_lor(v___x_2170_, v___x_2171_);
v___x_2173_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_a_2154_);
if (v___x_2173_ == 0)
{
uint8_t v___x_2174_; lean_object* v___x_2175_; 
v___x_2174_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_b_2155_);
v___x_2175_ = lean_alloc_ctor(14, 3, 8);
lean_ctor_set(v___x_2175_, 0, v___x_2162_);
lean_ctor_set(v___x_2175_, 1, v_a_2154_);
lean_ctor_set(v___x_2175_, 2, v_b_2155_);
lean_ctor_set_uint16(v___x_2175_, sizeof(void*)*3, v___x_2159_);
lean_ctor_set_uint8(v___x_2175_, sizeof(void*)*3 + 4, v___x_2165_);
lean_ctor_set_uint8(v___x_2175_, sizeof(void*)*3 + 5, v___x_2168_);
lean_ctor_set_uint8(v___x_2175_, sizeof(void*)*3 + 6, v___x_2169_);
lean_ctor_set_uint16(v___x_2175_, sizeof(void*)*3 + 2, v___x_2172_);
lean_ctor_set_uint8(v___x_2175_, sizeof(void*)*3 + 7, v___x_2174_);
return v___x_2175_;
}
else
{
lean_object* v___x_2176_; 
v___x_2176_ = lean_alloc_ctor(14, 3, 8);
lean_ctor_set(v___x_2176_, 0, v___x_2162_);
lean_ctor_set(v___x_2176_, 1, v_a_2154_);
lean_ctor_set(v___x_2176_, 2, v_b_2155_);
lean_ctor_set_uint16(v___x_2176_, sizeof(void*)*3, v___x_2159_);
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*3 + 4, v___x_2165_);
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*3 + 5, v___x_2168_);
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*3 + 6, v___x_2169_);
lean_ctor_set_uint16(v___x_2176_, sizeof(void*)*3 + 2, v___x_2172_);
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*3 + 7, v___x_2173_);
return v___x_2176_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override(lean_object* v_00_u03c4_2177_, lean_object* v_a_2178_, lean_object* v_b_2179_){
_start:
{
lean_object* v___x_2180_; 
v___x_2180_ = l_Lean_Fmt_Doc_either___override___redArg(v_a_2178_, v_b_2179_);
return v___x_2180_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_failureSet___override(lean_object* v_00_u03c4_2181_, lean_object* v_x_2182_){
_start:
{
uint16_t v___x_2183_; 
v___x_2183_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_x_2182_);
return v___x_2183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failureSet___override___boxed(lean_object* v_00_u03c4_2184_, lean_object* v_x_2185_){
_start:
{
uint16_t v_res_2186_; lean_object* v_r_2187_; 
v_res_2186_ = l_Lean_Fmt_Doc_failureSet___override(v_00_u03c4_2184_, v_x_2185_);
lean_dec(v_x_2185_);
v_r_2187_ = lean_box(v_res_2186_);
return v_r_2187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override(lean_object* v_00_u03c4_2188_, lean_object* v_x_2189_){
_start:
{
lean_object* v___x_2190_; 
v___x_2190_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_x_2189_);
return v___x_2190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___boxed(lean_object* v_00_u03c4_2191_, lean_object* v_x_2192_){
_start:
{
lean_object* v_res_2193_; 
v_res_2193_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override(v_00_u03c4_2191_, v_x_2192_);
lean_dec(v_x_2192_);
return v_res_2193_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysEmptiness___override(lean_object* v_00_u03c4_2194_, lean_object* v_x_2195_){
_start:
{
uint8_t v___x_2196_; 
v___x_2196_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_x_2195_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysEmptiness___override___boxed(lean_object* v_00_u03c4_2197_, lean_object* v_x_2198_){
_start:
{
uint8_t v_res_2199_; lean_object* v_r_2200_; 
v_res_2199_ = l_Lean_Fmt_Doc_alwaysEmptiness___override(v_00_u03c4_2197_, v_x_2198_);
lean_dec(v_x_2198_);
v_r_2200_ = lean_box(v_res_2199_);
return v_r_2200_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysNonEmptiness___override(lean_object* v_00_u03c4_2201_, lean_object* v_x_2202_){
_start:
{
uint8_t v___x_2203_; 
v___x_2203_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_x_2202_);
return v___x_2203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysNonEmptiness___override___boxed(lean_object* v_00_u03c4_2204_, lean_object* v_x_2205_){
_start:
{
uint8_t v_res_2206_; lean_object* v_r_2207_; 
v_res_2206_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override(v_00_u03c4_2204_, v_x_2205_);
lean_dec(v_x_2205_);
v_r_2207_ = lean_box(v_res_2206_);
return v_r_2207_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_atomicness___override(lean_object* v_00_u03c4_2208_, lean_object* v_x_2209_){
_start:
{
uint8_t v___x_2210_; 
v___x_2210_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_x_2209_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_atomicness___override___boxed(lean_object* v_00_u03c4_2211_, lean_object* v_x_2212_){
_start:
{
uint8_t v_res_2213_; lean_object* v_r_2214_; 
v_res_2213_ = l_Lean_Fmt_Doc_atomicness___override(v_00_u03c4_2211_, v_x_2212_);
lean_dec(v_x_2212_);
v_r_2214_ = lean_box(v_res_2213_);
return v_r_2214_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_neverFailsSet___override(lean_object* v_00_u03c4_2215_, lean_object* v_x_2216_){
_start:
{
uint16_t v___x_2217_; 
v___x_2217_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_x_2216_);
return v___x_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFailsSet___override___boxed(lean_object* v_00_u03c4_2218_, lean_object* v_x_2219_){
_start:
{
uint16_t v_res_2220_; lean_object* v_r_2221_; 
v_res_2220_ = l_Lean_Fmt_Doc_neverFailsSet___override(v_00_u03c4_2218_, v_x_2219_);
lean_dec(v_x_2219_);
v_r_2221_ = lean_box(v_res_2220_);
return v_r_2221_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_containsGuarded___override(lean_object* v_00_u03c4_2222_, lean_object* v_x_2223_){
_start:
{
uint8_t v___x_2224_; 
v___x_2224_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_x_2223_);
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_containsGuarded___override___boxed(lean_object* v_00_u03c4_2225_, lean_object* v_x_2226_){
_start:
{
uint8_t v_res_2227_; lean_object* v_r_2228_; 
v_res_2227_ = l_Lean_Fmt_Doc_containsGuarded___override(v_00_u03c4_2225_, v_x_2226_);
lean_dec(v_x_2226_);
v_r_2228_ = lean_box(v_res_2227_);
return v_r_2228_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(lean_object* v___x_2229_, lean_object* v_s_2230_, lean_object* v_a_2231_, lean_object* v_b_2232_){
_start:
{
uint8_t v_decide_2233_; 
v_decide_2233_ = lean_nat_dec_eq(v_a_2231_, v___x_2229_);
if (v_decide_2233_ == 0)
{
uint32_t v___x_2234_; lean_object* v___x_2235_; uint32_t v___x_2236_; uint8_t v___x_2237_; 
v___x_2234_ = lean_string_utf8_get_fast(v_s_2230_, v_a_2231_);
v___x_2235_ = lean_string_utf8_next_fast(v_s_2230_, v_a_2231_);
lean_dec(v_a_2231_);
v___x_2236_ = 10;
v___x_2237_ = lean_uint32_dec_eq(v___x_2234_, v___x_2236_);
if (v___x_2237_ == 0)
{
v_a_2231_ = v___x_2235_;
goto _start;
}
else
{
lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2239_ = lean_unsigned_to_nat(1u);
v___x_2240_ = lean_nat_add(v_b_2232_, v___x_2239_);
lean_dec(v_b_2232_);
v_a_2231_ = v___x_2235_;
v_b_2232_ = v___x_2240_;
goto _start;
}
}
else
{
lean_dec(v_a_2231_);
return v_b_2232_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg___boxed(lean_object* v___x_2242_, lean_object* v_s_2243_, lean_object* v_a_2244_, lean_object* v_b_2245_){
_start:
{
lean_object* v_res_2246_; 
v_res_2246_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_2242_, v_s_2243_, v_a_2244_, v_b_2245_);
lean_dec_ref(v_s_2243_);
lean_dec(v___x_2242_);
return v_res_2246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text___override___redArg(lean_object* v_s_2247_){
_start:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; uint8_t v___x_2250_; uint16_t v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; uint8_t v___y_2255_; uint8_t v___y_2256_; uint8_t v___y_2262_; 
v___x_2248_ = lean_string_utf8_byte_size(v_s_2247_);
v___x_2249_ = lean_unsigned_to_nat(0u);
v___x_2250_ = lean_nat_dec_eq(v___x_2248_, v___x_2249_);
v___x_2251_ = l_Lean_Fmt_textFailureSet(v___x_2250_);
v___x_2252_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_2248_, v_s_2247_, v___x_2249_, v___x_2249_);
v___x_2253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2252_);
if (v___x_2250_ == 0)
{
uint8_t v___x_2265_; 
v___x_2265_ = 2;
v___y_2262_ = v___x_2265_;
goto v___jp_2261_;
}
else
{
uint8_t v___x_2266_; 
v___x_2266_ = 0;
v___y_2262_ = v___x_2266_;
goto v___jp_2261_;
}
v___jp_2254_:
{
uint8_t v___x_2257_; uint16_t v___x_2258_; uint8_t v___x_2259_; lean_object* v___x_2260_; 
v___x_2257_ = 0;
v___x_2258_ = lean_uint16_complement(v___x_2251_);
v___x_2259_ = 0;
v___x_2260_ = lean_alloc_ctor(2, 2, 8);
lean_ctor_set(v___x_2260_, 0, v___x_2253_);
lean_ctor_set(v___x_2260_, 1, v_s_2247_);
lean_ctor_set_uint16(v___x_2260_, sizeof(void*)*2, v___x_2251_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*2 + 4, v___y_2255_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*2 + 5, v___y_2256_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*2 + 6, v___x_2257_);
lean_ctor_set_uint16(v___x_2260_, sizeof(void*)*2 + 2, v___x_2258_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*2 + 7, v___x_2259_);
return v___x_2260_;
}
v___jp_2261_:
{
if (v___x_2250_ == 0)
{
uint8_t v___x_2263_; 
v___x_2263_ = 0;
v___y_2255_ = v___y_2262_;
v___y_2256_ = v___x_2263_;
goto v___jp_2254_;
}
else
{
uint8_t v___x_2264_; 
v___x_2264_ = 1;
v___y_2255_ = v___y_2262_;
v___y_2256_ = v___x_2264_;
goto v___jp_2254_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text___override(lean_object* v_00_u03c4_2267_, lean_object* v_s_2268_){
_start:
{
lean_object* v___x_2269_; 
v___x_2269_ = l_Lean_Fmt_Doc_text___override___redArg(v_s_2268_);
return v___x_2269_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(uint8_t v_s_2270_, uint16_t v___x_2271_, uint8_t v___y_2272_, lean_object* v_b_2273_, uint8_t v_isMidFull_2274_, uint8_t v_isMidInitial_2275_){
_start:
{
uint8_t v___x_2276_; uint8_t v___x_2277_; uint8_t v___x_2278_; uint8_t v___x_2279_; uint8_t v___x_2280_; uint8_t v___x_2281_; uint8_t v___x_2282_; uint8_t v___x_2283_; uint8_t v___x_2284_; uint8_t v___x_2285_; uint16_t v___x_2286_; uint16_t v___x_2287_; uint16_t v___x_2288_; uint16_t v___x_2289_; uint16_t v___x_2290_; uint8_t v___x_2291_; 
v___x_2276_ = 254;
v___x_2277_ = lean_uint8_land(v_s_2270_, v___x_2276_);
v___x_2278_ = lean_bool_to_uint8(v_isMidFull_2274_);
v___x_2279_ = lean_uint8_lor(v___x_2277_, v___x_2278_);
v___x_2280_ = 251;
v___x_2281_ = lean_uint8_land(v___x_2279_, v___x_2280_);
v___x_2282_ = lean_bool_to_uint8(v_isMidInitial_2275_);
v___x_2283_ = 2;
v___x_2284_ = lean_uint8_shift_left(v___x_2282_, v___x_2283_);
v___x_2285_ = lean_uint8_lor(v___x_2281_, v___x_2284_);
v___x_2286_ = lean_uint8_to_uint16(v___x_2285_);
v___x_2287_ = lean_uint16_shift_right(v___x_2271_, v___x_2286_);
v___x_2288_ = 1;
v___x_2289_ = lean_uint16_land(v___x_2287_, v___x_2288_);
v___x_2290_ = 0;
v___x_2291_ = lean_uint16_dec_eq(v___x_2289_, v___x_2290_);
if (v___x_2291_ == 0)
{
return v___y_2272_;
}
else
{
uint8_t v___x_2292_; uint8_t v___x_2293_; uint8_t v___x_2294_; uint8_t v___x_2295_; uint8_t v___x_2296_; uint8_t v___x_2297_; uint8_t v___x_2298_; uint8_t v___x_2299_; uint8_t v___x_2300_; uint8_t v___x_2301_; uint16_t v___x_2302_; uint16_t v___x_2303_; uint16_t v___x_2304_; uint16_t v___x_2305_; uint8_t v___x_2306_; 
v___x_2292_ = 253;
v___x_2293_ = lean_uint8_land(v_s_2270_, v___x_2292_);
v___x_2294_ = 1;
v___x_2295_ = lean_uint8_shift_left(v___x_2278_, v___x_2294_);
v___x_2296_ = lean_uint8_lor(v___x_2293_, v___x_2295_);
v___x_2297_ = 247;
v___x_2298_ = lean_uint8_land(v___x_2296_, v___x_2297_);
v___x_2299_ = 3;
v___x_2300_ = lean_uint8_shift_left(v___x_2282_, v___x_2299_);
v___x_2301_ = lean_uint8_lor(v___x_2298_, v___x_2300_);
v___x_2302_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_2273_);
v___x_2303_ = lean_uint8_to_uint16(v___x_2301_);
v___x_2304_ = lean_uint16_shift_right(v___x_2302_, v___x_2303_);
v___x_2305_ = lean_uint16_land(v___x_2304_, v___x_2288_);
v___x_2306_ = lean_uint16_dec_eq(v___x_2305_, v___x_2290_);
if (v___x_2306_ == 0)
{
return v___y_2272_;
}
else
{
return v___x_2306_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0___boxed(lean_object* v_s_2307_, lean_object* v___x_2308_, lean_object* v___y_2309_, lean_object* v_b_2310_, lean_object* v_isMidFull_2311_, lean_object* v_isMidInitial_2312_){
_start:
{
uint8_t v_s_boxed_2313_; uint16_t v___x_2684__boxed_2314_; uint8_t v___y_2685__boxed_2315_; uint8_t v_isMidFull_boxed_2316_; uint8_t v_isMidInitial_boxed_2317_; uint8_t v_res_2318_; lean_object* v_r_2319_; 
v_s_boxed_2313_ = lean_unbox(v_s_2307_);
v___x_2684__boxed_2314_ = lean_unbox(v___x_2308_);
v___y_2685__boxed_2315_ = lean_unbox(v___y_2309_);
v_isMidFull_boxed_2316_ = lean_unbox(v_isMidFull_2311_);
v_isMidInitial_boxed_2317_ = lean_unbox(v_isMidInitial_2312_);
v_res_2318_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_boxed_2313_, v___x_2684__boxed_2314_, v___y_2685__boxed_2315_, v_b_2310_, v_isMidFull_boxed_2316_, v_isMidInitial_boxed_2317_);
lean_dec(v_b_2310_);
v_r_2319_ = lean_box(v_res_2318_);
return v_r_2319_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(uint16_t v___x_2320_, uint8_t v___y_2321_, lean_object* v_b_2322_, lean_object* v_x_2323_, uint16_t v_x_2324_){
_start:
{
lean_object* v_zero_2325_; uint8_t v_isZero_2326_; 
v_zero_2325_ = lean_unsigned_to_nat(0u);
v_isZero_2326_ = lean_nat_dec_eq(v_x_2323_, v_zero_2325_);
if (v_isZero_2326_ == 1)
{
lean_dec(v_x_2323_);
return v_x_2324_;
}
else
{
lean_object* v_one_2327_; lean_object* v_n_2328_; uint8_t v_s_2335_; uint8_t v___x_2336_; 
v_one_2327_ = lean_unsigned_to_nat(1u);
v_n_2328_ = lean_nat_sub(v_x_2323_, v_one_2327_);
lean_dec(v_x_2323_);
v_s_2335_ = lean_uint8_of_nat(v_n_2328_);
v___x_2336_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_2335_, v___x_2320_, v___y_2321_, v_b_2322_, v_isZero_2326_, v_isZero_2326_);
if (v___x_2336_ == 0)
{
uint8_t v___x_2337_; uint8_t v___x_2338_; 
v___x_2337_ = 1;
v___x_2338_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_2335_, v___x_2320_, v___y_2321_, v_b_2322_, v___x_2336_, v___x_2337_);
if (v___x_2338_ == 0)
{
uint8_t v___x_2339_; 
v___x_2339_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_2335_, v___x_2320_, v___y_2321_, v_b_2322_, v___x_2337_, v___x_2338_);
if (v___x_2339_ == 0)
{
uint8_t v___x_2340_; 
v___x_2340_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_2335_, v___x_2320_, v___y_2321_, v_b_2322_, v___x_2337_, v___x_2337_);
if (v___x_2340_ == 0)
{
v_x_2323_ = v_n_2328_;
goto _start;
}
else
{
goto v___jp_2329_;
}
}
else
{
goto v___jp_2329_;
}
}
else
{
goto v___jp_2329_;
}
}
else
{
goto v___jp_2329_;
}
v___jp_2329_:
{
uint16_t v___x_2330_; uint16_t v___x_2331_; uint16_t v___x_2332_; uint16_t v___x_2333_; 
v___x_2330_ = 1;
v___x_2331_ = lean_uint16_of_nat(v_n_2328_);
v___x_2332_ = lean_uint16_shift_left(v___x_2330_, v___x_2331_);
v___x_2333_ = lean_uint16_lor(v_x_2324_, v___x_2332_);
v_x_2323_ = v_n_2328_;
v_x_2324_ = v___x_2333_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___boxed(lean_object* v___x_2342_, lean_object* v___y_2343_, lean_object* v_b_2344_, lean_object* v_x_2345_, lean_object* v_x_2346_){
_start:
{
uint16_t v___x_2752__boxed_2347_; uint8_t v___y_2753__boxed_2348_; uint16_t v_x_2755__boxed_2349_; uint16_t v_res_2350_; lean_object* v_r_2351_; 
v___x_2752__boxed_2347_ = lean_unbox(v___x_2342_);
v___y_2753__boxed_2348_ = lean_unbox(v___y_2343_);
v_x_2755__boxed_2349_ = lean_unbox(v_x_2346_);
v_res_2350_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_2752__boxed_2347_, v___y_2753__boxed_2348_, v_b_2344_, v_x_2345_, v_x_2755__boxed_2349_);
lean_dec(v_b_2344_);
v_r_2351_ = lean_box(v_res_2350_);
return v_r_2351_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(uint16_t v___x_2352_, uint8_t v___y_2353_, lean_object* v_b_2354_){
_start:
{
lean_object* v___x_2355_; uint16_t v___x_2356_; uint16_t v___x_2357_; 
v___x_2355_ = lean_unsigned_to_nat(16u);
v___x_2356_ = 0;
v___x_2357_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_2352_, v___y_2353_, v_b_2354_, v___x_2355_, v___x_2356_);
return v___x_2357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg___boxed(lean_object* v___x_2358_, lean_object* v___y_2359_, lean_object* v_b_2360_){
_start:
{
uint16_t v___x_2790__boxed_2361_; uint8_t v___y_2791__boxed_2362_; uint16_t v_res_2363_; lean_object* v_r_2364_; 
v___x_2790__boxed_2361_ = lean_unbox(v___x_2358_);
v___y_2791__boxed_2362_ = lean_unbox(v___y_2359_);
v_res_2363_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_2790__boxed_2361_, v___y_2791__boxed_2362_, v_b_2360_);
lean_dec(v_b_2360_);
v_r_2364_ = lean_box(v_res_2363_);
return v_r_2364_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(uint8_t v_s_2365_, uint16_t v___x_2366_, lean_object* v_b_2367_, uint8_t v___y_2368_, uint8_t v_isMidFull_2369_, uint8_t v_isMidInitial_2370_){
_start:
{
uint8_t v___x_2371_; uint8_t v___x_2372_; uint8_t v___x_2373_; uint8_t v___x_2374_; uint8_t v___x_2375_; uint8_t v___x_2376_; uint8_t v___x_2377_; uint8_t v___x_2378_; uint8_t v___x_2379_; uint8_t v___x_2380_; uint16_t v___x_2381_; uint16_t v___x_2382_; uint16_t v___x_2383_; uint16_t v___x_2384_; uint16_t v___x_2385_; uint8_t v___x_2386_; 
v___x_2371_ = 254;
v___x_2372_ = lean_uint8_land(v_s_2365_, v___x_2371_);
v___x_2373_ = lean_bool_to_uint8(v_isMidFull_2369_);
v___x_2374_ = lean_uint8_lor(v___x_2372_, v___x_2373_);
v___x_2375_ = 251;
v___x_2376_ = lean_uint8_land(v___x_2374_, v___x_2375_);
v___x_2377_ = lean_bool_to_uint8(v_isMidInitial_2370_);
v___x_2378_ = 2;
v___x_2379_ = lean_uint8_shift_left(v___x_2377_, v___x_2378_);
v___x_2380_ = lean_uint8_lor(v___x_2376_, v___x_2379_);
v___x_2381_ = lean_uint8_to_uint16(v___x_2380_);
v___x_2382_ = lean_uint16_shift_right(v___x_2366_, v___x_2381_);
v___x_2383_ = 1;
v___x_2384_ = lean_uint16_land(v___x_2382_, v___x_2383_);
v___x_2385_ = 0;
v___x_2386_ = lean_uint16_dec_eq(v___x_2384_, v___x_2385_);
if (v___x_2386_ == 0)
{
uint8_t v___x_2387_; uint8_t v___x_2388_; uint8_t v___x_2389_; uint8_t v___x_2390_; uint8_t v___x_2391_; uint8_t v___x_2392_; uint8_t v___x_2393_; uint8_t v___x_2394_; uint8_t v___x_2395_; uint8_t v___x_2396_; uint16_t v___x_2397_; uint16_t v___x_2398_; uint16_t v___x_2399_; uint16_t v___x_2400_; uint8_t v___x_2401_; 
v___x_2387_ = 253;
v___x_2388_ = lean_uint8_land(v_s_2365_, v___x_2387_);
v___x_2389_ = 1;
v___x_2390_ = lean_uint8_shift_left(v___x_2373_, v___x_2389_);
v___x_2391_ = lean_uint8_lor(v___x_2388_, v___x_2390_);
v___x_2392_ = 247;
v___x_2393_ = lean_uint8_land(v___x_2391_, v___x_2392_);
v___x_2394_ = 3;
v___x_2395_ = lean_uint8_shift_left(v___x_2377_, v___x_2394_);
v___x_2396_ = lean_uint8_lor(v___x_2393_, v___x_2395_);
v___x_2397_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_2367_);
v___x_2398_ = lean_uint8_to_uint16(v___x_2396_);
v___x_2399_ = lean_uint16_shift_right(v___x_2397_, v___x_2398_);
v___x_2400_ = lean_uint16_land(v___x_2399_, v___x_2383_);
v___x_2401_ = lean_uint16_dec_eq(v___x_2400_, v___x_2385_);
if (v___x_2401_ == 0)
{
uint8_t v___x_2402_; 
v___x_2402_ = 1;
return v___x_2402_;
}
else
{
return v___y_2368_;
}
}
else
{
return v___y_2368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0___boxed(lean_object* v_s_2403_, lean_object* v___x_2404_, lean_object* v_b_2405_, lean_object* v___y_2406_, lean_object* v_isMidFull_2407_, lean_object* v_isMidInitial_2408_){
_start:
{
uint8_t v_s_boxed_2409_; uint16_t v___x_2802__boxed_2410_; uint8_t v___y_2803__boxed_2411_; uint8_t v_isMidFull_boxed_2412_; uint8_t v_isMidInitial_boxed_2413_; uint8_t v_res_2414_; lean_object* v_r_2415_; 
v_s_boxed_2409_ = lean_unbox(v_s_2403_);
v___x_2802__boxed_2410_ = lean_unbox(v___x_2404_);
v___y_2803__boxed_2411_ = lean_unbox(v___y_2406_);
v_isMidFull_boxed_2412_ = lean_unbox(v_isMidFull_2407_);
v_isMidInitial_boxed_2413_ = lean_unbox(v_isMidInitial_2408_);
v_res_2414_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_boxed_2409_, v___x_2802__boxed_2410_, v_b_2405_, v___y_2803__boxed_2411_, v_isMidFull_boxed_2412_, v_isMidInitial_boxed_2413_);
lean_dec(v_b_2405_);
v_r_2415_ = lean_box(v_res_2414_);
return v_r_2415_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(uint16_t v___x_2416_, lean_object* v_b_2417_, uint8_t v___y_2418_, lean_object* v_x_2419_, uint16_t v_x_2420_){
_start:
{
lean_object* v_zero_2421_; uint8_t v_isZero_2422_; 
v_zero_2421_ = lean_unsigned_to_nat(0u);
v_isZero_2422_ = lean_nat_dec_eq(v_x_2419_, v_zero_2421_);
if (v_isZero_2422_ == 1)
{
lean_dec(v_x_2419_);
return v_x_2420_;
}
else
{
lean_object* v_one_2423_; lean_object* v_n_2424_; uint8_t v_s_2431_; uint8_t v___x_2432_; 
v_one_2423_ = lean_unsigned_to_nat(1u);
v_n_2424_ = lean_nat_sub(v_x_2419_, v_one_2423_);
lean_dec(v_x_2419_);
v_s_2431_ = lean_uint8_of_nat(v_n_2424_);
v___x_2432_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_2431_, v___x_2416_, v_b_2417_, v___y_2418_, v_isZero_2422_, v_isZero_2422_);
if (v___x_2432_ == 0)
{
uint8_t v___x_2433_; uint8_t v___x_2434_; 
v___x_2433_ = 1;
v___x_2434_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_2431_, v___x_2416_, v_b_2417_, v___y_2418_, v___x_2432_, v___x_2433_);
if (v___x_2434_ == 0)
{
uint8_t v___x_2435_; 
v___x_2435_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_2431_, v___x_2416_, v_b_2417_, v___y_2418_, v___x_2433_, v___x_2434_);
if (v___x_2435_ == 0)
{
uint8_t v___x_2436_; 
v___x_2436_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_2431_, v___x_2416_, v_b_2417_, v___y_2418_, v___x_2433_, v___x_2433_);
if (v___x_2436_ == 0)
{
v_x_2419_ = v_n_2424_;
goto _start;
}
else
{
goto v___jp_2425_;
}
}
else
{
goto v___jp_2425_;
}
}
else
{
goto v___jp_2425_;
}
}
else
{
goto v___jp_2425_;
}
v___jp_2425_:
{
uint16_t v___x_2426_; uint16_t v___x_2427_; uint16_t v___x_2428_; uint16_t v___x_2429_; 
v___x_2426_ = 1;
v___x_2427_ = lean_uint16_of_nat(v_n_2424_);
v___x_2428_ = lean_uint16_shift_left(v___x_2426_, v___x_2427_);
v___x_2429_ = lean_uint16_lor(v_x_2420_, v___x_2428_);
v_x_2419_ = v_n_2424_;
v_x_2420_ = v___x_2429_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___boxed(lean_object* v___x_2438_, lean_object* v_b_2439_, lean_object* v___y_2440_, lean_object* v_x_2441_, lean_object* v_x_2442_){
_start:
{
uint16_t v___x_2872__boxed_2443_; uint8_t v___y_2873__boxed_2444_; uint16_t v_x_2875__boxed_2445_; uint16_t v_res_2446_; lean_object* v_r_2447_; 
v___x_2872__boxed_2443_ = lean_unbox(v___x_2438_);
v___y_2873__boxed_2444_ = lean_unbox(v___y_2440_);
v_x_2875__boxed_2445_ = lean_unbox(v_x_2442_);
v_res_2446_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_2872__boxed_2443_, v_b_2439_, v___y_2873__boxed_2444_, v_x_2441_, v_x_2875__boxed_2445_);
lean_dec(v_b_2439_);
v_r_2447_ = lean_box(v_res_2446_);
return v_r_2447_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(uint16_t v___x_2448_, lean_object* v_b_2449_, uint8_t v___y_2450_){
_start:
{
lean_object* v___x_2451_; uint16_t v___x_2452_; uint16_t v___x_2453_; 
v___x_2451_ = lean_unsigned_to_nat(16u);
v___x_2452_ = 0;
v___x_2453_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_2448_, v_b_2449_, v___y_2450_, v___x_2451_, v___x_2452_);
return v___x_2453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg___boxed(lean_object* v___x_2454_, lean_object* v_b_2455_, lean_object* v___y_2456_){
_start:
{
uint16_t v___x_2910__boxed_2457_; uint8_t v___y_2911__boxed_2458_; uint16_t v_res_2459_; lean_object* v_r_2460_; 
v___x_2910__boxed_2457_ = lean_unbox(v___x_2454_);
v___y_2911__boxed_2458_ = lean_unbox(v___y_2456_);
v_res_2459_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_2910__boxed_2457_, v_b_2455_, v___y_2911__boxed_2458_);
lean_dec(v_b_2455_);
v_r_2460_ = lean_box(v_res_2459_);
return v_r_2460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append___override___redArg(lean_object* v_a_2461_, lean_object* v_b_2462_){
_start:
{
uint8_t v___y_2464_; uint16_t v___y_2465_; uint8_t v___y_2466_; lean_object* v___y_2467_; uint8_t v___y_2468_; uint16_t v___y_2469_; uint8_t v___y_2475_; uint16_t v___y_2476_; uint8_t v___y_2477_; lean_object* v___y_2478_; uint8_t v___y_2479_; uint8_t v___y_2487_; uint16_t v___y_2488_; uint8_t v___y_2489_; lean_object* v___y_2490_; uint8_t v___y_2497_; uint8_t v___y_2498_; uint16_t v___y_2499_; uint8_t v___y_2500_; lean_object* v___y_2501_; lean_object* v___f_2503_; uint16_t v___y_2505_; uint16_t v___x_2516_; uint16_t v___x_2517_; uint8_t v___x_2518_; 
v___f_2503_ = ((lean_object*)(l_Lean_Fmt_instHAddTagIdNat___closed__0));
v___x_2516_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_a_2461_);
v___x_2517_ = 65535;
v___x_2518_ = lean_uint16_dec_eq(v___x_2516_, v___x_2517_);
if (v___x_2518_ == 0)
{
uint16_t v___x_2519_; uint8_t v___x_2520_; 
v___x_2519_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_2462_);
v___x_2520_ = lean_uint16_dec_eq(v___x_2519_, v___x_2517_);
if (v___x_2520_ == 0)
{
uint16_t v___x_2521_; uint16_t v___x_2522_; 
v___x_2521_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_2516_, v___x_2520_, v_b_2462_);
v___x_2522_ = lean_uint16_complement(v___x_2521_);
v___y_2505_ = v___x_2522_;
goto v___jp_2504_;
}
else
{
v___y_2505_ = v___x_2517_;
goto v___jp_2504_;
}
}
else
{
v___y_2505_ = v___x_2517_;
goto v___jp_2504_;
}
v___jp_2463_:
{
uint8_t v___x_2470_; 
v___x_2470_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_a_2461_);
if (v___x_2470_ == 0)
{
uint8_t v___x_2471_; lean_object* v___x_2472_; 
v___x_2471_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_b_2462_);
v___x_2472_ = lean_alloc_ctor(15, 3, 8);
lean_ctor_set(v___x_2472_, 0, v___y_2467_);
lean_ctor_set(v___x_2472_, 1, v_a_2461_);
lean_ctor_set(v___x_2472_, 2, v_b_2462_);
lean_ctor_set_uint16(v___x_2472_, sizeof(void*)*3, v___y_2465_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 4, v___y_2466_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 5, v___y_2464_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 6, v___y_2468_);
lean_ctor_set_uint16(v___x_2472_, sizeof(void*)*3 + 2, v___y_2469_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 7, v___x_2471_);
return v___x_2472_;
}
else
{
lean_object* v___x_2473_; 
v___x_2473_ = lean_alloc_ctor(15, 3, 8);
lean_ctor_set(v___x_2473_, 0, v___y_2467_);
lean_ctor_set(v___x_2473_, 1, v_a_2461_);
lean_ctor_set(v___x_2473_, 2, v_b_2462_);
lean_ctor_set_uint16(v___x_2473_, sizeof(void*)*3, v___y_2465_);
lean_ctor_set_uint8(v___x_2473_, sizeof(void*)*3 + 4, v___y_2466_);
lean_ctor_set_uint8(v___x_2473_, sizeof(void*)*3 + 5, v___y_2464_);
lean_ctor_set_uint8(v___x_2473_, sizeof(void*)*3 + 6, v___y_2468_);
lean_ctor_set_uint16(v___x_2473_, sizeof(void*)*3 + 2, v___y_2469_);
lean_ctor_set_uint8(v___x_2473_, sizeof(void*)*3 + 7, v___x_2470_);
return v___x_2473_;
}
}
v___jp_2474_:
{
uint16_t v___x_2480_; uint16_t v___x_2481_; uint8_t v___x_2482_; 
v___x_2480_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_a_2461_);
v___x_2481_ = 0;
v___x_2482_ = lean_uint16_dec_eq(v___x_2480_, v___x_2481_);
if (v___x_2482_ == 0)
{
uint16_t v___x_2483_; uint8_t v___x_2484_; 
v___x_2483_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_2462_);
v___x_2484_ = lean_uint16_dec_eq(v___x_2483_, v___x_2481_);
if (v___x_2484_ == 0)
{
uint16_t v___x_2485_; 
v___x_2485_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_2480_, v_b_2462_, v___x_2484_);
v___y_2464_ = v___y_2475_;
v___y_2465_ = v___y_2476_;
v___y_2466_ = v___y_2477_;
v___y_2467_ = v___y_2478_;
v___y_2468_ = v___y_2479_;
v___y_2469_ = v___x_2485_;
goto v___jp_2463_;
}
else
{
v___y_2464_ = v___y_2475_;
v___y_2465_ = v___y_2476_;
v___y_2466_ = v___y_2477_;
v___y_2467_ = v___y_2478_;
v___y_2468_ = v___y_2479_;
v___y_2469_ = v___x_2481_;
goto v___jp_2463_;
}
}
else
{
v___y_2464_ = v___y_2475_;
v___y_2465_ = v___y_2476_;
v___y_2466_ = v___y_2477_;
v___y_2467_ = v___y_2478_;
v___y_2468_ = v___y_2479_;
v___y_2469_ = v___x_2481_;
goto v___jp_2463_;
}
}
v___jp_2486_:
{
uint8_t v___x_2491_; uint8_t v___x_2492_; uint8_t v___x_2493_; uint8_t v___x_2494_; uint8_t v___x_2495_; 
v___x_2491_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_a_2461_);
v___x_2492_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_b_2462_);
v___x_2493_ = l_Lean_Fmt_Doc_Atomicness_max(v___x_2491_, v___x_2492_);
v___x_2494_ = 2;
v___x_2495_ = l_Lean_Fmt_Doc_Atomicness_max(v___x_2493_, v___x_2494_);
v___y_2475_ = v___y_2487_;
v___y_2476_ = v___y_2488_;
v___y_2477_ = v___y_2489_;
v___y_2478_ = v___y_2490_;
v___y_2479_ = v___x_2495_;
goto v___jp_2474_;
}
v___jp_2496_:
{
if (v___y_2497_ == 0)
{
uint8_t v___x_2502_; 
v___x_2502_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_a_2461_);
v___y_2475_ = v___y_2498_;
v___y_2476_ = v___y_2499_;
v___y_2477_ = v___y_2500_;
v___y_2478_ = v___y_2501_;
v___y_2479_ = v___x_2502_;
goto v___jp_2474_;
}
else
{
v___y_2487_ = v___y_2498_;
v___y_2488_ = v___y_2499_;
v___y_2489_ = v___y_2500_;
v___y_2490_ = v___y_2501_;
goto v___jp_2486_;
}
}
v___jp_2504_:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; uint8_t v___x_2509_; uint8_t v___x_2510_; uint8_t v___x_2511_; uint8_t v___x_2512_; uint8_t v___x_2513_; uint8_t v___x_2514_; 
v___x_2506_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_a_2461_);
v___x_2507_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_b_2462_);
v___x_2508_ = l_Option_merge___redArg(v___f_2503_, v___x_2506_, v___x_2507_);
v___x_2509_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_a_2461_);
v___x_2510_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_b_2462_);
v___x_2511_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max(v___x_2509_, v___x_2510_);
v___x_2512_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_a_2461_);
v___x_2513_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_b_2462_);
v___x_2514_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(v___x_2512_, v___x_2513_);
if (v___x_2509_ == 0)
{
uint8_t v___x_2515_; 
v___x_2515_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_b_2462_);
v___y_2475_ = v___x_2514_;
v___y_2476_ = v___y_2505_;
v___y_2477_ = v___x_2511_;
v___y_2478_ = v___x_2508_;
v___y_2479_ = v___x_2515_;
goto v___jp_2474_;
}
else
{
v___y_2497_ = v___x_2510_;
v___y_2498_ = v___x_2514_;
v___y_2499_ = v___y_2505_;
v___y_2500_ = v___x_2511_;
v___y_2501_ = v___x_2508_;
goto v___jp_2496_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append___override(lean_object* v_00_u03c4_2523_, lean_object* v_a_2524_, lean_object* v_b_2525_){
_start:
{
lean_object* v___x_2526_; 
v___x_2526_ = l_Lean_Fmt_Doc_append___override___redArg(v_a_2524_, v_b_2525_);
return v___x_2526_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2(lean_object* v___x_2527_, lean_object* v___x_2528_, lean_object* v_s_2529_, lean_object* v_inst_2530_, lean_object* v_R_2531_, lean_object* v_a_2532_, lean_object* v_b_2533_, lean_object* v_c_2534_){
_start:
{
lean_object* v___x_2535_; 
v___x_2535_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_2528_, v_s_2529_, v_a_2532_, v_b_2533_);
return v___x_2535_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___boxed(lean_object* v___x_2536_, lean_object* v___x_2537_, lean_object* v_s_2538_, lean_object* v_inst_2539_, lean_object* v_R_2540_, lean_object* v_a_2541_, lean_object* v_b_2542_, lean_object* v_c_2543_){
_start:
{
lean_object* v_res_2544_; 
v_res_2544_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2(v___x_2536_, v___x_2537_, v_s_2538_, v_inst_2539_, v_R_2540_, v_a_2541_, v_b_2542_, v_c_2543_);
lean_dec_ref(v_s_2538_);
lean_dec(v___x_2537_);
lean_dec_ref(v___x_2536_);
return v_res_2544_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16(uint16_t v___x_2545_, lean_object* v_00_u03c4_2546_, lean_object* v_b_2547_, uint8_t v___y_2548_){
_start:
{
uint16_t v___x_2549_; 
v___x_2549_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_2545_, v_b_2547_, v___y_2548_);
return v___x_2549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___boxed(lean_object* v___x_2550_, lean_object* v_00_u03c4_2551_, lean_object* v_b_2552_, lean_object* v___y_2553_){
_start:
{
uint16_t v___x_3056__boxed_2554_; uint8_t v___y_3057__boxed_2555_; uint16_t v_res_2556_; lean_object* v_r_2557_; 
v___x_3056__boxed_2554_ = lean_unbox(v___x_2550_);
v___y_3057__boxed_2555_ = lean_unbox(v___y_2553_);
v_res_2556_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16(v___x_3056__boxed_2554_, v_00_u03c4_2551_, v_b_2552_, v___y_3057__boxed_2555_);
lean_dec(v_b_2552_);
v_r_2557_ = lean_box(v_res_2556_);
return v_r_2557_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17(uint16_t v___x_2558_, uint8_t v___y_2559_, lean_object* v_00_u03c4_2560_, lean_object* v_b_2561_){
_start:
{
uint16_t v___x_2562_; 
v___x_2562_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_2558_, v___y_2559_, v_b_2561_);
return v___x_2562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___boxed(lean_object* v___x_2563_, lean_object* v___y_2564_, lean_object* v_00_u03c4_2565_, lean_object* v_b_2566_){
_start:
{
uint16_t v___x_3064__boxed_2567_; uint8_t v___y_3065__boxed_2568_; uint16_t v_res_2569_; lean_object* v_r_2570_; 
v___x_3064__boxed_2567_ = lean_unbox(v___x_2563_);
v___y_3065__boxed_2568_ = lean_unbox(v___y_2564_);
v_res_2569_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17(v___x_3064__boxed_2567_, v___y_3065__boxed_2568_, v_00_u03c4_2565_, v_b_2566_);
lean_dec(v_b_2566_);
v_r_2570_ = lean_box(v_res_2569_);
return v_r_2570_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23(uint16_t v___x_2571_, lean_object* v_00_u03c4_2572_, lean_object* v_b_2573_, uint8_t v___y_2574_, lean_object* v_x_2575_, uint16_t v_x_2576_){
_start:
{
uint16_t v___x_2577_; 
v___x_2577_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_2571_, v_b_2573_, v___y_2574_, v_x_2575_, v_x_2576_);
return v___x_2577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___boxed(lean_object* v___x_2578_, lean_object* v_00_u03c4_2579_, lean_object* v_b_2580_, lean_object* v___y_2581_, lean_object* v_x_2582_, lean_object* v_x_2583_){
_start:
{
uint16_t v___x_3072__boxed_2584_; uint8_t v___y_3073__boxed_2585_; uint16_t v_x_3075__boxed_2586_; uint16_t v_res_2587_; lean_object* v_r_2588_; 
v___x_3072__boxed_2584_ = lean_unbox(v___x_2578_);
v___y_3073__boxed_2585_ = lean_unbox(v___y_2581_);
v_x_3075__boxed_2586_ = lean_unbox(v_x_2583_);
v_res_2587_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23(v___x_3072__boxed_2584_, v_00_u03c4_2579_, v_b_2580_, v___y_3073__boxed_2585_, v_x_2582_, v_x_3075__boxed_2586_);
lean_dec(v_b_2580_);
v_r_2588_ = lean_box(v_res_2587_);
return v_r_2588_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25(uint16_t v___x_2589_, uint8_t v___y_2590_, lean_object* v_00_u03c4_2591_, lean_object* v_b_2592_, lean_object* v_x_2593_, uint16_t v_x_2594_){
_start:
{
uint16_t v___x_2595_; 
v___x_2595_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_2589_, v___y_2590_, v_b_2592_, v_x_2593_, v_x_2594_);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___boxed(lean_object* v___x_2596_, lean_object* v___y_2597_, lean_object* v_00_u03c4_2598_, lean_object* v_b_2599_, lean_object* v_x_2600_, lean_object* v_x_2601_){
_start:
{
uint16_t v___x_3086__boxed_2602_; uint8_t v___y_3087__boxed_2603_; uint16_t v_x_3089__boxed_2604_; uint16_t v_res_2605_; lean_object* v_r_2606_; 
v___x_3086__boxed_2602_ = lean_unbox(v___x_2596_);
v___y_3087__boxed_2603_ = lean_unbox(v___y_2597_);
v_x_3089__boxed_2604_ = lean_unbox(v_x_2601_);
v_res_2605_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25(v___x_3086__boxed_2602_, v___y_3087__boxed_2603_, v_00_u03c4_2598_, v_b_2599_, v_x_2600_, v_x_3089__boxed_2604_);
lean_dec(v_b_2599_);
v_r_2606_ = lean_box(v_res_2605_);
return v_r_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default___redArg(){
_start:
{
lean_object* v___x_2608_; 
v___x_2608_ = lean_box(0);
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default___redArg___boxed(lean_object* v___dummy_2609_){
_start:
{
lean_object* v_res_2610_; 
v_res_2610_ = l_Lean_Fmt_instInhabitedDoc_default___redArg();
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default(lean_object* v_00_u03c4_2611_){
_start:
{
lean_object* v___x_2612_; 
v___x_2612_ = lean_box(0);
return v___x_2612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc___redArg(){
_start:
{
lean_object* v___x_2614_; 
v___x_2614_ = lean_box(0);
return v___x_2614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc___redArg___boxed(lean_object* v___dummy_2615_){
_start:
{
lean_object* v_res_2616_; 
v_res_2616_ = l_Lean_Fmt_instInhabitedDoc___redArg();
return v_res_2616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc(lean_object* v_a_2617_){
_start:
{
lean_object* v___x_2618_; 
v___x_2618_ = lean_box(0);
return v___x_2618_;
}
}
static lean_object* _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_2622_; lean_object* v___x_2623_; 
v___x_2622_ = lean_unsigned_to_nat(2u);
v___x_2623_ = lean_nat_to_int(v___x_2622_);
return v___x_2623_;
}
}
static lean_object* _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; 
v___x_2624_ = lean_unsigned_to_nat(1u);
v___x_2625_ = lean_nat_to_int(v___x_2624_);
return v___x_2625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___redArg(lean_object* v_inst_2722_, lean_object* v_x_2723_, lean_object* v_prec_2724_){
_start:
{
lean_object* v___y_2726_; 
switch(lean_obj_tag(v_x_2723_))
{
case 0:
{
lean_object* v___x_2732_; uint8_t v___x_2733_; 
lean_dec_ref(v_inst_2722_);
v___x_2732_ = lean_unsigned_to_nat(1024u);
v___x_2733_ = lean_nat_dec_le(v___x_2732_, v_prec_2724_);
if (v___x_2733_ == 0)
{
lean_object* v___x_2734_; 
v___x_2734_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2726_ = v___x_2734_;
goto v___jp_2725_;
}
else
{
lean_object* v___x_2735_; 
v___x_2735_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2726_ = v___x_2735_;
goto v___jp_2725_;
}
}
case 1:
{
lean_object* v_f_2736_; lean_object* v___y_2738_; lean_object* v___x_2747_; uint8_t v___x_2748_; 
lean_dec_ref(v_inst_2722_);
v_f_2736_ = lean_ctor_get(v_x_2723_, 1);
lean_inc_ref(v_f_2736_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2747_ = lean_unsigned_to_nat(1024u);
v___x_2748_ = lean_nat_dec_le(v___x_2747_, v_prec_2724_);
if (v___x_2748_ == 0)
{
lean_object* v___x_2749_; 
v___x_2749_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2738_ = v___x_2749_;
goto v___jp_2737_;
}
else
{
lean_object* v___x_2750_; 
v___x_2750_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2738_ = v___x_2750_;
goto v___jp_2737_;
}
v___jp_2737_:
{
lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; 
v___x_2739_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__6));
v___x_2740_ = l_String_quote(v_f_2736_);
v___x_2741_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2741_, 0, v___x_2740_);
v___x_2742_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2742_, 0, v___x_2739_);
lean_ctor_set(v___x_2742_, 1, v___x_2741_);
lean_inc(v___y_2738_);
v___x_2743_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2743_, 0, v___y_2738_);
lean_ctor_set(v___x_2743_, 1, v___x_2742_);
v___x_2744_ = 0;
v___x_2745_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2745_, 0, v___x_2743_);
lean_ctor_set_uint8(v___x_2745_, sizeof(void*)*1, v___x_2744_);
v___x_2746_ = l_Repr_addAppParen(v___x_2745_, v_prec_2724_);
return v___x_2746_;
}
}
case 2:
{
lean_object* v_s_2751_; lean_object* v___y_2753_; lean_object* v___x_2762_; uint8_t v___x_2763_; 
lean_dec_ref(v_inst_2722_);
v_s_2751_ = lean_ctor_get(v_x_2723_, 1);
lean_inc_ref(v_s_2751_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2762_ = lean_unsigned_to_nat(1024u);
v___x_2763_ = lean_nat_dec_le(v___x_2762_, v_prec_2724_);
if (v___x_2763_ == 0)
{
lean_object* v___x_2764_; 
v___x_2764_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2753_ = v___x_2764_;
goto v___jp_2752_;
}
else
{
lean_object* v___x_2765_; 
v___x_2765_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2753_ = v___x_2765_;
goto v___jp_2752_;
}
v___jp_2752_:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; uint8_t v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; 
v___x_2754_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__9));
v___x_2755_ = l_String_quote(v_s_2751_);
v___x_2756_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2755_);
v___x_2757_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2757_, 0, v___x_2754_);
lean_ctor_set(v___x_2757_, 1, v___x_2756_);
lean_inc(v___y_2753_);
v___x_2758_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2758_, 0, v___y_2753_);
lean_ctor_set(v___x_2758_, 1, v___x_2757_);
v___x_2759_ = 0;
v___x_2760_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2760_, 0, v___x_2758_);
lean_ctor_set_uint8(v___x_2760_, sizeof(void*)*1, v___x_2759_);
v___x_2761_ = l_Repr_addAppParen(v___x_2760_, v_prec_2724_);
return v___x_2761_;
}
}
case 3:
{
lean_object* v_id_2766_; lean_object* v_d_2767_; lean_object* v___x_2768_; lean_object* v___y_2770_; uint8_t v___x_2783_; 
v_id_2766_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_id_2766_);
v_d_2767_ = lean_ctor_get(v_x_2723_, 2);
lean_inc(v_d_2767_);
lean_dec_ref_known(v_x_2723_, 3);
v___x_2768_ = lean_unsigned_to_nat(1024u);
v___x_2783_ = lean_nat_dec_le(v___x_2768_, v_prec_2724_);
if (v___x_2783_ == 0)
{
lean_object* v___x_2784_; 
v___x_2784_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2770_ = v___x_2784_;
goto v___jp_2769_;
}
else
{
lean_object* v___x_2785_; 
v___x_2785_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2770_ = v___x_2785_;
goto v___jp_2769_;
}
v___jp_2769_:
{
lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; uint8_t v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2771_ = lean_box(1);
v___x_2772_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__12));
v___x_2773_ = l_Nat_reprFast(v_id_2766_);
lean_dec(v_id_2766_);
v___x_2774_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2774_, 0, v___x_2773_);
v___x_2775_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2775_, 0, v___x_2772_);
lean_ctor_set(v___x_2775_, 1, v___x_2774_);
v___x_2776_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2776_, 0, v___x_2775_);
lean_ctor_set(v___x_2776_, 1, v___x_2771_);
v___x_2777_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2767_, v___x_2768_);
v___x_2778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2776_);
lean_ctor_set(v___x_2778_, 1, v___x_2777_);
lean_inc(v___y_2770_);
v___x_2779_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2779_, 0, v___y_2770_);
lean_ctor_set(v___x_2779_, 1, v___x_2778_);
v___x_2780_ = 0;
v___x_2781_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2781_, 0, v___x_2779_);
lean_ctor_set_uint8(v___x_2781_, sizeof(void*)*1, v___x_2780_);
v___x_2782_ = l_Repr_addAppParen(v___x_2781_, v_prec_2724_);
return v___x_2782_;
}
}
case 4:
{
lean_object* v_d_2786_; lean_object* v___x_2787_; lean_object* v___y_2789_; uint8_t v___x_2797_; 
v_d_2786_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_d_2786_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2787_ = lean_unsigned_to_nat(1024u);
v___x_2797_ = lean_nat_dec_le(v___x_2787_, v_prec_2724_);
if (v___x_2797_ == 0)
{
lean_object* v___x_2798_; 
v___x_2798_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2789_ = v___x_2798_;
goto v___jp_2788_;
}
else
{
lean_object* v___x_2799_; 
v___x_2799_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2789_ = v___x_2799_;
goto v___jp_2788_;
}
v___jp_2788_:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; uint8_t v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; 
v___x_2790_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__15));
v___x_2791_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2786_, v___x_2787_);
v___x_2792_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2792_, 0, v___x_2790_);
lean_ctor_set(v___x_2792_, 1, v___x_2791_);
lean_inc(v___y_2789_);
v___x_2793_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2793_, 0, v___y_2789_);
lean_ctor_set(v___x_2793_, 1, v___x_2792_);
v___x_2794_ = 0;
v___x_2795_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2795_, 0, v___x_2793_);
lean_ctor_set_uint8(v___x_2795_, sizeof(void*)*1, v___x_2794_);
v___x_2796_ = l_Repr_addAppParen(v___x_2795_, v_prec_2724_);
return v___x_2796_;
}
}
case 5:
{
lean_object* v_d_2800_; lean_object* v___x_2801_; lean_object* v___y_2803_; uint8_t v___x_2811_; 
v_d_2800_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_d_2800_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2801_ = lean_unsigned_to_nat(1024u);
v___x_2811_ = lean_nat_dec_le(v___x_2801_, v_prec_2724_);
if (v___x_2811_ == 0)
{
lean_object* v___x_2812_; 
v___x_2812_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2803_ = v___x_2812_;
goto v___jp_2802_;
}
else
{
lean_object* v___x_2813_; 
v___x_2813_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2803_ = v___x_2813_;
goto v___jp_2802_;
}
v___jp_2802_:
{
lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; uint8_t v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2804_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__18));
v___x_2805_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2800_, v___x_2801_);
v___x_2806_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2806_, 0, v___x_2804_);
lean_ctor_set(v___x_2806_, 1, v___x_2805_);
lean_inc(v___y_2803_);
v___x_2807_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2807_, 0, v___y_2803_);
lean_ctor_set(v___x_2807_, 1, v___x_2806_);
v___x_2808_ = 0;
v___x_2809_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2809_, 0, v___x_2807_);
lean_ctor_set_uint8(v___x_2809_, sizeof(void*)*1, v___x_2808_);
v___x_2810_ = l_Repr_addAppParen(v___x_2809_, v_prec_2724_);
return v___x_2810_;
}
}
case 6:
{
lean_object* v_n_2814_; uint8_t v_isCumulative_2815_; lean_object* v_d_2816_; lean_object* v___x_2817_; lean_object* v___y_2819_; uint8_t v___x_2835_; 
v_n_2814_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_n_2814_);
v_isCumulative_2815_ = lean_ctor_get_uint8(v_x_2723_, sizeof(void*)*3 + 8);
v_d_2816_ = lean_ctor_get(v_x_2723_, 2);
lean_inc(v_d_2816_);
lean_dec_ref_known(v_x_2723_, 3);
v___x_2817_ = lean_unsigned_to_nat(1024u);
v___x_2835_ = lean_nat_dec_le(v___x_2817_, v_prec_2724_);
if (v___x_2835_ == 0)
{
lean_object* v___x_2836_; 
v___x_2836_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2819_ = v___x_2836_;
goto v___jp_2818_;
}
else
{
lean_object* v___x_2837_; 
v___x_2837_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2819_ = v___x_2837_;
goto v___jp_2818_;
}
v___jp_2818_:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; uint8_t v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
v___x_2820_ = lean_box(1);
v___x_2821_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__21));
v___x_2822_ = l_Nat_reprFast(v_n_2814_);
lean_dec(v_n_2814_);
v___x_2823_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2823_, 0, v___x_2822_);
v___x_2824_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2824_, 0, v___x_2821_);
lean_ctor_set(v___x_2824_, 1, v___x_2823_);
v___x_2825_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2825_, 0, v___x_2824_);
lean_ctor_set(v___x_2825_, 1, v___x_2820_);
v___x_2826_ = l_Bool_repr___redArg(v_isCumulative_2815_);
v___x_2827_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2827_, 0, v___x_2825_);
lean_ctor_set(v___x_2827_, 1, v___x_2826_);
v___x_2828_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2828_, 0, v___x_2827_);
lean_ctor_set(v___x_2828_, 1, v___x_2820_);
v___x_2829_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2816_, v___x_2817_);
v___x_2830_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2830_, 0, v___x_2828_);
lean_ctor_set(v___x_2830_, 1, v___x_2829_);
lean_inc(v___y_2819_);
v___x_2831_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2831_, 0, v___y_2819_);
lean_ctor_set(v___x_2831_, 1, v___x_2830_);
v___x_2832_ = 0;
v___x_2833_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2833_, 0, v___x_2831_);
lean_ctor_set_uint8(v___x_2833_, sizeof(void*)*1, v___x_2832_);
v___x_2834_ = l_Repr_addAppParen(v___x_2833_, v_prec_2724_);
return v___x_2834_;
}
}
case 7:
{
lean_object* v_d_2838_; lean_object* v___x_2839_; lean_object* v___y_2841_; uint8_t v___x_2849_; 
v_d_2838_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_d_2838_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2839_ = lean_unsigned_to_nat(1024u);
v___x_2849_ = lean_nat_dec_le(v___x_2839_, v_prec_2724_);
if (v___x_2849_ == 0)
{
lean_object* v___x_2850_; 
v___x_2850_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2841_ = v___x_2850_;
goto v___jp_2840_;
}
else
{
lean_object* v___x_2851_; 
v___x_2851_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2841_ = v___x_2851_;
goto v___jp_2840_;
}
v___jp_2840_:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; uint8_t v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; 
v___x_2842_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__24));
v___x_2843_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2838_, v___x_2839_);
v___x_2844_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2844_, 0, v___x_2842_);
lean_ctor_set(v___x_2844_, 1, v___x_2843_);
lean_inc(v___y_2841_);
v___x_2845_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2845_, 0, v___y_2841_);
lean_ctor_set(v___x_2845_, 1, v___x_2844_);
v___x_2846_ = 0;
v___x_2847_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2847_, 0, v___x_2845_);
lean_ctor_set_uint8(v___x_2847_, sizeof(void*)*1, v___x_2846_);
v___x_2848_ = l_Repr_addAppParen(v___x_2847_, v_prec_2724_);
return v___x_2848_;
}
}
case 8:
{
uint8_t v_onlyNonCumulative_2852_; lean_object* v_d_2853_; lean_object* v___x_2854_; lean_object* v___y_2856_; uint8_t v___x_2868_; 
v_onlyNonCumulative_2852_ = lean_ctor_get_uint8(v_x_2723_, sizeof(void*)*2 + 8);
v_d_2853_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_d_2853_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2854_ = lean_unsigned_to_nat(1024u);
v___x_2868_ = lean_nat_dec_le(v___x_2854_, v_prec_2724_);
if (v___x_2868_ == 0)
{
lean_object* v___x_2869_; 
v___x_2869_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2856_ = v___x_2869_;
goto v___jp_2855_;
}
else
{
lean_object* v___x_2870_; 
v___x_2870_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2856_ = v___x_2870_;
goto v___jp_2855_;
}
v___jp_2855_:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; uint8_t v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; 
v___x_2857_ = lean_box(1);
v___x_2858_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__27));
v___x_2859_ = l_Bool_repr___redArg(v_onlyNonCumulative_2852_);
v___x_2860_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2860_, 0, v___x_2858_);
lean_ctor_set(v___x_2860_, 1, v___x_2859_);
v___x_2861_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2861_, 0, v___x_2860_);
lean_ctor_set(v___x_2861_, 1, v___x_2857_);
v___x_2862_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2853_, v___x_2854_);
v___x_2863_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2863_, 0, v___x_2861_);
lean_ctor_set(v___x_2863_, 1, v___x_2862_);
lean_inc(v___y_2856_);
v___x_2864_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2864_, 0, v___y_2856_);
lean_ctor_set(v___x_2864_, 1, v___x_2863_);
v___x_2865_ = 0;
v___x_2866_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2866_, 0, v___x_2864_);
lean_ctor_set_uint8(v___x_2866_, sizeof(void*)*1, v___x_2865_);
v___x_2867_ = l_Repr_addAppParen(v___x_2866_, v_prec_2724_);
return v___x_2867_;
}
}
case 9:
{
lean_object* v_d_2871_; lean_object* v___x_2872_; lean_object* v___y_2874_; uint8_t v___x_2882_; 
v_d_2871_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_d_2871_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2872_ = lean_unsigned_to_nat(1024u);
v___x_2882_ = lean_nat_dec_le(v___x_2872_, v_prec_2724_);
if (v___x_2882_ == 0)
{
lean_object* v___x_2883_; 
v___x_2883_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2874_ = v___x_2883_;
goto v___jp_2873_;
}
else
{
lean_object* v___x_2884_; 
v___x_2884_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2874_ = v___x_2884_;
goto v___jp_2873_;
}
v___jp_2873_:
{
lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; uint8_t v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2875_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__30));
v___x_2876_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2871_, v___x_2872_);
v___x_2877_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2877_, 0, v___x_2875_);
lean_ctor_set(v___x_2877_, 1, v___x_2876_);
lean_inc(v___y_2874_);
v___x_2878_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2878_, 0, v___y_2874_);
lean_ctor_set(v___x_2878_, 1, v___x_2877_);
v___x_2879_ = 0;
v___x_2880_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2880_, 0, v___x_2878_);
lean_ctor_set_uint8(v___x_2880_, sizeof(void*)*1, v___x_2879_);
v___x_2881_ = l_Repr_addAppParen(v___x_2880_, v_prec_2724_);
return v___x_2881_;
}
}
case 10:
{
lean_object* v_d_2885_; lean_object* v___x_2886_; lean_object* v___y_2888_; uint8_t v___x_2896_; 
v_d_2885_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_d_2885_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2886_ = lean_unsigned_to_nat(1024u);
v___x_2896_ = lean_nat_dec_le(v___x_2886_, v_prec_2724_);
if (v___x_2896_ == 0)
{
lean_object* v___x_2897_; 
v___x_2897_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2888_ = v___x_2897_;
goto v___jp_2887_;
}
else
{
lean_object* v___x_2898_; 
v___x_2898_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2888_ = v___x_2898_;
goto v___jp_2887_;
}
v___jp_2887_:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; uint8_t v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; 
v___x_2889_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__33));
v___x_2890_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2885_, v___x_2886_);
v___x_2891_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2891_, 0, v___x_2889_);
lean_ctor_set(v___x_2891_, 1, v___x_2890_);
lean_inc(v___y_2888_);
v___x_2892_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2892_, 0, v___y_2888_);
lean_ctor_set(v___x_2892_, 1, v___x_2891_);
v___x_2893_ = 0;
v___x_2894_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2894_, 0, v___x_2892_);
lean_ctor_set_uint8(v___x_2894_, sizeof(void*)*1, v___x_2893_);
v___x_2895_ = l_Repr_addAppParen(v___x_2894_, v_prec_2724_);
return v___x_2895_;
}
}
case 11:
{
lean_object* v_d_2899_; lean_object* v___x_2900_; lean_object* v___y_2902_; uint8_t v___x_2910_; 
v_d_2899_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_d_2899_);
lean_dec_ref_known(v_x_2723_, 2);
v___x_2900_ = lean_unsigned_to_nat(1024u);
v___x_2910_ = lean_nat_dec_le(v___x_2900_, v_prec_2724_);
if (v___x_2910_ == 0)
{
lean_object* v___x_2911_; 
v___x_2911_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2902_ = v___x_2911_;
goto v___jp_2901_;
}
else
{
lean_object* v___x_2912_; 
v___x_2912_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2902_ = v___x_2912_;
goto v___jp_2901_;
}
v___jp_2901_:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; uint8_t v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2903_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__36));
v___x_2904_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2899_, v___x_2900_);
v___x_2905_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2905_, 0, v___x_2903_);
lean_ctor_set(v___x_2905_, 1, v___x_2904_);
lean_inc(v___y_2902_);
v___x_2906_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2906_, 0, v___y_2902_);
lean_ctor_set(v___x_2906_, 1, v___x_2905_);
v___x_2907_ = 0;
v___x_2908_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2908_, 0, v___x_2906_);
lean_ctor_set_uint8(v___x_2908_, sizeof(void*)*1, v___x_2907_);
v___x_2909_ = l_Repr_addAppParen(v___x_2908_, v_prec_2724_);
return v___x_2909_;
}
}
case 12:
{
lean_object* v_d_2913_; lean_object* v___x_2914_; lean_object* v___y_2916_; uint8_t v___x_2924_; 
v_d_2913_ = lean_ctor_get(v_x_2723_, 2);
lean_inc(v_d_2913_);
lean_dec_ref_known(v_x_2723_, 3);
v___x_2914_ = lean_unsigned_to_nat(1024u);
v___x_2924_ = lean_nat_dec_le(v___x_2914_, v_prec_2724_);
if (v___x_2924_ == 0)
{
lean_object* v___x_2925_; 
v___x_2925_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2916_ = v___x_2925_;
goto v___jp_2915_;
}
else
{
lean_object* v___x_2926_; 
v___x_2926_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2916_ = v___x_2926_;
goto v___jp_2915_;
}
v___jp_2915_:
{
lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; uint8_t v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; 
v___x_2917_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__41));
v___x_2918_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2913_, v___x_2914_);
v___x_2919_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2919_, 0, v___x_2917_);
lean_ctor_set(v___x_2919_, 1, v___x_2918_);
lean_inc(v___y_2916_);
v___x_2920_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2920_, 0, v___y_2916_);
lean_ctor_set(v___x_2920_, 1, v___x_2919_);
v___x_2921_ = 0;
v___x_2922_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2922_, 0, v___x_2920_);
lean_ctor_set_uint8(v___x_2922_, sizeof(void*)*1, v___x_2921_);
v___x_2923_ = l_Repr_addAppParen(v___x_2922_, v_prec_2724_);
return v___x_2923_;
}
}
case 13:
{
lean_object* v_cost_2927_; lean_object* v_d_2928_; lean_object* v___x_2929_; lean_object* v___y_2931_; uint8_t v___x_2943_; 
v_cost_2927_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_cost_2927_);
v_d_2928_ = lean_ctor_get(v_x_2723_, 2);
lean_inc(v_d_2928_);
lean_dec_ref_known(v_x_2723_, 3);
v___x_2929_ = lean_unsigned_to_nat(1024u);
v___x_2943_ = lean_nat_dec_le(v___x_2929_, v_prec_2724_);
if (v___x_2943_ == 0)
{
lean_object* v___x_2944_; 
v___x_2944_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2931_ = v___x_2944_;
goto v___jp_2930_;
}
else
{
lean_object* v___x_2945_; 
v___x_2945_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2931_ = v___x_2945_;
goto v___jp_2930_;
}
v___jp_2930_:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; uint8_t v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2932_ = lean_box(1);
v___x_2933_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__44));
lean_inc_ref(v_inst_2722_);
v___x_2934_ = lean_apply_2(v_inst_2722_, v_cost_2927_, v___x_2929_);
v___x_2935_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2933_);
lean_ctor_set(v___x_2935_, 1, v___x_2934_);
v___x_2936_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2936_, 0, v___x_2935_);
lean_ctor_set(v___x_2936_, 1, v___x_2932_);
v___x_2937_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_d_2928_, v___x_2929_);
v___x_2938_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2938_, 0, v___x_2936_);
lean_ctor_set(v___x_2938_, 1, v___x_2937_);
lean_inc(v___y_2931_);
v___x_2939_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___y_2931_);
lean_ctor_set(v___x_2939_, 1, v___x_2938_);
v___x_2940_ = 0;
v___x_2941_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2941_, 0, v___x_2939_);
lean_ctor_set_uint8(v___x_2941_, sizeof(void*)*1, v___x_2940_);
v___x_2942_ = l_Repr_addAppParen(v___x_2941_, v_prec_2724_);
return v___x_2942_;
}
}
case 14:
{
lean_object* v_a_2946_; lean_object* v_b_2947_; lean_object* v___x_2948_; lean_object* v___y_2950_; uint8_t v___x_2962_; 
v_a_2946_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_a_2946_);
v_b_2947_ = lean_ctor_get(v_x_2723_, 2);
lean_inc(v_b_2947_);
lean_dec_ref_known(v_x_2723_, 3);
v___x_2948_ = lean_unsigned_to_nat(1024u);
v___x_2962_ = lean_nat_dec_le(v___x_2948_, v_prec_2724_);
if (v___x_2962_ == 0)
{
lean_object* v___x_2963_; 
v___x_2963_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2950_ = v___x_2963_;
goto v___jp_2949_;
}
else
{
lean_object* v___x_2964_; 
v___x_2964_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2950_ = v___x_2964_;
goto v___jp_2949_;
}
v___jp_2949_:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; 
v___x_2951_ = lean_box(1);
v___x_2952_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__47));
lean_inc_ref(v_inst_2722_);
v___x_2953_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_a_2946_, v___x_2948_);
v___x_2954_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2954_, 0, v___x_2952_);
lean_ctor_set(v___x_2954_, 1, v___x_2953_);
v___x_2955_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2954_);
lean_ctor_set(v___x_2955_, 1, v___x_2951_);
v___x_2956_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_b_2947_, v___x_2948_);
v___x_2957_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2955_);
lean_ctor_set(v___x_2957_, 1, v___x_2956_);
lean_inc(v___y_2950_);
v___x_2958_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___y_2950_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
v___x_2959_ = 0;
v___x_2960_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2960_, 0, v___x_2958_);
lean_ctor_set_uint8(v___x_2960_, sizeof(void*)*1, v___x_2959_);
v___x_2961_ = l_Repr_addAppParen(v___x_2960_, v_prec_2724_);
return v___x_2961_;
}
}
default: 
{
lean_object* v_a_2965_; lean_object* v_b_2966_; lean_object* v___x_2967_; lean_object* v___y_2969_; uint8_t v___x_2981_; 
v_a_2965_ = lean_ctor_get(v_x_2723_, 1);
lean_inc(v_a_2965_);
v_b_2966_ = lean_ctor_get(v_x_2723_, 2);
lean_inc(v_b_2966_);
lean_dec_ref_known(v_x_2723_, 3);
v___x_2967_ = lean_unsigned_to_nat(1024u);
v___x_2981_ = lean_nat_dec_le(v___x_2967_, v_prec_2724_);
if (v___x_2981_ == 0)
{
lean_object* v___x_2982_; 
v___x_2982_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2969_ = v___x_2982_;
goto v___jp_2968_;
}
else
{
lean_object* v___x_2983_; 
v___x_2983_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2969_ = v___x_2983_;
goto v___jp_2968_;
}
v___jp_2968_:
{
lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; uint8_t v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; 
v___x_2970_ = lean_box(1);
v___x_2971_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__50));
lean_inc_ref(v_inst_2722_);
v___x_2972_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_a_2965_, v___x_2967_);
v___x_2973_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2973_, 0, v___x_2971_);
lean_ctor_set(v___x_2973_, 1, v___x_2972_);
v___x_2974_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2974_, 0, v___x_2973_);
lean_ctor_set(v___x_2974_, 1, v___x_2970_);
v___x_2975_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2722_, v_b_2966_, v___x_2967_);
v___x_2976_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2976_, 0, v___x_2974_);
lean_ctor_set(v___x_2976_, 1, v___x_2975_);
lean_inc(v___y_2969_);
v___x_2977_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2977_, 0, v___y_2969_);
lean_ctor_set(v___x_2977_, 1, v___x_2976_);
v___x_2978_ = 0;
v___x_2979_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2979_, 0, v___x_2977_);
lean_ctor_set_uint8(v___x_2979_, sizeof(void*)*1, v___x_2978_);
v___x_2980_ = l_Repr_addAppParen(v___x_2979_, v_prec_2724_);
return v___x_2980_;
}
}
}
v___jp_2725_:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; uint8_t v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2727_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__1));
lean_inc(v___y_2726_);
v___x_2728_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2728_, 0, v___y_2726_);
lean_ctor_set(v___x_2728_, 1, v___x_2727_);
v___x_2729_ = 0;
v___x_2730_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2730_, 0, v___x_2728_);
lean_ctor_set_uint8(v___x_2730_, sizeof(void*)*1, v___x_2729_);
v___x_2731_ = l_Repr_addAppParen(v___x_2730_, v_prec_2724_);
return v___x_2731_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___boxed(lean_object* v_inst_2984_, lean_object* v_x_2985_, lean_object* v_prec_2986_){
_start:
{
lean_object* v_res_2987_; 
v_res_2987_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2984_, v_x_2985_, v_prec_2986_);
lean_dec(v_prec_2986_);
return v_res_2987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr(lean_object* v_00_u03c4_2988_, lean_object* v_inst_2989_, lean_object* v_x_2990_, lean_object* v_prec_2991_){
_start:
{
lean_object* v___x_2992_; 
v___x_2992_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2989_, v_x_2990_, v_prec_2991_);
return v___x_2992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___boxed(lean_object* v_00_u03c4_2993_, lean_object* v_inst_2994_, lean_object* v_x_2995_, lean_object* v_prec_2996_){
_start:
{
lean_object* v_res_2997_; 
v_res_2997_ = l_Lean_Fmt_instReprDoc_repr(v_00_u03c4_2993_, v_inst_2994_, v_x_2995_, v_prec_2996_);
lean_dec(v_prec_2996_);
return v_res_2997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc___redArg(lean_object* v_inst_2998_){
_start:
{
lean_object* v___x_2999_; 
v___x_2999_ = lean_alloc_closure((void*)(l_Lean_Fmt_instReprDoc_repr___boxed), 4, 2);
lean_closure_set(v___x_2999_, 0, lean_box(0));
lean_closure_set(v___x_2999_, 1, v_inst_2998_);
return v___x_2999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc(lean_object* v_00_u03c4_3000_, lean_object* v_inst_3001_){
_start:
{
lean_object* v___x_3002_; 
v___x_3002_ = lean_alloc_closure((void*)(l_Lean_Fmt_instReprDoc_repr___boxed), 4, 2);
lean_closure_set(v___x_3002_, 0, lean_box(0));
lean_closure_set(v___x_3002_, 1, v_inst_3001_);
return v___x_3002_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isFailure___redArg(lean_object* v_d_3003_, uint8_t v_fullness_3004_){
_start:
{
uint16_t v___x_3005_; uint16_t v___x_3006_; uint16_t v___x_3007_; uint16_t v___x_3008_; uint16_t v___x_3009_; uint16_t v___x_3010_; uint8_t v___x_3011_; 
v___x_3005_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_3003_);
v___x_3006_ = lean_uint8_to_uint16(v_fullness_3004_);
v___x_3007_ = lean_uint16_shift_right(v___x_3005_, v___x_3006_);
v___x_3008_ = 1;
v___x_3009_ = lean_uint16_land(v___x_3007_, v___x_3008_);
v___x_3010_ = 0;
v___x_3011_ = lean_uint16_dec_eq(v___x_3009_, v___x_3010_);
if (v___x_3011_ == 0)
{
uint8_t v___x_3012_; 
v___x_3012_ = 1;
return v___x_3012_;
}
else
{
uint8_t v___x_3013_; 
v___x_3013_ = 0;
return v___x_3013_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isFailure___redArg___boxed(lean_object* v_d_3014_, lean_object* v_fullness_3015_){
_start:
{
uint8_t v_fullness_boxed_3016_; uint8_t v_res_3017_; lean_object* v_r_3018_; 
v_fullness_boxed_3016_ = lean_unbox(v_fullness_3015_);
v_res_3017_ = l_Lean_Fmt_Doc_isFailure___redArg(v_d_3014_, v_fullness_boxed_3016_);
lean_dec(v_d_3014_);
v_r_3018_ = lean_box(v_res_3017_);
return v_r_3018_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isFailure(lean_object* v_00_u03c4_3019_, lean_object* v_d_3020_, uint8_t v_fullness_3021_){
_start:
{
uint8_t v___x_3022_; 
v___x_3022_ = l_Lean_Fmt_Doc_isFailure___redArg(v_d_3020_, v_fullness_3021_);
return v___x_3022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isFailure___boxed(lean_object* v_00_u03c4_3023_, lean_object* v_d_3024_, lean_object* v_fullness_3025_){
_start:
{
uint8_t v_fullness_boxed_3026_; uint8_t v_res_3027_; lean_object* v_r_3028_; 
v_fullness_boxed_3026_ = lean_unbox(v_fullness_3025_);
v_res_3027_ = l_Lean_Fmt_Doc_isFailure(v_00_u03c4_3023_, v_d_3024_, v_fullness_boxed_3026_);
lean_dec(v_d_3024_);
v_r_3028_ = lean_box(v_res_3027_);
return v_r_3028_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_neverFails___redArg(lean_object* v_d_3029_, uint8_t v_fullness_3030_){
_start:
{
uint16_t v___x_3031_; uint16_t v___x_3032_; uint16_t v___x_3033_; uint16_t v___x_3034_; uint16_t v___x_3035_; uint16_t v___x_3036_; uint8_t v___x_3037_; 
v___x_3031_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_3029_);
v___x_3032_ = lean_uint8_to_uint16(v_fullness_3030_);
v___x_3033_ = lean_uint16_shift_right(v___x_3031_, v___x_3032_);
v___x_3034_ = 1;
v___x_3035_ = lean_uint16_land(v___x_3033_, v___x_3034_);
v___x_3036_ = 0;
v___x_3037_ = lean_uint16_dec_eq(v___x_3035_, v___x_3036_);
if (v___x_3037_ == 0)
{
uint8_t v___x_3038_; 
v___x_3038_ = 1;
return v___x_3038_;
}
else
{
uint8_t v___x_3039_; 
v___x_3039_ = 0;
return v___x_3039_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFails___redArg___boxed(lean_object* v_d_3040_, lean_object* v_fullness_3041_){
_start:
{
uint8_t v_fullness_boxed_3042_; uint8_t v_res_3043_; lean_object* v_r_3044_; 
v_fullness_boxed_3042_ = lean_unbox(v_fullness_3041_);
v_res_3043_ = l_Lean_Fmt_Doc_neverFails___redArg(v_d_3040_, v_fullness_boxed_3042_);
lean_dec(v_d_3040_);
v_r_3044_ = lean_box(v_res_3043_);
return v_r_3044_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_neverFails(lean_object* v_00_u03c4_3045_, lean_object* v_d_3046_, uint8_t v_fullness_3047_){
_start:
{
uint8_t v___x_3048_; 
v___x_3048_ = l_Lean_Fmt_Doc_neverFails___redArg(v_d_3046_, v_fullness_3047_);
return v___x_3048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFails___boxed(lean_object* v_00_u03c4_3049_, lean_object* v_d_3050_, lean_object* v_fullness_3051_){
_start:
{
uint8_t v_fullness_boxed_3052_; uint8_t v_res_3053_; lean_object* v_r_3054_; 
v_fullness_boxed_3052_ = lean_unbox(v_fullness_3051_);
v_res_3053_ = l_Lean_Fmt_Doc_neverFails(v_00_u03c4_3049_, v_d_3050_, v_fullness_boxed_3052_);
lean_dec(v_d_3050_);
v_r_3054_ = lean_box(v_res_3053_);
return v_r_3054_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(lean_object* v_d_3055_, uint8_t v_fullness_3056_){
_start:
{
uint16_t v___x_3057_; uint16_t v___x_3058_; uint16_t v___x_3059_; uint16_t v___x_3060_; uint16_t v___x_3061_; uint16_t v___x_3062_; uint16_t v___x_3063_; uint16_t v___x_3064_; uint8_t v___x_3065_; 
v___x_3057_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_3055_);
v___x_3058_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_3055_);
v___x_3059_ = lean_uint16_lor(v___x_3057_, v___x_3058_);
v___x_3060_ = lean_uint8_to_uint16(v_fullness_3056_);
v___x_3061_ = lean_uint16_shift_right(v___x_3059_, v___x_3060_);
v___x_3062_ = 1;
v___x_3063_ = lean_uint16_land(v___x_3061_, v___x_3062_);
v___x_3064_ = 0;
v___x_3065_ = lean_uint16_dec_eq(v___x_3063_, v___x_3064_);
return v___x_3065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hasContextDependentFailure___redArg___boxed(lean_object* v_d_3066_, lean_object* v_fullness_3067_){
_start:
{
uint8_t v_fullness_boxed_3068_; uint8_t v_res_3069_; lean_object* v_r_3070_; 
v_fullness_boxed_3068_ = lean_unbox(v_fullness_3067_);
v_res_3069_ = l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(v_d_3066_, v_fullness_boxed_3068_);
lean_dec(v_d_3066_);
v_r_3070_ = lean_box(v_res_3069_);
return v_r_3070_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_hasContextDependentFailure(lean_object* v_00_u03c4_3071_, lean_object* v_d_3072_, uint8_t v_fullness_3073_){
_start:
{
uint8_t v___x_3074_; 
v___x_3074_ = l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(v_d_3072_, v_fullness_3073_);
return v___x_3074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hasContextDependentFailure___boxed(lean_object* v_00_u03c4_3075_, lean_object* v_d_3076_, lean_object* v_fullness_3077_){
_start:
{
uint8_t v_fullness_boxed_3078_; uint8_t v_res_3079_; lean_object* v_r_3080_; 
v_fullness_boxed_3078_ = lean_unbox(v_fullness_3077_);
v_res_3079_ = l_Lean_Fmt_Doc_hasContextDependentFailure(v_00_u03c4_3075_, v_d_3076_, v_fullness_boxed_3078_);
lean_dec(v_d_3076_);
v_r_3080_ = lean_box(v_res_3079_);
return v_r_3080_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(lean_object* v_d_3081_){
_start:
{
uint8_t v___x_3082_; 
v___x_3082_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_3081_);
if (v___x_3082_ == 0)
{
uint8_t v___x_3083_; 
v___x_3083_ = 1;
return v___x_3083_;
}
else
{
uint8_t v___x_3084_; 
v___x_3084_ = 0;
return v___x_3084_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysEmpty___redArg___boxed(lean_object* v_d_3085_){
_start:
{
uint8_t v_res_3086_; lean_object* v_r_3087_; 
v_res_3086_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d_3085_);
lean_dec(v_d_3085_);
v_r_3087_ = lean_box(v_res_3086_);
return v_r_3087_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty(lean_object* v_00_u03c4_3088_, lean_object* v_d_3089_){
_start:
{
uint8_t v___x_3090_; 
v___x_3090_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d_3089_);
return v___x_3090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysEmpty___boxed(lean_object* v_00_u03c4_3091_, lean_object* v_d_3092_){
_start:
{
uint8_t v_res_3093_; lean_object* v_r_3094_; 
v_res_3093_ = l_Lean_Fmt_Doc_isAlwaysEmpty(v_00_u03c4_3091_, v_d_3092_);
lean_dec(v_d_3092_);
v_r_3094_ = lean_box(v_res_3093_);
return v_r_3094_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(lean_object* v_d_3095_){
_start:
{
uint8_t v___x_3096_; 
v___x_3096_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_3095_);
if (v___x_3096_ == 0)
{
uint8_t v___x_3097_; 
v___x_3097_ = 1;
return v___x_3097_;
}
else
{
uint8_t v___x_3098_; 
v___x_3098_ = 0;
return v___x_3098_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg___boxed(lean_object* v_d_3099_){
_start:
{
uint8_t v_res_3100_; lean_object* v_r_3101_; 
v_res_3100_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(v_d_3099_);
lean_dec(v_d_3099_);
v_r_3101_ = lean_box(v_res_3100_);
return v_r_3101_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty(lean_object* v_00_u03c4_3102_, lean_object* v_d_3103_){
_start:
{
uint8_t v___x_3104_; 
v___x_3104_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(v_d_3103_);
return v___x_3104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysNonEmpty___boxed(lean_object* v_00_u03c4_3105_, lean_object* v_d_3106_){
_start:
{
uint8_t v_res_3107_; lean_object* v_r_3108_; 
v_res_3107_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty(v_00_u03c4_3105_, v_d_3106_);
lean_dec(v_d_3106_);
v_r_3108_ = lean_box(v_res_3107_);
return v_r_3108_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isCompoundAtomic___redArg(lean_object* v_d_3109_){
_start:
{
uint8_t v___x_3110_; 
v___x_3110_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_3109_);
if (v___x_3110_ == 2)
{
uint8_t v___x_3111_; 
v___x_3111_ = 1;
return v___x_3111_;
}
else
{
if (v___x_3110_ == 0)
{
uint8_t v___x_3112_; 
v___x_3112_ = 1;
return v___x_3112_;
}
else
{
uint8_t v___x_3113_; 
v___x_3113_ = 0;
return v___x_3113_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isCompoundAtomic___redArg___boxed(lean_object* v_d_3114_){
_start:
{
uint8_t v_res_3115_; lean_object* v_r_3116_; 
v_res_3115_ = l_Lean_Fmt_Doc_isCompoundAtomic___redArg(v_d_3114_);
lean_dec(v_d_3114_);
v_r_3116_ = lean_box(v_res_3115_);
return v_r_3116_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isCompoundAtomic(lean_object* v_00_u03c4_3117_, lean_object* v_d_3118_){
_start:
{
uint8_t v___x_3119_; 
v___x_3119_ = l_Lean_Fmt_Doc_isCompoundAtomic___redArg(v_d_3118_);
return v___x_3119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isCompoundAtomic___boxed(lean_object* v_00_u03c4_3120_, lean_object* v_d_3121_){
_start:
{
uint8_t v_res_3122_; lean_object* v_r_3123_; 
v_res_3122_ = l_Lean_Fmt_Doc_isCompoundAtomic(v_00_u03c4_3120_, v_d_3121_);
lean_dec(v_d_3121_);
v_r_3123_ = lean_box(v_res_3122_);
return v_r_3123_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAtomic___redArg(lean_object* v_d_3124_){
_start:
{
uint8_t v___x_3125_; 
v___x_3125_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_3124_);
if (v___x_3125_ == 0)
{
uint8_t v___x_3126_; 
v___x_3126_ = 1;
return v___x_3126_;
}
else
{
uint8_t v___x_3127_; 
v___x_3127_ = 0;
return v___x_3127_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAtomic___redArg___boxed(lean_object* v_d_3128_){
_start:
{
uint8_t v_res_3129_; lean_object* v_r_3130_; 
v_res_3129_ = l_Lean_Fmt_Doc_isAtomic___redArg(v_d_3128_);
lean_dec(v_d_3128_);
v_r_3130_ = lean_box(v_res_3129_);
return v_r_3130_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAtomic(lean_object* v_00_u03c4_3131_, lean_object* v_d_3132_){
_start:
{
uint8_t v___x_3133_; 
v___x_3133_ = l_Lean_Fmt_Doc_isAtomic___redArg(v_d_3132_);
return v___x_3133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAtomic___boxed(lean_object* v_00_u03c4_3134_, lean_object* v_d_3135_){
_start:
{
uint8_t v_res_3136_; lean_object* v_r_3137_; 
v_res_3136_ = l_Lean_Fmt_Doc_isAtomic(v_00_u03c4_3134_, v_d_3135_);
lean_dec(v_d_3135_);
v_r_3137_ = lean_box(v_res_3136_);
return v_r_3137_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_empty___redArg___closed__1(void){
_start:
{
lean_object* v___x_3139_; lean_object* v___x_3140_; 
v___x_3139_ = ((lean_object*)(l_Lean_Fmt_Doc_empty___redArg___closed__0));
v___x_3140_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_3139_);
return v___x_3140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty___redArg(){
_start:
{
lean_object* v___x_3142_; 
v___x_3142_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_3142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty___redArg___boxed(lean_object* v___dummy_3143_){
_start:
{
lean_object* v_res_3144_; 
v_res_3144_ = l_Lean_Fmt_Doc_empty___redArg();
return v_res_3144_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_empty___closed__0(void){
_start:
{
lean_object* v___x_3145_; 
v___x_3145_ = l_Lean_Fmt_Doc_empty___redArg();
return v___x_3145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty(lean_object* v_00_u03c4_3146_){
_start:
{
lean_object* v___x_3147_; 
v___x_3147_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_3147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maybeFlattened___redArg(lean_object* v_d_3148_){
_start:
{
lean_object* v___x_3149_; lean_object* v___x_3150_; 
lean_inc(v_d_3148_);
v___x_3149_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_d_3148_);
v___x_3150_ = l_Lean_Fmt_Doc_either___override___redArg(v_d_3148_, v___x_3149_);
return v___x_3150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maybeFlattened(lean_object* v_00_u03c4_3151_, lean_object* v_d_3152_){
_start:
{
lean_object* v___x_3153_; 
v___x_3153_ = l_Lean_Fmt_Doc_maybeFlattened___redArg(v_d_3152_);
return v___x_3153_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_nl___redArg___closed__1(void){
_start:
{
lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___x_3155_ = ((lean_object*)(l_Lean_Fmt_Doc_nl___redArg___closed__0));
v___x_3156_ = l_Lean_Fmt_Doc_newline___override___redArg(v___x_3155_);
return v___x_3156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl___redArg(){
_start:
{
lean_object* v___x_3158_; 
v___x_3158_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___redArg___closed__1, &l_Lean_Fmt_Doc_nl___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_nl___redArg___closed__1);
return v___x_3158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl___redArg___boxed(lean_object* v___dummy_3159_){
_start:
{
lean_object* v_res_3160_; 
v_res_3160_ = l_Lean_Fmt_Doc_nl___redArg();
return v_res_3160_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_nl___closed__0(void){
_start:
{
lean_object* v___x_3161_; 
v___x_3161_ = l_Lean_Fmt_Doc_nl___redArg();
return v___x_3161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl(lean_object* v_00_u03c4_3162_){
_start:
{
lean_object* v___x_3163_; 
v___x_3163_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
return v___x_3163_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_break___redArg___closed__0(void){
_start:
{
lean_object* v___x_3164_; lean_object* v___x_3165_; 
v___x_3164_ = ((lean_object*)(l_Lean_Fmt_Doc_empty___redArg___closed__0));
v___x_3165_ = l_Lean_Fmt_Doc_newline___override___redArg(v___x_3164_);
return v___x_3165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break___redArg(){
_start:
{
lean_object* v___x_3167_; 
v___x_3167_ = lean_obj_once(&l_Lean_Fmt_Doc_break___redArg___closed__0, &l_Lean_Fmt_Doc_break___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_break___redArg___closed__0);
return v___x_3167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break___redArg___boxed(lean_object* v___dummy_3168_){
_start:
{
lean_object* v_res_3169_; 
v_res_3169_ = l_Lean_Fmt_Doc_break___redArg();
return v_res_3169_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_break___closed__0(void){
_start:
{
lean_object* v___x_3170_; 
v___x_3170_ = l_Lean_Fmt_Doc_break___redArg();
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break(lean_object* v_00_u03c4_3171_){
_start:
{
lean_object* v___x_3172_; 
v___x_3172_ = lean_obj_once(&l_Lean_Fmt_Doc_break___closed__0, &l_Lean_Fmt_Doc_break___closed__0_once, _init_l_Lean_Fmt_Doc_break___closed__0);
return v___x_3172_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_hardNl___redArg___closed__0(void){
_start:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3173_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v___x_3174_ = l_Lean_Fmt_Doc_unflattenable___override___redArg(v___x_3173_);
return v___x_3174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl___redArg(){
_start:
{
lean_object* v___x_3176_; 
v___x_3176_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___redArg___closed__0, &l_Lean_Fmt_Doc_hardNl___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___redArg___closed__0);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl___redArg___boxed(lean_object* v___dummy_3177_){
_start:
{
lean_object* v_res_3178_; 
v_res_3178_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v_res_3178_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_hardNl___closed__0(void){
_start:
{
lean_object* v___x_3179_; 
v___x_3179_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_3179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl(lean_object* v_00_u03c4_3180_){
_start:
{
lean_object* v___x_3181_; 
v___x_3181_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nested___redArg(lean_object* v_d_3182_){
_start:
{
lean_object* v___x_3183_; uint8_t v___x_3184_; lean_object* v___x_3185_; 
v___x_3183_ = lean_unsigned_to_nat(2u);
v___x_3184_ = 0;
v___x_3185_ = l_Lean_Fmt_Doc_indented___override___redArg(v___x_3183_, v___x_3184_, v_d_3182_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nested(lean_object* v_00_u03c4_3186_, lean_object* v_d_3187_){
_start:
{
lean_object* v___x_3188_; 
v___x_3188_ = l_Lean_Fmt_Doc_nested___redArg(v_d_3187_);
return v___x_3188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNested___redArg(lean_object* v_d_3189_){
_start:
{
lean_object* v___x_3190_; uint8_t v___x_3191_; lean_object* v___x_3192_; 
v___x_3190_ = lean_unsigned_to_nat(2u);
v___x_3191_ = 1;
v___x_3192_ = l_Lean_Fmt_Doc_indented___override___redArg(v___x_3190_, v___x_3191_, v_d_3189_);
return v___x_3192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNested(lean_object* v_00_u03c4_3193_, lean_object* v_d_3194_){
_start:
{
lean_object* v___x_3195_; 
v___x_3195_ = l_Lean_Fmt_Doc_hardNested___redArg(v_d_3194_);
return v___x_3195_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(lean_object* v_a_3196_, lean_object* v_b_3197_){
_start:
{
lean_object* v_array_3198_; lean_object* v_start_3199_; lean_object* v_stop_3200_; lean_object* v___x_3202_; uint8_t v_isShared_3203_; uint8_t v_isSharedCheck_3213_; 
v_array_3198_ = lean_ctor_get(v_a_3196_, 0);
v_start_3199_ = lean_ctor_get(v_a_3196_, 1);
v_stop_3200_ = lean_ctor_get(v_a_3196_, 2);
v_isSharedCheck_3213_ = !lean_is_exclusive(v_a_3196_);
if (v_isSharedCheck_3213_ == 0)
{
v___x_3202_ = v_a_3196_;
v_isShared_3203_ = v_isSharedCheck_3213_;
goto v_resetjp_3201_;
}
else
{
lean_inc(v_stop_3200_);
lean_inc(v_start_3199_);
lean_inc(v_array_3198_);
lean_dec(v_a_3196_);
v___x_3202_ = lean_box(0);
v_isShared_3203_ = v_isSharedCheck_3213_;
goto v_resetjp_3201_;
}
v_resetjp_3201_:
{
uint8_t v___x_3204_; 
v___x_3204_ = lean_nat_dec_lt(v_start_3199_, v_stop_3200_);
if (v___x_3204_ == 0)
{
lean_del_object(v___x_3202_);
lean_dec(v_stop_3200_);
lean_dec(v_start_3199_);
lean_dec_ref(v_array_3198_);
return v_b_3197_;
}
else
{
lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3208_; 
v___x_3205_ = lean_unsigned_to_nat(1u);
v___x_3206_ = lean_nat_add(v_start_3199_, v___x_3205_);
lean_inc_ref(v_array_3198_);
if (v_isShared_3203_ == 0)
{
lean_ctor_set(v___x_3202_, 1, v___x_3206_);
v___x_3208_ = v___x_3202_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3212_; 
v_reuseFailAlloc_3212_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3212_, 0, v_array_3198_);
lean_ctor_set(v_reuseFailAlloc_3212_, 1, v___x_3206_);
lean_ctor_set(v_reuseFailAlloc_3212_, 2, v_stop_3200_);
v___x_3208_ = v_reuseFailAlloc_3212_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
lean_object* v___x_3209_; lean_object* v___x_3210_; 
v___x_3209_ = lean_array_fget(v_array_3198_, v_start_3199_);
lean_dec(v_start_3199_);
lean_dec_ref(v_array_3198_);
v___x_3210_ = l_Lean_Fmt_Doc_either___override___redArg(v_b_3197_, v___x_3209_);
v_a_3196_ = v___x_3208_;
v_b_3197_ = v___x_3210_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_oneOf___redArg(lean_object* v_ds_3214_){
_start:
{
lean_object* v___x_3215_; lean_object* v___x_3216_; uint8_t v___x_3217_; 
v___x_3215_ = lean_unsigned_to_nat(0u);
v___x_3216_ = lean_array_get_size(v_ds_3214_);
v___x_3217_ = lean_nat_dec_lt(v___x_3215_, v___x_3216_);
if (v___x_3217_ == 0)
{
lean_object* v___x_3218_; 
lean_dec_ref(v_ds_3214_);
v___x_3218_ = lean_box(0);
return v___x_3218_;
}
else
{
lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; 
v___x_3219_ = lean_array_fget(v_ds_3214_, v___x_3215_);
v___x_3220_ = lean_unsigned_to_nat(1u);
v___x_3221_ = l_Array_toSubarray___redArg(v_ds_3214_, v___x_3220_, v___x_3216_);
v___x_3222_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(v___x_3221_, v___x_3219_);
return v___x_3222_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_oneOf(lean_object* v_00_u03c4_3223_, lean_object* v_ds_3224_){
_start:
{
lean_object* v___x_3225_; 
v___x_3225_ = l_Lean_Fmt_Doc_oneOf___redArg(v_ds_3224_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0(lean_object* v_00_u03c4_3226_, lean_object* v_inst_3227_, lean_object* v_R_3228_, lean_object* v_a_3229_, lean_object* v_b_3230_, lean_object* v_c_3231_){
_start:
{
lean_object* v___x_3232_; 
v___x_3232_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(v_a_3229_, v_b_3230_);
return v___x_3232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg___lam__0(lean_object* v_d1_3233_, lean_object* v_d2_3234_){
_start:
{
uint8_t v___x_3235_; 
v___x_3235_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d1_3233_);
if (v___x_3235_ == 0)
{
uint8_t v___x_3236_; 
v___x_3236_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d2_3234_);
if (v___x_3236_ == 0)
{
lean_object* v___x_3237_; 
v___x_3237_ = l_Lean_Fmt_Doc_append___override___redArg(v_d1_3233_, v_d2_3234_);
return v___x_3237_;
}
else
{
lean_dec(v_d2_3234_);
return v_d1_3233_;
}
}
else
{
lean_dec(v_d1_3233_);
return v_d2_3234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg(){
_start:
{
lean_object* v___f_3240_; 
v___f_3240_ = ((lean_object*)(l_Lean_Fmt_instAppendDoc___redArg___closed__0));
return v___f_3240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg___boxed(lean_object* v___dummy_3241_){
_start:
{
lean_object* v_res_3242_; 
v_res_3242_ = l_Lean_Fmt_instAppendDoc___redArg();
return v_res_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc(lean_object* v_00_u03c4_3243_){
_start:
{
lean_object* v___f_3244_; 
v___f_3244_ = ((lean_object*)(l_Lean_Fmt_instAppendDoc___redArg___closed__0));
return v___f_3244_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(lean_object* v_a_3245_, lean_object* v_b_3246_){
_start:
{
lean_object* v_array_3247_; lean_object* v_start_3248_; lean_object* v_stop_3249_; lean_object* v___x_3251_; uint8_t v_isShared_3252_; uint8_t v_isSharedCheck_3266_; 
v_array_3247_ = lean_ctor_get(v_a_3245_, 0);
v_start_3248_ = lean_ctor_get(v_a_3245_, 1);
v_stop_3249_ = lean_ctor_get(v_a_3245_, 2);
v_isSharedCheck_3266_ = !lean_is_exclusive(v_a_3245_);
if (v_isSharedCheck_3266_ == 0)
{
v___x_3251_ = v_a_3245_;
v_isShared_3252_ = v_isSharedCheck_3266_;
goto v_resetjp_3250_;
}
else
{
lean_inc(v_stop_3249_);
lean_inc(v_start_3248_);
lean_inc(v_array_3247_);
lean_dec(v_a_3245_);
v___x_3251_ = lean_box(0);
v_isShared_3252_ = v_isSharedCheck_3266_;
goto v_resetjp_3250_;
}
v_resetjp_3250_:
{
uint8_t v___x_3253_; 
v___x_3253_ = lean_nat_dec_lt(v_start_3248_, v_stop_3249_);
if (v___x_3253_ == 0)
{
lean_del_object(v___x_3251_);
lean_dec(v_stop_3249_);
lean_dec(v_start_3248_);
lean_dec_ref(v_array_3247_);
return v_b_3246_;
}
else
{
lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3257_; 
v___x_3254_ = lean_unsigned_to_nat(1u);
v___x_3255_ = lean_nat_add(v_start_3248_, v___x_3254_);
lean_inc_ref(v_array_3247_);
if (v_isShared_3252_ == 0)
{
lean_ctor_set(v___x_3251_, 1, v___x_3255_);
v___x_3257_ = v___x_3251_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3265_; 
v_reuseFailAlloc_3265_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3265_, 0, v_array_3247_);
lean_ctor_set(v_reuseFailAlloc_3265_, 1, v___x_3255_);
lean_ctor_set(v_reuseFailAlloc_3265_, 2, v_stop_3249_);
v___x_3257_ = v_reuseFailAlloc_3265_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
lean_object* v___x_3258_; uint8_t v___x_3259_; 
v___x_3258_ = lean_array_fget(v_array_3247_, v_start_3248_);
lean_dec(v_start_3248_);
lean_dec_ref(v_array_3247_);
v___x_3259_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_b_3246_);
if (v___x_3259_ == 0)
{
uint8_t v___x_3260_; 
v___x_3260_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___x_3258_);
if (v___x_3260_ == 0)
{
lean_object* v___x_3261_; 
v___x_3261_ = l_Lean_Fmt_Doc_append___override___redArg(v_b_3246_, v___x_3258_);
v_a_3245_ = v___x_3257_;
v_b_3246_ = v___x_3261_;
goto _start;
}
else
{
lean_dec(v___x_3258_);
v_a_3245_ = v___x_3257_;
goto _start;
}
}
else
{
lean_dec(v_b_3246_);
v_a_3245_ = v___x_3257_;
v_b_3246_ = v___x_3258_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_join___redArg(lean_object* v_ds_3267_){
_start:
{
lean_object* v___x_3268_; lean_object* v___x_3269_; uint8_t v___x_3270_; 
v___x_3268_ = lean_unsigned_to_nat(0u);
v___x_3269_ = lean_array_get_size(v_ds_3267_);
v___x_3270_ = lean_nat_dec_lt(v___x_3268_, v___x_3269_);
if (v___x_3270_ == 0)
{
lean_object* v___x_3271_; 
lean_dec_ref(v_ds_3267_);
v___x_3271_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_3271_;
}
else
{
lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; 
v___x_3272_ = lean_array_fget(v_ds_3267_, v___x_3268_);
v___x_3273_ = lean_unsigned_to_nat(1u);
v___x_3274_ = l_Array_toSubarray___redArg(v_ds_3267_, v___x_3273_, v___x_3269_);
v___x_3275_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(v___x_3274_, v___x_3272_);
return v___x_3275_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_join(lean_object* v_00_u03c4_3276_, lean_object* v_ds_3277_){
_start:
{
lean_object* v___x_3278_; 
v___x_3278_ = l_Lean_Fmt_Doc_join___redArg(v_ds_3277_);
return v___x_3278_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0(lean_object* v_00_u03c4_3279_, lean_object* v_inst_3280_, lean_object* v_R_3281_, lean_object* v_a_3282_, lean_object* v_b_3283_, lean_object* v_c_3284_){
_start:
{
lean_object* v___x_3285_; 
v___x_3285_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(v_a_3282_, v_b_3283_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(lean_object* v_sep_3286_, lean_object* v_a_3287_, lean_object* v_b_3288_){
_start:
{
lean_object* v_array_3289_; lean_object* v_start_3290_; lean_object* v_stop_3291_; lean_object* v___x_3293_; uint8_t v_isShared_3294_; uint8_t v_isSharedCheck_3313_; 
v_array_3289_ = lean_ctor_get(v_a_3287_, 0);
v_start_3290_ = lean_ctor_get(v_a_3287_, 1);
v_stop_3291_ = lean_ctor_get(v_a_3287_, 2);
v_isSharedCheck_3313_ = !lean_is_exclusive(v_a_3287_);
if (v_isSharedCheck_3313_ == 0)
{
v___x_3293_ = v_a_3287_;
v_isShared_3294_ = v_isSharedCheck_3313_;
goto v_resetjp_3292_;
}
else
{
lean_inc(v_stop_3291_);
lean_inc(v_start_3290_);
lean_inc(v_array_3289_);
lean_dec(v_a_3287_);
v___x_3293_ = lean_box(0);
v_isShared_3294_ = v_isSharedCheck_3313_;
goto v_resetjp_3292_;
}
v_resetjp_3292_:
{
uint8_t v___x_3295_; 
v___x_3295_ = lean_nat_dec_lt(v_start_3290_, v_stop_3291_);
if (v___x_3295_ == 0)
{
lean_del_object(v___x_3293_);
lean_dec(v_stop_3291_);
lean_dec(v_start_3290_);
lean_dec_ref(v_array_3289_);
lean_dec(v_sep_3286_);
return v_b_3288_;
}
else
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3299_; 
v___x_3296_ = lean_unsigned_to_nat(1u);
v___x_3297_ = lean_nat_add(v_start_3290_, v___x_3296_);
lean_inc_ref(v_array_3289_);
if (v_isShared_3294_ == 0)
{
lean_ctor_set(v___x_3293_, 1, v___x_3297_);
v___x_3299_ = v___x_3293_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v_array_3289_);
lean_ctor_set(v_reuseFailAlloc_3312_, 1, v___x_3297_);
lean_ctor_set(v_reuseFailAlloc_3312_, 2, v_stop_3291_);
v___x_3299_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
lean_object* v___x_3300_; lean_object* v___y_3302_; uint8_t v___x_3309_; 
v___x_3300_ = lean_array_fget(v_array_3289_, v_start_3290_);
lean_dec(v_start_3290_);
lean_dec_ref(v_array_3289_);
v___x_3309_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_b_3288_);
if (v___x_3309_ == 0)
{
uint8_t v___x_3310_; 
v___x_3310_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_sep_3286_);
if (v___x_3310_ == 0)
{
lean_object* v___x_3311_; 
lean_inc(v_sep_3286_);
v___x_3311_ = l_Lean_Fmt_Doc_append___override___redArg(v_b_3288_, v_sep_3286_);
v___y_3302_ = v___x_3311_;
goto v___jp_3301_;
}
else
{
v___y_3302_ = v_b_3288_;
goto v___jp_3301_;
}
}
else
{
lean_dec(v_b_3288_);
lean_inc(v_sep_3286_);
v___y_3302_ = v_sep_3286_;
goto v___jp_3301_;
}
v___jp_3301_:
{
uint8_t v___x_3303_; 
v___x_3303_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___y_3302_);
if (v___x_3303_ == 0)
{
uint8_t v___x_3304_; 
v___x_3304_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___x_3300_);
if (v___x_3304_ == 0)
{
lean_object* v___x_3305_; 
v___x_3305_ = l_Lean_Fmt_Doc_append___override___redArg(v___y_3302_, v___x_3300_);
v_a_3287_ = v___x_3299_;
v_b_3288_ = v___x_3305_;
goto _start;
}
else
{
lean_dec(v___x_3300_);
v_a_3287_ = v___x_3299_;
v_b_3288_ = v___y_3302_;
goto _start;
}
}
else
{
lean_dec(v___y_3302_);
v_a_3287_ = v___x_3299_;
v_b_3288_ = v___x_3300_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_joinUsing___redArg(lean_object* v_sep_3314_, lean_object* v_ds_3315_){
_start:
{
lean_object* v___x_3316_; lean_object* v___x_3317_; uint8_t v___x_3318_; 
v___x_3316_ = lean_unsigned_to_nat(0u);
v___x_3317_ = lean_array_get_size(v_ds_3315_);
v___x_3318_ = lean_nat_dec_lt(v___x_3316_, v___x_3317_);
if (v___x_3318_ == 0)
{
lean_object* v___x_3319_; 
lean_dec_ref(v_ds_3315_);
lean_dec(v_sep_3314_);
v___x_3319_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_3319_;
}
else
{
lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; 
v___x_3320_ = lean_array_fget(v_ds_3315_, v___x_3316_);
v___x_3321_ = lean_unsigned_to_nat(1u);
v___x_3322_ = l_Array_toSubarray___redArg(v_ds_3315_, v___x_3321_, v___x_3317_);
v___x_3323_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(v_sep_3314_, v___x_3322_, v___x_3320_);
return v___x_3323_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_joinUsing(lean_object* v_00_u03c4_3324_, lean_object* v_sep_3325_, lean_object* v_ds_3326_){
_start:
{
lean_object* v___x_3327_; 
v___x_3327_ = l_Lean_Fmt_Doc_joinUsing___redArg(v_sep_3325_, v_ds_3326_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0(lean_object* v_00_u03c4_3328_, lean_object* v_sep_3329_, lean_object* v_inst_3330_, lean_object* v_R_3331_, lean_object* v_a_3332_, lean_object* v_b_3333_, lean_object* v_c_3334_){
_start:
{
lean_object* v___x_3335_; 
v___x_3335_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(v_sep_3329_, v_a_3332_, v_b_3333_);
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(lean_object* v_upperBound_3336_, lean_object* v_sep_3337_, lean_object* v_ds_3338_, lean_object* v_a_3339_, lean_object* v_b_3340_){
_start:
{
uint8_t v___x_3341_; 
v___x_3341_ = lean_nat_dec_lt(v_a_3339_, v_upperBound_3336_);
if (v___x_3341_ == 0)
{
lean_dec(v_a_3339_);
lean_dec_ref(v_sep_3337_);
return v_b_3340_;
}
else
{
lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v_flat_3345_; lean_object* v_broken_3346_; lean_object* v_fst_3347_; lean_object* v_snd_3348_; lean_object* v___x_3350_; uint8_t v_isShared_3351_; uint8_t v_isSharedCheck_3383_; 
v___x_3342_ = lean_unsigned_to_nat(1u);
v___x_3343_ = lean_nat_sub(v_a_3339_, v___x_3342_);
lean_inc_ref(v_sep_3337_);
v___x_3344_ = lean_apply_1(v_sep_3337_, v___x_3343_);
v_flat_3345_ = lean_ctor_get(v___x_3344_, 0);
lean_inc(v_flat_3345_);
v_broken_3346_ = lean_ctor_get(v___x_3344_, 1);
lean_inc(v_broken_3346_);
lean_dec_ref(v___x_3344_);
v_fst_3347_ = lean_ctor_get(v_b_3340_, 0);
v_snd_3348_ = lean_ctor_get(v_b_3340_, 1);
v_isSharedCheck_3383_ = !lean_is_exclusive(v_b_3340_);
if (v_isSharedCheck_3383_ == 0)
{
v___x_3350_ = v_b_3340_;
v_isShared_3351_ = v_isSharedCheck_3383_;
goto v_resetjp_3349_;
}
else
{
lean_inc(v_snd_3348_);
lean_inc(v_fst_3347_);
lean_dec(v_b_3340_);
v___x_3350_ = lean_box(0);
v_isShared_3351_ = v_isSharedCheck_3383_;
goto v_resetjp_3349_;
}
v_resetjp_3349_:
{
lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3379_; 
v___x_3352_ = lean_array_fget_borrowed(v_ds_3338_, v_a_3339_);
v___x_3353_ = lean_unsigned_to_nat(2u);
v___x_3354_ = lean_mk_empty_array_with_capacity(v___x_3353_);
lean_inc(v_fst_3347_);
lean_inc_ref(v___x_3354_);
v___x_3355_ = lean_array_push(v___x_3354_, v_fst_3347_);
v___x_3356_ = lean_array_push(v___x_3355_, v_snd_3348_);
v___x_3357_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3356_);
lean_inc_n(v___x_3352_, 2);
v___x_3358_ = l_Lean_Fmt_Doc_flattened___override___redArg(v___x_3352_);
v___x_3359_ = lean_unsigned_to_nat(3u);
v___x_3360_ = lean_mk_empty_array_with_capacity(v___x_3359_);
v___x_3361_ = lean_array_push(v___x_3360_, v_fst_3347_);
v___x_3362_ = lean_array_push(v___x_3361_, v_flat_3345_);
lean_inc(v___x_3358_);
v___x_3363_ = lean_array_push(v___x_3362_, v___x_3358_);
v___x_3364_ = l_Lean_Fmt_Doc_join___redArg(v___x_3363_);
v___x_3365_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
v___x_3366_ = lean_unsigned_to_nat(4u);
v___x_3367_ = lean_mk_empty_array_with_capacity(v___x_3366_);
v___x_3368_ = lean_array_push(v___x_3367_, v___x_3357_);
v___x_3369_ = lean_array_push(v___x_3368_, v_broken_3346_);
v___x_3370_ = lean_array_push(v___x_3369_, v___x_3365_);
lean_inc_ref(v___x_3370_);
v___x_3371_ = lean_array_push(v___x_3370_, v___x_3358_);
v___x_3372_ = l_Lean_Fmt_Doc_join___redArg(v___x_3371_);
v___x_3373_ = lean_array_push(v___x_3354_, v___x_3364_);
v___x_3374_ = lean_array_push(v___x_3373_, v___x_3372_);
v___x_3375_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3374_);
v___x_3376_ = lean_array_push(v___x_3370_, v___x_3352_);
v___x_3377_ = l_Lean_Fmt_Doc_join___redArg(v___x_3376_);
if (v_isShared_3351_ == 0)
{
lean_ctor_set(v___x_3350_, 1, v___x_3377_);
lean_ctor_set(v___x_3350_, 0, v___x_3375_);
v___x_3379_ = v___x_3350_;
goto v_reusejp_3378_;
}
else
{
lean_object* v_reuseFailAlloc_3382_; 
v_reuseFailAlloc_3382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3382_, 0, v___x_3375_);
lean_ctor_set(v_reuseFailAlloc_3382_, 1, v___x_3377_);
v___x_3379_ = v_reuseFailAlloc_3382_;
goto v_reusejp_3378_;
}
v_reusejp_3378_:
{
lean_object* v___x_3380_; 
v___x_3380_ = lean_nat_add(v_a_3339_, v___x_3342_);
lean_dec(v_a_3339_);
v_a_3339_ = v___x_3380_;
v_b_3340_ = v___x_3379_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg___boxed(lean_object* v_upperBound_3384_, lean_object* v_sep_3385_, lean_object* v_ds_3386_, lean_object* v_a_3387_, lean_object* v_b_3388_){
_start:
{
lean_object* v_res_3389_; 
v_res_3389_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v_upperBound_3384_, v_sep_3385_, v_ds_3386_, v_a_3387_, v_b_3388_);
lean_dec_ref(v_ds_3386_);
lean_dec(v_upperBound_3384_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___redArg(lean_object* v_ds_3390_, lean_object* v_sep_3391_){
_start:
{
lean_object* v___x_3392_; lean_object* v___x_3393_; uint8_t v___x_3394_; 
v___x_3392_ = lean_array_get_size(v_ds_3390_);
v___x_3393_ = lean_unsigned_to_nat(0u);
v___x_3394_ = lean_nat_dec_eq(v___x_3392_, v___x_3393_);
if (v___x_3394_ == 0)
{
lean_object* v___x_3395_; lean_object* v_lastNotFlattened_3396_; lean_object* v___x_3397_; uint8_t v___x_3398_; 
v___x_3395_ = lean_box(0);
v_lastNotFlattened_3396_ = lean_array_get_borrowed(v___x_3395_, v_ds_3390_, v___x_3393_);
v___x_3397_ = lean_unsigned_to_nat(1u);
v___x_3398_ = lean_nat_dec_eq(v___x_3392_, v___x_3397_);
if (v___x_3398_ == 0)
{
lean_object* v_lastFlattened_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v_fst_3402_; lean_object* v_snd_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; 
lean_inc_n(v_lastNotFlattened_3396_, 2);
v_lastFlattened_3399_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_lastNotFlattened_3396_);
v___x_3400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3400_, 0, v_lastFlattened_3399_);
lean_ctor_set(v___x_3400_, 1, v_lastNotFlattened_3396_);
v___x_3401_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v___x_3392_, v_sep_3391_, v_ds_3390_, v___x_3397_, v___x_3400_);
v_fst_3402_ = lean_ctor_get(v___x_3401_, 0);
lean_inc(v_fst_3402_);
v_snd_3403_ = lean_ctor_get(v___x_3401_, 1);
lean_inc(v_snd_3403_);
lean_dec_ref(v___x_3401_);
v___x_3404_ = lean_unsigned_to_nat(2u);
v___x_3405_ = lean_mk_empty_array_with_capacity(v___x_3404_);
v___x_3406_ = lean_array_push(v___x_3405_, v_fst_3402_);
v___x_3407_ = lean_array_push(v___x_3406_, v_snd_3403_);
v___x_3408_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3407_);
return v___x_3408_;
}
else
{
lean_dec_ref(v_sep_3391_);
lean_inc(v_lastNotFlattened_3396_);
return v_lastNotFlattened_3396_;
}
}
else
{
lean_object* v___x_3409_; 
lean_dec_ref(v_sep_3391_);
v___x_3409_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_3409_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___redArg___boxed(lean_object* v_ds_3410_, lean_object* v_sep_3411_){
_start:
{
lean_object* v_res_3412_; 
v_res_3412_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3410_, v_sep_3411_);
lean_dec_ref(v_ds_3410_);
return v_res_3412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith(lean_object* v_00_u03c4_3413_, lean_object* v_ds_3414_, lean_object* v_sep_3415_){
_start:
{
lean_object* v___x_3416_; 
v___x_3416_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3414_, v_sep_3415_);
return v___x_3416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___boxed(lean_object* v_00_u03c4_3417_, lean_object* v_ds_3418_, lean_object* v_sep_3419_){
_start:
{
lean_object* v_res_3420_; 
v_res_3420_ = l_Lean_Fmt_Doc_fillWith(v_00_u03c4_3417_, v_ds_3418_, v_sep_3419_);
lean_dec_ref(v_ds_3418_);
return v_res_3420_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0(lean_object* v_00_u03c4_3421_, lean_object* v_upperBound_3422_, lean_object* v_sep_3423_, lean_object* v_ds_3424_, lean_object* v_inst_3425_, lean_object* v_R_3426_, lean_object* v_a_3427_, lean_object* v_b_3428_, lean_object* v_c_3429_){
_start:
{
lean_object* v___x_3430_; 
v___x_3430_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v_upperBound_3422_, v_sep_3423_, v_ds_3424_, v_a_3427_, v_b_3428_);
return v___x_3430_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___boxed(lean_object* v_00_u03c4_3431_, lean_object* v_upperBound_3432_, lean_object* v_sep_3433_, lean_object* v_ds_3434_, lean_object* v_inst_3435_, lean_object* v_R_3436_, lean_object* v_a_3437_, lean_object* v_b_3438_, lean_object* v_c_3439_){
_start:
{
lean_object* v_res_3440_; 
v_res_3440_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0(v_00_u03c4_3431_, v_upperBound_3432_, v_sep_3433_, v_ds_3434_, v_inst_3435_, v_R_3436_, v_a_3437_, v_b_3438_, v_c_3439_);
lean_dec_ref(v_ds_3434_);
lean_dec(v_upperBound_3432_);
return v_res_3440_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; 
v___x_3441_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3442_, 0, v___x_3441_);
lean_ctor_set(v___x_3442_, 1, v___x_3441_);
return v___x_3442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0(lean_object* v_x_3443_){
_start:
{
lean_object* v___x_3444_; 
v___x_3444_ = lean_obj_once(&l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0);
return v___x_3444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0___boxed(lean_object* v_x_3445_){
_start:
{
lean_object* v_res_3446_; 
v_res_3446_ = l_Lean_Fmt_Doc_fill___redArg___lam__0(v_x_3445_);
lean_dec(v_x_3445_);
return v_res_3446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg(lean_object* v_ds_3448_){
_start:
{
lean_object* v___f_3449_; lean_object* v___x_3450_; 
v___f_3449_ = ((lean_object*)(l_Lean_Fmt_Doc_fill___redArg___closed__0));
v___x_3450_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3448_, v___f_3449_);
return v___x_3450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___boxed(lean_object* v_ds_3451_){
_start:
{
lean_object* v_res_3452_; 
v_res_3452_ = l_Lean_Fmt_Doc_fill___redArg(v_ds_3451_);
lean_dec_ref(v_ds_3451_);
return v_res_3452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill(lean_object* v_00_u03c4_3453_, lean_object* v_ds_3454_){
_start:
{
lean_object* v___x_3455_; 
v___x_3455_ = l_Lean_Fmt_Doc_fill___redArg(v_ds_3454_);
return v___x_3455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___boxed(lean_object* v_00_u03c4_3456_, lean_object* v_ds_3457_){
_start:
{
lean_object* v_res_3458_; 
v_res_3458_ = l_Lean_Fmt_Doc_fill(v_00_u03c4_3456_, v_ds_3457_);
lean_dec_ref(v_ds_3457_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___lam__0(lean_object* v_sep_3459_, lean_object* v_x_3460_){
_start:
{
lean_object* v___x_3461_; 
lean_inc(v_sep_3459_);
v___x_3461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3461_, 0, v_sep_3459_);
lean_ctor_set(v___x_3461_, 1, v_sep_3459_);
return v___x_3461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___lam__0___boxed(lean_object* v_sep_3462_, lean_object* v_x_3463_){
_start:
{
lean_object* v_res_3464_; 
v_res_3464_ = l_Lean_Fmt_Doc_fillUsing___redArg___lam__0(v_sep_3462_, v_x_3463_);
lean_dec(v_x_3463_);
return v_res_3464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg(lean_object* v_sep_3465_, lean_object* v_ds_3466_){
_start:
{
lean_object* v___f_3467_; lean_object* v___x_3468_; 
v___f_3467_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillUsing___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3467_, 0, v_sep_3465_);
v___x_3468_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3466_, v___f_3467_);
return v___x_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___boxed(lean_object* v_sep_3469_, lean_object* v_ds_3470_){
_start:
{
lean_object* v_res_3471_; 
v_res_3471_ = l_Lean_Fmt_Doc_fillUsing___redArg(v_sep_3469_, v_ds_3470_);
lean_dec_ref(v_ds_3470_);
return v_res_3471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing(lean_object* v_00_u03c4_3472_, lean_object* v_sep_3473_, lean_object* v_ds_3474_){
_start:
{
lean_object* v___x_3475_; 
v___x_3475_ = l_Lean_Fmt_Doc_fillUsing___redArg(v_sep_3473_, v_ds_3474_);
return v___x_3475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___boxed(lean_object* v_00_u03c4_3476_, lean_object* v_sep_3477_, lean_object* v_ds_3478_){
_start:
{
lean_object* v_res_3479_; 
v_res_3479_ = l_Lean_Fmt_Doc_fillUsing(v_00_u03c4_3476_, v_sep_3477_, v_ds_3478_);
lean_dec_ref(v_ds_3478_);
return v_res_3479_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3480_; lean_object* v___x_3481_; 
v___x_3480_ = ((lean_object*)(l_Lean_Fmt_Doc_nl___redArg___closed__0));
v___x_3481_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_3480_);
return v___x_3481_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; 
v___x_3482_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3483_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v___x_3484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3484_, 0, v___x_3483_);
lean_ctor_set(v___x_3484_, 1, v___x_3482_);
return v___x_3484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0(lean_object* v_x_3485_){
_start:
{
lean_object* v___x_3486_; 
v___x_3486_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1);
return v___x_3486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___boxed(lean_object* v_x_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0(v_x_3487_);
lean_dec(v_x_3487_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg(lean_object* v_ds_3490_){
_start:
{
lean_object* v___f_3491_; lean_object* v___x_3492_; 
v___f_3491_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpace___redArg___closed__0));
v___x_3492_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3490_, v___f_3491_);
return v___x_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___boxed(lean_object* v_ds_3493_){
_start:
{
lean_object* v_res_3494_; 
v_res_3494_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_ds_3493_);
lean_dec_ref(v_ds_3493_);
return v_res_3494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace(lean_object* v_00_u03c4_3495_, lean_object* v_ds_3496_){
_start:
{
lean_object* v___x_3497_; 
v___x_3497_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_ds_3496_);
return v___x_3497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___boxed(lean_object* v_00_u03c4_3498_, lean_object* v_ds_3499_){
_start:
{
lean_object* v_res_3500_; 
v_res_3500_ = l_Lean_Fmt_Doc_fillUsingSpace(v_00_u03c4_3498_, v_ds_3499_);
lean_dec_ref(v_ds_3499_);
return v_res_3500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0(uint8_t v___x_3501_, lean_object* v___y_3502_, lean_object* v_sep_3503_, lean_object* v_boundarySep_3504_, lean_object* v_i_3505_){
_start:
{
lean_object* v___y_3507_; lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; uint8_t v___x_3514_; 
v___x_3510_ = lean_unsigned_to_nat(1u);
v___x_3511_ = lean_nat_add(v_i_3505_, v___x_3510_);
v___x_3512_ = lean_box(v___x_3501_);
v___x_3513_ = lean_array_get(v___x_3512_, v___y_3502_, v___x_3511_);
lean_dec(v___x_3511_);
lean_dec(v___x_3512_);
v___x_3514_ = lean_unbox(v___x_3513_);
lean_dec(v___x_3513_);
if (v___x_3514_ == 0)
{
lean_dec(v_boundarySep_3504_);
v___y_3507_ = v_sep_3503_;
goto v___jp_3506_;
}
else
{
lean_dec(v_sep_3503_);
v___y_3507_ = v_boundarySep_3504_;
goto v___jp_3506_;
}
v___jp_3506_:
{
lean_object* v___x_3508_; lean_object* v___x_3509_; 
v___x_3508_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3509_, 0, v___y_3507_);
lean_ctor_set(v___x_3509_, 1, v___x_3508_);
return v___x_3509_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0___boxed(lean_object* v___x_3515_, lean_object* v___y_3516_, lean_object* v_sep_3517_, lean_object* v_boundarySep_3518_, lean_object* v_i_3519_){
_start:
{
uint8_t v___x_550__boxed_3520_; lean_object* v_res_3521_; 
v___x_550__boxed_3520_ = lean_unbox(v___x_3515_);
v_res_3521_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0(v___x_550__boxed_3520_, v___y_3516_, v_sep_3517_, v_boundarySep_3518_, v_i_3519_);
lean_dec(v_i_3519_);
lean_dec_ref(v___y_3516_);
return v_res_3521_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(size_t v_sz_3522_, size_t v_i_3523_, lean_object* v_bs_3524_){
_start:
{
uint8_t v___x_3525_; 
v___x_3525_ = lean_usize_dec_lt(v_i_3523_, v_sz_3522_);
if (v___x_3525_ == 0)
{
return v_bs_3524_;
}
else
{
lean_object* v___x_3526_; lean_object* v_bs_x27_3527_; lean_object* v___x_3528_; uint8_t v___x_3529_; size_t v___x_3530_; size_t v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3526_ = lean_unsigned_to_nat(0u);
v_bs_x27_3527_ = lean_array_uset(v_bs_3524_, v_i_3523_, v___x_3526_);
v___x_3528_ = lean_usize_to_nat(v_i_3523_);
v___x_3529_ = lean_nat_dec_eq(v___x_3528_, v___x_3526_);
lean_dec(v___x_3528_);
v___x_3530_ = ((size_t)1ULL);
v___x_3531_ = lean_usize_add(v_i_3523_, v___x_3530_);
v___x_3532_ = lean_box(v___x_3529_);
v___x_3533_ = lean_array_uset(v_bs_x27_3527_, v_i_3523_, v___x_3532_);
v_i_3523_ = v___x_3531_;
v_bs_3524_ = v___x_3533_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg___boxed(lean_object* v_sz_3535_, lean_object* v_i_3536_, lean_object* v_bs_3537_){
_start:
{
size_t v_sz_boxed_3538_; size_t v_i_boxed_3539_; lean_object* v_res_3540_; 
v_sz_boxed_3538_ = lean_unbox_usize(v_sz_3535_);
lean_dec(v_sz_3535_);
v_i_boxed_3539_ = lean_unbox_usize(v_i_3536_);
lean_dec(v_i_3536_);
v_res_3540_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_boxed_3538_, v_i_boxed_3539_, v_bs_3537_);
return v_res_3540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(lean_object* v_as_3541_, size_t v_i_3542_, size_t v_stop_3543_, lean_object* v_b_3544_){
_start:
{
uint8_t v___x_3545_; 
v___x_3545_ = lean_usize_dec_eq(v_i_3542_, v_stop_3543_);
if (v___x_3545_ == 0)
{
lean_object* v___x_3546_; size_t v_sz_3547_; size_t v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; size_t v___x_3551_; size_t v___x_3552_; 
v___x_3546_ = lean_array_uget_borrowed(v_as_3541_, v_i_3542_);
v_sz_3547_ = lean_array_size(v___x_3546_);
v___x_3548_ = ((size_t)0ULL);
lean_inc(v___x_3546_);
v___x_3549_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_3547_, v___x_3548_, v___x_3546_);
v___x_3550_ = l_Array_append___redArg(v_b_3544_, v___x_3549_);
lean_dec_ref(v___x_3549_);
v___x_3551_ = ((size_t)1ULL);
v___x_3552_ = lean_usize_add(v_i_3542_, v___x_3551_);
v_i_3542_ = v___x_3552_;
v_b_3544_ = v___x_3550_;
goto _start;
}
else
{
return v_b_3544_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg___boxed(lean_object* v_as_3554_, lean_object* v_i_3555_, lean_object* v_stop_3556_, lean_object* v_b_3557_){
_start:
{
size_t v_i_boxed_3558_; size_t v_stop_boxed_3559_; lean_object* v_res_3560_; 
v_i_boxed_3558_ = lean_unbox_usize(v_i_3555_);
lean_dec(v_i_3555_);
v_stop_boxed_3559_ = lean_unbox_usize(v_stop_3556_);
lean_dec(v_stop_3556_);
v_res_3560_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_as_3554_, v_i_boxed_3558_, v_stop_boxed_3559_, v_b_3557_);
lean_dec_ref(v_as_3554_);
return v_res_3560_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(lean_object* v_as_3561_, size_t v_i_3562_, size_t v_stop_3563_, lean_object* v_b_3564_){
_start:
{
uint8_t v___x_3565_; 
v___x_3565_ = lean_usize_dec_eq(v_i_3562_, v_stop_3563_);
if (v___x_3565_ == 0)
{
lean_object* v___x_3566_; lean_object* v___x_3567_; size_t v___x_3568_; size_t v___x_3569_; 
v___x_3566_ = lean_array_uget_borrowed(v_as_3561_, v_i_3562_);
v___x_3567_ = l_Array_append___redArg(v_b_3564_, v___x_3566_);
v___x_3568_ = ((size_t)1ULL);
v___x_3569_ = lean_usize_add(v_i_3562_, v___x_3568_);
v_i_3562_ = v___x_3569_;
v_b_3564_ = v___x_3567_;
goto _start;
}
else
{
return v_b_3564_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg___boxed(lean_object* v_as_3571_, lean_object* v_i_3572_, lean_object* v_stop_3573_, lean_object* v_b_3574_){
_start:
{
size_t v_i_boxed_3575_; size_t v_stop_boxed_3576_; lean_object* v_res_3577_; 
v_i_boxed_3575_ = lean_unbox_usize(v_i_3572_);
lean_dec(v_i_3572_);
v_stop_boxed_3576_ = lean_unbox_usize(v_stop_3573_);
lean_dec(v_stop_3573_);
v_res_3577_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_as_3571_, v_i_boxed_3575_, v_stop_boxed_3576_, v_b_3574_);
lean_dec_ref(v_as_3571_);
return v_res_3577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(lean_object* v_boundaryPenalty_3582_, lean_object* v_dss_3583_){
_start:
{
uint8_t v___x_3584_; lean_object* v___y_3586_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; uint8_t v___x_3603_; 
v___x_3584_ = 0;
v___x_3600_ = lean_unsigned_to_nat(0u);
v___x_3601_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__1));
v___x_3602_ = lean_array_get_size(v_dss_3583_);
v___x_3603_ = lean_nat_dec_lt(v___x_3600_, v___x_3602_);
if (v___x_3603_ == 0)
{
v___y_3586_ = v___x_3601_;
goto v___jp_3585_;
}
else
{
size_t v___x_3604_; size_t v___x_3605_; lean_object* v___x_3606_; 
v___x_3604_ = ((size_t)0ULL);
v___x_3605_ = lean_usize_of_nat(v___x_3602_);
v___x_3606_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_dss_3583_, v___x_3604_, v___x_3605_, v___x_3601_);
v___y_3586_ = v___x_3606_;
goto v___jp_3585_;
}
v___jp_3585_:
{
lean_object* v_sep_3587_; lean_object* v_boundarySep_3588_; lean_object* v___x_3589_; lean_object* v___f_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; uint8_t v___x_3594_; 
v_sep_3587_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v_boundarySep_3588_ = l_Lean_Fmt_Doc_costing___override___redArg(v_boundaryPenalty_3582_, v_sep_3587_);
v___x_3589_ = lean_box(v___x_3584_);
v___f_3590_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3590_, 0, v___x_3589_);
lean_closure_set(v___f_3590_, 1, v___y_3586_);
lean_closure_set(v___f_3590_, 2, v_sep_3587_);
lean_closure_set(v___f_3590_, 3, v_boundarySep_3588_);
v___x_3591_ = lean_unsigned_to_nat(0u);
v___x_3592_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__0));
v___x_3593_ = lean_array_get_size(v_dss_3583_);
v___x_3594_ = lean_nat_dec_lt(v___x_3591_, v___x_3593_);
if (v___x_3594_ == 0)
{
lean_object* v___x_3595_; 
v___x_3595_ = l_Lean_Fmt_Doc_fillWith___redArg(v___x_3592_, v___f_3590_);
return v___x_3595_;
}
else
{
size_t v___x_3596_; size_t v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3596_ = ((size_t)0ULL);
v___x_3597_ = lean_usize_of_nat(v___x_3593_);
v___x_3598_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_dss_3583_, v___x_3596_, v___x_3597_, v___x_3592_);
v___x_3599_ = l_Lean_Fmt_Doc_fillWith___redArg(v___x_3598_, v___f_3590_);
lean_dec_ref(v___x_3598_);
return v___x_3599_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___boxed(lean_object* v_boundaryPenalty_3607_, lean_object* v_dss_3608_){
_start:
{
lean_object* v_res_3609_; 
v_res_3609_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(v_boundaryPenalty_3607_, v_dss_3608_);
lean_dec_ref(v_dss_3608_);
return v_res_3609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries(lean_object* v_00_u03c4_3610_, lean_object* v_boundaryPenalty_3611_, lean_object* v_dss_3612_){
_start:
{
lean_object* v___x_3613_; 
v___x_3613_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(v_boundaryPenalty_3611_, v_dss_3612_);
return v___x_3613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___boxed(lean_object* v_00_u03c4_3614_, lean_object* v_boundaryPenalty_3615_, lean_object* v_dss_3616_){
_start:
{
lean_object* v_res_3617_; 
v_res_3617_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries(v_00_u03c4_3614_, v_boundaryPenalty_3615_, v_dss_3616_);
lean_dec_ref(v_dss_3616_);
return v_res_3617_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0(lean_object* v_00_u03c4_3618_, lean_object* v_as_3619_, size_t v_sz_3620_, size_t v_i_3621_, lean_object* v_bs_3622_){
_start:
{
lean_object* v___x_3623_; 
v___x_3623_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_3620_, v_i_3621_, v_bs_3622_);
return v___x_3623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___boxed(lean_object* v_00_u03c4_3624_, lean_object* v_as_3625_, lean_object* v_sz_3626_, lean_object* v_i_3627_, lean_object* v_bs_3628_){
_start:
{
size_t v_sz_boxed_3629_; size_t v_i_boxed_3630_; lean_object* v_res_3631_; 
v_sz_boxed_3629_ = lean_unbox_usize(v_sz_3626_);
lean_dec(v_sz_3626_);
v_i_boxed_3630_ = lean_unbox_usize(v_i_3627_);
lean_dec(v_i_3627_);
v_res_3631_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0(v_00_u03c4_3624_, v_as_3625_, v_sz_boxed_3629_, v_i_boxed_3630_, v_bs_3628_);
lean_dec_ref(v_as_3625_);
return v_res_3631_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1(lean_object* v_00_u03c4_3632_, lean_object* v_as_3633_, size_t v_i_3634_, size_t v_stop_3635_, lean_object* v_b_3636_){
_start:
{
lean_object* v___x_3637_; 
v___x_3637_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_as_3633_, v_i_3634_, v_stop_3635_, v_b_3636_);
return v___x_3637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___boxed(lean_object* v_00_u03c4_3638_, lean_object* v_as_3639_, lean_object* v_i_3640_, lean_object* v_stop_3641_, lean_object* v_b_3642_){
_start:
{
size_t v_i_boxed_3643_; size_t v_stop_boxed_3644_; lean_object* v_res_3645_; 
v_i_boxed_3643_ = lean_unbox_usize(v_i_3640_);
lean_dec(v_i_3640_);
v_stop_boxed_3644_ = lean_unbox_usize(v_stop_3641_);
lean_dec(v_stop_3641_);
v_res_3645_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1(v_00_u03c4_3638_, v_as_3639_, v_i_boxed_3643_, v_stop_boxed_3644_, v_b_3642_);
lean_dec_ref(v_as_3639_);
return v_res_3645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2(lean_object* v_00_u03c4_3646_, lean_object* v_as_3647_, size_t v_i_3648_, size_t v_stop_3649_, lean_object* v_b_3650_){
_start:
{
lean_object* v___x_3651_; 
v___x_3651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_as_3647_, v_i_3648_, v_stop_3649_, v_b_3650_);
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___boxed(lean_object* v_00_u03c4_3652_, lean_object* v_as_3653_, lean_object* v_i_3654_, lean_object* v_stop_3655_, lean_object* v_b_3656_){
_start:
{
size_t v_i_boxed_3657_; size_t v_stop_boxed_3658_; lean_object* v_res_3659_; 
v_i_boxed_3657_ = lean_unbox_usize(v_i_3654_);
lean_dec(v_i_3654_);
v_stop_boxed_3658_ = lean_unbox_usize(v_stop_3655_);
lean_dec(v_stop_3655_);
v_res_3659_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2(v_00_u03c4_3652_, v_as_3653_, v_i_boxed_3657_, v_stop_boxed_3658_, v_b_3656_);
lean_dec_ref(v_as_3653_);
return v_res_3659_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3660_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v___x_3661_ = lean_unsigned_to_nat(2u);
v___x_3662_ = lean_mk_empty_array_with_capacity(v___x_3661_);
v___x_3663_ = lean_array_push(v___x_3662_, v___x_3660_);
return v___x_3663_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; 
v___x_3664_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
v___x_3665_ = lean_unsigned_to_nat(2u);
v___x_3666_ = lean_mk_empty_array_with_capacity(v___x_3665_);
v___x_3667_ = lean_array_push(v___x_3666_, v___x_3664_);
return v___x_3667_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(lean_object* v_sep_3668_, lean_object* v_wrap_3669_, lean_object* v_as_3670_, size_t v_sz_3671_, size_t v_i_3672_, lean_object* v_b_3673_){
_start:
{
lean_object* v_a_3675_; uint8_t v___x_3679_; 
v___x_3679_ = lean_usize_dec_lt(v_i_3672_, v_sz_3671_);
if (v___x_3679_ == 0)
{
lean_dec_ref(v_wrap_3669_);
lean_dec_ref(v_sep_3668_);
return v_b_3673_;
}
else
{
lean_object* v_a_3680_; lean_object* v_fst_3681_; lean_object* v_snd_3682_; lean_object* v_fst_3683_; lean_object* v_snd_3684_; lean_object* v___x_3686_; uint8_t v_isShared_3687_; uint8_t v_isSharedCheck_3732_; 
v_a_3680_ = lean_array_uget_borrowed(v_as_3670_, v_i_3672_);
v_fst_3681_ = lean_ctor_get(v_a_3680_, 0);
v_snd_3682_ = lean_ctor_get(v_a_3680_, 1);
v_fst_3683_ = lean_ctor_get(v_b_3673_, 0);
v_snd_3684_ = lean_ctor_get(v_b_3673_, 1);
v_isSharedCheck_3732_ = !lean_is_exclusive(v_b_3673_);
if (v_isSharedCheck_3732_ == 0)
{
v___x_3686_ = v_b_3673_;
v_isShared_3687_ = v_isSharedCheck_3732_;
goto v_resetjp_3685_;
}
else
{
lean_inc(v_snd_3684_);
lean_inc(v_fst_3683_);
lean_dec(v_b_3673_);
v___x_3686_ = lean_box(0);
v_isShared_3687_ = v_isSharedCheck_3732_;
goto v_resetjp_3685_;
}
v_resetjp_3685_:
{
lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; 
v___x_3688_ = lean_unsigned_to_nat(2u);
v___x_3689_ = lean_mk_empty_array_with_capacity(v___x_3688_);
lean_inc(v_fst_3683_);
lean_inc_ref(v___x_3689_);
v___x_3690_ = lean_array_push(v___x_3689_, v_fst_3683_);
v___x_3691_ = lean_array_push(v___x_3690_, v_snd_3684_);
v___x_3692_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3691_);
lean_inc_ref(v_sep_3668_);
lean_inc(v_snd_3682_);
v___x_3693_ = lean_apply_1(v_sep_3668_, v_snd_3682_);
if (lean_obj_tag(v___x_3693_) == 0)
{
lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3706_; 
lean_dec(v_fst_3683_);
v___x_3694_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0);
v___x_3695_ = lean_array_push(v___x_3694_, v___x_3692_);
v___x_3696_ = l_Lean_Fmt_Doc_join___redArg(v___x_3695_);
lean_inc_ref(v_wrap_3669_);
v___x_3697_ = lean_apply_1(v_wrap_3669_, v___x_3696_);
lean_inc_n(v_fst_3681_, 2);
v___x_3698_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_fst_3681_);
lean_inc_ref(v___x_3689_);
v___x_3699_ = lean_array_push(v___x_3689_, v___x_3698_);
lean_inc(v___x_3697_);
v___x_3700_ = lean_array_push(v___x_3699_, v___x_3697_);
v___x_3701_ = l_Lean_Fmt_Doc_join___redArg(v___x_3700_);
v___x_3702_ = lean_array_push(v___x_3689_, v_fst_3681_);
v___x_3703_ = lean_array_push(v___x_3702_, v___x_3697_);
v___x_3704_ = l_Lean_Fmt_Doc_join___redArg(v___x_3703_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 1, v___x_3704_);
lean_ctor_set(v___x_3686_, 0, v___x_3701_);
v___x_3706_ = v___x_3686_;
goto v_reusejp_3705_;
}
else
{
lean_object* v_reuseFailAlloc_3707_; 
v_reuseFailAlloc_3707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3707_, 0, v___x_3701_);
lean_ctor_set(v_reuseFailAlloc_3707_, 1, v___x_3704_);
v___x_3706_ = v_reuseFailAlloc_3707_;
goto v_reusejp_3705_;
}
v_reusejp_3705_:
{
v_a_3675_ = v___x_3706_;
goto v___jp_3674_;
}
}
else
{
lean_object* v_val_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3730_; 
v_val_3708_ = lean_ctor_get(v___x_3693_, 0);
lean_inc(v_val_3708_);
lean_dec_ref_known(v___x_3693_, 1);
v___x_3709_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1);
v___x_3710_ = lean_array_push(v___x_3709_, v___x_3692_);
v___x_3711_ = l_Lean_Fmt_Doc_join___redArg(v___x_3710_);
lean_inc_ref_n(v_wrap_3669_, 2);
v___x_3712_ = lean_apply_1(v_wrap_3669_, v___x_3711_);
lean_inc_n(v_fst_3681_, 2);
v___x_3713_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_fst_3681_);
lean_inc_ref_n(v___x_3689_, 3);
v___x_3714_ = lean_array_push(v___x_3689_, v_val_3708_);
v___x_3715_ = lean_array_push(v___x_3714_, v_fst_3683_);
v___x_3716_ = l_Lean_Fmt_Doc_join___redArg(v___x_3715_);
v___x_3717_ = lean_apply_1(v_wrap_3669_, v___x_3716_);
v___x_3718_ = lean_array_push(v___x_3689_, v___x_3713_);
lean_inc_ref(v___x_3718_);
v___x_3719_ = lean_array_push(v___x_3718_, v___x_3717_);
v___x_3720_ = l_Lean_Fmt_Doc_join___redArg(v___x_3719_);
lean_inc(v___x_3712_);
v___x_3721_ = lean_array_push(v___x_3718_, v___x_3712_);
v___x_3722_ = l_Lean_Fmt_Doc_join___redArg(v___x_3721_);
v___x_3723_ = lean_array_push(v___x_3689_, v___x_3720_);
v___x_3724_ = lean_array_push(v___x_3723_, v___x_3722_);
v___x_3725_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3724_);
v___x_3726_ = lean_array_push(v___x_3689_, v_fst_3681_);
v___x_3727_ = lean_array_push(v___x_3726_, v___x_3712_);
v___x_3728_ = l_Lean_Fmt_Doc_join___redArg(v___x_3727_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 1, v___x_3728_);
lean_ctor_set(v___x_3686_, 0, v___x_3725_);
v___x_3730_ = v___x_3686_;
goto v_reusejp_3729_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v___x_3725_);
lean_ctor_set(v_reuseFailAlloc_3731_, 1, v___x_3728_);
v___x_3730_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3729_;
}
v_reusejp_3729_:
{
v_a_3675_ = v___x_3730_;
goto v___jp_3674_;
}
}
}
}
v___jp_3674_:
{
size_t v___x_3676_; size_t v___x_3677_; 
v___x_3676_ = ((size_t)1ULL);
v___x_3677_ = lean_usize_add(v_i_3672_, v___x_3676_);
v_i_3672_ = v___x_3677_;
v_b_3673_ = v_a_3675_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___boxed(lean_object* v_sep_3733_, lean_object* v_wrap_3734_, lean_object* v_as_3735_, lean_object* v_sz_3736_, lean_object* v_i_3737_, lean_object* v_b_3738_){
_start:
{
size_t v_sz_boxed_3739_; size_t v_i_boxed_3740_; lean_object* v_res_3741_; 
v_sz_boxed_3739_ = lean_unbox_usize(v_sz_3736_);
lean_dec(v_sz_3736_);
v_i_boxed_3740_ = lean_unbox_usize(v_i_3737_);
lean_dec(v_i_3737_);
v_res_3741_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3733_, v_wrap_3734_, v_as_3735_, v_sz_boxed_3739_, v_i_boxed_3740_, v_b_3738_);
lean_dec_ref(v_as_3735_);
return v_res_3741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrappingWith___redArg(lean_object* v_ds_3742_, lean_object* v_wrap_3743_, lean_object* v_sep_3744_){
_start:
{
lean_object* v___x_3745_; lean_object* v___x_3746_; uint8_t v___x_3747_; 
v___x_3745_ = lean_array_get_size(v_ds_3742_);
v___x_3746_ = lean_unsigned_to_nat(0u);
v___x_3747_ = lean_nat_dec_eq(v___x_3745_, v___x_3746_);
if (v___x_3747_ == 0)
{
lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v_restNotFlattened_3751_; uint8_t v___x_3752_; 
v___x_3748_ = lean_box(0);
v___x_3749_ = lean_unsigned_to_nat(1u);
v___x_3750_ = lean_nat_sub(v___x_3745_, v___x_3749_);
v_restNotFlattened_3751_ = lean_array_get(v___x_3748_, v_ds_3742_, v___x_3750_);
lean_dec(v___x_3750_);
v___x_3752_ = lean_nat_dec_eq(v___x_3745_, v___x_3749_);
if (v___x_3752_ == 0)
{
lean_object* v_restFlattened_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; size_t v_sz_3758_; size_t v___x_3759_; lean_object* v___x_3760_; lean_object* v_fst_3761_; lean_object* v_snd_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; 
lean_inc(v_restNotFlattened_3751_);
v_restFlattened_3753_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_restNotFlattened_3751_);
v___x_3754_ = lean_array_pop(v_ds_3742_);
v___x_3755_ = l_Array_zipIdx___redArg(v___x_3754_, v___x_3746_);
v___x_3756_ = l_Array_reverse___redArg(v___x_3755_);
v___x_3757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3757_, 0, v_restFlattened_3753_);
lean_ctor_set(v___x_3757_, 1, v_restNotFlattened_3751_);
v_sz_3758_ = lean_array_size(v___x_3756_);
v___x_3759_ = ((size_t)0ULL);
v___x_3760_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3744_, v_wrap_3743_, v___x_3756_, v_sz_3758_, v___x_3759_, v___x_3757_);
lean_dec_ref(v___x_3756_);
v_fst_3761_ = lean_ctor_get(v___x_3760_, 0);
lean_inc(v_fst_3761_);
v_snd_3762_ = lean_ctor_get(v___x_3760_, 1);
lean_inc(v_snd_3762_);
lean_dec_ref(v___x_3760_);
v___x_3763_ = lean_unsigned_to_nat(2u);
v___x_3764_ = lean_mk_empty_array_with_capacity(v___x_3763_);
v___x_3765_ = lean_array_push(v___x_3764_, v_fst_3761_);
v___x_3766_ = lean_array_push(v___x_3765_, v_snd_3762_);
v___x_3767_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3766_);
return v___x_3767_;
}
else
{
lean_dec_ref(v_sep_3744_);
lean_dec_ref(v_wrap_3743_);
lean_dec_ref(v_ds_3742_);
return v_restNotFlattened_3751_;
}
}
else
{
lean_object* v___x_3768_; 
lean_dec_ref(v_sep_3744_);
lean_dec_ref(v_wrap_3743_);
lean_dec_ref(v_ds_3742_);
v___x_3768_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_3768_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrappingWith(lean_object* v_00_u03c4_3769_, lean_object* v_ds_3770_, lean_object* v_wrap_3771_, lean_object* v_sep_3772_){
_start:
{
lean_object* v___x_3773_; 
v___x_3773_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3770_, v_wrap_3771_, v_sep_3772_);
return v___x_3773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0(lean_object* v_00_u03c4_3774_, lean_object* v_sep_3775_, lean_object* v_wrap_3776_, lean_object* v_as_3777_, size_t v_sz_3778_, size_t v_i_3779_, lean_object* v_b_3780_){
_start:
{
lean_object* v___x_3781_; 
v___x_3781_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3775_, v_wrap_3776_, v_as_3777_, v_sz_3778_, v_i_3779_, v_b_3780_);
return v___x_3781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___boxed(lean_object* v_00_u03c4_3782_, lean_object* v_sep_3783_, lean_object* v_wrap_3784_, lean_object* v_as_3785_, lean_object* v_sz_3786_, lean_object* v_i_3787_, lean_object* v_b_3788_){
_start:
{
size_t v_sz_boxed_3789_; size_t v_i_boxed_3790_; lean_object* v_res_3791_; 
v_sz_boxed_3789_ = lean_unbox_usize(v_sz_3786_);
lean_dec(v_sz_3786_);
v_i_boxed_3790_ = lean_unbox_usize(v_i_3787_);
lean_dec(v_i_3787_);
v_res_3791_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0(v_00_u03c4_3782_, v_sep_3783_, v_wrap_3784_, v_as_3785_, v_sz_boxed_3789_, v_i_boxed_3790_, v_b_3788_);
lean_dec_ref(v_as_3785_);
return v_res_3791_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
v___x_3792_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3792_);
return v___x_3793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0(lean_object* v_x_3794_){
_start:
{
lean_object* v___x_3795_; 
v___x_3795_ = lean_obj_once(&l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0);
return v___x_3795_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___boxed(lean_object* v_x_3796_){
_start:
{
lean_object* v_res_3797_; 
v_res_3797_ = l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0(v_x_3796_);
lean_dec(v_x_3796_);
return v_res_3797_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg(lean_object* v_ds_3799_, lean_object* v_wrap_3800_){
_start:
{
lean_object* v___f_3801_; lean_object* v___x_3802_; 
v___f_3801_ = ((lean_object*)(l_Lean_Fmt_Doc_fillWrapping___redArg___closed__0));
v___x_3802_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3799_, v_wrap_3800_, v___f_3801_);
return v___x_3802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping(lean_object* v_00_u03c4_3803_, lean_object* v_ds_3804_, lean_object* v_wrap_3805_){
_start:
{
lean_object* v___x_3806_; 
v___x_3806_ = l_Lean_Fmt_Doc_fillWrapping___redArg(v_ds_3804_, v_wrap_3805_);
return v___x_3806_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3807_; lean_object* v___x_3808_; 
v___x_3807_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v___x_3808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3808_, 0, v___x_3807_);
return v___x_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0(lean_object* v_x_3809_){
_start:
{
lean_object* v___x_3810_; 
v___x_3810_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0);
return v___x_3810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___boxed(lean_object* v_x_3811_){
_start:
{
lean_object* v_res_3812_; 
v_res_3812_ = l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0(v_x_3811_);
lean_dec(v_x_3811_);
return v_res_3812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(lean_object* v_ds_3814_, lean_object* v_wrap_3815_){
_start:
{
lean_object* v___f_3816_; lean_object* v___x_3817_; 
v___f_3816_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___closed__0));
v___x_3817_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3814_, v_wrap_3815_, v___f_3816_);
return v___x_3817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping(lean_object* v_00_u03c4_3818_, lean_object* v_ds_3819_, lean_object* v_wrap_3820_){
_start:
{
lean_object* v___x_3821_; 
v___x_3821_ = l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(v_ds_3819_, v_wrap_3820_);
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable_default___redArg(lean_object* v_inst_3822_){
_start:
{
uint8_t v___x_3823_; lean_object* v___x_3824_; 
v___x_3823_ = 0;
v___x_3824_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3824_, 0, v_inst_3822_);
lean_ctor_set_uint8(v___x_3824_, sizeof(void*)*1, v___x_3823_);
return v___x_3824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable_default(lean_object* v_00_u03b1_3825_, lean_object* v_inst_3826_){
_start:
{
lean_object* v___x_3827_; 
v___x_3827_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3826_);
return v___x_3827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable___redArg(lean_object* v_inst_3828_){
_start:
{
lean_object* v___x_3829_; 
v___x_3829_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3828_);
return v___x_3829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable(lean_object* v_a_3830_, lean_object* v_inst_3831_){
_start:
{
lean_object* v___x_3832_; 
v___x_3832_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3831_);
return v___x_3832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(size_t v_sz_3833_, size_t v_i_3834_, lean_object* v_bs_3835_){
_start:
{
uint8_t v___x_3836_; 
v___x_3836_ = lean_usize_dec_lt(v_i_3834_, v_sz_3833_);
if (v___x_3836_ == 0)
{
return v_bs_3835_;
}
else
{
lean_object* v_v_3837_; lean_object* v_v_3838_; lean_object* v___x_3839_; lean_object* v_bs_x27_3840_; size_t v___x_3841_; size_t v___x_3842_; lean_object* v___x_3843_; 
v_v_3837_ = lean_array_uget_borrowed(v_bs_3835_, v_i_3834_);
v_v_3838_ = lean_ctor_get(v_v_3837_, 0);
lean_inc(v_v_3838_);
v___x_3839_ = lean_unsigned_to_nat(0u);
v_bs_x27_3840_ = lean_array_uset(v_bs_3835_, v_i_3834_, v___x_3839_);
v___x_3841_ = ((size_t)1ULL);
v___x_3842_ = lean_usize_add(v_i_3834_, v___x_3841_);
v___x_3843_ = lean_array_uset(v_bs_x27_3840_, v_i_3834_, v_v_3838_);
v_i_3834_ = v___x_3842_;
v_bs_3835_ = v___x_3843_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg___boxed(lean_object* v_sz_3845_, lean_object* v_i_3846_, lean_object* v_bs_3847_){
_start:
{
size_t v_sz_boxed_3848_; size_t v_i_boxed_3849_; lean_object* v_res_3850_; 
v_sz_boxed_3848_ = lean_unbox_usize(v_sz_3845_);
lean_dec(v_sz_3845_);
v_i_boxed_3849_ = lean_unbox_usize(v_i_3846_);
lean_dec(v_i_3846_);
v_res_3850_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_boxed_3848_, v_i_boxed_3849_, v_bs_3847_);
return v_res_3850_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(size_t v_sz_3851_, size_t v_i_3852_, lean_object* v_bs_3853_){
_start:
{
uint8_t v___x_3854_; 
v___x_3854_ = lean_usize_dec_lt(v_i_3852_, v_sz_3851_);
if (v___x_3854_ == 0)
{
return v_bs_3853_;
}
else
{
lean_object* v_v_3855_; lean_object* v___x_3856_; lean_object* v_bs_x27_3857_; size_t v_sz_3858_; size_t v___x_3859_; lean_object* v___x_3860_; size_t v___x_3861_; size_t v___x_3862_; lean_object* v___x_3863_; 
v_v_3855_ = lean_array_uget(v_bs_3853_, v_i_3852_);
v___x_3856_ = lean_unsigned_to_nat(0u);
v_bs_x27_3857_ = lean_array_uset(v_bs_3853_, v_i_3852_, v___x_3856_);
v_sz_3858_ = lean_array_size(v_v_3855_);
v___x_3859_ = ((size_t)0ULL);
v___x_3860_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_3858_, v___x_3859_, v_v_3855_);
v___x_3861_ = ((size_t)1ULL);
v___x_3862_ = lean_usize_add(v_i_3852_, v___x_3861_);
v___x_3863_ = lean_array_uset(v_bs_x27_3857_, v_i_3852_, v___x_3860_);
v_i_3852_ = v___x_3862_;
v_bs_3853_ = v___x_3863_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg___boxed(lean_object* v_sz_3865_, lean_object* v_i_3866_, lean_object* v_bs_3867_){
_start:
{
size_t v_sz_boxed_3868_; size_t v_i_boxed_3869_; lean_object* v_res_3870_; 
v_sz_boxed_3868_ = lean_unbox_usize(v_sz_3865_);
lean_dec(v_sz_3865_);
v_i_boxed_3869_ = lean_unbox_usize(v_i_3866_);
lean_dec(v_i_3866_);
v_res_3870_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_boxed_3868_, v_i_boxed_3869_, v_bs_3867_);
return v_res_3870_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(lean_object* v_a_3871_, lean_object* v_a_3872_){
_start:
{
if (lean_obj_tag(v_a_3871_) == 0)
{
lean_object* v___x_3873_; 
v___x_3873_ = l_List_reverse___redArg(v_a_3872_);
return v___x_3873_;
}
else
{
lean_object* v_head_3874_; lean_object* v_tail_3875_; lean_object* v___x_3877_; uint8_t v_isShared_3878_; uint8_t v_isSharedCheck_3884_; 
v_head_3874_ = lean_ctor_get(v_a_3871_, 0);
v_tail_3875_ = lean_ctor_get(v_a_3871_, 1);
v_isSharedCheck_3884_ = !lean_is_exclusive(v_a_3871_);
if (v_isSharedCheck_3884_ == 0)
{
v___x_3877_ = v_a_3871_;
v_isShared_3878_ = v_isSharedCheck_3884_;
goto v_resetjp_3876_;
}
else
{
lean_inc(v_tail_3875_);
lean_inc(v_head_3874_);
lean_dec(v_a_3871_);
v___x_3877_ = lean_box(0);
v_isShared_3878_ = v_isSharedCheck_3884_;
goto v_resetjp_3876_;
}
v_resetjp_3876_:
{
lean_object* v___x_3879_; lean_object* v___x_3881_; 
v___x_3879_ = lean_array_mk(v_head_3874_);
if (v_isShared_3878_ == 0)
{
lean_ctor_set(v___x_3877_, 1, v_a_3872_);
lean_ctor_set(v___x_3877_, 0, v___x_3879_);
v___x_3881_ = v___x_3877_;
goto v_reusejp_3880_;
}
else
{
lean_object* v_reuseFailAlloc_3883_; 
v_reuseFailAlloc_3883_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3883_, 0, v___x_3879_);
lean_ctor_set(v_reuseFailAlloc_3883_, 1, v_a_3872_);
v___x_3881_ = v_reuseFailAlloc_3883_;
goto v_reusejp_3880_;
}
v_reusejp_3880_:
{
v_a_3871_ = v_tail_3875_;
v_a_3872_ = v___x_3881_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(lean_object* v_a_3885_, lean_object* v_a_3886_, lean_object* v_a_3887_, lean_object* v_a_3888_){
_start:
{
if (lean_obj_tag(v_a_3885_) == 0)
{
lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___x_3889_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3889_, 0, v_a_3886_);
lean_ctor_set(v___x_3889_, 1, v_a_3887_);
v___x_3890_ = l_List_reverse___redArg(v___x_3889_);
v___x_3891_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3890_);
lean_ctor_set(v___x_3891_, 1, v_a_3888_);
v___x_3892_ = l_List_reverse___redArg(v___x_3891_);
return v___x_3892_;
}
else
{
lean_object* v_head_3893_; lean_object* v_tail_3894_; lean_object* v___x_3896_; uint8_t v_isShared_3897_; uint8_t v_isSharedCheck_3910_; 
v_head_3893_ = lean_ctor_get(v_a_3885_, 0);
v_tail_3894_ = lean_ctor_get(v_a_3885_, 1);
v_isSharedCheck_3910_ = !lean_is_exclusive(v_a_3885_);
if (v_isSharedCheck_3910_ == 0)
{
v___x_3896_ = v_a_3885_;
v_isShared_3897_ = v_isSharedCheck_3910_;
goto v_resetjp_3895_;
}
else
{
lean_inc(v_tail_3894_);
lean_inc(v_head_3893_);
lean_dec(v_a_3885_);
v___x_3896_ = lean_box(0);
v_isShared_3897_ = v_isSharedCheck_3910_;
goto v_resetjp_3895_;
}
v_resetjp_3895_:
{
uint8_t v_allowFill_3906_; 
v_allowFill_3906_ = lean_ctor_get_uint8(v_a_3886_, sizeof(void*)*1);
if (v_allowFill_3906_ == 0)
{
goto v___jp_3898_;
}
else
{
uint8_t v_allowFill_3907_; 
v_allowFill_3907_ = lean_ctor_get_uint8(v_head_3893_, sizeof(void*)*1);
if (v_allowFill_3907_ == 0)
{
goto v___jp_3898_;
}
else
{
lean_object* v___x_3908_; 
lean_del_object(v___x_3896_);
v___x_3908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3908_, 0, v_a_3886_);
lean_ctor_set(v___x_3908_, 1, v_a_3887_);
v_a_3885_ = v_tail_3894_;
v_a_3886_ = v_head_3893_;
v_a_3887_ = v___x_3908_;
goto _start;
}
}
v___jp_3898_:
{
lean_object* v___x_3899_; lean_object* v___x_3901_; 
v___x_3899_ = lean_box(0);
if (v_isShared_3897_ == 0)
{
lean_ctor_set(v___x_3896_, 1, v_a_3887_);
lean_ctor_set(v___x_3896_, 0, v_a_3886_);
v___x_3901_ = v___x_3896_;
goto v_reusejp_3900_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v_a_3886_);
lean_ctor_set(v_reuseFailAlloc_3905_, 1, v_a_3887_);
v___x_3901_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3900_;
}
v_reusejp_3900_:
{
lean_object* v___x_3902_; lean_object* v___x_3903_; 
v___x_3902_ = l_List_reverse___redArg(v___x_3901_);
v___x_3903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3903_, 0, v___x_3902_);
lean_ctor_set(v___x_3903_, 1, v_a_3888_);
v_a_3885_ = v_tail_3894_;
v_a_3886_ = v_head_3893_;
v_a_3887_ = v___x_3899_;
v_a_3888_ = v___x_3903_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(lean_object* v_x_3911_){
_start:
{
if (lean_obj_tag(v_x_3911_) == 0)
{
lean_object* v___x_3912_; 
v___x_3912_ = lean_box(0);
return v___x_3912_;
}
else
{
lean_object* v_head_3913_; lean_object* v_tail_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; 
v_head_3913_ = lean_ctor_get(v_x_3911_, 0);
lean_inc(v_head_3913_);
v_tail_3914_ = lean_ctor_get(v_x_3911_, 1);
lean_inc(v_tail_3914_);
lean_dec_ref_known(v_x_3911_, 2);
v___x_3915_ = lean_box(0);
v___x_3916_ = l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(v_tail_3914_, v_head_3913_, v___x_3915_, v___x_3915_);
return v___x_3916_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_splitFillGroups___redArg(lean_object* v_ds_3917_){
_start:
{
lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; size_t v_sz_3923_; size_t v___x_3924_; lean_object* v___x_3925_; 
v___x_3918_ = lean_array_to_list(v_ds_3917_);
v___x_3919_ = l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(v___x_3918_);
v___x_3920_ = lean_box(0);
v___x_3921_ = l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(v___x_3919_, v___x_3920_);
v___x_3922_ = lean_array_mk(v___x_3921_);
v_sz_3923_ = lean_array_size(v___x_3922_);
v___x_3924_ = ((size_t)0ULL);
v___x_3925_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_3923_, v___x_3924_, v___x_3922_);
return v___x_3925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_splitFillGroups(lean_object* v_00_u03c4_3926_, lean_object* v_ds_3927_){
_start:
{
lean_object* v___x_3928_; 
v___x_3928_ = l_Lean_Fmt_Doc_splitFillGroups___redArg(v_ds_3927_);
return v___x_3928_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0(lean_object* v_00_u03c4_3929_, size_t v_sz_3930_, size_t v_i_3931_, lean_object* v_bs_3932_){
_start:
{
lean_object* v___x_3933_; 
v___x_3933_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_3930_, v_i_3931_, v_bs_3932_);
return v___x_3933_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___boxed(lean_object* v_00_u03c4_3934_, lean_object* v_sz_3935_, lean_object* v_i_3936_, lean_object* v_bs_3937_){
_start:
{
size_t v_sz_boxed_3938_; size_t v_i_boxed_3939_; lean_object* v_res_3940_; 
v_sz_boxed_3938_ = lean_unbox_usize(v_sz_3935_);
lean_dec(v_sz_3935_);
v_i_boxed_3939_ = lean_unbox_usize(v_i_3936_);
lean_dec(v_i_3936_);
v_res_3940_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0(v_00_u03c4_3934_, v_sz_boxed_3938_, v_i_boxed_3939_, v_bs_3937_);
return v_res_3940_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1(lean_object* v_00_u03c4_3941_, lean_object* v_x_3942_){
_start:
{
lean_object* v___x_3943_; 
v___x_3943_ = l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(v_x_3942_);
return v___x_3943_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2(lean_object* v_00_u03c4_3944_, lean_object* v_a_3945_, lean_object* v_a_3946_){
_start:
{
lean_object* v___x_3947_; 
v___x_3947_ = l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(v_a_3945_, v_a_3946_);
return v___x_3947_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3(lean_object* v_00_u03c4_3948_, size_t v_sz_3949_, size_t v_i_3950_, lean_object* v_bs_3951_){
_start:
{
lean_object* v___x_3952_; 
v___x_3952_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_3949_, v_i_3950_, v_bs_3951_);
return v___x_3952_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___boxed(lean_object* v_00_u03c4_3953_, lean_object* v_sz_3954_, lean_object* v_i_3955_, lean_object* v_bs_3956_){
_start:
{
size_t v_sz_boxed_3957_; size_t v_i_boxed_3958_; lean_object* v_res_3959_; 
v_sz_boxed_3957_ = lean_unbox_usize(v_sz_3954_);
lean_dec(v_sz_3954_);
v_i_boxed_3958_ = lean_unbox_usize(v_i_3955_);
lean_dec(v_i_3955_);
v_res_3959_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3(v_00_u03c4_3953_, v_sz_boxed_3957_, v_i_boxed_3958_, v_bs_3956_);
return v_res_3959_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1(lean_object* v_00_u03c4_3960_, lean_object* v_a_3961_, lean_object* v_a_3962_, lean_object* v_a_3963_, lean_object* v_a_3964_){
_start:
{
lean_object* v___x_3965_; 
v___x_3965_ = l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(v_a_3961_, v_a_3962_, v_a_3963_, v_a_3964_);
return v___x_3965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(size_t v_sz_3966_, size_t v_i_3967_, lean_object* v_bs_3968_){
_start:
{
uint8_t v___x_3969_; 
v___x_3969_ = lean_usize_dec_lt(v_i_3967_, v_sz_3966_);
if (v___x_3969_ == 0)
{
return v_bs_3968_;
}
else
{
lean_object* v_v_3970_; lean_object* v___x_3971_; lean_object* v_bs_x27_3972_; lean_object* v___x_3973_; size_t v___x_3974_; size_t v___x_3975_; lean_object* v___x_3976_; 
v_v_3970_ = lean_array_uget(v_bs_3968_, v_i_3967_);
v___x_3971_ = lean_unsigned_to_nat(0u);
v_bs_x27_3972_ = lean_array_uset(v_bs_3968_, v_i_3967_, v___x_3971_);
v___x_3973_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_v_3970_);
lean_dec(v_v_3970_);
v___x_3974_ = ((size_t)1ULL);
v___x_3975_ = lean_usize_add(v_i_3967_, v___x_3974_);
v___x_3976_ = lean_array_uset(v_bs_x27_3972_, v_i_3967_, v___x_3973_);
v_i_3967_ = v___x_3975_;
v_bs_3968_ = v___x_3976_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg___boxed(lean_object* v_sz_3978_, lean_object* v_i_3979_, lean_object* v_bs_3980_){
_start:
{
size_t v_sz_boxed_3981_; size_t v_i_boxed_3982_; lean_object* v_res_3983_; 
v_sz_boxed_3981_ = lean_unbox_usize(v_sz_3978_);
lean_dec(v_sz_3978_);
v_i_boxed_3982_ = lean_unbox_usize(v_i_3979_);
lean_dec(v_i_3979_);
v_res_3983_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_boxed_3981_, v_i_boxed_3982_, v_bs_3980_);
return v_res_3983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(lean_object* v_ds_3984_){
_start:
{
lean_object* v_fillGroups_3985_; lean_object* v___x_3986_; size_t v_sz_3987_; size_t v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; 
v_fillGroups_3985_ = l_Lean_Fmt_Doc_splitFillGroups___redArg(v_ds_3984_);
v___x_3986_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v_sz_3987_ = lean_array_size(v_fillGroups_3985_);
v___x_3988_ = ((size_t)0ULL);
v___x_3989_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_3987_, v___x_3988_, v_fillGroups_3985_);
v___x_3990_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_3986_, v___x_3989_);
return v___x_3990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace(lean_object* v_00_u03c4_3991_, lean_object* v_ds_3992_){
_start:
{
lean_object* v___x_3993_; 
v___x_3993_ = l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(v_ds_3992_);
return v___x_3993_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0(lean_object* v_00_u03c4_3994_, size_t v_sz_3995_, size_t v_i_3996_, lean_object* v_bs_3997_){
_start:
{
lean_object* v___x_3998_; 
v___x_3998_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_3995_, v_i_3996_, v_bs_3997_);
return v___x_3998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___boxed(lean_object* v_00_u03c4_3999_, lean_object* v_sz_4000_, lean_object* v_i_4001_, lean_object* v_bs_4002_){
_start:
{
size_t v_sz_boxed_4003_; size_t v_i_boxed_4004_; lean_object* v_res_4005_; 
v_sz_boxed_4003_ = lean_unbox_usize(v_sz_4000_);
lean_dec(v_sz_4000_);
v_i_boxed_4004_ = lean_unbox_usize(v_i_4001_);
lean_dec(v_i_4001_);
v_res_4005_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0(v_00_u03c4_3999_, v_sz_boxed_4003_, v_i_boxed_4004_, v_bs_4002_);
return v_res_4005_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0(lean_object* v___x_4006_, lean_object* v_ds_4007_, lean_object* v_i_4008_){
_start:
{
lean_object* v___x_4009_; uint8_t v_allowFill_4010_; 
v___x_4009_ = lean_array_get_borrowed(v___x_4006_, v_ds_4007_, v_i_4008_);
v_allowFill_4010_ = lean_ctor_get_uint8(v___x_4009_, sizeof(void*)*1);
if (v_allowFill_4010_ == 0)
{
lean_object* v___x_4011_; 
v___x_4011_ = lean_box(0);
return v___x_4011_;
}
else
{
lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; uint8_t v_allowFill_4015_; 
v___x_4012_ = lean_unsigned_to_nat(1u);
v___x_4013_ = lean_nat_add(v_i_4008_, v___x_4012_);
v___x_4014_ = lean_array_get_borrowed(v___x_4006_, v_ds_4007_, v___x_4013_);
lean_dec(v___x_4013_);
v_allowFill_4015_ = lean_ctor_get_uint8(v___x_4014_, sizeof(void*)*1);
if (v_allowFill_4015_ == 0)
{
lean_object* v___x_4016_; 
v___x_4016_ = lean_box(0);
return v___x_4016_;
}
else
{
lean_object* v___x_4017_; 
v___x_4017_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0);
return v___x_4017_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0___boxed(lean_object* v___x_4018_, lean_object* v_ds_4019_, lean_object* v_i_4020_){
_start:
{
lean_object* v_res_4021_; 
v_res_4021_ = l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0(v___x_4018_, v_ds_4019_, v_i_4020_);
lean_dec(v_i_4020_);
lean_dec_ref(v_ds_4019_);
lean_dec_ref(v___x_4018_);
return v_res_4021_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0(void){
_start:
{
lean_object* v___x_4022_; lean_object* v___x_4023_; 
v___x_4022_ = lean_box(0);
v___x_4023_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v___x_4022_);
return v___x_4023_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(lean_object* v_ds_4024_, lean_object* v_wrap_4025_){
_start:
{
lean_object* v___x_4026_; lean_object* v___f_4027_; size_t v_sz_4028_; size_t v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; 
v___x_4026_ = lean_obj_once(&l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0, &l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0);
lean_inc_ref(v_ds_4024_);
v___f_4027_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4027_, 0, v___x_4026_);
lean_closure_set(v___f_4027_, 1, v_ds_4024_);
v_sz_4028_ = lean_array_size(v_ds_4024_);
v___x_4029_ = ((size_t)0ULL);
v___x_4030_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_4028_, v___x_4029_, v_ds_4024_);
v___x_4031_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v___x_4030_, v_wrap_4025_, v___f_4027_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping(lean_object* v_00_u03c4_4032_, lean_object* v_ds_4033_, lean_object* v_wrap_4034_){
_start:
{
lean_object* v___x_4035_; 
v___x_4035_ = l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(v_ds_4033_, v_wrap_4034_);
return v___x_4035_;
}
}
static size_t _init_l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_4036_; size_t v___x_4037_; 
v___x_4036_ = lean_unsigned_to_nat(0u);
v___x_4037_ = lean_usize_of_nat(v___x_4036_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey_default___redArg(lean_object* v_inst_4038_){
_start:
{
size_t v___x_4039_; lean_object* v___x_4040_; 
v___x_4039_ = lean_usize_once(&l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0, &l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0_once, _init_l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0);
v___x_4040_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_4040_, 0, v_inst_4038_);
lean_ctor_set_usize(v___x_4040_, 1, v___x_4039_);
return v___x_4040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey_default(lean_object* v_00_u03b1_4041_, lean_object* v_inst_4042_){
_start:
{
lean_object* v___x_4043_; 
v___x_4043_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_4042_);
return v___x_4043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey___redArg(lean_object* v_inst_4044_){
_start:
{
lean_object* v___x_4045_; 
v___x_4045_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_4044_);
return v___x_4045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey(lean_object* v_a_4046_, lean_object* v_inst_4047_){
_start:
{
lean_object* v___x_4048_; 
v___x_4048_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_4047_);
return v___x_4048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_PtrKey_ofKey___redArg(lean_object* v_v_4049_){
_start:
{
size_t v___x_4050_; lean_object* v___x_4051_; 
v___x_4050_ = lean_ptr_addr(v_v_4049_);
v___x_4051_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_4051_, 0, v_v_4049_);
lean_ctor_set_usize(v___x_4051_, 1, v___x_4050_);
return v___x_4051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_PtrKey_ofKey(lean_object* v_00_u03b1_4052_, lean_object* v_v_4053_){
_start:
{
lean_object* v___x_4054_; 
v___x_4054_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_4053_);
return v___x_4054_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqPtrKey___redArg___lam__0(lean_object* v_v1_4055_, lean_object* v_v2_4056_){
_start:
{
size_t v_ptr_4057_; size_t v_ptr_4058_; uint8_t v___x_4059_; 
v_ptr_4057_ = lean_ctor_get_usize(v_v1_4055_, 1);
v_ptr_4058_ = lean_ctor_get_usize(v_v2_4056_, 1);
v___x_4059_ = lean_usize_dec_eq(v_ptr_4057_, v_ptr_4058_);
return v___x_4059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___lam__0___boxed(lean_object* v_v1_4060_, lean_object* v_v2_4061_){
_start:
{
uint8_t v_res_4062_; lean_object* v_r_4063_; 
v_res_4062_ = l_Lean_Fmt_instBEqPtrKey___redArg___lam__0(v_v1_4060_, v_v2_4061_);
lean_dec_ref(v_v2_4061_);
lean_dec_ref(v_v1_4060_);
v_r_4063_ = lean_box(v_res_4062_);
return v_r_4063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg(){
_start:
{
lean_object* v___f_4066_; 
v___f_4066_ = ((lean_object*)(l_Lean_Fmt_instBEqPtrKey___redArg___closed__0));
return v___f_4066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___boxed(lean_object* v___dummy_4067_){
_start:
{
lean_object* v_res_4068_; 
v_res_4068_ = l_Lean_Fmt_instBEqPtrKey___redArg();
return v_res_4068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey(lean_object* v_00_u03b1_4069_){
_start:
{
lean_object* v___f_4070_; 
v___f_4070_ = ((lean_object*)(l_Lean_Fmt_instBEqPtrKey___redArg___closed__0));
return v___f_4070_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashablePtrKey___redArg___lam__0(lean_object* v_v_4071_){
_start:
{
size_t v_ptr_4072_; uint64_t v___x_4073_; 
v_ptr_4072_ = lean_ctor_get_usize(v_v_4071_, 1);
v___x_4073_ = lean_usize_to_uint64(v_ptr_4072_);
return v___x_4073_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___lam__0___boxed(lean_object* v_v_4074_){
_start:
{
uint64_t v_res_4075_; lean_object* v_r_4076_; 
v_res_4075_ = l_Lean_Fmt_instHashablePtrKey___redArg___lam__0(v_v_4074_);
lean_dec_ref(v_v_4074_);
v_r_4076_ = lean_box_uint64(v_res_4075_);
return v_r_4076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg(){
_start:
{
lean_object* v___f_4079_; 
v___f_4079_ = ((lean_object*)(l_Lean_Fmt_instHashablePtrKey___redArg___closed__0));
return v___f_4079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___boxed(lean_object* v___dummy_4080_){
_start:
{
lean_object* v_res_4081_; 
v_res_4081_ = l_Lean_Fmt_instHashablePtrKey___redArg();
return v_res_4081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey(lean_object* v_00_u03b1_4082_){
_start:
{
lean_object* v___f_4083_; 
v___f_4083_ = ((lean_object*)(l_Lean_Fmt_instHashablePtrKey___redArg___closed__0));
return v___f_4083_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(lean_object* v_x_4084_, lean_object* v_x_4085_){
_start:
{
lean_object* v_aPtr_4086_; lean_object* v_aPtr_4087_; lean_object* v_bPtr_4088_; lean_object* v_bPtr_4089_; size_t v_ptr_4090_; size_t v_ptr_4091_; uint8_t v___x_4092_; 
v_aPtr_4086_ = lean_ctor_get(v_x_4084_, 0);
v_aPtr_4087_ = lean_ctor_get(v_x_4085_, 0);
v_bPtr_4088_ = lean_ctor_get(v_x_4084_, 1);
v_bPtr_4089_ = lean_ctor_get(v_x_4085_, 1);
v_ptr_4090_ = lean_ctor_get_usize(v_aPtr_4086_, 1);
v_ptr_4091_ = lean_ctor_get_usize(v_aPtr_4087_, 1);
v___x_4092_ = lean_usize_dec_eq(v_ptr_4090_, v_ptr_4091_);
if (v___x_4092_ == 0)
{
return v___x_4092_;
}
else
{
size_t v_ptr_4093_; size_t v_ptr_4094_; uint8_t v___x_4095_; 
v_ptr_4093_ = lean_ctor_get_usize(v_bPtr_4088_, 1);
v_ptr_4094_ = lean_ctor_get_usize(v_bPtr_4089_, 1);
v___x_4095_ = lean_usize_dec_eq(v_ptr_4093_, v_ptr_4094_);
return v___x_4095_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg___boxed(lean_object* v_x_4096_, lean_object* v_x_4097_){
_start:
{
uint8_t v_res_4098_; lean_object* v_r_4099_; 
v_res_4098_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(v_x_4096_, v_x_4097_);
lean_dec_ref(v_x_4097_);
lean_dec_ref(v_x_4096_);
v_r_4099_ = lean_box(v_res_4098_);
return v_r_4099_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq(lean_object* v_00_u03c4_4100_, lean_object* v_inst_4101_, lean_object* v_x_4102_, lean_object* v_x_4103_){
_start:
{
uint8_t v___x_4104_; 
v___x_4104_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(v_x_4102_, v_x_4103_);
return v___x_4104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed(lean_object* v_00_u03c4_4105_, lean_object* v_inst_4106_, lean_object* v_x_4107_, lean_object* v_x_4108_){
_start:
{
uint8_t v_res_4109_; lean_object* v_r_4110_; 
v_res_4109_ = l_Lean_Fmt_instBEqBEqCacheKey_beq(v_00_u03c4_4105_, v_inst_4106_, v_x_4107_, v_x_4108_);
lean_dec_ref(v_x_4108_);
lean_dec_ref(v_x_4107_);
lean_dec_ref(v_inst_4106_);
v_r_4110_ = lean_box(v_res_4109_);
return v_r_4110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey___redArg(lean_object* v_inst_4111_){
_start:
{
lean_object* v___x_4112_; 
v___x_4112_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_4112_, 0, lean_box(0));
lean_closure_set(v___x_4112_, 1, v_inst_4111_);
return v___x_4112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey(lean_object* v_00_u03c4_4113_, lean_object* v_inst_4114_){
_start:
{
lean_object* v___x_4115_; 
v___x_4115_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_4115_, 0, lean_box(0));
lean_closure_set(v___x_4115_, 1, v_inst_4114_);
return v___x_4115_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(lean_object* v_t_4116_){
_start:
{
lean_object* v_aPtr_4117_; lean_object* v_bPtr_4118_; size_t v_ptr_4119_; size_t v_ptr_4120_; uint64_t v___x_4121_; uint64_t v___x_4122_; uint64_t v___x_4123_; 
v_aPtr_4117_ = lean_ctor_get(v_t_4116_, 0);
v_bPtr_4118_ = lean_ctor_get(v_t_4116_, 1);
v_ptr_4119_ = lean_ctor_get_usize(v_aPtr_4117_, 1);
v_ptr_4120_ = lean_ctor_get_usize(v_bPtr_4118_, 1);
v___x_4121_ = lean_usize_to_uint64(v_ptr_4119_);
v___x_4122_ = lean_usize_to_uint64(v_ptr_4120_);
v___x_4123_ = lean_uint64_mix_hash(v___x_4121_, v___x_4122_);
return v___x_4123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg___boxed(lean_object* v_t_4124_){
_start:
{
uint64_t v_res_4125_; lean_object* v_r_4126_; 
v_res_4125_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_t_4124_);
lean_dec_ref(v_t_4124_);
v_r_4126_ = lean_box_uint64(v_res_4125_);
return v_r_4126_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash(lean_object* v_00_u03c4_4127_, lean_object* v_t_4128_){
_start:
{
uint64_t v___x_4129_; 
v___x_4129_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_t_4128_);
return v___x_4129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey_hash___boxed(lean_object* v_00_u03c4_4130_, lean_object* v_t_4131_){
_start:
{
uint64_t v_res_4132_; lean_object* v_r_4133_; 
v_res_4132_ = l_Lean_Fmt_instHashableBEqCacheKey_hash(v_00_u03c4_4130_, v_t_4131_);
lean_dec_ref(v_t_4131_);
v_r_4133_ = lean_box_uint64(v_res_4132_);
return v_r_4133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg(){
_start:
{
lean_object* v___x_4136_; 
v___x_4136_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
return v___x_4136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg___boxed(lean_object* v___dummy_4137_){
_start:
{
lean_object* v_res_4138_; 
v_res_4138_ = l_Lean_Fmt_instHashableBEqCacheKey___redArg();
return v_res_4138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey(lean_object* v_00_u03c4_4139_){
_start:
{
lean_object* v___x_4140_; 
v___x_4140_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
return v___x_4140_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__1___redArg(lean_object* v_a_4141_){
_start:
{
lean_object* v___x_4142_; 
v___x_4142_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_4141_);
return v___x_4142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__1(lean_object* v_00_u03c4_4143_, lean_object* v_a_4144_){
_start:
{
lean_object* v___x_4145_; 
v___x_4145_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_4144_);
return v___x_4145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__4___redArg(lean_object* v_b_4146_){
_start:
{
lean_object* v___x_4147_; 
v___x_4147_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_4146_);
return v___x_4147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__4(lean_object* v_00_u03c4_4148_, lean_object* v_b_4149_){
_start:
{
lean_object* v___x_4150_; 
v___x_4150_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_4149_);
return v___x_4150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(lean_object* v_inst_4151_, lean_object* v_inst_4152_, lean_object* v_a_4153_, lean_object* v_b_4154_, lean_object* v_a_4155_){
_start:
{
lean_object* v___y_4157_; lean_object* v_da1_4162_; lean_object* v_da2_4163_; lean_object* v_db1_4164_; lean_object* v_db2_4165_; lean_object* v___y_4166_; lean_object* v_sa_4173_; lean_object* v_sb_4174_; lean_object* v___y_4175_; 
switch(lean_obj_tag(v_a_4153_))
{
case 0:
{
lean_dec_ref(v_inst_4151_);
if (lean_obj_tag(v_b_4154_) == 0)
{
uint8_t v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; 
v___x_4183_ = 1;
v___x_4184_ = lean_box(v___x_4183_);
v___x_4185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4185_, 0, v___x_4184_);
lean_ctor_set(v___x_4185_, 1, v_a_4155_);
return v___x_4185_;
}
else
{
lean_dec(v_b_4154_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 1:
{
lean_dec_ref(v_inst_4151_);
if (lean_obj_tag(v_b_4154_) == 1)
{
lean_object* v_f_4186_; lean_object* v_f_4187_; 
v_f_4186_ = lean_ctor_get(v_a_4153_, 1);
lean_inc_ref(v_f_4186_);
lean_dec_ref_known(v_a_4153_, 2);
v_f_4187_ = lean_ctor_get(v_b_4154_, 1);
lean_inc_ref(v_f_4187_);
lean_dec_ref_known(v_b_4154_, 2);
v_sa_4173_ = v_f_4186_;
v_sb_4174_ = v_f_4187_;
v___y_4175_ = v_a_4155_;
goto v___jp_4172_;
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 2:
{
lean_dec_ref(v_inst_4151_);
if (lean_obj_tag(v_b_4154_) == 2)
{
lean_object* v_s_4188_; lean_object* v_s_4189_; 
v_s_4188_ = lean_ctor_get(v_a_4153_, 1);
lean_inc_ref(v_s_4188_);
lean_dec_ref_known(v_a_4153_, 2);
v_s_4189_ = lean_ctor_get(v_b_4154_, 1);
lean_inc_ref(v_s_4189_);
lean_dec_ref_known(v_b_4154_, 2);
v_sa_4173_ = v_s_4188_;
v_sb_4174_ = v_s_4189_;
v___y_4175_ = v_a_4155_;
goto v___jp_4172_;
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 3:
{
if (lean_obj_tag(v_b_4154_) == 3)
{
lean_object* v_id_4190_; lean_object* v_d_4191_; lean_object* v_id_4192_; lean_object* v_d_4193_; uint8_t v___x_4194_; 
v_id_4190_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_id_4190_);
v_d_4191_ = lean_ctor_get(v_a_4153_, 2);
lean_inc(v_d_4191_);
lean_dec_ref_known(v_a_4153_, 3);
v_id_4192_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_id_4192_);
v_d_4193_ = lean_ctor_get(v_b_4154_, 2);
lean_inc(v_d_4193_);
lean_dec_ref_known(v_b_4154_, 3);
v___x_4194_ = lean_nat_dec_eq(v_id_4190_, v_id_4192_);
lean_dec(v_id_4192_);
lean_dec(v_id_4190_);
if (v___x_4194_ == 0)
{
lean_object* v___x_4195_; lean_object* v___x_4196_; 
lean_dec(v_d_4193_);
lean_dec(v_d_4191_);
lean_dec_ref(v_inst_4151_);
v___x_4195_ = lean_box(v___x_4194_);
v___x_4196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4196_, 0, v___x_4195_);
lean_ctor_set(v___x_4196_, 1, v_a_4155_);
return v___x_4196_;
}
else
{
lean_object* v___x_4197_; 
v___x_4197_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4191_, v_d_4193_, v_a_4155_);
return v___x_4197_;
}
}
else
{
lean_dec_ref_known(v_a_4153_, 3);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 4:
{
if (lean_obj_tag(v_b_4154_) == 4)
{
lean_object* v_d_4198_; lean_object* v_d_4199_; lean_object* v___x_4200_; 
v_d_4198_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_d_4198_);
lean_dec_ref_known(v_a_4153_, 2);
v_d_4199_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_d_4199_);
lean_dec_ref_known(v_b_4154_, 2);
v___x_4200_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4198_, v_d_4199_, v_a_4155_);
return v___x_4200_;
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 5:
{
if (lean_obj_tag(v_b_4154_) == 5)
{
lean_object* v_d_4201_; lean_object* v_d_4202_; lean_object* v___x_4203_; 
v_d_4201_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_d_4201_);
lean_dec_ref_known(v_a_4153_, 2);
v_d_4202_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_d_4202_);
lean_dec_ref_known(v_b_4154_, 2);
v___x_4203_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4201_, v_d_4202_, v_a_4155_);
return v___x_4203_;
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 6:
{
if (lean_obj_tag(v_b_4154_) == 6)
{
lean_object* v_n_4204_; uint8_t v_isCumulative_4205_; lean_object* v_d_4206_; lean_object* v_n_4207_; uint8_t v_isCumulative_4208_; lean_object* v_d_4209_; uint8_t v___x_4210_; 
v_n_4204_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_n_4204_);
v_isCumulative_4205_ = lean_ctor_get_uint8(v_a_4153_, sizeof(void*)*3 + 8);
v_d_4206_ = lean_ctor_get(v_a_4153_, 2);
lean_inc(v_d_4206_);
lean_dec_ref_known(v_a_4153_, 3);
v_n_4207_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_n_4207_);
v_isCumulative_4208_ = lean_ctor_get_uint8(v_b_4154_, sizeof(void*)*3 + 8);
v_d_4209_ = lean_ctor_get(v_b_4154_, 2);
lean_inc(v_d_4209_);
lean_dec_ref_known(v_b_4154_, 3);
v___x_4210_ = lean_nat_dec_eq(v_n_4204_, v_n_4207_);
lean_dec(v_n_4207_);
lean_dec(v_n_4204_);
if (v___x_4210_ == 0)
{
lean_dec(v_d_4209_);
lean_dec(v_d_4206_);
lean_dec_ref(v_inst_4151_);
goto v___jp_4179_;
}
else
{
if (v_isCumulative_4208_ == 0)
{
if (v_isCumulative_4205_ == 0)
{
lean_object* v___x_4211_; 
v___x_4211_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4206_, v_d_4209_, v_a_4155_);
return v___x_4211_;
}
else
{
lean_dec(v_d_4209_);
lean_dec(v_d_4206_);
lean_dec_ref(v_inst_4151_);
goto v___jp_4179_;
}
}
else
{
if (v_isCumulative_4205_ == 0)
{
lean_dec(v_d_4209_);
lean_dec(v_d_4206_);
lean_dec_ref(v_inst_4151_);
goto v___jp_4179_;
}
else
{
lean_object* v___x_4212_; 
v___x_4212_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4206_, v_d_4209_, v_a_4155_);
return v___x_4212_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_4153_, 3);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 7:
{
if (lean_obj_tag(v_b_4154_) == 7)
{
lean_object* v_d_4213_; lean_object* v_d_4214_; lean_object* v___x_4215_; 
v_d_4213_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_d_4213_);
lean_dec_ref_known(v_a_4153_, 2);
v_d_4214_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_d_4214_);
lean_dec_ref_known(v_b_4154_, 2);
v___x_4215_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4213_, v_d_4214_, v_a_4155_);
return v___x_4215_;
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 8:
{
if (lean_obj_tag(v_b_4154_) == 8)
{
uint8_t v_onlyNonCumulative_4216_; 
v_onlyNonCumulative_4216_ = lean_ctor_get_uint8(v_b_4154_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_4216_ == 0)
{
uint8_t v_onlyNonCumulative_4217_; 
v_onlyNonCumulative_4217_ = lean_ctor_get_uint8(v_a_4153_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_4217_ == 0)
{
lean_object* v_d_4218_; lean_object* v_d_4219_; lean_object* v___x_4220_; 
v_d_4218_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_d_4218_);
lean_dec_ref_known(v_a_4153_, 2);
v_d_4219_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_d_4219_);
lean_dec_ref_known(v_b_4154_, 2);
v___x_4220_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4218_, v_d_4219_, v_a_4155_);
return v___x_4220_;
}
else
{
lean_object* v___x_4221_; lean_object* v___x_4222_; 
lean_dec_ref_known(v_b_4154_, 2);
lean_dec_ref_known(v_a_4153_, 2);
lean_dec_ref(v_inst_4151_);
v___x_4221_ = lean_box(v_onlyNonCumulative_4216_);
v___x_4222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4222_, 0, v___x_4221_);
lean_ctor_set(v___x_4222_, 1, v_a_4155_);
return v___x_4222_;
}
}
else
{
uint8_t v_onlyNonCumulative_4223_; 
v_onlyNonCumulative_4223_ = lean_ctor_get_uint8(v_a_4153_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_4223_ == 0)
{
lean_object* v___x_4224_; lean_object* v___x_4225_; 
lean_dec_ref_known(v_b_4154_, 2);
lean_dec_ref_known(v_a_4153_, 2);
lean_dec_ref(v_inst_4151_);
v___x_4224_ = lean_box(v_onlyNonCumulative_4223_);
v___x_4225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4225_, 0, v___x_4224_);
lean_ctor_set(v___x_4225_, 1, v_a_4155_);
return v___x_4225_;
}
else
{
lean_object* v_d_4226_; lean_object* v_d_4227_; lean_object* v___x_4228_; 
v_d_4226_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_d_4226_);
lean_dec_ref_known(v_a_4153_, 2);
v_d_4227_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_d_4227_);
lean_dec_ref_known(v_b_4154_, 2);
v___x_4228_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4226_, v_d_4227_, v_a_4155_);
return v___x_4228_;
}
}
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 9:
{
if (lean_obj_tag(v_b_4154_) == 9)
{
lean_object* v_d_4229_; lean_object* v_d_4230_; lean_object* v___x_4231_; 
v_d_4229_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_d_4229_);
lean_dec_ref_known(v_a_4153_, 2);
v_d_4230_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_d_4230_);
lean_dec_ref_known(v_b_4154_, 2);
v___x_4231_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4229_, v_d_4230_, v_a_4155_);
return v___x_4231_;
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 10:
{
if (lean_obj_tag(v_b_4154_) == 10)
{
lean_object* v_d_4232_; lean_object* v_d_4233_; lean_object* v___x_4234_; 
v_d_4232_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_d_4232_);
lean_dec_ref_known(v_a_4153_, 2);
v_d_4233_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_d_4233_);
lean_dec_ref_known(v_b_4154_, 2);
v___x_4234_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4232_, v_d_4233_, v_a_4155_);
return v___x_4234_;
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 11:
{
if (lean_obj_tag(v_b_4154_) == 11)
{
lean_object* v_d_4235_; lean_object* v_d_4236_; lean_object* v___x_4237_; 
v_d_4235_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_d_4235_);
lean_dec_ref_known(v_a_4153_, 2);
v_d_4236_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_d_4236_);
lean_dec_ref_known(v_b_4154_, 2);
v___x_4237_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4235_, v_d_4236_, v_a_4155_);
return v___x_4237_;
}
else
{
lean_dec_ref_known(v_a_4153_, 2);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 12:
{
if (lean_obj_tag(v_b_4154_) == 12)
{
lean_object* v_p_4238_; lean_object* v_p_4239_; lean_object* v_d_4240_; lean_object* v_d_4241_; lean_object* v_id_4242_; lean_object* v_id_4243_; lean_object* v___x_4245_; uint8_t v_isShared_4246_; uint8_t v_isSharedCheck_4253_; 
v_p_4238_ = lean_ctor_get(v_a_4153_, 1);
lean_inc_ref(v_p_4238_);
v_p_4239_ = lean_ctor_get(v_b_4154_, 1);
lean_inc_ref(v_p_4239_);
v_d_4240_ = lean_ctor_get(v_a_4153_, 2);
lean_inc(v_d_4240_);
lean_dec_ref_known(v_a_4153_, 3);
v_d_4241_ = lean_ctor_get(v_b_4154_, 2);
lean_inc(v_d_4241_);
lean_dec_ref_known(v_b_4154_, 3);
v_id_4242_ = lean_ctor_get(v_p_4238_, 1);
lean_inc(v_id_4242_);
lean_dec_ref(v_p_4238_);
v_id_4243_ = lean_ctor_get(v_p_4239_, 1);
v_isSharedCheck_4253_ = !lean_is_exclusive(v_p_4239_);
if (v_isSharedCheck_4253_ == 0)
{
lean_object* v_unused_4254_; 
v_unused_4254_ = lean_ctor_get(v_p_4239_, 0);
lean_dec(v_unused_4254_);
v___x_4245_ = v_p_4239_;
v_isShared_4246_ = v_isSharedCheck_4253_;
goto v_resetjp_4244_;
}
else
{
lean_inc(v_id_4243_);
lean_dec(v_p_4239_);
v___x_4245_ = lean_box(0);
v_isShared_4246_ = v_isSharedCheck_4253_;
goto v_resetjp_4244_;
}
v_resetjp_4244_:
{
uint8_t v___x_4247_; 
v___x_4247_ = lean_name_eq(v_id_4242_, v_id_4243_);
lean_dec(v_id_4243_);
lean_dec(v_id_4242_);
if (v___x_4247_ == 0)
{
lean_object* v___x_4248_; lean_object* v___x_4250_; 
lean_dec(v_d_4241_);
lean_dec(v_d_4240_);
lean_dec_ref(v_inst_4151_);
v___x_4248_ = lean_box(v___x_4247_);
if (v_isShared_4246_ == 0)
{
lean_ctor_set(v___x_4245_, 1, v_a_4155_);
lean_ctor_set(v___x_4245_, 0, v___x_4248_);
v___x_4250_ = v___x_4245_;
goto v_reusejp_4249_;
}
else
{
lean_object* v_reuseFailAlloc_4251_; 
v_reuseFailAlloc_4251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4251_, 0, v___x_4248_);
lean_ctor_set(v_reuseFailAlloc_4251_, 1, v_a_4155_);
v___x_4250_ = v_reuseFailAlloc_4251_;
goto v_reusejp_4249_;
}
v_reusejp_4249_:
{
return v___x_4250_;
}
}
else
{
lean_object* v___x_4252_; 
lean_del_object(v___x_4245_);
v___x_4252_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4240_, v_d_4241_, v_a_4155_);
return v___x_4252_;
}
}
}
else
{
lean_dec_ref_known(v_a_4153_, 3);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 13:
{
if (lean_obj_tag(v_b_4154_) == 13)
{
lean_object* v_cost_4255_; lean_object* v_d_4256_; lean_object* v_cost_4257_; lean_object* v_d_4258_; lean_object* v___x_4259_; uint8_t v___x_4260_; 
v_cost_4255_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_cost_4255_);
v_d_4256_ = lean_ctor_get(v_a_4153_, 2);
lean_inc(v_d_4256_);
lean_dec_ref_known(v_a_4153_, 3);
v_cost_4257_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_cost_4257_);
v_d_4258_ = lean_ctor_get(v_b_4154_, 2);
lean_inc(v_d_4258_);
lean_dec_ref_known(v_b_4154_, 3);
lean_inc_ref(v_inst_4151_);
v___x_4259_ = lean_apply_2(v_inst_4151_, v_cost_4255_, v_cost_4257_);
v___x_4260_ = lean_unbox(v___x_4259_);
if (v___x_4260_ == 0)
{
lean_object* v___x_4261_; 
lean_dec(v_d_4258_);
lean_dec(v_d_4256_);
lean_dec_ref(v_inst_4151_);
v___x_4261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4261_, 0, v___x_4259_);
lean_ctor_set(v___x_4261_, 1, v_a_4155_);
return v___x_4261_;
}
else
{
lean_object* v___x_4262_; 
v___x_4262_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_d_4256_, v_d_4258_, v_a_4155_);
return v___x_4262_;
}
}
else
{
lean_dec_ref_known(v_a_4153_, 3);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
case 14:
{
if (lean_obj_tag(v_b_4154_) == 14)
{
lean_object* v_a_4263_; lean_object* v_b_4264_; lean_object* v_a_4265_; lean_object* v_b_4266_; 
v_a_4263_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_a_4263_);
v_b_4264_ = lean_ctor_get(v_a_4153_, 2);
lean_inc(v_b_4264_);
lean_dec_ref_known(v_a_4153_, 3);
v_a_4265_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_a_4265_);
v_b_4266_ = lean_ctor_get(v_b_4154_, 2);
lean_inc(v_b_4266_);
lean_dec_ref_known(v_b_4154_, 3);
v_da1_4162_ = v_a_4263_;
v_da2_4163_ = v_b_4264_;
v_db1_4164_ = v_a_4265_;
v_db2_4165_ = v_b_4266_;
v___y_4166_ = v_a_4155_;
goto v___jp_4161_;
}
else
{
lean_dec_ref_known(v_a_4153_, 3);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
default: 
{
if (lean_obj_tag(v_b_4154_) == 15)
{
lean_object* v_a_4267_; lean_object* v_b_4268_; lean_object* v_a_4269_; lean_object* v_b_4270_; 
v_a_4267_ = lean_ctor_get(v_a_4153_, 1);
lean_inc(v_a_4267_);
v_b_4268_ = lean_ctor_get(v_a_4153_, 2);
lean_inc(v_b_4268_);
lean_dec_ref_known(v_a_4153_, 3);
v_a_4269_ = lean_ctor_get(v_b_4154_, 1);
lean_inc(v_a_4269_);
v_b_4270_ = lean_ctor_get(v_b_4154_, 2);
lean_inc(v_b_4270_);
lean_dec_ref_known(v_b_4154_, 3);
v_da1_4162_ = v_a_4267_;
v_da2_4163_ = v_b_4268_;
v_db1_4164_ = v_a_4269_;
v_db2_4165_ = v_b_4270_;
v___y_4166_ = v_a_4155_;
goto v___jp_4161_;
}
else
{
lean_dec_ref_known(v_a_4153_, 3);
lean_dec(v_b_4154_);
lean_dec_ref(v_inst_4151_);
v___y_4157_ = v_a_4155_;
goto v___jp_4156_;
}
}
}
v___jp_4156_:
{
uint8_t v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; 
v___x_4158_ = 0;
v___x_4159_ = lean_box(v___x_4158_);
v___x_4160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4160_, 0, v___x_4159_);
lean_ctor_set(v___x_4160_, 1, v___y_4157_);
return v___x_4160_;
}
v___jp_4161_:
{
lean_object* v___x_4167_; lean_object* v_fst_4168_; uint8_t v___x_4169_; 
lean_inc_ref(v_inst_4151_);
v___x_4167_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_da1_4162_, v_db1_4164_, v___y_4166_);
v_fst_4168_ = lean_ctor_get(v___x_4167_, 0);
v___x_4169_ = lean_unbox(v_fst_4168_);
if (v___x_4169_ == 0)
{
lean_dec(v_db2_4165_);
lean_dec(v_da2_4163_);
lean_dec_ref(v_inst_4151_);
return v___x_4167_;
}
else
{
lean_object* v_snd_4170_; lean_object* v___x_4171_; 
v_snd_4170_ = lean_ctor_get(v___x_4167_, 1);
lean_inc(v_snd_4170_);
lean_dec_ref(v___x_4167_);
v___x_4171_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4151_, v_inst_4152_, v_da2_4163_, v_db2_4165_, v_snd_4170_);
return v___x_4171_;
}
}
v___jp_4172_:
{
uint8_t v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4176_ = lean_string_dec_eq(v_sa_4173_, v_sb_4174_);
lean_dec_ref(v_sb_4174_);
lean_dec_ref(v_sa_4173_);
v___x_4177_ = lean_box(v___x_4176_);
v___x_4178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4178_, 0, v___x_4177_);
lean_ctor_set(v___x_4178_, 1, v___y_4175_);
return v___x_4178_;
}
v___jp_4179_:
{
uint8_t v___x_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; 
v___x_4180_ = 0;
v___x_4181_ = lean_box(v___x_4180_);
v___x_4182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4182_, 0, v___x_4181_);
lean_ctor_set(v___x_4182_, 1, v_a_4155_);
return v___x_4182_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(lean_object* v_inst_4271_, lean_object* v_inst_4272_, lean_object* v_a_4273_, lean_object* v_b_4274_, lean_object* v_a_4275_){
_start:
{
lean_object* v___x_4276_; lean_object* v___x_4277_; lean_object* v_cacheKey_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; 
lean_inc(v_a_4273_);
v___x_4276_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_4273_);
lean_inc(v_b_4274_);
v___x_4277_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_4274_);
v_cacheKey_4278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cacheKey_4278_, 0, v___x_4276_);
lean_ctor_set(v_cacheKey_4278_, 1, v___x_4277_);
lean_inc_ref(v_inst_4271_);
v___x_4279_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_4279_, 0, lean_box(0));
lean_closure_set(v___x_4279_, 1, v_inst_4271_);
v___x_4280_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
lean_inc_ref(v_cacheKey_4278_);
lean_inc_ref(v___x_4279_);
v___x_4281_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_4279_, v___x_4280_, v_a_4275_, v_cacheKey_4278_);
if (lean_obj_tag(v___x_4281_) == 0)
{
lean_object* v___x_4282_; lean_object* v_fst_4283_; lean_object* v_snd_4284_; lean_object* v___x_4286_; uint8_t v_isShared_4287_; uint8_t v_isSharedCheck_4292_; 
v___x_4282_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_4271_, v_inst_4272_, v_a_4273_, v_b_4274_, v_a_4275_);
v_fst_4283_ = lean_ctor_get(v___x_4282_, 0);
v_snd_4284_ = lean_ctor_get(v___x_4282_, 1);
v_isSharedCheck_4292_ = !lean_is_exclusive(v___x_4282_);
if (v_isSharedCheck_4292_ == 0)
{
v___x_4286_ = v___x_4282_;
v_isShared_4287_ = v_isSharedCheck_4292_;
goto v_resetjp_4285_;
}
else
{
lean_inc(v_snd_4284_);
lean_inc(v_fst_4283_);
lean_dec(v___x_4282_);
v___x_4286_ = lean_box(0);
v_isShared_4287_ = v_isSharedCheck_4292_;
goto v_resetjp_4285_;
}
v_resetjp_4285_:
{
lean_object* v___x_4288_; lean_object* v___x_4290_; 
lean_inc(v_fst_4283_);
v___x_4288_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_4279_, v___x_4280_, v_snd_4284_, v_cacheKey_4278_, v_fst_4283_);
if (v_isShared_4287_ == 0)
{
lean_ctor_set(v___x_4286_, 1, v___x_4288_);
v___x_4290_ = v___x_4286_;
goto v_reusejp_4289_;
}
else
{
lean_object* v_reuseFailAlloc_4291_; 
v_reuseFailAlloc_4291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4291_, 0, v_fst_4283_);
lean_ctor_set(v_reuseFailAlloc_4291_, 1, v___x_4288_);
v___x_4290_ = v_reuseFailAlloc_4291_;
goto v_reusejp_4289_;
}
v_reusejp_4289_:
{
return v___x_4290_;
}
}
}
else
{
lean_object* v_val_4293_; lean_object* v___x_4294_; 
lean_dec_ref(v___x_4279_);
lean_dec_ref_known(v_cacheKey_4278_, 2);
lean_dec(v_b_4274_);
lean_dec(v_a_4273_);
lean_dec_ref(v_inst_4271_);
v_val_4293_ = lean_ctor_get(v___x_4281_, 0);
lean_inc(v_val_4293_);
lean_dec_ref_known(v___x_4281_, 1);
v___x_4294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4294_, 0, v_val_4293_);
lean_ctor_set(v___x_4294_, 1, v_a_4275_);
return v___x_4294_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg___boxed(lean_object* v_inst_4295_, lean_object* v_inst_4296_, lean_object* v_a_4297_, lean_object* v_b_4298_, lean_object* v_a_4299_){
_start:
{
lean_object* v_res_4300_; 
v_res_4300_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4295_, v_inst_4296_, v_a_4297_, v_b_4298_, v_a_4299_);
lean_dec_ref(v_inst_4296_);
return v_res_4300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg___boxed(lean_object* v_inst_4301_, lean_object* v_inst_4302_, lean_object* v_a_4303_, lean_object* v_b_4304_, lean_object* v_a_4305_){
_start:
{
lean_object* v_res_4306_; 
v_res_4306_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_4301_, v_inst_4302_, v_a_4303_, v_b_4304_, v_a_4305_);
lean_dec_ref(v_inst_4302_);
return v_res_4306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized(lean_object* v_00_u03c4_4307_, lean_object* v_inst_4308_, lean_object* v_inst_4309_, lean_object* v_a_4310_, lean_object* v_b_4311_, lean_object* v_a_4312_){
_start:
{
lean_object* v___x_4313_; 
v___x_4313_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4308_, v_inst_4309_, v_a_4310_, v_b_4311_, v_a_4312_);
return v___x_4313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___boxed(lean_object* v_00_u03c4_4314_, lean_object* v_inst_4315_, lean_object* v_inst_4316_, lean_object* v_a_4317_, lean_object* v_b_4318_, lean_object* v_a_4319_){
_start:
{
lean_object* v_res_4320_; 
v_res_4320_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized(v_00_u03c4_4314_, v_inst_4315_, v_inst_4316_, v_a_4317_, v_b_4318_, v_a_4319_);
lean_dec_ref(v_inst_4316_);
return v_res_4320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go(lean_object* v_00_u03c4_4321_, lean_object* v_inst_4322_, lean_object* v_inst_4323_, lean_object* v_a_4324_, lean_object* v_b_4325_, lean_object* v_a_4326_){
_start:
{
lean_object* v___x_4327_; 
v___x_4327_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_4322_, v_inst_4323_, v_a_4324_, v_b_4325_, v_a_4326_);
return v___x_4327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___boxed(lean_object* v_00_u03c4_4328_, lean_object* v_inst_4329_, lean_object* v_inst_4330_, lean_object* v_a_4331_, lean_object* v_b_4332_, lean_object* v_a_4333_){
_start:
{
lean_object* v_res_4334_; 
v_res_4334_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go(v_00_u03c4_4328_, v_inst_4329_, v_inst_4330_, v_a_4331_, v_b_4332_, v_a_4333_);
lean_dec_ref(v_inst_4330_);
return v_res_4334_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___redArg___closed__0(void){
_start:
{
lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; 
v___x_4335_ = lean_box(0);
v___x_4336_ = lean_unsigned_to_nat(16u);
v___x_4337_ = lean_mk_array(v___x_4336_, v___x_4335_);
return v___x_4337_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___redArg___closed__1(void){
_start:
{
lean_object* v___x_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; 
v___x_4338_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___redArg___closed__0, &l_Lean_Fmt_Doc_beq___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_beq___redArg___closed__0);
v___x_4339_ = lean_unsigned_to_nat(0u);
v___x_4340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4340_, 0, v___x_4339_);
lean_ctor_set(v___x_4340_, 1, v___x_4338_);
return v___x_4340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___redArg(lean_object* v_inst_4341_, lean_object* v_inst_4342_, lean_object* v_a_4343_, lean_object* v_b_4344_){
_start:
{
lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v_fst_4347_; 
v___x_4345_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___redArg___closed__1, &l_Lean_Fmt_Doc_beq___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_beq___redArg___closed__1);
v___x_4346_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4341_, v_inst_4342_, v_a_4343_, v_b_4344_, v___x_4345_);
v_fst_4347_ = lean_ctor_get(v___x_4346_, 0);
lean_inc(v_fst_4347_);
lean_dec_ref(v___x_4346_);
return v_fst_4347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___redArg___boxed(lean_object* v_inst_4348_, lean_object* v_inst_4349_, lean_object* v_a_4350_, lean_object* v_b_4351_){
_start:
{
lean_object* v_res_4352_; 
v_res_4352_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_4348_, v_inst_4349_, v_a_4350_, v_b_4351_);
lean_dec_ref(v_inst_4349_);
return v_res_4352_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq(lean_object* v_00_u03c4_4353_, lean_object* v_inst_4354_, lean_object* v_inst_4355_, lean_object* v_a_4356_, lean_object* v_b_4357_){
_start:
{
lean_object* v___x_4358_; uint8_t v___x_4359_; 
v___x_4358_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_4354_, v_inst_4355_, v_a_4356_, v_b_4357_);
v___x_4359_ = lean_unbox(v___x_4358_);
lean_dec(v___x_4358_);
return v___x_4359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___boxed(lean_object* v_00_u03c4_4360_, lean_object* v_inst_4361_, lean_object* v_inst_4362_, lean_object* v_a_4363_, lean_object* v_b_4364_){
_start:
{
uint8_t v_res_4365_; lean_object* v_r_4366_; 
v_res_4365_ = l_Lean_Fmt_Doc_beq(v_00_u03c4_4360_, v_inst_4361_, v_inst_4362_, v_a_4363_, v_b_4364_);
lean_dec_ref(v_inst_4362_);
v_r_4366_ = lean_box(v_res_4365_);
return v_r_4366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0(lean_object* v_inst_4367_, lean_object* v_inst_4368_, lean_object* v_a_4369_, lean_object* v_b_4370_){
_start:
{
lean_object* v___x_4371_; 
v___x_4371_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_4367_, v_inst_4368_, v_a_4369_, v_b_4370_);
return v___x_4371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed(lean_object* v_inst_4372_, lean_object* v_inst_4373_, lean_object* v_a_4374_, lean_object* v_b_4375_){
_start:
{
lean_object* v_res_4376_; 
v_res_4376_ = l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0(v_inst_4372_, v_inst_4373_, v_a_4374_, v_b_4375_);
lean_dec_ref(v_inst_4373_);
return v_res_4376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg(lean_object* v_inst_4377_, lean_object* v_inst_4378_){
_start:
{
lean_object* v___f_4379_; 
v___f_4379_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4379_, 0, v_inst_4377_);
lean_closure_set(v___f_4379_, 1, v_inst_4378_);
return v___f_4379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable(lean_object* v_00_u03c4_4380_, lean_object* v_inst_4381_, lean_object* v_inst_4382_){
_start:
{
lean_object* v___f_4383_; 
v___f_4383_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4383_, 0, v_inst_4381_);
lean_closure_set(v___f_4383_, 1, v_inst_4382_);
return v___f_4383_;
}
}
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Core_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_instInhabitedFullnessState___aux__1 = _init_l_Lean_Fmt_instInhabitedFullnessState___aux__1();
l_Lean_Fmt_instInhabitedFullnessState = _init_l_Lean_Fmt_instInhabitedFullnessState();
l_Lean_Fmt_newlineFailureSet = _init_l_Lean_Fmt_newlineFailureSet();
l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet = _init_l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_emptyTextFailureSet();
l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet = _init_l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_textFailureSet_nonEmptyTextFailureSet();
l_Lean_Fmt_instInhabitedTagId___aux__1 = _init_l_Lean_Fmt_instInhabitedTagId___aux__1();
lean_mark_persistent(l_Lean_Fmt_instInhabitedTagId___aux__1);
l_Lean_Fmt_instInhabitedTagId = _init_l_Lean_Fmt_instInhabitedTagId();
lean_mark_persistent(l_Lean_Fmt_instInhabitedTagId);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Core_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Core_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Core_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Core_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Core_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
