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
lean_object* l_Nat_add___boxed(lean_object*, lean_object*);
lean_object* l_Option_merge___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
case 2:
{
lean_object* v___x_568_; 
v___x_568_ = lean_unsigned_to_nat(2u);
return v___x_568_;
}
default: LEAN_UNREACHABLE();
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
case 4:
{
lean_object* v___x_738_; 
v___x_738_ = lean_unsigned_to_nat(4u);
return v___x_738_;
}
default: LEAN_UNREACHABLE();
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
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___redArg(lean_object* v_t_964_, lean_object* v_failure_965_, lean_object* v_newline_966_, lean_object* v_text_967_, lean_object* v_tagged_968_, lean_object* v_flattened_969_, lean_object* v_unflattenable_970_, lean_object* v_indented_971_, lean_object* v_aligned_972_, lean_object* v_unindented_973_, lean_object* v_final_974_, lean_object* v_initial_975_, lean_object* v_free_976_, lean_object* v_guarded_977_, lean_object* v_costing_978_, lean_object* v_either_979_, lean_object* v_append_980_){
_start:
{
switch(lean_obj_tag(v_t_964_))
{
case 0:
{
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
lean_inc(v_failure_965_);
return v_failure_965_;
}
case 1:
{
lean_object* v_f_981_; lean_object* v___x_982_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
v_f_981_ = lean_ctor_get(v_t_964_, 1);
lean_inc_ref(v_f_981_);
lean_dec_ref_known(v_t_964_, 2);
v___x_982_ = lean_apply_1(v_newline_966_, v_f_981_);
return v___x_982_;
}
case 2:
{
lean_object* v_s_983_; lean_object* v___x_984_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_newline_966_);
v_s_983_ = lean_ctor_get(v_t_964_, 1);
lean_inc_ref(v_s_983_);
lean_dec_ref_known(v_t_964_, 2);
v___x_984_ = lean_apply_1(v_text_967_, v_s_983_);
return v___x_984_;
}
case 3:
{
lean_object* v_id_985_; lean_object* v_d_986_; lean_object* v___x_987_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_id_985_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_id_985_);
v_d_986_ = lean_ctor_get(v_t_964_, 2);
lean_inc(v_d_986_);
lean_dec_ref_known(v_t_964_, 3);
v___x_987_ = lean_apply_2(v_tagged_968_, v_id_985_, v_d_986_);
return v___x_987_;
}
case 4:
{
lean_object* v_d_988_; lean_object* v___x_989_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_d_988_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_d_988_);
lean_dec_ref_known(v_t_964_, 2);
v___x_989_ = lean_apply_1(v_flattened_969_, v_d_988_);
return v___x_989_;
}
case 5:
{
lean_object* v_d_990_; lean_object* v___x_991_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_d_990_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_d_990_);
lean_dec_ref_known(v_t_964_, 2);
v___x_991_ = lean_apply_1(v_unflattenable_970_, v_d_990_);
return v___x_991_;
}
case 6:
{
lean_object* v_n_992_; uint8_t v_isCumulative_993_; lean_object* v_d_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_n_992_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_n_992_);
v_isCumulative_993_ = lean_ctor_get_uint8(v_t_964_, sizeof(void*)*3 + 8);
v_d_994_ = lean_ctor_get(v_t_964_, 2);
lean_inc(v_d_994_);
lean_dec_ref_known(v_t_964_, 3);
v___x_995_ = lean_box(v_isCumulative_993_);
v___x_996_ = lean_apply_3(v_indented_971_, v_n_992_, v___x_995_, v_d_994_);
return v___x_996_;
}
case 7:
{
lean_object* v_d_997_; lean_object* v___x_998_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_d_997_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_d_997_);
lean_dec_ref_known(v_t_964_, 2);
v___x_998_ = lean_apply_1(v_aligned_972_, v_d_997_);
return v___x_998_;
}
case 8:
{
uint8_t v_onlyNonCumulative_999_; lean_object* v_d_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_onlyNonCumulative_999_ = lean_ctor_get_uint8(v_t_964_, sizeof(void*)*2 + 8);
v_d_1000_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_d_1000_);
lean_dec_ref_known(v_t_964_, 2);
v___x_1001_ = lean_box(v_onlyNonCumulative_999_);
v___x_1002_ = lean_apply_2(v_unindented_973_, v___x_1001_, v_d_1000_);
return v___x_1002_;
}
case 9:
{
lean_object* v_d_1003_; lean_object* v___x_1004_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_d_1003_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_d_1003_);
lean_dec_ref_known(v_t_964_, 2);
v___x_1004_ = lean_apply_1(v_final_974_, v_d_1003_);
return v___x_1004_;
}
case 10:
{
lean_object* v_d_1005_; lean_object* v___x_1006_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_d_1005_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_d_1005_);
lean_dec_ref_known(v_t_964_, 2);
v___x_1006_ = lean_apply_1(v_initial_975_, v_d_1005_);
return v___x_1006_;
}
case 11:
{
lean_object* v_d_1007_; lean_object* v___x_1008_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_d_1007_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_d_1007_);
lean_dec_ref_known(v_t_964_, 2);
v___x_1008_ = lean_apply_1(v_free_976_, v_d_1007_);
return v___x_1008_;
}
case 12:
{
lean_object* v_p_1009_; lean_object* v_d_1010_; lean_object* v___x_1011_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_p_1009_ = lean_ctor_get(v_t_964_, 1);
lean_inc_ref(v_p_1009_);
v_d_1010_ = lean_ctor_get(v_t_964_, 2);
lean_inc(v_d_1010_);
lean_dec_ref_known(v_t_964_, 3);
v___x_1011_ = lean_apply_2(v_guarded_977_, v_p_1009_, v_d_1010_);
return v___x_1011_;
}
case 13:
{
lean_object* v_cost_1012_; lean_object* v_d_1013_; lean_object* v___x_1014_; 
lean_dec(v_append_980_);
lean_dec(v_either_979_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_cost_1012_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_cost_1012_);
v_d_1013_ = lean_ctor_get(v_t_964_, 2);
lean_inc(v_d_1013_);
lean_dec_ref_known(v_t_964_, 3);
v___x_1014_ = lean_apply_2(v_costing_978_, v_cost_1012_, v_d_1013_);
return v___x_1014_;
}
case 14:
{
lean_object* v_a_1015_; lean_object* v_b_1016_; lean_object* v___x_1017_; 
lean_dec(v_append_980_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_a_1015_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_a_1015_);
v_b_1016_ = lean_ctor_get(v_t_964_, 2);
lean_inc(v_b_1016_);
lean_dec_ref_known(v_t_964_, 3);
v___x_1017_ = lean_apply_2(v_either_979_, v_a_1015_, v_b_1016_);
return v___x_1017_;
}
case 15:
{
lean_object* v_a_1018_; lean_object* v_b_1019_; lean_object* v___x_1020_; 
lean_dec(v_either_979_);
lean_dec(v_costing_978_);
lean_dec(v_guarded_977_);
lean_dec(v_free_976_);
lean_dec(v_initial_975_);
lean_dec(v_final_974_);
lean_dec(v_unindented_973_);
lean_dec(v_aligned_972_);
lean_dec(v_indented_971_);
lean_dec(v_unflattenable_970_);
lean_dec(v_flattened_969_);
lean_dec(v_tagged_968_);
lean_dec(v_text_967_);
lean_dec(v_newline_966_);
v_a_1018_ = lean_ctor_get(v_t_964_, 1);
lean_inc(v_a_1018_);
v_b_1019_ = lean_ctor_get(v_t_964_, 2);
lean_inc(v_b_1019_);
lean_dec_ref_known(v_t_964_, 3);
v___x_1020_ = lean_apply_2(v_append_980_, v_a_1018_, v_b_1019_);
return v___x_1020_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___redArg___boxed(lean_object** _args){
lean_object* v_t_1021_ = _args[0];
lean_object* v_failure_1022_ = _args[1];
lean_object* v_newline_1023_ = _args[2];
lean_object* v_text_1024_ = _args[3];
lean_object* v_tagged_1025_ = _args[4];
lean_object* v_flattened_1026_ = _args[5];
lean_object* v_unflattenable_1027_ = _args[6];
lean_object* v_indented_1028_ = _args[7];
lean_object* v_aligned_1029_ = _args[8];
lean_object* v_unindented_1030_ = _args[9];
lean_object* v_final_1031_ = _args[10];
lean_object* v_initial_1032_ = _args[11];
lean_object* v_free_1033_ = _args[12];
lean_object* v_guarded_1034_ = _args[13];
lean_object* v_costing_1035_ = _args[14];
lean_object* v_either_1036_ = _args[15];
lean_object* v_append_1037_ = _args[16];
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_Lean_Fmt_Doc_casesOn___override___redArg(v_t_1021_, v_failure_1022_, v_newline_1023_, v_text_1024_, v_tagged_1025_, v_flattened_1026_, v_unflattenable_1027_, v_indented_1028_, v_aligned_1029_, v_unindented_1030_, v_final_1031_, v_initial_1032_, v_free_1033_, v_guarded_1034_, v_costing_1035_, v_either_1036_, v_append_1037_);
lean_dec(v_failure_1022_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override(lean_object* v_00_u03c4_1039_, lean_object* v_motive_1040_, lean_object* v_t_1041_, lean_object* v_failure_1042_, lean_object* v_newline_1043_, lean_object* v_text_1044_, lean_object* v_tagged_1045_, lean_object* v_flattened_1046_, lean_object* v_unflattenable_1047_, lean_object* v_indented_1048_, lean_object* v_aligned_1049_, lean_object* v_unindented_1050_, lean_object* v_final_1051_, lean_object* v_initial_1052_, lean_object* v_free_1053_, lean_object* v_guarded_1054_, lean_object* v_costing_1055_, lean_object* v_either_1056_, lean_object* v_append_1057_){
_start:
{
switch(lean_obj_tag(v_t_1041_))
{
case 0:
{
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
lean_inc(v_failure_1042_);
return v_failure_1042_;
}
case 1:
{
lean_object* v_f_1058_; lean_object* v___x_1059_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
v_f_1058_ = lean_ctor_get(v_t_1041_, 1);
lean_inc_ref(v_f_1058_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1059_ = lean_apply_1(v_newline_1043_, v_f_1058_);
return v___x_1059_;
}
case 2:
{
lean_object* v_s_1060_; lean_object* v___x_1061_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_newline_1043_);
v_s_1060_ = lean_ctor_get(v_t_1041_, 1);
lean_inc_ref(v_s_1060_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1061_ = lean_apply_1(v_text_1044_, v_s_1060_);
return v___x_1061_;
}
case 3:
{
lean_object* v_id_1062_; lean_object* v_d_1063_; lean_object* v___x_1064_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_id_1062_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_id_1062_);
v_d_1063_ = lean_ctor_get(v_t_1041_, 2);
lean_inc(v_d_1063_);
lean_dec_ref_known(v_t_1041_, 3);
v___x_1064_ = lean_apply_2(v_tagged_1045_, v_id_1062_, v_d_1063_);
return v___x_1064_;
}
case 4:
{
lean_object* v_d_1065_; lean_object* v___x_1066_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_d_1065_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_d_1065_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1066_ = lean_apply_1(v_flattened_1046_, v_d_1065_);
return v___x_1066_;
}
case 5:
{
lean_object* v_d_1067_; lean_object* v___x_1068_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_d_1067_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_d_1067_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1068_ = lean_apply_1(v_unflattenable_1047_, v_d_1067_);
return v___x_1068_;
}
case 6:
{
lean_object* v_n_1069_; uint8_t v_isCumulative_1070_; lean_object* v_d_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_n_1069_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_n_1069_);
v_isCumulative_1070_ = lean_ctor_get_uint8(v_t_1041_, sizeof(void*)*3 + 8);
v_d_1071_ = lean_ctor_get(v_t_1041_, 2);
lean_inc(v_d_1071_);
lean_dec_ref_known(v_t_1041_, 3);
v___x_1072_ = lean_box(v_isCumulative_1070_);
v___x_1073_ = lean_apply_3(v_indented_1048_, v_n_1069_, v___x_1072_, v_d_1071_);
return v___x_1073_;
}
case 7:
{
lean_object* v_d_1074_; lean_object* v___x_1075_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_d_1074_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_d_1074_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1075_ = lean_apply_1(v_aligned_1049_, v_d_1074_);
return v___x_1075_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1076_; lean_object* v_d_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_onlyNonCumulative_1076_ = lean_ctor_get_uint8(v_t_1041_, sizeof(void*)*2 + 8);
v_d_1077_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_d_1077_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1078_ = lean_box(v_onlyNonCumulative_1076_);
v___x_1079_ = lean_apply_2(v_unindented_1050_, v___x_1078_, v_d_1077_);
return v___x_1079_;
}
case 9:
{
lean_object* v_d_1080_; lean_object* v___x_1081_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_d_1080_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_d_1080_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1081_ = lean_apply_1(v_final_1051_, v_d_1080_);
return v___x_1081_;
}
case 10:
{
lean_object* v_d_1082_; lean_object* v___x_1083_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_d_1082_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_d_1082_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1083_ = lean_apply_1(v_initial_1052_, v_d_1082_);
return v___x_1083_;
}
case 11:
{
lean_object* v_d_1084_; lean_object* v___x_1085_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_d_1084_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_d_1084_);
lean_dec_ref_known(v_t_1041_, 2);
v___x_1085_ = lean_apply_1(v_free_1053_, v_d_1084_);
return v___x_1085_;
}
case 12:
{
lean_object* v_p_1086_; lean_object* v_d_1087_; lean_object* v___x_1088_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_p_1086_ = lean_ctor_get(v_t_1041_, 1);
lean_inc_ref(v_p_1086_);
v_d_1087_ = lean_ctor_get(v_t_1041_, 2);
lean_inc(v_d_1087_);
lean_dec_ref_known(v_t_1041_, 3);
v___x_1088_ = lean_apply_2(v_guarded_1054_, v_p_1086_, v_d_1087_);
return v___x_1088_;
}
case 13:
{
lean_object* v_cost_1089_; lean_object* v_d_1090_; lean_object* v___x_1091_; 
lean_dec(v_append_1057_);
lean_dec(v_either_1056_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_cost_1089_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_cost_1089_);
v_d_1090_ = lean_ctor_get(v_t_1041_, 2);
lean_inc(v_d_1090_);
lean_dec_ref_known(v_t_1041_, 3);
v___x_1091_ = lean_apply_2(v_costing_1055_, v_cost_1089_, v_d_1090_);
return v___x_1091_;
}
case 14:
{
lean_object* v_a_1092_; lean_object* v_b_1093_; lean_object* v___x_1094_; 
lean_dec(v_append_1057_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_a_1092_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_a_1092_);
v_b_1093_ = lean_ctor_get(v_t_1041_, 2);
lean_inc(v_b_1093_);
lean_dec_ref_known(v_t_1041_, 3);
v___x_1094_ = lean_apply_2(v_either_1056_, v_a_1092_, v_b_1093_);
return v___x_1094_;
}
case 15:
{
lean_object* v_a_1095_; lean_object* v_b_1096_; lean_object* v___x_1097_; 
lean_dec(v_either_1056_);
lean_dec(v_costing_1055_);
lean_dec(v_guarded_1054_);
lean_dec(v_free_1053_);
lean_dec(v_initial_1052_);
lean_dec(v_final_1051_);
lean_dec(v_unindented_1050_);
lean_dec(v_aligned_1049_);
lean_dec(v_indented_1048_);
lean_dec(v_unflattenable_1047_);
lean_dec(v_flattened_1046_);
lean_dec(v_tagged_1045_);
lean_dec(v_text_1044_);
lean_dec(v_newline_1043_);
v_a_1095_ = lean_ctor_get(v_t_1041_, 1);
lean_inc(v_a_1095_);
v_b_1096_ = lean_ctor_get(v_t_1041_, 2);
lean_inc(v_b_1096_);
lean_dec_ref_known(v_t_1041_, 3);
v___x_1097_ = lean_apply_2(v_append_1057_, v_a_1095_, v_b_1096_);
return v___x_1097_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___boxed(lean_object** _args){
lean_object* v_00_u03c4_1098_ = _args[0];
lean_object* v_motive_1099_ = _args[1];
lean_object* v_t_1100_ = _args[2];
lean_object* v_failure_1101_ = _args[3];
lean_object* v_newline_1102_ = _args[4];
lean_object* v_text_1103_ = _args[5];
lean_object* v_tagged_1104_ = _args[6];
lean_object* v_flattened_1105_ = _args[7];
lean_object* v_unflattenable_1106_ = _args[8];
lean_object* v_indented_1107_ = _args[9];
lean_object* v_aligned_1108_ = _args[10];
lean_object* v_unindented_1109_ = _args[11];
lean_object* v_final_1110_ = _args[12];
lean_object* v_initial_1111_ = _args[13];
lean_object* v_free_1112_ = _args[14];
lean_object* v_guarded_1113_ = _args[15];
lean_object* v_costing_1114_ = _args[16];
lean_object* v_either_1115_ = _args[17];
lean_object* v_append_1116_ = _args[18];
_start:
{
lean_object* v_res_1117_; 
v_res_1117_ = l_Lean_Fmt_Doc_casesOn___override(v_00_u03c4_1098_, v_motive_1099_, v_t_1100_, v_failure_1101_, v_newline_1102_, v_text_1103_, v_tagged_1104_, v_flattened_1105_, v_unflattenable_1106_, v_indented_1107_, v_aligned_1108_, v_unindented_1109_, v_final_1110_, v_initial_1111_, v_free_1112_, v_guarded_1113_, v_costing_1114_, v_either_1115_, v_append_1116_);
lean_dec(v_failure_1101_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override___redArg(){
_start:
{
lean_object* v___x_1119_; 
v___x_1119_ = lean_box(0);
return v___x_1119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override___redArg___boxed(lean_object* v___dummy_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_Lean_Fmt_Doc_failure___override___redArg();
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override(lean_object* v_00_u03c4_1122_){
_start:
{
lean_object* v___x_1123_; 
v___x_1123_ = lean_box(0);
return v___x_1123_;
}
}
static uint16_t _init_l_Lean_Fmt_Doc_newline___override___redArg___closed__1(void){
_start:
{
uint16_t v___x_1126_; uint16_t v___x_1127_; 
v___x_1126_ = l_Lean_Fmt_newlineFailureSet;
v___x_1127_ = lean_uint16_complement(v___x_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline___override___redArg(lean_object* v_f_1128_){
_start:
{
uint16_t v___x_1129_; lean_object* v___x_1130_; uint8_t v___y_1132_; uint8_t v___y_1133_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; uint8_t v___y_1142_; 
v___x_1129_ = l_Lean_Fmt_newlineFailureSet;
v___x_1130_ = ((lean_object*)(l_Lean_Fmt_Doc_newline___override___redArg___closed__0));
v___x_1138_ = lean_string_utf8_byte_size(v_f_1128_);
v___x_1139_ = lean_unsigned_to_nat(0u);
v___x_1140_ = lean_nat_dec_eq(v___x_1138_, v___x_1139_);
if (v___x_1140_ == 0)
{
uint8_t v___x_1145_; 
v___x_1145_ = 2;
v___y_1142_ = v___x_1145_;
goto v___jp_1141_;
}
else
{
uint8_t v___x_1146_; 
v___x_1146_ = 1;
v___y_1142_ = v___x_1146_;
goto v___jp_1141_;
}
v___jp_1131_:
{
uint8_t v___x_1134_; uint16_t v___x_1135_; uint8_t v___x_1136_; lean_object* v___x_1137_; 
v___x_1134_ = 1;
v___x_1135_ = lean_uint16_once(&l_Lean_Fmt_Doc_newline___override___redArg___closed__1, &l_Lean_Fmt_Doc_newline___override___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_newline___override___redArg___closed__1);
v___x_1136_ = 0;
v___x_1137_ = lean_alloc_ctor(1, 2, 8);
lean_ctor_set(v___x_1137_, 0, v___x_1130_);
lean_ctor_set(v___x_1137_, 1, v_f_1128_);
lean_ctor_set_uint16(v___x_1137_, sizeof(void*)*2, v___x_1129_);
lean_ctor_set_uint8(v___x_1137_, sizeof(void*)*2 + 4, v___y_1132_);
lean_ctor_set_uint8(v___x_1137_, sizeof(void*)*2 + 5, v___y_1133_);
lean_ctor_set_uint8(v___x_1137_, sizeof(void*)*2 + 6, v___x_1134_);
lean_ctor_set_uint16(v___x_1137_, sizeof(void*)*2 + 2, v___x_1135_);
lean_ctor_set_uint8(v___x_1137_, sizeof(void*)*2 + 7, v___x_1136_);
return v___x_1137_;
}
v___jp_1141_:
{
if (v___x_1140_ == 0)
{
uint8_t v___x_1143_; 
v___x_1143_ = 0;
v___y_1132_ = v___y_1142_;
v___y_1133_ = v___x_1143_;
goto v___jp_1131_;
}
else
{
uint8_t v___x_1144_; 
v___x_1144_ = 1;
v___y_1132_ = v___y_1142_;
v___y_1133_ = v___x_1144_;
goto v___jp_1131_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline___override(lean_object* v_00_u03c4_1147_, lean_object* v_f_1148_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = l_Lean_Fmt_Doc_newline___override___redArg(v_f_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_atomicness___override___redArg(lean_object* v_x_1150_){
_start:
{
switch(lean_obj_tag(v_x_1150_))
{
case 0:
{
uint8_t v___x_1151_; 
v___x_1151_ = 0;
return v___x_1151_;
}
case 3:
{
uint8_t v_atomicness_1152_; 
v_atomicness_1152_ = lean_ctor_get_uint8(v_x_1150_, sizeof(void*)*3 + 6);
return v_atomicness_1152_;
}
case 6:
{
uint8_t v_atomicness_1153_; 
v_atomicness_1153_ = lean_ctor_get_uint8(v_x_1150_, sizeof(void*)*3 + 6);
return v_atomicness_1153_;
}
case 12:
{
uint8_t v_atomicness_1154_; 
v_atomicness_1154_ = lean_ctor_get_uint8(v_x_1150_, sizeof(void*)*3 + 6);
return v_atomicness_1154_;
}
case 13:
{
uint8_t v_atomicness_1155_; 
v_atomicness_1155_ = lean_ctor_get_uint8(v_x_1150_, sizeof(void*)*3 + 6);
return v_atomicness_1155_;
}
case 14:
{
uint8_t v_atomicness_1156_; 
v_atomicness_1156_ = lean_ctor_get_uint8(v_x_1150_, sizeof(void*)*3 + 6);
return v_atomicness_1156_;
}
case 15:
{
uint8_t v_atomicness_1157_; 
v_atomicness_1157_ = lean_ctor_get_uint8(v_x_1150_, sizeof(void*)*3 + 6);
return v_atomicness_1157_;
}
default: 
{
uint8_t v_atomicness_1158_; 
v_atomicness_1158_ = lean_ctor_get_uint8(v_x_1150_, sizeof(void*)*2 + 6);
return v_atomicness_1158_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_atomicness___override___redArg___boxed(lean_object* v_x_1159_){
_start:
{
uint8_t v_res_1160_; lean_object* v_r_1161_; 
v_res_1160_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_x_1159_);
lean_dec(v_x_1159_);
v_r_1161_ = lean_box(v_res_1160_);
return v_r_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(lean_object* v_x_1162_){
_start:
{
if (lean_obj_tag(v_x_1162_) == 0)
{
lean_object* v___x_1163_; 
v___x_1163_ = lean_box(0);
return v___x_1163_;
}
else
{
lean_object* v_maxNewlineCount_x3f_1164_; 
v_maxNewlineCount_x3f_1164_ = lean_ctor_get(v_x_1162_, 0);
lean_inc(v_maxNewlineCount_x3f_1164_);
return v_maxNewlineCount_x3f_1164_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg___boxed(lean_object* v_x_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_x_1165_);
lean_dec(v_x_1165_);
return v_res_1166_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(lean_object* v_x_1167_){
_start:
{
switch(lean_obj_tag(v_x_1167_))
{
case 0:
{
uint8_t v___x_1168_; 
v___x_1168_ = 1;
return v___x_1168_;
}
case 3:
{
uint8_t v_alwaysNonEmptiness_1169_; 
v_alwaysNonEmptiness_1169_ = lean_ctor_get_uint8(v_x_1167_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1169_;
}
case 6:
{
uint8_t v_alwaysNonEmptiness_1170_; 
v_alwaysNonEmptiness_1170_ = lean_ctor_get_uint8(v_x_1167_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1170_;
}
case 12:
{
uint8_t v_alwaysNonEmptiness_1171_; 
v_alwaysNonEmptiness_1171_ = lean_ctor_get_uint8(v_x_1167_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1171_;
}
case 13:
{
uint8_t v_alwaysNonEmptiness_1172_; 
v_alwaysNonEmptiness_1172_ = lean_ctor_get_uint8(v_x_1167_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1172_;
}
case 14:
{
uint8_t v_alwaysNonEmptiness_1173_; 
v_alwaysNonEmptiness_1173_ = lean_ctor_get_uint8(v_x_1167_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1173_;
}
case 15:
{
uint8_t v_alwaysNonEmptiness_1174_; 
v_alwaysNonEmptiness_1174_ = lean_ctor_get_uint8(v_x_1167_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1174_;
}
default: 
{
uint8_t v_alwaysNonEmptiness_1175_; 
v_alwaysNonEmptiness_1175_ = lean_ctor_get_uint8(v_x_1167_, sizeof(void*)*2 + 5);
return v_alwaysNonEmptiness_1175_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg___boxed(lean_object* v_x_1176_){
_start:
{
uint8_t v_res_1177_; lean_object* v_r_1178_; 
v_res_1177_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_x_1176_);
lean_dec(v_x_1176_);
v_r_1178_ = lean_box(v_res_1177_);
return v_r_1178_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_neverFailsSet___override___redArg(lean_object* v_x_1179_){
_start:
{
switch(lean_obj_tag(v_x_1179_))
{
case 0:
{
uint16_t v___x_1180_; 
v___x_1180_ = 0;
return v___x_1180_;
}
case 3:
{
uint16_t v_neverFailsSet_1181_; 
v_neverFailsSet_1181_ = lean_ctor_get_uint16(v_x_1179_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1181_;
}
case 6:
{
uint16_t v_neverFailsSet_1182_; 
v_neverFailsSet_1182_ = lean_ctor_get_uint16(v_x_1179_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1182_;
}
case 12:
{
uint16_t v_neverFailsSet_1183_; 
v_neverFailsSet_1183_ = lean_ctor_get_uint16(v_x_1179_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1183_;
}
case 13:
{
uint16_t v_neverFailsSet_1184_; 
v_neverFailsSet_1184_ = lean_ctor_get_uint16(v_x_1179_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1184_;
}
case 14:
{
uint16_t v_neverFailsSet_1185_; 
v_neverFailsSet_1185_ = lean_ctor_get_uint16(v_x_1179_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1185_;
}
case 15:
{
uint16_t v_neverFailsSet_1186_; 
v_neverFailsSet_1186_ = lean_ctor_get_uint16(v_x_1179_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1186_;
}
default: 
{
uint16_t v_neverFailsSet_1187_; 
v_neverFailsSet_1187_ = lean_ctor_get_uint16(v_x_1179_, sizeof(void*)*2 + 2);
return v_neverFailsSet_1187_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFailsSet___override___redArg___boxed(lean_object* v_x_1188_){
_start:
{
uint16_t v_res_1189_; lean_object* v_r_1190_; 
v_res_1189_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_x_1188_);
lean_dec(v_x_1188_);
v_r_1190_ = lean_box(v_res_1189_);
return v_r_1190_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_containsGuarded___override___redArg(lean_object* v_x_1191_){
_start:
{
switch(lean_obj_tag(v_x_1191_))
{
case 0:
{
uint8_t v___x_1192_; 
v___x_1192_ = 0;
return v___x_1192_;
}
case 3:
{
uint8_t v_containsGuarded_1193_; 
v_containsGuarded_1193_ = lean_ctor_get_uint8(v_x_1191_, sizeof(void*)*3 + 7);
return v_containsGuarded_1193_;
}
case 6:
{
uint8_t v_containsGuarded_1194_; 
v_containsGuarded_1194_ = lean_ctor_get_uint8(v_x_1191_, sizeof(void*)*3 + 7);
return v_containsGuarded_1194_;
}
case 12:
{
uint8_t v_containsGuarded_1195_; 
v_containsGuarded_1195_ = lean_ctor_get_uint8(v_x_1191_, sizeof(void*)*3 + 7);
return v_containsGuarded_1195_;
}
case 13:
{
uint8_t v_containsGuarded_1196_; 
v_containsGuarded_1196_ = lean_ctor_get_uint8(v_x_1191_, sizeof(void*)*3 + 7);
return v_containsGuarded_1196_;
}
case 14:
{
uint8_t v_containsGuarded_1197_; 
v_containsGuarded_1197_ = lean_ctor_get_uint8(v_x_1191_, sizeof(void*)*3 + 7);
return v_containsGuarded_1197_;
}
case 15:
{
uint8_t v_containsGuarded_1198_; 
v_containsGuarded_1198_ = lean_ctor_get_uint8(v_x_1191_, sizeof(void*)*3 + 7);
return v_containsGuarded_1198_;
}
default: 
{
uint8_t v_containsGuarded_1199_; 
v_containsGuarded_1199_ = lean_ctor_get_uint8(v_x_1191_, sizeof(void*)*2 + 7);
return v_containsGuarded_1199_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_containsGuarded___override___redArg___boxed(lean_object* v_x_1200_){
_start:
{
uint8_t v_res_1201_; lean_object* v_r_1202_; 
v_res_1201_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_x_1200_);
lean_dec(v_x_1200_);
v_r_1202_ = lean_box(v_res_1201_);
return v_r_1202_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(lean_object* v_x_1203_){
_start:
{
switch(lean_obj_tag(v_x_1203_))
{
case 0:
{
uint8_t v___x_1204_; 
v___x_1204_ = 2;
return v___x_1204_;
}
case 3:
{
uint8_t v_alwaysEmptiness_1205_; 
v_alwaysEmptiness_1205_ = lean_ctor_get_uint8(v_x_1203_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1205_;
}
case 6:
{
uint8_t v_alwaysEmptiness_1206_; 
v_alwaysEmptiness_1206_ = lean_ctor_get_uint8(v_x_1203_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1206_;
}
case 12:
{
uint8_t v_alwaysEmptiness_1207_; 
v_alwaysEmptiness_1207_ = lean_ctor_get_uint8(v_x_1203_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1207_;
}
case 13:
{
uint8_t v_alwaysEmptiness_1208_; 
v_alwaysEmptiness_1208_ = lean_ctor_get_uint8(v_x_1203_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1208_;
}
case 14:
{
uint8_t v_alwaysEmptiness_1209_; 
v_alwaysEmptiness_1209_ = lean_ctor_get_uint8(v_x_1203_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1209_;
}
case 15:
{
uint8_t v_alwaysEmptiness_1210_; 
v_alwaysEmptiness_1210_ = lean_ctor_get_uint8(v_x_1203_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1210_;
}
default: 
{
uint8_t v_alwaysEmptiness_1211_; 
v_alwaysEmptiness_1211_ = lean_ctor_get_uint8(v_x_1203_, sizeof(void*)*2 + 4);
return v_alwaysEmptiness_1211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg___boxed(lean_object* v_x_1212_){
_start:
{
uint8_t v_res_1213_; lean_object* v_r_1214_; 
v_res_1213_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_x_1212_);
lean_dec(v_x_1212_);
v_r_1214_ = lean_box(v_res_1213_);
return v_r_1214_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_failureSet___override___redArg(lean_object* v_x_1215_){
_start:
{
switch(lean_obj_tag(v_x_1215_))
{
case 0:
{
uint16_t v___x_1216_; 
v___x_1216_ = 65535;
return v___x_1216_;
}
case 3:
{
uint16_t v_failureSet_1217_; 
v_failureSet_1217_ = lean_ctor_get_uint16(v_x_1215_, sizeof(void*)*3);
return v_failureSet_1217_;
}
case 6:
{
uint16_t v_failureSet_1218_; 
v_failureSet_1218_ = lean_ctor_get_uint16(v_x_1215_, sizeof(void*)*3);
return v_failureSet_1218_;
}
case 12:
{
uint16_t v_failureSet_1219_; 
v_failureSet_1219_ = lean_ctor_get_uint16(v_x_1215_, sizeof(void*)*3);
return v_failureSet_1219_;
}
case 13:
{
uint16_t v_failureSet_1220_; 
v_failureSet_1220_ = lean_ctor_get_uint16(v_x_1215_, sizeof(void*)*3);
return v_failureSet_1220_;
}
case 14:
{
uint16_t v_failureSet_1221_; 
v_failureSet_1221_ = lean_ctor_get_uint16(v_x_1215_, sizeof(void*)*3);
return v_failureSet_1221_;
}
case 15:
{
uint16_t v_failureSet_1222_; 
v_failureSet_1222_ = lean_ctor_get_uint16(v_x_1215_, sizeof(void*)*3);
return v_failureSet_1222_;
}
default: 
{
uint16_t v_failureSet_1223_; 
v_failureSet_1223_ = lean_ctor_get_uint16(v_x_1215_, sizeof(void*)*2);
return v_failureSet_1223_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failureSet___override___redArg___boxed(lean_object* v_x_1224_){
_start:
{
uint16_t v_res_1225_; lean_object* v_r_1226_; 
v_res_1225_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_x_1224_);
lean_dec(v_x_1224_);
v_r_1226_ = lean_box(v_res_1225_);
return v_r_1226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged___override___redArg(lean_object* v_id_1227_, lean_object* v_d_1228_){
_start:
{
uint16_t v___x_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; uint8_t v___x_1232_; uint8_t v___x_1233_; uint16_t v___x_1234_; uint8_t v___x_1235_; lean_object* v___x_1236_; 
v___x_1229_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1228_);
v___x_1230_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1228_);
v___x_1231_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1228_);
v___x_1232_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1228_);
v___x_1233_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1228_);
v___x_1234_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1228_);
v___x_1235_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1228_);
v___x_1236_ = lean_alloc_ctor(3, 3, 8);
lean_ctor_set(v___x_1236_, 0, v___x_1230_);
lean_ctor_set(v___x_1236_, 1, v_id_1227_);
lean_ctor_set(v___x_1236_, 2, v_d_1228_);
lean_ctor_set_uint16(v___x_1236_, sizeof(void*)*3, v___x_1229_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 4, v___x_1231_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 5, v___x_1232_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 6, v___x_1233_);
lean_ctor_set_uint16(v___x_1236_, sizeof(void*)*3 + 2, v___x_1234_);
lean_ctor_set_uint8(v___x_1236_, sizeof(void*)*3 + 7, v___x_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged___override(lean_object* v_00_u03c4_1237_, lean_object* v_id_1238_, lean_object* v_d_1239_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Lean_Fmt_Doc_tagged___override___redArg(v_id_1238_, v_d_1239_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened___override___redArg(lean_object* v_d_1243_){
_start:
{
uint16_t v___x_1244_; lean_object* v___x_1245_; uint8_t v___y_1247_; uint8_t v___y_1248_; uint8_t v___y_1249_; uint8_t v___y_1253_; uint8_t v___x_1258_; 
v___x_1244_ = 0;
v___x_1245_ = ((lean_object*)(l_Lean_Fmt_Doc_flattened___override___redArg___closed__0));
v___x_1258_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1243_);
if (v___x_1258_ == 1)
{
uint8_t v___x_1259_; 
v___x_1259_ = 0;
v___y_1253_ = v___x_1259_;
goto v___jp_1252_;
}
else
{
v___y_1253_ = v___x_1258_;
goto v___jp_1252_;
}
v___jp_1246_:
{
uint8_t v___x_1250_; lean_object* v___x_1251_; 
v___x_1250_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1243_);
v___x_1251_ = lean_alloc_ctor(4, 2, 8);
lean_ctor_set(v___x_1251_, 0, v___x_1245_);
lean_ctor_set(v___x_1251_, 1, v_d_1243_);
lean_ctor_set_uint16(v___x_1251_, sizeof(void*)*2, v___x_1244_);
lean_ctor_set_uint8(v___x_1251_, sizeof(void*)*2 + 4, v___y_1248_);
lean_ctor_set_uint8(v___x_1251_, sizeof(void*)*2 + 5, v___y_1247_);
lean_ctor_set_uint8(v___x_1251_, sizeof(void*)*2 + 6, v___y_1249_);
lean_ctor_set_uint16(v___x_1251_, sizeof(void*)*2 + 2, v___x_1244_);
lean_ctor_set_uint8(v___x_1251_, sizeof(void*)*2 + 7, v___x_1250_);
return v___x_1251_;
}
v___jp_1252_:
{
uint8_t v___x_1254_; uint8_t v___x_1255_; 
v___x_1254_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1243_);
v___x_1255_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1243_);
switch(v___x_1255_)
{
case 1:
{
uint8_t v___x_1256_; 
v___x_1256_ = 0;
v___y_1247_ = v___x_1254_;
v___y_1248_ = v___y_1253_;
v___y_1249_ = v___x_1256_;
goto v___jp_1246_;
}
case 3:
{
uint8_t v___x_1257_; 
v___x_1257_ = 2;
v___y_1247_ = v___x_1254_;
v___y_1248_ = v___y_1253_;
v___y_1249_ = v___x_1257_;
goto v___jp_1246_;
}
default: 
{
v___y_1247_ = v___x_1254_;
v___y_1248_ = v___y_1253_;
v___y_1249_ = v___x_1255_;
goto v___jp_1246_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened___override(lean_object* v_00_u03c4_1260_, lean_object* v_d_1261_){
_start:
{
lean_object* v___x_1262_; 
v___x_1262_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_d_1261_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable___override___redArg(lean_object* v_d_1263_){
_start:
{
uint16_t v___x_1264_; uint8_t v___y_1266_; lean_object* v___y_1267_; uint8_t v___y_1268_; uint8_t v___y_1269_; lean_object* v___y_1273_; uint8_t v___y_1274_; lean_object* v___y_1280_; lean_object* v___y_1284_; lean_object* v___x_1286_; 
v___x_1264_ = 0;
v___x_1286_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1263_);
if (!lean_is_scalar(v___x_1286_))
{
lean_object* v_val_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
v_val_1287_ = lean_ctor_get(v___x_1286_, 0);
lean_inc(v_val_1287_);
lean_dec_ref_known(v___x_1286_, 1);
v___x_1288_ = lean_unsigned_to_nat(1u);
v___x_1289_ = lean_nat_dec_le(v___x_1288_, v_val_1287_);
if (v___x_1289_ == 0)
{
lean_dec(v_val_1287_);
v___y_1284_ = v___x_1288_;
goto v___jp_1283_;
}
else
{
v___y_1284_ = v_val_1287_;
goto v___jp_1283_;
}
}
else
{
v___y_1280_ = v___x_1286_;
goto v___jp_1279_;
}
v___jp_1265_:
{
uint8_t v___x_1270_; lean_object* v___x_1271_; 
v___x_1270_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1263_);
v___x_1271_ = lean_alloc_ctor(5, 2, 8);
lean_ctor_set(v___x_1271_, 0, v___y_1267_);
lean_ctor_set(v___x_1271_, 1, v_d_1263_);
lean_ctor_set_uint16(v___x_1271_, sizeof(void*)*2, v___x_1264_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*2 + 4, v___y_1266_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*2 + 5, v___y_1268_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*2 + 6, v___y_1269_);
lean_ctor_set_uint16(v___x_1271_, sizeof(void*)*2 + 2, v___x_1264_);
lean_ctor_set_uint8(v___x_1271_, sizeof(void*)*2 + 7, v___x_1270_);
return v___x_1271_;
}
v___jp_1272_:
{
uint8_t v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1263_);
v___x_1276_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1263_);
switch(v___x_1276_)
{
case 1:
{
uint8_t v___x_1277_; 
v___x_1277_ = 4;
v___y_1266_ = v___y_1274_;
v___y_1267_ = v___y_1273_;
v___y_1268_ = v___x_1275_;
v___y_1269_ = v___x_1277_;
goto v___jp_1265_;
}
case 3:
{
uint8_t v___x_1278_; 
v___x_1278_ = 4;
v___y_1266_ = v___y_1274_;
v___y_1267_ = v___y_1273_;
v___y_1268_ = v___x_1275_;
v___y_1269_ = v___x_1278_;
goto v___jp_1265_;
}
default: 
{
v___y_1266_ = v___y_1274_;
v___y_1267_ = v___y_1273_;
v___y_1268_ = v___x_1275_;
v___y_1269_ = v___x_1276_;
goto v___jp_1265_;
}
}
}
v___jp_1279_:
{
uint8_t v___x_1281_; 
v___x_1281_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1263_);
if (v___x_1281_ == 1)
{
uint8_t v___x_1282_; 
v___x_1282_ = 2;
v___y_1273_ = v___y_1280_;
v___y_1274_ = v___x_1282_;
goto v___jp_1272_;
}
else
{
v___y_1273_ = v___y_1280_;
v___y_1274_ = v___x_1281_;
goto v___jp_1272_;
}
}
v___jp_1283_:
{
lean_object* v___x_1285_; 
v___x_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1285_, 0, v___y_1284_);
v___y_1280_ = v___x_1285_;
goto v___jp_1279_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable___override(lean_object* v_00_u03c4_1290_, lean_object* v_d_1291_){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = l_Lean_Fmt_Doc_unflattenable___override___redArg(v_d_1291_);
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___redArg(lean_object* v_n_1293_, uint8_t v_isCumulative_1294_, lean_object* v_d_1295_){
_start:
{
uint16_t v___x_1296_; lean_object* v___x_1297_; uint8_t v___x_1298_; uint8_t v___x_1299_; uint8_t v___x_1300_; uint16_t v___x_1301_; uint8_t v___x_1302_; lean_object* v___x_1303_; 
v___x_1296_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1295_);
v___x_1297_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1295_);
v___x_1298_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1295_);
v___x_1299_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1295_);
v___x_1300_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1295_);
v___x_1301_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1295_);
v___x_1302_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1295_);
v___x_1303_ = lean_alloc_ctor(6, 3, 9);
lean_ctor_set(v___x_1303_, 0, v___x_1297_);
lean_ctor_set(v___x_1303_, 1, v_n_1293_);
lean_ctor_set(v___x_1303_, 2, v_d_1295_);
lean_ctor_set_uint16(v___x_1303_, sizeof(void*)*3, v___x_1296_);
lean_ctor_set_uint8(v___x_1303_, sizeof(void*)*3 + 4, v___x_1298_);
lean_ctor_set_uint8(v___x_1303_, sizeof(void*)*3 + 5, v___x_1299_);
lean_ctor_set_uint8(v___x_1303_, sizeof(void*)*3 + 6, v___x_1300_);
lean_ctor_set_uint16(v___x_1303_, sizeof(void*)*3 + 2, v___x_1301_);
lean_ctor_set_uint8(v___x_1303_, sizeof(void*)*3 + 7, v___x_1302_);
lean_ctor_set_uint8(v___x_1303_, sizeof(void*)*3 + 8, v_isCumulative_1294_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___redArg___boxed(lean_object* v_n_1304_, lean_object* v_isCumulative_1305_, lean_object* v_d_1306_){
_start:
{
uint8_t v_isCumulative_boxed_1307_; lean_object* v_res_1308_; 
v_isCumulative_boxed_1307_ = lean_unbox(v_isCumulative_1305_);
v_res_1308_ = l_Lean_Fmt_Doc_indented___override___redArg(v_n_1304_, v_isCumulative_boxed_1307_, v_d_1306_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override(lean_object* v_00_u03c4_1309_, lean_object* v_n_1310_, uint8_t v_isCumulative_1311_, lean_object* v_d_1312_){
_start:
{
lean_object* v___x_1313_; 
v___x_1313_ = l_Lean_Fmt_Doc_indented___override___redArg(v_n_1310_, v_isCumulative_1311_, v_d_1312_);
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___boxed(lean_object* v_00_u03c4_1314_, lean_object* v_n_1315_, lean_object* v_isCumulative_1316_, lean_object* v_d_1317_){
_start:
{
uint8_t v_isCumulative_boxed_1318_; lean_object* v_res_1319_; 
v_isCumulative_boxed_1318_ = lean_unbox(v_isCumulative_1316_);
v_res_1319_ = l_Lean_Fmt_Doc_indented___override(v_00_u03c4_1314_, v_n_1315_, v_isCumulative_boxed_1318_, v_d_1317_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned___override___redArg(lean_object* v_d_1320_){
_start:
{
uint16_t v___x_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; uint8_t v___x_1324_; uint8_t v___x_1325_; uint16_t v___x_1326_; uint8_t v___x_1327_; lean_object* v___x_1328_; 
v___x_1321_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1320_);
v___x_1322_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1320_);
v___x_1323_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1320_);
v___x_1324_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1320_);
v___x_1325_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1320_);
v___x_1326_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1320_);
v___x_1327_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1320_);
v___x_1328_ = lean_alloc_ctor(7, 2, 8);
lean_ctor_set(v___x_1328_, 0, v___x_1322_);
lean_ctor_set(v___x_1328_, 1, v_d_1320_);
lean_ctor_set_uint16(v___x_1328_, sizeof(void*)*2, v___x_1321_);
lean_ctor_set_uint8(v___x_1328_, sizeof(void*)*2 + 4, v___x_1323_);
lean_ctor_set_uint8(v___x_1328_, sizeof(void*)*2 + 5, v___x_1324_);
lean_ctor_set_uint8(v___x_1328_, sizeof(void*)*2 + 6, v___x_1325_);
lean_ctor_set_uint16(v___x_1328_, sizeof(void*)*2 + 2, v___x_1326_);
lean_ctor_set_uint8(v___x_1328_, sizeof(void*)*2 + 7, v___x_1327_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned___override(lean_object* v_00_u03c4_1329_, lean_object* v_d_1330_){
_start:
{
lean_object* v___x_1331_; 
v___x_1331_ = l_Lean_Fmt_Doc_aligned___override___redArg(v_d_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___redArg(uint8_t v_onlyNonCumulative_1332_, lean_object* v_d_1333_){
_start:
{
uint16_t v___x_1334_; lean_object* v___x_1335_; uint8_t v___x_1336_; uint8_t v___x_1337_; uint8_t v___x_1338_; uint16_t v___x_1339_; uint8_t v___x_1340_; lean_object* v___x_1341_; 
v___x_1334_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1333_);
v___x_1335_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1333_);
v___x_1336_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1333_);
v___x_1337_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1333_);
v___x_1338_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1333_);
v___x_1339_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1333_);
v___x_1340_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1333_);
v___x_1341_ = lean_alloc_ctor(8, 2, 9);
lean_ctor_set(v___x_1341_, 0, v___x_1335_);
lean_ctor_set(v___x_1341_, 1, v_d_1333_);
lean_ctor_set_uint16(v___x_1341_, sizeof(void*)*2, v___x_1334_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*2 + 4, v___x_1336_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*2 + 5, v___x_1337_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*2 + 6, v___x_1338_);
lean_ctor_set_uint16(v___x_1341_, sizeof(void*)*2 + 2, v___x_1339_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*2 + 7, v___x_1340_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*2 + 8, v_onlyNonCumulative_1332_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___redArg___boxed(lean_object* v_onlyNonCumulative_1342_, lean_object* v_d_1343_){
_start:
{
uint8_t v_onlyNonCumulative_boxed_1344_; lean_object* v_res_1345_; 
v_onlyNonCumulative_boxed_1344_ = lean_unbox(v_onlyNonCumulative_1342_);
v_res_1345_ = l_Lean_Fmt_Doc_unindented___override___redArg(v_onlyNonCumulative_boxed_1344_, v_d_1343_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override(lean_object* v_00_u03c4_1346_, uint8_t v_onlyNonCumulative_1347_, lean_object* v_d_1348_){
_start:
{
lean_object* v___x_1349_; 
v___x_1349_ = l_Lean_Fmt_Doc_unindented___override___redArg(v_onlyNonCumulative_1347_, v_d_1348_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___boxed(lean_object* v_00_u03c4_1350_, lean_object* v_onlyNonCumulative_1351_, lean_object* v_d_1352_){
_start:
{
uint8_t v_onlyNonCumulative_boxed_1353_; lean_object* v_res_1354_; 
v_onlyNonCumulative_boxed_1353_ = lean_unbox(v_onlyNonCumulative_1351_);
v_res_1354_ = l_Lean_Fmt_Doc_unindented___override(v_00_u03c4_1350_, v_onlyNonCumulative_boxed_1353_, v_d_1352_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final___override___redArg(lean_object* v_d_1355_){
_start:
{
uint16_t v___x_1356_; uint16_t v___x_1357_; uint16_t v___x_1358_; uint16_t v___x_1359_; uint16_t v___x_1360_; uint16_t v___x_1361_; uint16_t v___x_1362_; uint16_t v___x_1363_; lean_object* v___x_1364_; uint8_t v___x_1365_; uint8_t v___x_1366_; uint8_t v___x_1367_; uint16_t v___x_1368_; uint16_t v___x_1369_; uint16_t v___x_1370_; uint16_t v___x_1371_; uint8_t v___x_1372_; lean_object* v___x_1373_; 
v___x_1356_ = 21845;
v___x_1357_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1355_);
v___x_1358_ = 1;
v___x_1359_ = lean_uint16_shift_left(v___x_1357_, v___x_1358_);
v___x_1360_ = lean_uint16_land(v___x_1359_, v___x_1357_);
v___x_1361_ = 43690;
v___x_1362_ = lean_uint16_land(v___x_1360_, v___x_1361_);
v___x_1363_ = lean_uint16_lor(v___x_1356_, v___x_1362_);
v___x_1364_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1355_);
v___x_1365_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1355_);
v___x_1366_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1355_);
v___x_1367_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1355_);
v___x_1368_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1355_);
v___x_1369_ = lean_uint16_shift_left(v___x_1368_, v___x_1358_);
v___x_1370_ = lean_uint16_lor(v___x_1369_, v___x_1368_);
v___x_1371_ = lean_uint16_land(v___x_1370_, v___x_1361_);
v___x_1372_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1355_);
v___x_1373_ = lean_alloc_ctor(9, 2, 8);
lean_ctor_set(v___x_1373_, 0, v___x_1364_);
lean_ctor_set(v___x_1373_, 1, v_d_1355_);
lean_ctor_set_uint16(v___x_1373_, sizeof(void*)*2, v___x_1363_);
lean_ctor_set_uint8(v___x_1373_, sizeof(void*)*2 + 4, v___x_1365_);
lean_ctor_set_uint8(v___x_1373_, sizeof(void*)*2 + 5, v___x_1366_);
lean_ctor_set_uint8(v___x_1373_, sizeof(void*)*2 + 6, v___x_1367_);
lean_ctor_set_uint16(v___x_1373_, sizeof(void*)*2 + 2, v___x_1371_);
lean_ctor_set_uint8(v___x_1373_, sizeof(void*)*2 + 7, v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final___override(lean_object* v_00_u03c4_1374_, lean_object* v_d_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Lean_Fmt_Doc_final___override___redArg(v_d_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial___override___redArg(lean_object* v_d_1377_){
_start:
{
uint16_t v___x_1378_; uint16_t v___x_1379_; uint16_t v___x_1380_; uint16_t v___x_1381_; uint16_t v___x_1382_; uint16_t v___x_1383_; uint16_t v___x_1384_; uint16_t v___x_1385_; lean_object* v___x_1386_; uint8_t v___x_1387_; uint8_t v___x_1388_; uint8_t v___x_1389_; uint16_t v___x_1390_; uint16_t v___x_1391_; uint16_t v___x_1392_; uint16_t v___x_1393_; uint8_t v___x_1394_; lean_object* v___x_1395_; 
v___x_1378_ = 255;
v___x_1379_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1377_);
v___x_1380_ = 8;
v___x_1381_ = lean_uint16_shift_left(v___x_1379_, v___x_1380_);
v___x_1382_ = lean_uint16_land(v___x_1381_, v___x_1379_);
v___x_1383_ = 65280;
v___x_1384_ = lean_uint16_land(v___x_1382_, v___x_1383_);
v___x_1385_ = lean_uint16_lor(v___x_1378_, v___x_1384_);
v___x_1386_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1377_);
v___x_1387_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1377_);
v___x_1388_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1377_);
v___x_1389_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1377_);
v___x_1390_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1377_);
v___x_1391_ = lean_uint16_shift_left(v___x_1390_, v___x_1380_);
v___x_1392_ = lean_uint16_lor(v___x_1391_, v___x_1390_);
v___x_1393_ = lean_uint16_land(v___x_1392_, v___x_1383_);
v___x_1394_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1377_);
v___x_1395_ = lean_alloc_ctor(10, 2, 8);
lean_ctor_set(v___x_1395_, 0, v___x_1386_);
lean_ctor_set(v___x_1395_, 1, v_d_1377_);
lean_ctor_set_uint16(v___x_1395_, sizeof(void*)*2, v___x_1385_);
lean_ctor_set_uint8(v___x_1395_, sizeof(void*)*2 + 4, v___x_1387_);
lean_ctor_set_uint8(v___x_1395_, sizeof(void*)*2 + 5, v___x_1388_);
lean_ctor_set_uint8(v___x_1395_, sizeof(void*)*2 + 6, v___x_1389_);
lean_ctor_set_uint16(v___x_1395_, sizeof(void*)*2 + 2, v___x_1393_);
lean_ctor_set_uint8(v___x_1395_, sizeof(void*)*2 + 7, v___x_1394_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial___override(lean_object* v_00_u03c4_1396_, lean_object* v_d_1397_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = l_Lean_Fmt_Doc_initial___override___redArg(v_d_1397_);
return v___x_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free___override___redArg(lean_object* v_d_1399_){
_start:
{
uint16_t v___x_1400_; lean_object* v___x_1401_; uint8_t v___x_1402_; uint8_t v___x_1403_; uint8_t v___x_1404_; uint16_t v___x_1405_; uint8_t v___x_1406_; lean_object* v___x_1407_; 
v___x_1400_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1399_);
v___x_1401_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1399_);
v___x_1402_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1399_);
v___x_1403_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1399_);
v___x_1404_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1399_);
v___x_1405_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1399_);
v___x_1406_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1399_);
v___x_1407_ = lean_alloc_ctor(11, 2, 8);
lean_ctor_set(v___x_1407_, 0, v___x_1401_);
lean_ctor_set(v___x_1407_, 1, v_d_1399_);
lean_ctor_set_uint16(v___x_1407_, sizeof(void*)*2, v___x_1400_);
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*2 + 4, v___x_1402_);
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*2 + 5, v___x_1403_);
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*2 + 6, v___x_1404_);
lean_ctor_set_uint16(v___x_1407_, sizeof(void*)*2 + 2, v___x_1405_);
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*2 + 7, v___x_1406_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free___override(lean_object* v_00_u03c4_1408_, lean_object* v_d_1409_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = l_Lean_Fmt_Doc_free___override___redArg(v_d_1409_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded___override___redArg(lean_object* v_p_1411_, lean_object* v_d_1412_){
_start:
{
uint16_t v___x_1413_; lean_object* v___x_1414_; uint8_t v___x_1415_; uint8_t v___x_1416_; uint8_t v___x_1417_; uint16_t v___x_1418_; uint8_t v___x_1419_; lean_object* v___x_1420_; 
v___x_1413_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1412_);
v___x_1414_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1412_);
v___x_1415_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1412_);
v___x_1416_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1412_);
v___x_1417_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1412_);
v___x_1418_ = 0;
v___x_1419_ = 1;
v___x_1420_ = lean_alloc_ctor(12, 3, 8);
lean_ctor_set(v___x_1420_, 0, v___x_1414_);
lean_ctor_set(v___x_1420_, 1, v_p_1411_);
lean_ctor_set(v___x_1420_, 2, v_d_1412_);
lean_ctor_set_uint16(v___x_1420_, sizeof(void*)*3, v___x_1413_);
lean_ctor_set_uint8(v___x_1420_, sizeof(void*)*3 + 4, v___x_1415_);
lean_ctor_set_uint8(v___x_1420_, sizeof(void*)*3 + 5, v___x_1416_);
lean_ctor_set_uint8(v___x_1420_, sizeof(void*)*3 + 6, v___x_1417_);
lean_ctor_set_uint16(v___x_1420_, sizeof(void*)*3 + 2, v___x_1418_);
lean_ctor_set_uint8(v___x_1420_, sizeof(void*)*3 + 7, v___x_1419_);
return v___x_1420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded___override(lean_object* v_00_u03c4_1421_, lean_object* v_p_1422_, lean_object* v_d_1423_){
_start:
{
lean_object* v___x_1424_; 
v___x_1424_ = l_Lean_Fmt_Doc_guarded___override___redArg(v_p_1422_, v_d_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing___override___redArg(lean_object* v_cost_1425_, lean_object* v_d_1426_){
_start:
{
uint16_t v___x_1427_; lean_object* v___x_1428_; uint8_t v___x_1429_; uint8_t v___x_1430_; uint8_t v___x_1431_; uint16_t v___x_1432_; uint8_t v___x_1433_; lean_object* v___x_1434_; 
v___x_1427_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1426_);
v___x_1428_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1426_);
v___x_1429_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1426_);
v___x_1430_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1426_);
v___x_1431_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1426_);
v___x_1432_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1426_);
v___x_1433_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1426_);
v___x_1434_ = lean_alloc_ctor(13, 3, 8);
lean_ctor_set(v___x_1434_, 0, v___x_1428_);
lean_ctor_set(v___x_1434_, 1, v_cost_1425_);
lean_ctor_set(v___x_1434_, 2, v_d_1426_);
lean_ctor_set_uint16(v___x_1434_, sizeof(void*)*3, v___x_1427_);
lean_ctor_set_uint8(v___x_1434_, sizeof(void*)*3 + 4, v___x_1429_);
lean_ctor_set_uint8(v___x_1434_, sizeof(void*)*3 + 5, v___x_1430_);
lean_ctor_set_uint8(v___x_1434_, sizeof(void*)*3 + 6, v___x_1431_);
lean_ctor_set_uint16(v___x_1434_, sizeof(void*)*3 + 2, v___x_1432_);
lean_ctor_set_uint8(v___x_1434_, sizeof(void*)*3 + 7, v___x_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing___override(lean_object* v_00_u03c4_1435_, lean_object* v_cost_1436_, lean_object* v_d_1437_){
_start:
{
lean_object* v___x_1438_; 
v___x_1438_ = l_Lean_Fmt_Doc_costing___override___redArg(v_cost_1436_, v_d_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg___lam__0(lean_object* v_x1_1439_, lean_object* v_x2_1440_){
_start:
{
uint8_t v___x_1441_; 
v___x_1441_ = lean_nat_dec_le(v_x1_1439_, v_x2_1440_);
if (v___x_1441_ == 0)
{
lean_inc(v_x1_1439_);
return v_x1_1439_;
}
else
{
lean_inc(v_x2_1440_);
return v_x2_1440_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg___lam__0___boxed(lean_object* v_x1_1442_, lean_object* v_x2_1443_){
_start:
{
lean_object* v_res_1444_; 
v_res_1444_ = l_Lean_Fmt_Doc_either___override___redArg___lam__0(v_x1_1442_, v_x2_1443_);
lean_dec(v_x2_1443_);
lean_dec(v_x1_1442_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg(lean_object* v_a_1446_, lean_object* v_b_1447_){
_start:
{
lean_object* v___f_1448_; uint16_t v___x_1449_; uint16_t v___x_1450_; uint16_t v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; uint8_t v___x_1455_; uint8_t v___x_1456_; uint8_t v___x_1457_; uint8_t v___x_1458_; uint8_t v___x_1459_; uint8_t v___x_1460_; uint8_t v___x_1461_; uint16_t v___x_1462_; uint16_t v___x_1463_; uint16_t v___x_1464_; uint8_t v___x_1465_; 
v___f_1448_ = ((lean_object*)(l_Lean_Fmt_Doc_either___override___redArg___closed__0));
v___x_1449_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_a_1446_);
v___x_1450_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_1447_);
v___x_1451_ = lean_uint16_land(v___x_1449_, v___x_1450_);
v___x_1452_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_a_1446_);
v___x_1453_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_b_1447_);
v___x_1454_ = l_Option_merge___redArg(v___f_1448_, v___x_1452_, v___x_1453_);
v___x_1455_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_a_1446_);
v___x_1456_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_b_1447_);
v___x_1457_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max(v___x_1455_, v___x_1456_);
v___x_1458_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_a_1446_);
v___x_1459_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_b_1447_);
v___x_1460_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(v___x_1458_, v___x_1459_);
v___x_1461_ = 4;
v___x_1462_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_a_1446_);
v___x_1463_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_1447_);
v___x_1464_ = lean_uint16_lor(v___x_1462_, v___x_1463_);
v___x_1465_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_a_1446_);
if (v___x_1465_ == 0)
{
uint8_t v___x_1466_; lean_object* v___x_1467_; 
v___x_1466_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_b_1447_);
v___x_1467_ = lean_alloc_ctor(14, 3, 8);
lean_ctor_set(v___x_1467_, 0, v___x_1454_);
lean_ctor_set(v___x_1467_, 1, v_a_1446_);
lean_ctor_set(v___x_1467_, 2, v_b_1447_);
lean_ctor_set_uint16(v___x_1467_, sizeof(void*)*3, v___x_1451_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 4, v___x_1457_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 5, v___x_1460_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 6, v___x_1461_);
lean_ctor_set_uint16(v___x_1467_, sizeof(void*)*3 + 2, v___x_1464_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*3 + 7, v___x_1466_);
return v___x_1467_;
}
else
{
lean_object* v___x_1468_; 
v___x_1468_ = lean_alloc_ctor(14, 3, 8);
lean_ctor_set(v___x_1468_, 0, v___x_1454_);
lean_ctor_set(v___x_1468_, 1, v_a_1446_);
lean_ctor_set(v___x_1468_, 2, v_b_1447_);
lean_ctor_set_uint16(v___x_1468_, sizeof(void*)*3, v___x_1451_);
lean_ctor_set_uint8(v___x_1468_, sizeof(void*)*3 + 4, v___x_1457_);
lean_ctor_set_uint8(v___x_1468_, sizeof(void*)*3 + 5, v___x_1460_);
lean_ctor_set_uint8(v___x_1468_, sizeof(void*)*3 + 6, v___x_1461_);
lean_ctor_set_uint16(v___x_1468_, sizeof(void*)*3 + 2, v___x_1464_);
lean_ctor_set_uint8(v___x_1468_, sizeof(void*)*3 + 7, v___x_1465_);
return v___x_1468_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override(lean_object* v_00_u03c4_1469_, lean_object* v_a_1470_, lean_object* v_b_1471_){
_start:
{
lean_object* v___x_1472_; 
v___x_1472_ = l_Lean_Fmt_Doc_either___override___redArg(v_a_1470_, v_b_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_failureSet___override(lean_object* v_00_u03c4_1473_, lean_object* v_x_1474_){
_start:
{
uint16_t v___x_1475_; 
v___x_1475_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_x_1474_);
return v___x_1475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failureSet___override___boxed(lean_object* v_00_u03c4_1476_, lean_object* v_x_1477_){
_start:
{
uint16_t v_res_1478_; lean_object* v_r_1479_; 
v_res_1478_ = l_Lean_Fmt_Doc_failureSet___override(v_00_u03c4_1476_, v_x_1477_);
lean_dec(v_x_1477_);
v_r_1479_ = lean_box(v_res_1478_);
return v_r_1479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override(lean_object* v_00_u03c4_1480_, lean_object* v_x_1481_){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_x_1481_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___boxed(lean_object* v_00_u03c4_1483_, lean_object* v_x_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override(v_00_u03c4_1483_, v_x_1484_);
lean_dec(v_x_1484_);
return v_res_1485_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysEmptiness___override(lean_object* v_00_u03c4_1486_, lean_object* v_x_1487_){
_start:
{
uint8_t v___x_1488_; 
v___x_1488_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_x_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysEmptiness___override___boxed(lean_object* v_00_u03c4_1489_, lean_object* v_x_1490_){
_start:
{
uint8_t v_res_1491_; lean_object* v_r_1492_; 
v_res_1491_ = l_Lean_Fmt_Doc_alwaysEmptiness___override(v_00_u03c4_1489_, v_x_1490_);
lean_dec(v_x_1490_);
v_r_1492_ = lean_box(v_res_1491_);
return v_r_1492_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysNonEmptiness___override(lean_object* v_00_u03c4_1493_, lean_object* v_x_1494_){
_start:
{
uint8_t v___x_1495_; 
v___x_1495_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_x_1494_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysNonEmptiness___override___boxed(lean_object* v_00_u03c4_1496_, lean_object* v_x_1497_){
_start:
{
uint8_t v_res_1498_; lean_object* v_r_1499_; 
v_res_1498_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override(v_00_u03c4_1496_, v_x_1497_);
lean_dec(v_x_1497_);
v_r_1499_ = lean_box(v_res_1498_);
return v_r_1499_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_atomicness___override(lean_object* v_00_u03c4_1500_, lean_object* v_x_1501_){
_start:
{
uint8_t v___x_1502_; 
v___x_1502_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_x_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_atomicness___override___boxed(lean_object* v_00_u03c4_1503_, lean_object* v_x_1504_){
_start:
{
uint8_t v_res_1505_; lean_object* v_r_1506_; 
v_res_1505_ = l_Lean_Fmt_Doc_atomicness___override(v_00_u03c4_1503_, v_x_1504_);
lean_dec(v_x_1504_);
v_r_1506_ = lean_box(v_res_1505_);
return v_r_1506_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_neverFailsSet___override(lean_object* v_00_u03c4_1507_, lean_object* v_x_1508_){
_start:
{
uint16_t v___x_1509_; 
v___x_1509_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_x_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFailsSet___override___boxed(lean_object* v_00_u03c4_1510_, lean_object* v_x_1511_){
_start:
{
uint16_t v_res_1512_; lean_object* v_r_1513_; 
v_res_1512_ = l_Lean_Fmt_Doc_neverFailsSet___override(v_00_u03c4_1510_, v_x_1511_);
lean_dec(v_x_1511_);
v_r_1513_ = lean_box(v_res_1512_);
return v_r_1513_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_containsGuarded___override(lean_object* v_00_u03c4_1514_, lean_object* v_x_1515_){
_start:
{
uint8_t v___x_1516_; 
v___x_1516_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_x_1515_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_containsGuarded___override___boxed(lean_object* v_00_u03c4_1517_, lean_object* v_x_1518_){
_start:
{
uint8_t v_res_1519_; lean_object* v_r_1520_; 
v_res_1519_ = l_Lean_Fmt_Doc_containsGuarded___override(v_00_u03c4_1517_, v_x_1518_);
lean_dec(v_x_1518_);
v_r_1520_ = lean_box(v_res_1519_);
return v_r_1520_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(lean_object* v___x_1521_, lean_object* v_s_1522_, lean_object* v_a_1523_, lean_object* v_b_1524_){
_start:
{
uint8_t v_decide_1525_; 
v_decide_1525_ = lean_nat_dec_eq(v_a_1523_, v___x_1521_);
if (v_decide_1525_ == 0)
{
uint32_t v___x_1526_; lean_object* v___x_1527_; uint32_t v___x_1528_; uint8_t v___x_1529_; 
v___x_1526_ = lean_string_utf8_get_fast(v_s_1522_, v_a_1523_);
v___x_1527_ = lean_string_utf8_next_fast(v_s_1522_, v_a_1523_);
lean_dec(v_a_1523_);
v___x_1528_ = 10;
v___x_1529_ = lean_uint32_dec_eq(v___x_1526_, v___x_1528_);
if (v___x_1529_ == 0)
{
v_a_1523_ = v___x_1527_;
goto _start;
}
else
{
lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1531_ = lean_unsigned_to_nat(1u);
v___x_1532_ = lean_nat_add(v_b_1524_, v___x_1531_);
lean_dec(v_b_1524_);
v_a_1523_ = v___x_1527_;
v_b_1524_ = v___x_1532_;
goto _start;
}
}
else
{
lean_dec(v_a_1523_);
return v_b_1524_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg___boxed(lean_object* v___x_1534_, lean_object* v_s_1535_, lean_object* v_a_1536_, lean_object* v_b_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_1534_, v_s_1535_, v_a_1536_, v_b_1537_);
lean_dec_ref(v_s_1535_);
lean_dec(v___x_1534_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text___override___redArg(lean_object* v_s_1539_){
_start:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; uint8_t v___x_1542_; uint16_t v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; uint8_t v___y_1547_; uint8_t v___y_1548_; uint8_t v___y_1554_; 
v___x_1540_ = lean_string_utf8_byte_size(v_s_1539_);
v___x_1541_ = lean_unsigned_to_nat(0u);
v___x_1542_ = lean_nat_dec_eq(v___x_1540_, v___x_1541_);
v___x_1543_ = l_Lean_Fmt_textFailureSet(v___x_1542_);
v___x_1544_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_1540_, v_s_1539_, v___x_1541_, v___x_1541_);
v___x_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1544_);
if (v___x_1542_ == 0)
{
uint8_t v___x_1557_; 
v___x_1557_ = 2;
v___y_1554_ = v___x_1557_;
goto v___jp_1553_;
}
else
{
uint8_t v___x_1558_; 
v___x_1558_ = 0;
v___y_1554_ = v___x_1558_;
goto v___jp_1553_;
}
v___jp_1546_:
{
uint8_t v___x_1549_; uint16_t v___x_1550_; uint8_t v___x_1551_; lean_object* v___x_1552_; 
v___x_1549_ = 0;
v___x_1550_ = lean_uint16_complement(v___x_1543_);
v___x_1551_ = 0;
v___x_1552_ = lean_alloc_ctor(2, 2, 8);
lean_ctor_set(v___x_1552_, 0, v___x_1545_);
lean_ctor_set(v___x_1552_, 1, v_s_1539_);
lean_ctor_set_uint16(v___x_1552_, sizeof(void*)*2, v___x_1543_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*2 + 4, v___y_1547_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*2 + 5, v___y_1548_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*2 + 6, v___x_1549_);
lean_ctor_set_uint16(v___x_1552_, sizeof(void*)*2 + 2, v___x_1550_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*2 + 7, v___x_1551_);
return v___x_1552_;
}
v___jp_1553_:
{
if (v___x_1542_ == 0)
{
uint8_t v___x_1555_; 
v___x_1555_ = 0;
v___y_1547_ = v___y_1554_;
v___y_1548_ = v___x_1555_;
goto v___jp_1546_;
}
else
{
uint8_t v___x_1556_; 
v___x_1556_ = 1;
v___y_1547_ = v___y_1554_;
v___y_1548_ = v___x_1556_;
goto v___jp_1546_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text___override(lean_object* v_00_u03c4_1559_, lean_object* v_s_1560_){
_start:
{
lean_object* v___x_1561_; 
v___x_1561_ = l_Lean_Fmt_Doc_text___override___redArg(v_s_1560_);
return v___x_1561_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(uint8_t v_s_1562_, uint16_t v___x_1563_, uint8_t v___y_1564_, lean_object* v_b_1565_, uint8_t v_isMidFull_1566_, uint8_t v_isMidInitial_1567_){
_start:
{
uint8_t v___x_1568_; uint8_t v___x_1569_; uint8_t v___x_1570_; uint8_t v___x_1571_; uint8_t v___x_1572_; uint8_t v___x_1573_; uint8_t v___x_1574_; uint8_t v___x_1575_; uint8_t v___x_1576_; uint8_t v___x_1577_; uint16_t v___x_1578_; uint16_t v___x_1579_; uint16_t v___x_1580_; uint16_t v___x_1581_; uint16_t v___x_1582_; uint8_t v___x_1583_; 
v___x_1568_ = 254;
v___x_1569_ = lean_uint8_land(v_s_1562_, v___x_1568_);
v___x_1570_ = lean_bool_to_uint8(v_isMidFull_1566_);
v___x_1571_ = lean_uint8_lor(v___x_1569_, v___x_1570_);
v___x_1572_ = 251;
v___x_1573_ = lean_uint8_land(v___x_1571_, v___x_1572_);
v___x_1574_ = lean_bool_to_uint8(v_isMidInitial_1567_);
v___x_1575_ = 2;
v___x_1576_ = lean_uint8_shift_left(v___x_1574_, v___x_1575_);
v___x_1577_ = lean_uint8_lor(v___x_1573_, v___x_1576_);
v___x_1578_ = lean_uint8_to_uint16(v___x_1577_);
v___x_1579_ = lean_uint16_shift_right(v___x_1563_, v___x_1578_);
v___x_1580_ = 1;
v___x_1581_ = lean_uint16_land(v___x_1579_, v___x_1580_);
v___x_1582_ = 0;
v___x_1583_ = lean_uint16_dec_eq(v___x_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
return v___y_1564_;
}
else
{
uint8_t v___x_1584_; uint8_t v___x_1585_; uint8_t v___x_1586_; uint8_t v___x_1587_; uint8_t v___x_1588_; uint8_t v___x_1589_; uint8_t v___x_1590_; uint8_t v___x_1591_; uint8_t v___x_1592_; uint8_t v___x_1593_; uint16_t v___x_1594_; uint16_t v___x_1595_; uint16_t v___x_1596_; uint16_t v___x_1597_; uint8_t v___x_1598_; 
v___x_1584_ = 253;
v___x_1585_ = lean_uint8_land(v_s_1562_, v___x_1584_);
v___x_1586_ = 1;
v___x_1587_ = lean_uint8_shift_left(v___x_1570_, v___x_1586_);
v___x_1588_ = lean_uint8_lor(v___x_1585_, v___x_1587_);
v___x_1589_ = 247;
v___x_1590_ = lean_uint8_land(v___x_1588_, v___x_1589_);
v___x_1591_ = 3;
v___x_1592_ = lean_uint8_shift_left(v___x_1574_, v___x_1591_);
v___x_1593_ = lean_uint8_lor(v___x_1590_, v___x_1592_);
v___x_1594_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_1565_);
v___x_1595_ = lean_uint8_to_uint16(v___x_1593_);
v___x_1596_ = lean_uint16_shift_right(v___x_1594_, v___x_1595_);
v___x_1597_ = lean_uint16_land(v___x_1596_, v___x_1580_);
v___x_1598_ = lean_uint16_dec_eq(v___x_1597_, v___x_1582_);
if (v___x_1598_ == 0)
{
return v___y_1564_;
}
else
{
return v___x_1598_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0___boxed(lean_object* v_s_1599_, lean_object* v___x_1600_, lean_object* v___y_1601_, lean_object* v_b_1602_, lean_object* v_isMidFull_1603_, lean_object* v_isMidInitial_1604_){
_start:
{
uint8_t v_s_boxed_1605_; uint16_t v___x_2660__boxed_1606_; uint8_t v___y_2661__boxed_1607_; uint8_t v_isMidFull_boxed_1608_; uint8_t v_isMidInitial_boxed_1609_; uint8_t v_res_1610_; lean_object* v_r_1611_; 
v_s_boxed_1605_ = lean_unbox(v_s_1599_);
v___x_2660__boxed_1606_ = lean_unbox(v___x_1600_);
v___y_2661__boxed_1607_ = lean_unbox(v___y_1601_);
v_isMidFull_boxed_1608_ = lean_unbox(v_isMidFull_1603_);
v_isMidInitial_boxed_1609_ = lean_unbox(v_isMidInitial_1604_);
v_res_1610_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_boxed_1605_, v___x_2660__boxed_1606_, v___y_2661__boxed_1607_, v_b_1602_, v_isMidFull_boxed_1608_, v_isMidInitial_boxed_1609_);
lean_dec(v_b_1602_);
v_r_1611_ = lean_box(v_res_1610_);
return v_r_1611_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(uint16_t v___x_1612_, uint8_t v___y_1613_, lean_object* v_b_1614_, lean_object* v_x_1615_, uint16_t v_x_1616_){
_start:
{
lean_object* v_zero_1617_; uint8_t v_isZero_1618_; 
v_zero_1617_ = lean_unsigned_to_nat(0u);
v_isZero_1618_ = lean_nat_dec_eq(v_x_1615_, v_zero_1617_);
if (v_isZero_1618_ == 1)
{
lean_dec(v_x_1615_);
return v_x_1616_;
}
else
{
lean_object* v_one_1619_; lean_object* v_n_1620_; uint8_t v_s_1627_; uint8_t v___x_1628_; 
v_one_1619_ = lean_unsigned_to_nat(1u);
v_n_1620_ = lean_nat_sub(v_x_1615_, v_one_1619_);
lean_dec(v_x_1615_);
v_s_1627_ = lean_uint8_of_nat(v_n_1620_);
v___x_1628_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_1627_, v___x_1612_, v___y_1613_, v_b_1614_, v_isZero_1618_, v_isZero_1618_);
if (v___x_1628_ == 0)
{
uint8_t v___x_1629_; uint8_t v___x_1630_; 
v___x_1629_ = 1;
v___x_1630_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_1627_, v___x_1612_, v___y_1613_, v_b_1614_, v___x_1628_, v___x_1629_);
if (v___x_1630_ == 0)
{
uint8_t v___x_1631_; 
v___x_1631_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_1627_, v___x_1612_, v___y_1613_, v_b_1614_, v___x_1629_, v___x_1630_);
if (v___x_1631_ == 0)
{
uint8_t v___x_1632_; 
v___x_1632_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_1627_, v___x_1612_, v___y_1613_, v_b_1614_, v___x_1629_, v___x_1629_);
if (v___x_1632_ == 0)
{
v_x_1615_ = v_n_1620_;
goto _start;
}
else
{
goto v___jp_1621_;
}
}
else
{
goto v___jp_1621_;
}
}
else
{
goto v___jp_1621_;
}
}
else
{
goto v___jp_1621_;
}
v___jp_1621_:
{
uint16_t v___x_1622_; uint16_t v___x_1623_; uint16_t v___x_1624_; uint16_t v___x_1625_; 
v___x_1622_ = 1;
v___x_1623_ = lean_uint16_of_nat(v_n_1620_);
v___x_1624_ = lean_uint16_shift_left(v___x_1622_, v___x_1623_);
v___x_1625_ = lean_uint16_lor(v_x_1616_, v___x_1624_);
v_x_1615_ = v_n_1620_;
v_x_1616_ = v___x_1625_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___boxed(lean_object* v___x_1634_, lean_object* v___y_1635_, lean_object* v_b_1636_, lean_object* v_x_1637_, lean_object* v_x_1638_){
_start:
{
uint16_t v___x_2728__boxed_1639_; uint8_t v___y_2729__boxed_1640_; uint16_t v_x_2731__boxed_1641_; uint16_t v_res_1642_; lean_object* v_r_1643_; 
v___x_2728__boxed_1639_ = lean_unbox(v___x_1634_);
v___y_2729__boxed_1640_ = lean_unbox(v___y_1635_);
v_x_2731__boxed_1641_ = lean_unbox(v_x_1638_);
v_res_1642_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_2728__boxed_1639_, v___y_2729__boxed_1640_, v_b_1636_, v_x_1637_, v_x_2731__boxed_1641_);
lean_dec(v_b_1636_);
v_r_1643_ = lean_box(v_res_1642_);
return v_r_1643_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(uint16_t v___x_1644_, uint8_t v___y_1645_, lean_object* v_b_1646_){
_start:
{
lean_object* v___x_1647_; uint16_t v___x_1648_; uint16_t v___x_1649_; 
v___x_1647_ = lean_unsigned_to_nat(16u);
v___x_1648_ = 0;
v___x_1649_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_1644_, v___y_1645_, v_b_1646_, v___x_1647_, v___x_1648_);
return v___x_1649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg___boxed(lean_object* v___x_1650_, lean_object* v___y_1651_, lean_object* v_b_1652_){
_start:
{
uint16_t v___x_2766__boxed_1653_; uint8_t v___y_2767__boxed_1654_; uint16_t v_res_1655_; lean_object* v_r_1656_; 
v___x_2766__boxed_1653_ = lean_unbox(v___x_1650_);
v___y_2767__boxed_1654_ = lean_unbox(v___y_1651_);
v_res_1655_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_2766__boxed_1653_, v___y_2767__boxed_1654_, v_b_1652_);
lean_dec(v_b_1652_);
v_r_1656_ = lean_box(v_res_1655_);
return v_r_1656_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(uint8_t v_s_1657_, uint16_t v___x_1658_, lean_object* v_b_1659_, uint8_t v___y_1660_, uint8_t v_isMidFull_1661_, uint8_t v_isMidInitial_1662_){
_start:
{
uint8_t v___x_1663_; uint8_t v___x_1664_; uint8_t v___x_1665_; uint8_t v___x_1666_; uint8_t v___x_1667_; uint8_t v___x_1668_; uint8_t v___x_1669_; uint8_t v___x_1670_; uint8_t v___x_1671_; uint8_t v___x_1672_; uint16_t v___x_1673_; uint16_t v___x_1674_; uint16_t v___x_1675_; uint16_t v___x_1676_; uint16_t v___x_1677_; uint8_t v___x_1678_; 
v___x_1663_ = 254;
v___x_1664_ = lean_uint8_land(v_s_1657_, v___x_1663_);
v___x_1665_ = lean_bool_to_uint8(v_isMidFull_1661_);
v___x_1666_ = lean_uint8_lor(v___x_1664_, v___x_1665_);
v___x_1667_ = 251;
v___x_1668_ = lean_uint8_land(v___x_1666_, v___x_1667_);
v___x_1669_ = lean_bool_to_uint8(v_isMidInitial_1662_);
v___x_1670_ = 2;
v___x_1671_ = lean_uint8_shift_left(v___x_1669_, v___x_1670_);
v___x_1672_ = lean_uint8_lor(v___x_1668_, v___x_1671_);
v___x_1673_ = lean_uint8_to_uint16(v___x_1672_);
v___x_1674_ = lean_uint16_shift_right(v___x_1658_, v___x_1673_);
v___x_1675_ = 1;
v___x_1676_ = lean_uint16_land(v___x_1674_, v___x_1675_);
v___x_1677_ = 0;
v___x_1678_ = lean_uint16_dec_eq(v___x_1676_, v___x_1677_);
if (v___x_1678_ == 0)
{
uint8_t v___x_1679_; uint8_t v___x_1680_; uint8_t v___x_1681_; uint8_t v___x_1682_; uint8_t v___x_1683_; uint8_t v___x_1684_; uint8_t v___x_1685_; uint8_t v___x_1686_; uint8_t v___x_1687_; uint8_t v___x_1688_; uint16_t v___x_1689_; uint16_t v___x_1690_; uint16_t v___x_1691_; uint16_t v___x_1692_; uint8_t v___x_1693_; 
v___x_1679_ = 253;
v___x_1680_ = lean_uint8_land(v_s_1657_, v___x_1679_);
v___x_1681_ = 1;
v___x_1682_ = lean_uint8_shift_left(v___x_1665_, v___x_1681_);
v___x_1683_ = lean_uint8_lor(v___x_1680_, v___x_1682_);
v___x_1684_ = 247;
v___x_1685_ = lean_uint8_land(v___x_1683_, v___x_1684_);
v___x_1686_ = 3;
v___x_1687_ = lean_uint8_shift_left(v___x_1669_, v___x_1686_);
v___x_1688_ = lean_uint8_lor(v___x_1685_, v___x_1687_);
v___x_1689_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_1659_);
v___x_1690_ = lean_uint8_to_uint16(v___x_1688_);
v___x_1691_ = lean_uint16_shift_right(v___x_1689_, v___x_1690_);
v___x_1692_ = lean_uint16_land(v___x_1691_, v___x_1675_);
v___x_1693_ = lean_uint16_dec_eq(v___x_1692_, v___x_1677_);
if (v___x_1693_ == 0)
{
uint8_t v___x_1694_; 
v___x_1694_ = 1;
return v___x_1694_;
}
else
{
return v___y_1660_;
}
}
else
{
return v___y_1660_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0___boxed(lean_object* v_s_1695_, lean_object* v___x_1696_, lean_object* v_b_1697_, lean_object* v___y_1698_, lean_object* v_isMidFull_1699_, lean_object* v_isMidInitial_1700_){
_start:
{
uint8_t v_s_boxed_1701_; uint16_t v___x_2778__boxed_1702_; uint8_t v___y_2779__boxed_1703_; uint8_t v_isMidFull_boxed_1704_; uint8_t v_isMidInitial_boxed_1705_; uint8_t v_res_1706_; lean_object* v_r_1707_; 
v_s_boxed_1701_ = lean_unbox(v_s_1695_);
v___x_2778__boxed_1702_ = lean_unbox(v___x_1696_);
v___y_2779__boxed_1703_ = lean_unbox(v___y_1698_);
v_isMidFull_boxed_1704_ = lean_unbox(v_isMidFull_1699_);
v_isMidInitial_boxed_1705_ = lean_unbox(v_isMidInitial_1700_);
v_res_1706_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_boxed_1701_, v___x_2778__boxed_1702_, v_b_1697_, v___y_2779__boxed_1703_, v_isMidFull_boxed_1704_, v_isMidInitial_boxed_1705_);
lean_dec(v_b_1697_);
v_r_1707_ = lean_box(v_res_1706_);
return v_r_1707_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(uint16_t v___x_1708_, lean_object* v_b_1709_, uint8_t v___y_1710_, lean_object* v_x_1711_, uint16_t v_x_1712_){
_start:
{
lean_object* v_zero_1713_; uint8_t v_isZero_1714_; 
v_zero_1713_ = lean_unsigned_to_nat(0u);
v_isZero_1714_ = lean_nat_dec_eq(v_x_1711_, v_zero_1713_);
if (v_isZero_1714_ == 1)
{
lean_dec(v_x_1711_);
return v_x_1712_;
}
else
{
lean_object* v_one_1715_; lean_object* v_n_1716_; uint8_t v_s_1723_; uint8_t v___x_1724_; 
v_one_1715_ = lean_unsigned_to_nat(1u);
v_n_1716_ = lean_nat_sub(v_x_1711_, v_one_1715_);
lean_dec(v_x_1711_);
v_s_1723_ = lean_uint8_of_nat(v_n_1716_);
v___x_1724_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_1723_, v___x_1708_, v_b_1709_, v___y_1710_, v_isZero_1714_, v_isZero_1714_);
if (v___x_1724_ == 0)
{
uint8_t v___x_1725_; uint8_t v___x_1726_; 
v___x_1725_ = 1;
v___x_1726_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_1723_, v___x_1708_, v_b_1709_, v___y_1710_, v___x_1724_, v___x_1725_);
if (v___x_1726_ == 0)
{
uint8_t v___x_1727_; 
v___x_1727_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_1723_, v___x_1708_, v_b_1709_, v___y_1710_, v___x_1725_, v___x_1726_);
if (v___x_1727_ == 0)
{
uint8_t v___x_1728_; 
v___x_1728_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_1723_, v___x_1708_, v_b_1709_, v___y_1710_, v___x_1725_, v___x_1725_);
if (v___x_1728_ == 0)
{
v_x_1711_ = v_n_1716_;
goto _start;
}
else
{
goto v___jp_1717_;
}
}
else
{
goto v___jp_1717_;
}
}
else
{
goto v___jp_1717_;
}
}
else
{
goto v___jp_1717_;
}
v___jp_1717_:
{
uint16_t v___x_1718_; uint16_t v___x_1719_; uint16_t v___x_1720_; uint16_t v___x_1721_; 
v___x_1718_ = 1;
v___x_1719_ = lean_uint16_of_nat(v_n_1716_);
v___x_1720_ = lean_uint16_shift_left(v___x_1718_, v___x_1719_);
v___x_1721_ = lean_uint16_lor(v_x_1712_, v___x_1720_);
v_x_1711_ = v_n_1716_;
v_x_1712_ = v___x_1721_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___boxed(lean_object* v___x_1730_, lean_object* v_b_1731_, lean_object* v___y_1732_, lean_object* v_x_1733_, lean_object* v_x_1734_){
_start:
{
uint16_t v___x_2848__boxed_1735_; uint8_t v___y_2849__boxed_1736_; uint16_t v_x_2851__boxed_1737_; uint16_t v_res_1738_; lean_object* v_r_1739_; 
v___x_2848__boxed_1735_ = lean_unbox(v___x_1730_);
v___y_2849__boxed_1736_ = lean_unbox(v___y_1732_);
v_x_2851__boxed_1737_ = lean_unbox(v_x_1734_);
v_res_1738_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_2848__boxed_1735_, v_b_1731_, v___y_2849__boxed_1736_, v_x_1733_, v_x_2851__boxed_1737_);
lean_dec(v_b_1731_);
v_r_1739_ = lean_box(v_res_1738_);
return v_r_1739_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(uint16_t v___x_1740_, lean_object* v_b_1741_, uint8_t v___y_1742_){
_start:
{
lean_object* v___x_1743_; uint16_t v___x_1744_; uint16_t v___x_1745_; 
v___x_1743_ = lean_unsigned_to_nat(16u);
v___x_1744_ = 0;
v___x_1745_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_1740_, v_b_1741_, v___y_1742_, v___x_1743_, v___x_1744_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg___boxed(lean_object* v___x_1746_, lean_object* v_b_1747_, lean_object* v___y_1748_){
_start:
{
uint16_t v___x_2886__boxed_1749_; uint8_t v___y_2887__boxed_1750_; uint16_t v_res_1751_; lean_object* v_r_1752_; 
v___x_2886__boxed_1749_ = lean_unbox(v___x_1746_);
v___y_2887__boxed_1750_ = lean_unbox(v___y_1748_);
v_res_1751_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_2886__boxed_1749_, v_b_1747_, v___y_2887__boxed_1750_);
lean_dec(v_b_1747_);
v_r_1752_ = lean_box(v_res_1751_);
return v_r_1752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append___override___redArg(lean_object* v_a_1753_, lean_object* v_b_1754_){
_start:
{
uint8_t v___y_1756_; uint8_t v___y_1757_; uint8_t v___y_1758_; lean_object* v___y_1759_; uint16_t v___y_1760_; uint16_t v___y_1761_; uint8_t v___y_1767_; uint8_t v___y_1768_; lean_object* v___y_1769_; uint16_t v___y_1770_; uint8_t v___y_1771_; lean_object* v___f_1778_; uint16_t v___y_1780_; uint16_t v___x_1797_; uint16_t v___x_1798_; uint8_t v___x_1799_; 
v___f_1778_ = ((lean_object*)(l_Lean_Fmt_instHAddTagIdNat___closed__0));
v___x_1797_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_a_1753_);
v___x_1798_ = 65535;
v___x_1799_ = lean_uint16_dec_eq(v___x_1797_, v___x_1798_);
if (v___x_1799_ == 0)
{
uint16_t v___x_1800_; uint8_t v___x_1801_; 
v___x_1800_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_1754_);
v___x_1801_ = lean_uint16_dec_eq(v___x_1800_, v___x_1798_);
if (v___x_1801_ == 0)
{
uint16_t v___x_1802_; uint16_t v___x_1803_; 
v___x_1802_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_1797_, v___x_1801_, v_b_1754_);
v___x_1803_ = lean_uint16_complement(v___x_1802_);
v___y_1780_ = v___x_1803_;
goto v___jp_1779_;
}
else
{
v___y_1780_ = v___x_1798_;
goto v___jp_1779_;
}
}
else
{
v___y_1780_ = v___x_1798_;
goto v___jp_1779_;
}
v___jp_1755_:
{
uint8_t v___x_1762_; 
v___x_1762_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_a_1753_);
if (v___x_1762_ == 0)
{
uint8_t v___x_1763_; lean_object* v___x_1764_; 
v___x_1763_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_b_1754_);
v___x_1764_ = lean_alloc_ctor(15, 3, 8);
lean_ctor_set(v___x_1764_, 0, v___y_1759_);
lean_ctor_set(v___x_1764_, 1, v_a_1753_);
lean_ctor_set(v___x_1764_, 2, v_b_1754_);
lean_ctor_set_uint16(v___x_1764_, sizeof(void*)*3, v___y_1760_);
lean_ctor_set_uint8(v___x_1764_, sizeof(void*)*3 + 4, v___y_1756_);
lean_ctor_set_uint8(v___x_1764_, sizeof(void*)*3 + 5, v___y_1757_);
lean_ctor_set_uint8(v___x_1764_, sizeof(void*)*3 + 6, v___y_1758_);
lean_ctor_set_uint16(v___x_1764_, sizeof(void*)*3 + 2, v___y_1761_);
lean_ctor_set_uint8(v___x_1764_, sizeof(void*)*3 + 7, v___x_1763_);
return v___x_1764_;
}
else
{
lean_object* v___x_1765_; 
v___x_1765_ = lean_alloc_ctor(15, 3, 8);
lean_ctor_set(v___x_1765_, 0, v___y_1759_);
lean_ctor_set(v___x_1765_, 1, v_a_1753_);
lean_ctor_set(v___x_1765_, 2, v_b_1754_);
lean_ctor_set_uint16(v___x_1765_, sizeof(void*)*3, v___y_1760_);
lean_ctor_set_uint8(v___x_1765_, sizeof(void*)*3 + 4, v___y_1756_);
lean_ctor_set_uint8(v___x_1765_, sizeof(void*)*3 + 5, v___y_1757_);
lean_ctor_set_uint8(v___x_1765_, sizeof(void*)*3 + 6, v___y_1758_);
lean_ctor_set_uint16(v___x_1765_, sizeof(void*)*3 + 2, v___y_1761_);
lean_ctor_set_uint8(v___x_1765_, sizeof(void*)*3 + 7, v___x_1762_);
return v___x_1765_;
}
}
v___jp_1766_:
{
uint16_t v___x_1772_; uint16_t v___x_1773_; uint8_t v___x_1774_; 
v___x_1772_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_a_1753_);
v___x_1773_ = 0;
v___x_1774_ = lean_uint16_dec_eq(v___x_1772_, v___x_1773_);
if (v___x_1774_ == 0)
{
uint16_t v___x_1775_; uint8_t v___x_1776_; 
v___x_1775_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_1754_);
v___x_1776_ = lean_uint16_dec_eq(v___x_1775_, v___x_1773_);
if (v___x_1776_ == 0)
{
uint16_t v___x_1777_; 
v___x_1777_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_1772_, v_b_1754_, v___x_1776_);
v___y_1756_ = v___y_1767_;
v___y_1757_ = v___y_1768_;
v___y_1758_ = v___y_1771_;
v___y_1759_ = v___y_1769_;
v___y_1760_ = v___y_1770_;
v___y_1761_ = v___x_1777_;
goto v___jp_1755_;
}
else
{
v___y_1756_ = v___y_1767_;
v___y_1757_ = v___y_1768_;
v___y_1758_ = v___y_1771_;
v___y_1759_ = v___y_1769_;
v___y_1760_ = v___y_1770_;
v___y_1761_ = v___x_1773_;
goto v___jp_1755_;
}
}
else
{
v___y_1756_ = v___y_1767_;
v___y_1757_ = v___y_1768_;
v___y_1758_ = v___y_1771_;
v___y_1759_ = v___y_1769_;
v___y_1760_ = v___y_1770_;
v___y_1761_ = v___x_1773_;
goto v___jp_1755_;
}
}
v___jp_1779_:
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; uint8_t v___x_1784_; uint8_t v___x_1785_; uint8_t v___x_1786_; uint8_t v___x_1787_; uint8_t v___x_1788_; uint8_t v___x_1789_; 
v___x_1781_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_a_1753_);
v___x_1782_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_b_1754_);
v___x_1783_ = l_Option_merge___redArg(v___f_1778_, v___x_1781_, v___x_1782_);
v___x_1784_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_a_1753_);
v___x_1785_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_b_1754_);
v___x_1786_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max(v___x_1784_, v___x_1785_);
v___x_1787_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_a_1753_);
v___x_1788_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_b_1754_);
v___x_1789_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(v___x_1787_, v___x_1788_);
if (v___x_1784_ == 0)
{
uint8_t v___x_1790_; 
v___x_1790_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_b_1754_);
v___y_1767_ = v___x_1786_;
v___y_1768_ = v___x_1789_;
v___y_1769_ = v___x_1783_;
v___y_1770_ = v___y_1780_;
v___y_1771_ = v___x_1790_;
goto v___jp_1766_;
}
else
{
if (v___x_1785_ == 0)
{
uint8_t v___x_1791_; 
v___x_1791_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_a_1753_);
v___y_1767_ = v___x_1786_;
v___y_1768_ = v___x_1789_;
v___y_1769_ = v___x_1783_;
v___y_1770_ = v___y_1780_;
v___y_1771_ = v___x_1791_;
goto v___jp_1766_;
}
else
{
uint8_t v___x_1792_; uint8_t v___x_1793_; uint8_t v___x_1794_; uint8_t v___x_1795_; uint8_t v___x_1796_; 
v___x_1792_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_a_1753_);
v___x_1793_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_b_1754_);
v___x_1794_ = l_Lean_Fmt_Doc_Atomicness_max(v___x_1792_, v___x_1793_);
v___x_1795_ = 2;
v___x_1796_ = l_Lean_Fmt_Doc_Atomicness_max(v___x_1794_, v___x_1795_);
v___y_1767_ = v___x_1786_;
v___y_1768_ = v___x_1789_;
v___y_1769_ = v___x_1783_;
v___y_1770_ = v___y_1780_;
v___y_1771_ = v___x_1796_;
goto v___jp_1766_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append___override(lean_object* v_00_u03c4_1804_, lean_object* v_a_1805_, lean_object* v_b_1806_){
_start:
{
lean_object* v___x_1807_; 
v___x_1807_ = l_Lean_Fmt_Doc_append___override___redArg(v_a_1805_, v_b_1806_);
return v___x_1807_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2(lean_object* v___x_1808_, lean_object* v___x_1809_, lean_object* v_s_1810_, lean_object* v_inst_1811_, lean_object* v_R_1812_, lean_object* v_a_1813_, lean_object* v_b_1814_, lean_object* v_c_1815_){
_start:
{
lean_object* v___x_1816_; 
v___x_1816_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_1809_, v_s_1810_, v_a_1813_, v_b_1814_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___boxed(lean_object* v___x_1817_, lean_object* v___x_1818_, lean_object* v_s_1819_, lean_object* v_inst_1820_, lean_object* v_R_1821_, lean_object* v_a_1822_, lean_object* v_b_1823_, lean_object* v_c_1824_){
_start:
{
lean_object* v_res_1825_; 
v_res_1825_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2(v___x_1817_, v___x_1818_, v_s_1819_, v_inst_1820_, v_R_1821_, v_a_1822_, v_b_1823_, v_c_1824_);
lean_dec_ref(v_s_1819_);
lean_dec(v___x_1818_);
lean_dec_ref(v___x_1817_);
return v_res_1825_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16(uint16_t v___x_1826_, lean_object* v_00_u03c4_1827_, lean_object* v_b_1828_, uint8_t v___y_1829_){
_start:
{
uint16_t v___x_1830_; 
v___x_1830_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_1826_, v_b_1828_, v___y_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___boxed(lean_object* v___x_1831_, lean_object* v_00_u03c4_1832_, lean_object* v_b_1833_, lean_object* v___y_1834_){
_start:
{
uint16_t v___x_3010__boxed_1835_; uint8_t v___y_3011__boxed_1836_; uint16_t v_res_1837_; lean_object* v_r_1838_; 
v___x_3010__boxed_1835_ = lean_unbox(v___x_1831_);
v___y_3011__boxed_1836_ = lean_unbox(v___y_1834_);
v_res_1837_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16(v___x_3010__boxed_1835_, v_00_u03c4_1832_, v_b_1833_, v___y_3011__boxed_1836_);
lean_dec(v_b_1833_);
v_r_1838_ = lean_box(v_res_1837_);
return v_r_1838_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17(uint16_t v___x_1839_, uint8_t v___y_1840_, lean_object* v_00_u03c4_1841_, lean_object* v_b_1842_){
_start:
{
uint16_t v___x_1843_; 
v___x_1843_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_1839_, v___y_1840_, v_b_1842_);
return v___x_1843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___boxed(lean_object* v___x_1844_, lean_object* v___y_1845_, lean_object* v_00_u03c4_1846_, lean_object* v_b_1847_){
_start:
{
uint16_t v___x_3018__boxed_1848_; uint8_t v___y_3019__boxed_1849_; uint16_t v_res_1850_; lean_object* v_r_1851_; 
v___x_3018__boxed_1848_ = lean_unbox(v___x_1844_);
v___y_3019__boxed_1849_ = lean_unbox(v___y_1845_);
v_res_1850_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17(v___x_3018__boxed_1848_, v___y_3019__boxed_1849_, v_00_u03c4_1846_, v_b_1847_);
lean_dec(v_b_1847_);
v_r_1851_ = lean_box(v_res_1850_);
return v_r_1851_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23(uint16_t v___x_1852_, lean_object* v_00_u03c4_1853_, lean_object* v_b_1854_, uint8_t v___y_1855_, lean_object* v_x_1856_, uint16_t v_x_1857_){
_start:
{
uint16_t v___x_1858_; 
v___x_1858_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_1852_, v_b_1854_, v___y_1855_, v_x_1856_, v_x_1857_);
return v___x_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___boxed(lean_object* v___x_1859_, lean_object* v_00_u03c4_1860_, lean_object* v_b_1861_, lean_object* v___y_1862_, lean_object* v_x_1863_, lean_object* v_x_1864_){
_start:
{
uint16_t v___x_3026__boxed_1865_; uint8_t v___y_3027__boxed_1866_; uint16_t v_x_3029__boxed_1867_; uint16_t v_res_1868_; lean_object* v_r_1869_; 
v___x_3026__boxed_1865_ = lean_unbox(v___x_1859_);
v___y_3027__boxed_1866_ = lean_unbox(v___y_1862_);
v_x_3029__boxed_1867_ = lean_unbox(v_x_1864_);
v_res_1868_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23(v___x_3026__boxed_1865_, v_00_u03c4_1860_, v_b_1861_, v___y_3027__boxed_1866_, v_x_1863_, v_x_3029__boxed_1867_);
lean_dec(v_b_1861_);
v_r_1869_ = lean_box(v_res_1868_);
return v_r_1869_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25(uint16_t v___x_1870_, uint8_t v___y_1871_, lean_object* v_00_u03c4_1872_, lean_object* v_b_1873_, lean_object* v_x_1874_, uint16_t v_x_1875_){
_start:
{
uint16_t v___x_1876_; 
v___x_1876_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_1870_, v___y_1871_, v_b_1873_, v_x_1874_, v_x_1875_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___boxed(lean_object* v___x_1877_, lean_object* v___y_1878_, lean_object* v_00_u03c4_1879_, lean_object* v_b_1880_, lean_object* v_x_1881_, lean_object* v_x_1882_){
_start:
{
uint16_t v___x_3040__boxed_1883_; uint8_t v___y_3041__boxed_1884_; uint16_t v_x_3043__boxed_1885_; uint16_t v_res_1886_; lean_object* v_r_1887_; 
v___x_3040__boxed_1883_ = lean_unbox(v___x_1877_);
v___y_3041__boxed_1884_ = lean_unbox(v___y_1878_);
v_x_3043__boxed_1885_ = lean_unbox(v_x_1882_);
v_res_1886_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25(v___x_3040__boxed_1883_, v___y_3041__boxed_1884_, v_00_u03c4_1879_, v_b_1880_, v_x_1881_, v_x_3043__boxed_1885_);
lean_dec(v_b_1880_);
v_r_1887_ = lean_box(v_res_1886_);
return v_r_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default___redArg(){
_start:
{
lean_object* v___x_1889_; 
v___x_1889_ = lean_box(0);
return v___x_1889_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default___redArg___boxed(lean_object* v___dummy_1890_){
_start:
{
lean_object* v_res_1891_; 
v_res_1891_ = l_Lean_Fmt_instInhabitedDoc_default___redArg();
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default(lean_object* v_00_u03c4_1892_){
_start:
{
lean_object* v___x_1893_; 
v___x_1893_ = lean_box(0);
return v___x_1893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc___redArg(){
_start:
{
lean_object* v___x_1895_; 
v___x_1895_ = lean_box(0);
return v___x_1895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc___redArg___boxed(lean_object* v___dummy_1896_){
_start:
{
lean_object* v_res_1897_; 
v_res_1897_ = l_Lean_Fmt_instInhabitedDoc___redArg();
return v_res_1897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc(lean_object* v_a_1898_){
_start:
{
lean_object* v___x_1899_; 
v___x_1899_ = lean_box(0);
return v___x_1899_;
}
}
static lean_object* _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; 
v___x_1903_ = lean_unsigned_to_nat(2u);
v___x_1904_ = lean_nat_to_int(v___x_1903_);
return v___x_1904_;
}
}
static lean_object* _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1905_ = lean_unsigned_to_nat(1u);
v___x_1906_ = lean_nat_to_int(v___x_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___redArg(lean_object* v_inst_2003_, lean_object* v_x_2004_, lean_object* v_prec_2005_){
_start:
{
lean_object* v___y_2007_; 
switch(lean_obj_tag(v_x_2004_))
{
case 0:
{
lean_object* v___x_2013_; uint8_t v___x_2014_; 
lean_dec_ref(v_inst_2003_);
v___x_2013_ = lean_unsigned_to_nat(1024u);
v___x_2014_ = lean_nat_dec_le(v___x_2013_, v_prec_2005_);
if (v___x_2014_ == 0)
{
lean_object* v___x_2015_; 
v___x_2015_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2007_ = v___x_2015_;
goto v___jp_2006_;
}
else
{
lean_object* v___x_2016_; 
v___x_2016_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2007_ = v___x_2016_;
goto v___jp_2006_;
}
}
case 1:
{
lean_object* v_f_2017_; lean_object* v___y_2019_; lean_object* v___x_2028_; uint8_t v___x_2029_; 
lean_dec_ref(v_inst_2003_);
v_f_2017_ = lean_ctor_get(v_x_2004_, 1);
lean_inc_ref(v_f_2017_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2028_ = lean_unsigned_to_nat(1024u);
v___x_2029_ = lean_nat_dec_le(v___x_2028_, v_prec_2005_);
if (v___x_2029_ == 0)
{
lean_object* v___x_2030_; 
v___x_2030_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2019_ = v___x_2030_;
goto v___jp_2018_;
}
else
{
lean_object* v___x_2031_; 
v___x_2031_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2019_ = v___x_2031_;
goto v___jp_2018_;
}
v___jp_2018_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; uint8_t v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2020_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__6));
v___x_2021_ = l_String_quote(v_f_2017_);
v___x_2022_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2022_, 0, v___x_2021_);
v___x_2023_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2023_, 0, v___x_2020_);
lean_ctor_set(v___x_2023_, 1, v___x_2022_);
lean_inc(v___y_2019_);
v___x_2024_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___y_2019_);
lean_ctor_set(v___x_2024_, 1, v___x_2023_);
v___x_2025_ = 0;
v___x_2026_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2026_, 0, v___x_2024_);
lean_ctor_set_uint8(v___x_2026_, sizeof(void*)*1, v___x_2025_);
v___x_2027_ = l_Repr_addAppParen(v___x_2026_, v_prec_2005_);
return v___x_2027_;
}
}
case 2:
{
lean_object* v_s_2032_; lean_object* v___y_2034_; lean_object* v___x_2043_; uint8_t v___x_2044_; 
lean_dec_ref(v_inst_2003_);
v_s_2032_ = lean_ctor_get(v_x_2004_, 1);
lean_inc_ref(v_s_2032_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2043_ = lean_unsigned_to_nat(1024u);
v___x_2044_ = lean_nat_dec_le(v___x_2043_, v_prec_2005_);
if (v___x_2044_ == 0)
{
lean_object* v___x_2045_; 
v___x_2045_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2034_ = v___x_2045_;
goto v___jp_2033_;
}
else
{
lean_object* v___x_2046_; 
v___x_2046_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2034_ = v___x_2046_;
goto v___jp_2033_;
}
v___jp_2033_:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; uint8_t v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2035_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__9));
v___x_2036_ = l_String_quote(v_s_2032_);
v___x_2037_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2037_, 0, v___x_2036_);
v___x_2038_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2035_);
lean_ctor_set(v___x_2038_, 1, v___x_2037_);
lean_inc(v___y_2034_);
v___x_2039_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2039_, 0, v___y_2034_);
lean_ctor_set(v___x_2039_, 1, v___x_2038_);
v___x_2040_ = 0;
v___x_2041_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2041_, 0, v___x_2039_);
lean_ctor_set_uint8(v___x_2041_, sizeof(void*)*1, v___x_2040_);
v___x_2042_ = l_Repr_addAppParen(v___x_2041_, v_prec_2005_);
return v___x_2042_;
}
}
case 3:
{
lean_object* v_id_2047_; lean_object* v_d_2048_; lean_object* v___x_2049_; lean_object* v___y_2051_; uint8_t v___x_2064_; 
v_id_2047_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_id_2047_);
v_d_2048_ = lean_ctor_get(v_x_2004_, 2);
lean_inc(v_d_2048_);
lean_dec_ref_known(v_x_2004_, 3);
v___x_2049_ = lean_unsigned_to_nat(1024u);
v___x_2064_ = lean_nat_dec_le(v___x_2049_, v_prec_2005_);
if (v___x_2064_ == 0)
{
lean_object* v___x_2065_; 
v___x_2065_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2051_ = v___x_2065_;
goto v___jp_2050_;
}
else
{
lean_object* v___x_2066_; 
v___x_2066_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2051_ = v___x_2066_;
goto v___jp_2050_;
}
v___jp_2050_:
{
lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; uint8_t v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2052_ = lean_box(1);
v___x_2053_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__12));
v___x_2054_ = l_Nat_reprFast(v_id_2047_);
lean_dec(v_id_2047_);
v___x_2055_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2054_);
v___x_2056_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2056_, 0, v___x_2053_);
lean_ctor_set(v___x_2056_, 1, v___x_2055_);
v___x_2057_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2056_);
lean_ctor_set(v___x_2057_, 1, v___x_2052_);
v___x_2058_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2048_, v___x_2049_);
v___x_2059_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2057_);
lean_ctor_set(v___x_2059_, 1, v___x_2058_);
lean_inc(v___y_2051_);
v___x_2060_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___y_2051_);
lean_ctor_set(v___x_2060_, 1, v___x_2059_);
v___x_2061_ = 0;
v___x_2062_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2062_, 0, v___x_2060_);
lean_ctor_set_uint8(v___x_2062_, sizeof(void*)*1, v___x_2061_);
v___x_2063_ = l_Repr_addAppParen(v___x_2062_, v_prec_2005_);
return v___x_2063_;
}
}
case 4:
{
lean_object* v_d_2067_; lean_object* v___x_2068_; lean_object* v___y_2070_; uint8_t v___x_2078_; 
v_d_2067_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_d_2067_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2068_ = lean_unsigned_to_nat(1024u);
v___x_2078_ = lean_nat_dec_le(v___x_2068_, v_prec_2005_);
if (v___x_2078_ == 0)
{
lean_object* v___x_2079_; 
v___x_2079_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2070_ = v___x_2079_;
goto v___jp_2069_;
}
else
{
lean_object* v___x_2080_; 
v___x_2080_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2070_ = v___x_2080_;
goto v___jp_2069_;
}
v___jp_2069_:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; uint8_t v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2071_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__15));
v___x_2072_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2067_, v___x_2068_);
v___x_2073_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2073_, 0, v___x_2071_);
lean_ctor_set(v___x_2073_, 1, v___x_2072_);
lean_inc(v___y_2070_);
v___x_2074_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2074_, 0, v___y_2070_);
lean_ctor_set(v___x_2074_, 1, v___x_2073_);
v___x_2075_ = 0;
v___x_2076_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2076_, 0, v___x_2074_);
lean_ctor_set_uint8(v___x_2076_, sizeof(void*)*1, v___x_2075_);
v___x_2077_ = l_Repr_addAppParen(v___x_2076_, v_prec_2005_);
return v___x_2077_;
}
}
case 5:
{
lean_object* v_d_2081_; lean_object* v___x_2082_; lean_object* v___y_2084_; uint8_t v___x_2092_; 
v_d_2081_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_d_2081_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2082_ = lean_unsigned_to_nat(1024u);
v___x_2092_ = lean_nat_dec_le(v___x_2082_, v_prec_2005_);
if (v___x_2092_ == 0)
{
lean_object* v___x_2093_; 
v___x_2093_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2084_ = v___x_2093_;
goto v___jp_2083_;
}
else
{
lean_object* v___x_2094_; 
v___x_2094_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2084_ = v___x_2094_;
goto v___jp_2083_;
}
v___jp_2083_:
{
lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; uint8_t v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2085_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__18));
v___x_2086_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2081_, v___x_2082_);
v___x_2087_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2085_);
lean_ctor_set(v___x_2087_, 1, v___x_2086_);
lean_inc(v___y_2084_);
v___x_2088_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2088_, 0, v___y_2084_);
lean_ctor_set(v___x_2088_, 1, v___x_2087_);
v___x_2089_ = 0;
v___x_2090_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2090_, 0, v___x_2088_);
lean_ctor_set_uint8(v___x_2090_, sizeof(void*)*1, v___x_2089_);
v___x_2091_ = l_Repr_addAppParen(v___x_2090_, v_prec_2005_);
return v___x_2091_;
}
}
case 6:
{
lean_object* v_n_2095_; uint8_t v_isCumulative_2096_; lean_object* v_d_2097_; lean_object* v___x_2098_; lean_object* v___y_2100_; uint8_t v___x_2116_; 
v_n_2095_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_n_2095_);
v_isCumulative_2096_ = lean_ctor_get_uint8(v_x_2004_, sizeof(void*)*3 + 8);
v_d_2097_ = lean_ctor_get(v_x_2004_, 2);
lean_inc(v_d_2097_);
lean_dec_ref_known(v_x_2004_, 3);
v___x_2098_ = lean_unsigned_to_nat(1024u);
v___x_2116_ = lean_nat_dec_le(v___x_2098_, v_prec_2005_);
if (v___x_2116_ == 0)
{
lean_object* v___x_2117_; 
v___x_2117_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2100_ = v___x_2117_;
goto v___jp_2099_;
}
else
{
lean_object* v___x_2118_; 
v___x_2118_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2100_ = v___x_2118_;
goto v___jp_2099_;
}
v___jp_2099_:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; uint8_t v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; 
v___x_2101_ = lean_box(1);
v___x_2102_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__21));
v___x_2103_ = l_Nat_reprFast(v_n_2095_);
lean_dec(v_n_2095_);
v___x_2104_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2103_);
v___x_2105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2105_, 0, v___x_2102_);
lean_ctor_set(v___x_2105_, 1, v___x_2104_);
v___x_2106_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2105_);
lean_ctor_set(v___x_2106_, 1, v___x_2101_);
v___x_2107_ = l_Bool_repr___redArg(v_isCumulative_2096_);
v___x_2108_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2106_);
lean_ctor_set(v___x_2108_, 1, v___x_2107_);
v___x_2109_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2108_);
lean_ctor_set(v___x_2109_, 1, v___x_2101_);
v___x_2110_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2097_, v___x_2098_);
v___x_2111_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2111_, 0, v___x_2109_);
lean_ctor_set(v___x_2111_, 1, v___x_2110_);
lean_inc(v___y_2100_);
v___x_2112_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2112_, 0, v___y_2100_);
lean_ctor_set(v___x_2112_, 1, v___x_2111_);
v___x_2113_ = 0;
v___x_2114_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2114_, 0, v___x_2112_);
lean_ctor_set_uint8(v___x_2114_, sizeof(void*)*1, v___x_2113_);
v___x_2115_ = l_Repr_addAppParen(v___x_2114_, v_prec_2005_);
return v___x_2115_;
}
}
case 7:
{
lean_object* v_d_2119_; lean_object* v___x_2120_; lean_object* v___y_2122_; uint8_t v___x_2130_; 
v_d_2119_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_d_2119_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2120_ = lean_unsigned_to_nat(1024u);
v___x_2130_ = lean_nat_dec_le(v___x_2120_, v_prec_2005_);
if (v___x_2130_ == 0)
{
lean_object* v___x_2131_; 
v___x_2131_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2122_ = v___x_2131_;
goto v___jp_2121_;
}
else
{
lean_object* v___x_2132_; 
v___x_2132_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2122_ = v___x_2132_;
goto v___jp_2121_;
}
v___jp_2121_:
{
lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; uint8_t v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2123_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__24));
v___x_2124_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2119_, v___x_2120_);
v___x_2125_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2123_);
lean_ctor_set(v___x_2125_, 1, v___x_2124_);
lean_inc(v___y_2122_);
v___x_2126_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___y_2122_);
lean_ctor_set(v___x_2126_, 1, v___x_2125_);
v___x_2127_ = 0;
v___x_2128_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2128_, 0, v___x_2126_);
lean_ctor_set_uint8(v___x_2128_, sizeof(void*)*1, v___x_2127_);
v___x_2129_ = l_Repr_addAppParen(v___x_2128_, v_prec_2005_);
return v___x_2129_;
}
}
case 8:
{
uint8_t v_onlyNonCumulative_2133_; lean_object* v_d_2134_; lean_object* v___x_2135_; lean_object* v___y_2137_; uint8_t v___x_2149_; 
v_onlyNonCumulative_2133_ = lean_ctor_get_uint8(v_x_2004_, sizeof(void*)*2 + 8);
v_d_2134_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_d_2134_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2135_ = lean_unsigned_to_nat(1024u);
v___x_2149_ = lean_nat_dec_le(v___x_2135_, v_prec_2005_);
if (v___x_2149_ == 0)
{
lean_object* v___x_2150_; 
v___x_2150_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2137_ = v___x_2150_;
goto v___jp_2136_;
}
else
{
lean_object* v___x_2151_; 
v___x_2151_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2137_ = v___x_2151_;
goto v___jp_2136_;
}
v___jp_2136_:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; uint8_t v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v___x_2138_ = lean_box(1);
v___x_2139_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__27));
v___x_2140_ = l_Bool_repr___redArg(v_onlyNonCumulative_2133_);
v___x_2141_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2141_, 0, v___x_2139_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
v___x_2142_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2142_, 0, v___x_2141_);
lean_ctor_set(v___x_2142_, 1, v___x_2138_);
v___x_2143_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2134_, v___x_2135_);
v___x_2144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2144_, 0, v___x_2142_);
lean_ctor_set(v___x_2144_, 1, v___x_2143_);
lean_inc(v___y_2137_);
v___x_2145_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2145_, 0, v___y_2137_);
lean_ctor_set(v___x_2145_, 1, v___x_2144_);
v___x_2146_ = 0;
v___x_2147_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2147_, 0, v___x_2145_);
lean_ctor_set_uint8(v___x_2147_, sizeof(void*)*1, v___x_2146_);
v___x_2148_ = l_Repr_addAppParen(v___x_2147_, v_prec_2005_);
return v___x_2148_;
}
}
case 9:
{
lean_object* v_d_2152_; lean_object* v___x_2153_; lean_object* v___y_2155_; uint8_t v___x_2163_; 
v_d_2152_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_d_2152_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2153_ = lean_unsigned_to_nat(1024u);
v___x_2163_ = lean_nat_dec_le(v___x_2153_, v_prec_2005_);
if (v___x_2163_ == 0)
{
lean_object* v___x_2164_; 
v___x_2164_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2155_ = v___x_2164_;
goto v___jp_2154_;
}
else
{
lean_object* v___x_2165_; 
v___x_2165_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2155_ = v___x_2165_;
goto v___jp_2154_;
}
v___jp_2154_:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; uint8_t v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2156_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__30));
v___x_2157_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2152_, v___x_2153_);
v___x_2158_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2156_);
lean_ctor_set(v___x_2158_, 1, v___x_2157_);
lean_inc(v___y_2155_);
v___x_2159_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2159_, 0, v___y_2155_);
lean_ctor_set(v___x_2159_, 1, v___x_2158_);
v___x_2160_ = 0;
v___x_2161_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2161_, 0, v___x_2159_);
lean_ctor_set_uint8(v___x_2161_, sizeof(void*)*1, v___x_2160_);
v___x_2162_ = l_Repr_addAppParen(v___x_2161_, v_prec_2005_);
return v___x_2162_;
}
}
case 10:
{
lean_object* v_d_2166_; lean_object* v___x_2167_; lean_object* v___y_2169_; uint8_t v___x_2177_; 
v_d_2166_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_d_2166_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2167_ = lean_unsigned_to_nat(1024u);
v___x_2177_ = lean_nat_dec_le(v___x_2167_, v_prec_2005_);
if (v___x_2177_ == 0)
{
lean_object* v___x_2178_; 
v___x_2178_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2169_ = v___x_2178_;
goto v___jp_2168_;
}
else
{
lean_object* v___x_2179_; 
v___x_2179_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2169_ = v___x_2179_;
goto v___jp_2168_;
}
v___jp_2168_:
{
lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; uint8_t v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
v___x_2170_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__33));
v___x_2171_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2166_, v___x_2167_);
v___x_2172_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2170_);
lean_ctor_set(v___x_2172_, 1, v___x_2171_);
lean_inc(v___y_2169_);
v___x_2173_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2173_, 0, v___y_2169_);
lean_ctor_set(v___x_2173_, 1, v___x_2172_);
v___x_2174_ = 0;
v___x_2175_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2175_, 0, v___x_2173_);
lean_ctor_set_uint8(v___x_2175_, sizeof(void*)*1, v___x_2174_);
v___x_2176_ = l_Repr_addAppParen(v___x_2175_, v_prec_2005_);
return v___x_2176_;
}
}
case 11:
{
lean_object* v_d_2180_; lean_object* v___x_2181_; lean_object* v___y_2183_; uint8_t v___x_2191_; 
v_d_2180_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_d_2180_);
lean_dec_ref_known(v_x_2004_, 2);
v___x_2181_ = lean_unsigned_to_nat(1024u);
v___x_2191_ = lean_nat_dec_le(v___x_2181_, v_prec_2005_);
if (v___x_2191_ == 0)
{
lean_object* v___x_2192_; 
v___x_2192_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2183_ = v___x_2192_;
goto v___jp_2182_;
}
else
{
lean_object* v___x_2193_; 
v___x_2193_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2183_ = v___x_2193_;
goto v___jp_2182_;
}
v___jp_2182_:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; uint8_t v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
v___x_2184_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__36));
v___x_2185_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2180_, v___x_2181_);
v___x_2186_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2186_, 0, v___x_2184_);
lean_ctor_set(v___x_2186_, 1, v___x_2185_);
lean_inc(v___y_2183_);
v___x_2187_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2187_, 0, v___y_2183_);
lean_ctor_set(v___x_2187_, 1, v___x_2186_);
v___x_2188_ = 0;
v___x_2189_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2189_, 0, v___x_2187_);
lean_ctor_set_uint8(v___x_2189_, sizeof(void*)*1, v___x_2188_);
v___x_2190_ = l_Repr_addAppParen(v___x_2189_, v_prec_2005_);
return v___x_2190_;
}
}
case 12:
{
lean_object* v_d_2194_; lean_object* v___x_2195_; lean_object* v___y_2197_; uint8_t v___x_2205_; 
v_d_2194_ = lean_ctor_get(v_x_2004_, 2);
lean_inc(v_d_2194_);
lean_dec_ref_known(v_x_2004_, 3);
v___x_2195_ = lean_unsigned_to_nat(1024u);
v___x_2205_ = lean_nat_dec_le(v___x_2195_, v_prec_2005_);
if (v___x_2205_ == 0)
{
lean_object* v___x_2206_; 
v___x_2206_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2197_ = v___x_2206_;
goto v___jp_2196_;
}
else
{
lean_object* v___x_2207_; 
v___x_2207_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2197_ = v___x_2207_;
goto v___jp_2196_;
}
v___jp_2196_:
{
lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; uint8_t v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2198_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__41));
v___x_2199_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2194_, v___x_2195_);
v___x_2200_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2198_);
lean_ctor_set(v___x_2200_, 1, v___x_2199_);
lean_inc(v___y_2197_);
v___x_2201_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2201_, 0, v___y_2197_);
lean_ctor_set(v___x_2201_, 1, v___x_2200_);
v___x_2202_ = 0;
v___x_2203_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2203_, 0, v___x_2201_);
lean_ctor_set_uint8(v___x_2203_, sizeof(void*)*1, v___x_2202_);
v___x_2204_ = l_Repr_addAppParen(v___x_2203_, v_prec_2005_);
return v___x_2204_;
}
}
case 13:
{
lean_object* v_cost_2208_; lean_object* v_d_2209_; lean_object* v___x_2210_; lean_object* v___y_2212_; uint8_t v___x_2224_; 
v_cost_2208_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_cost_2208_);
v_d_2209_ = lean_ctor_get(v_x_2004_, 2);
lean_inc(v_d_2209_);
lean_dec_ref_known(v_x_2004_, 3);
v___x_2210_ = lean_unsigned_to_nat(1024u);
v___x_2224_ = lean_nat_dec_le(v___x_2210_, v_prec_2005_);
if (v___x_2224_ == 0)
{
lean_object* v___x_2225_; 
v___x_2225_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2212_ = v___x_2225_;
goto v___jp_2211_;
}
else
{
lean_object* v___x_2226_; 
v___x_2226_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2212_ = v___x_2226_;
goto v___jp_2211_;
}
v___jp_2211_:
{
lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; uint8_t v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v___x_2213_ = lean_box(1);
v___x_2214_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__44));
lean_inc_ref(v_inst_2003_);
v___x_2215_ = lean_apply_2(v_inst_2003_, v_cost_2208_, v___x_2210_);
v___x_2216_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2214_);
lean_ctor_set(v___x_2216_, 1, v___x_2215_);
v___x_2217_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
lean_ctor_set(v___x_2217_, 1, v___x_2213_);
v___x_2218_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_d_2209_, v___x_2210_);
v___x_2219_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2217_);
lean_ctor_set(v___x_2219_, 1, v___x_2218_);
lean_inc(v___y_2212_);
v___x_2220_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2220_, 0, v___y_2212_);
lean_ctor_set(v___x_2220_, 1, v___x_2219_);
v___x_2221_ = 0;
v___x_2222_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2222_, 0, v___x_2220_);
lean_ctor_set_uint8(v___x_2222_, sizeof(void*)*1, v___x_2221_);
v___x_2223_ = l_Repr_addAppParen(v___x_2222_, v_prec_2005_);
return v___x_2223_;
}
}
case 14:
{
lean_object* v_a_2227_; lean_object* v_b_2228_; lean_object* v___x_2229_; lean_object* v___y_2231_; uint8_t v___x_2243_; 
v_a_2227_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_a_2227_);
v_b_2228_ = lean_ctor_get(v_x_2004_, 2);
lean_inc(v_b_2228_);
lean_dec_ref_known(v_x_2004_, 3);
v___x_2229_ = lean_unsigned_to_nat(1024u);
v___x_2243_ = lean_nat_dec_le(v___x_2229_, v_prec_2005_);
if (v___x_2243_ == 0)
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2231_ = v___x_2244_;
goto v___jp_2230_;
}
else
{
lean_object* v___x_2245_; 
v___x_2245_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2231_ = v___x_2245_;
goto v___jp_2230_;
}
v___jp_2230_:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; uint8_t v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; 
v___x_2232_ = lean_box(1);
v___x_2233_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__47));
lean_inc_ref(v_inst_2003_);
v___x_2234_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_a_2227_, v___x_2229_);
v___x_2235_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2235_, 0, v___x_2233_);
lean_ctor_set(v___x_2235_, 1, v___x_2234_);
v___x_2236_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2235_);
lean_ctor_set(v___x_2236_, 1, v___x_2232_);
v___x_2237_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_b_2228_, v___x_2229_);
v___x_2238_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2236_);
lean_ctor_set(v___x_2238_, 1, v___x_2237_);
lean_inc(v___y_2231_);
v___x_2239_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2239_, 0, v___y_2231_);
lean_ctor_set(v___x_2239_, 1, v___x_2238_);
v___x_2240_ = 0;
v___x_2241_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2241_, 0, v___x_2239_);
lean_ctor_set_uint8(v___x_2241_, sizeof(void*)*1, v___x_2240_);
v___x_2242_ = l_Repr_addAppParen(v___x_2241_, v_prec_2005_);
return v___x_2242_;
}
}
case 15:
{
lean_object* v_a_2246_; lean_object* v_b_2247_; lean_object* v___x_2248_; lean_object* v___y_2250_; uint8_t v___x_2262_; 
v_a_2246_ = lean_ctor_get(v_x_2004_, 1);
lean_inc(v_a_2246_);
v_b_2247_ = lean_ctor_get(v_x_2004_, 2);
lean_inc(v_b_2247_);
lean_dec_ref_known(v_x_2004_, 3);
v___x_2248_ = lean_unsigned_to_nat(1024u);
v___x_2262_ = lean_nat_dec_le(v___x_2248_, v_prec_2005_);
if (v___x_2262_ == 0)
{
lean_object* v___x_2263_; 
v___x_2263_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2250_ = v___x_2263_;
goto v___jp_2249_;
}
else
{
lean_object* v___x_2264_; 
v___x_2264_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2250_ = v___x_2264_;
goto v___jp_2249_;
}
v___jp_2249_:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v___x_2251_ = lean_box(1);
v___x_2252_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__50));
lean_inc_ref(v_inst_2003_);
v___x_2253_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_a_2246_, v___x_2248_);
v___x_2254_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2252_);
lean_ctor_set(v___x_2254_, 1, v___x_2253_);
v___x_2255_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
lean_ctor_set(v___x_2255_, 1, v___x_2251_);
v___x_2256_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2003_, v_b_2247_, v___x_2248_);
v___x_2257_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2257_, 0, v___x_2255_);
lean_ctor_set(v___x_2257_, 1, v___x_2256_);
lean_inc(v___y_2250_);
v___x_2258_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2258_, 0, v___y_2250_);
lean_ctor_set(v___x_2258_, 1, v___x_2257_);
v___x_2259_ = 0;
v___x_2260_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2260_, 0, v___x_2258_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*1, v___x_2259_);
v___x_2261_ = l_Repr_addAppParen(v___x_2260_, v_prec_2005_);
return v___x_2261_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2006_:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; uint8_t v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; 
v___x_2008_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__1));
lean_inc(v___y_2007_);
v___x_2009_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2009_, 0, v___y_2007_);
lean_ctor_set(v___x_2009_, 1, v___x_2008_);
v___x_2010_ = 0;
v___x_2011_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2011_, 0, v___x_2009_);
lean_ctor_set_uint8(v___x_2011_, sizeof(void*)*1, v___x_2010_);
v___x_2012_ = l_Repr_addAppParen(v___x_2011_, v_prec_2005_);
return v___x_2012_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___boxed(lean_object* v_inst_2265_, lean_object* v_x_2266_, lean_object* v_prec_2267_){
_start:
{
lean_object* v_res_2268_; 
v_res_2268_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2265_, v_x_2266_, v_prec_2267_);
lean_dec(v_prec_2267_);
return v_res_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr(lean_object* v_00_u03c4_2269_, lean_object* v_inst_2270_, lean_object* v_x_2271_, lean_object* v_prec_2272_){
_start:
{
lean_object* v___x_2273_; 
v___x_2273_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2270_, v_x_2271_, v_prec_2272_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___boxed(lean_object* v_00_u03c4_2274_, lean_object* v_inst_2275_, lean_object* v_x_2276_, lean_object* v_prec_2277_){
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l_Lean_Fmt_instReprDoc_repr(v_00_u03c4_2274_, v_inst_2275_, v_x_2276_, v_prec_2277_);
lean_dec(v_prec_2277_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc___redArg(lean_object* v_inst_2279_){
_start:
{
lean_object* v___x_2280_; 
v___x_2280_ = lean_alloc_closure((void*)(l_Lean_Fmt_instReprDoc_repr___boxed), 4, 2);
lean_closure_set(v___x_2280_, 0, lean_box(0));
lean_closure_set(v___x_2280_, 1, v_inst_2279_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc(lean_object* v_00_u03c4_2281_, lean_object* v_inst_2282_){
_start:
{
lean_object* v___x_2283_; 
v___x_2283_ = lean_alloc_closure((void*)(l_Lean_Fmt_instReprDoc_repr___boxed), 4, 2);
lean_closure_set(v___x_2283_, 0, lean_box(0));
lean_closure_set(v___x_2283_, 1, v_inst_2282_);
return v___x_2283_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isFailure___redArg(lean_object* v_d_2284_, uint8_t v_fullness_2285_){
_start:
{
uint16_t v___x_2286_; uint16_t v___x_2287_; uint16_t v___x_2288_; uint16_t v___x_2289_; uint16_t v___x_2290_; uint16_t v___x_2291_; uint8_t v___x_2292_; 
v___x_2286_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2284_);
v___x_2287_ = lean_uint8_to_uint16(v_fullness_2285_);
v___x_2288_ = lean_uint16_shift_right(v___x_2286_, v___x_2287_);
v___x_2289_ = 1;
v___x_2290_ = lean_uint16_land(v___x_2288_, v___x_2289_);
v___x_2291_ = 0;
v___x_2292_ = lean_uint16_dec_eq(v___x_2290_, v___x_2291_);
if (v___x_2292_ == 0)
{
uint8_t v___x_2293_; 
v___x_2293_ = 1;
return v___x_2293_;
}
else
{
uint8_t v___x_2294_; 
v___x_2294_ = 0;
return v___x_2294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isFailure___redArg___boxed(lean_object* v_d_2295_, lean_object* v_fullness_2296_){
_start:
{
uint8_t v_fullness_boxed_2297_; uint8_t v_res_2298_; lean_object* v_r_2299_; 
v_fullness_boxed_2297_ = lean_unbox(v_fullness_2296_);
v_res_2298_ = l_Lean_Fmt_Doc_isFailure___redArg(v_d_2295_, v_fullness_boxed_2297_);
lean_dec(v_d_2295_);
v_r_2299_ = lean_box(v_res_2298_);
return v_r_2299_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isFailure(lean_object* v_00_u03c4_2300_, lean_object* v_d_2301_, uint8_t v_fullness_2302_){
_start:
{
uint8_t v___x_2303_; 
v___x_2303_ = l_Lean_Fmt_Doc_isFailure___redArg(v_d_2301_, v_fullness_2302_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isFailure___boxed(lean_object* v_00_u03c4_2304_, lean_object* v_d_2305_, lean_object* v_fullness_2306_){
_start:
{
uint8_t v_fullness_boxed_2307_; uint8_t v_res_2308_; lean_object* v_r_2309_; 
v_fullness_boxed_2307_ = lean_unbox(v_fullness_2306_);
v_res_2308_ = l_Lean_Fmt_Doc_isFailure(v_00_u03c4_2304_, v_d_2305_, v_fullness_boxed_2307_);
lean_dec(v_d_2305_);
v_r_2309_ = lean_box(v_res_2308_);
return v_r_2309_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_neverFails___redArg(lean_object* v_d_2310_, uint8_t v_fullness_2311_){
_start:
{
uint16_t v___x_2312_; uint16_t v___x_2313_; uint16_t v___x_2314_; uint16_t v___x_2315_; uint16_t v___x_2316_; uint16_t v___x_2317_; uint8_t v___x_2318_; 
v___x_2312_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2310_);
v___x_2313_ = lean_uint8_to_uint16(v_fullness_2311_);
v___x_2314_ = lean_uint16_shift_right(v___x_2312_, v___x_2313_);
v___x_2315_ = 1;
v___x_2316_ = lean_uint16_land(v___x_2314_, v___x_2315_);
v___x_2317_ = 0;
v___x_2318_ = lean_uint16_dec_eq(v___x_2316_, v___x_2317_);
if (v___x_2318_ == 0)
{
uint8_t v___x_2319_; 
v___x_2319_ = 1;
return v___x_2319_;
}
else
{
uint8_t v___x_2320_; 
v___x_2320_ = 0;
return v___x_2320_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFails___redArg___boxed(lean_object* v_d_2321_, lean_object* v_fullness_2322_){
_start:
{
uint8_t v_fullness_boxed_2323_; uint8_t v_res_2324_; lean_object* v_r_2325_; 
v_fullness_boxed_2323_ = lean_unbox(v_fullness_2322_);
v_res_2324_ = l_Lean_Fmt_Doc_neverFails___redArg(v_d_2321_, v_fullness_boxed_2323_);
lean_dec(v_d_2321_);
v_r_2325_ = lean_box(v_res_2324_);
return v_r_2325_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_neverFails(lean_object* v_00_u03c4_2326_, lean_object* v_d_2327_, uint8_t v_fullness_2328_){
_start:
{
uint8_t v___x_2329_; 
v___x_2329_ = l_Lean_Fmt_Doc_neverFails___redArg(v_d_2327_, v_fullness_2328_);
return v___x_2329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFails___boxed(lean_object* v_00_u03c4_2330_, lean_object* v_d_2331_, lean_object* v_fullness_2332_){
_start:
{
uint8_t v_fullness_boxed_2333_; uint8_t v_res_2334_; lean_object* v_r_2335_; 
v_fullness_boxed_2333_ = lean_unbox(v_fullness_2332_);
v_res_2334_ = l_Lean_Fmt_Doc_neverFails(v_00_u03c4_2330_, v_d_2331_, v_fullness_boxed_2333_);
lean_dec(v_d_2331_);
v_r_2335_ = lean_box(v_res_2334_);
return v_r_2335_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(lean_object* v_d_2336_, uint8_t v_fullness_2337_){
_start:
{
uint16_t v___x_2338_; uint16_t v___x_2339_; uint16_t v___x_2340_; uint16_t v___x_2341_; uint16_t v___x_2342_; uint16_t v___x_2343_; uint16_t v___x_2344_; uint16_t v___x_2345_; uint8_t v___x_2346_; 
v___x_2338_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2336_);
v___x_2339_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2336_);
v___x_2340_ = lean_uint16_lor(v___x_2338_, v___x_2339_);
v___x_2341_ = lean_uint8_to_uint16(v_fullness_2337_);
v___x_2342_ = lean_uint16_shift_right(v___x_2340_, v___x_2341_);
v___x_2343_ = 1;
v___x_2344_ = lean_uint16_land(v___x_2342_, v___x_2343_);
v___x_2345_ = 0;
v___x_2346_ = lean_uint16_dec_eq(v___x_2344_, v___x_2345_);
return v___x_2346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hasContextDependentFailure___redArg___boxed(lean_object* v_d_2347_, lean_object* v_fullness_2348_){
_start:
{
uint8_t v_fullness_boxed_2349_; uint8_t v_res_2350_; lean_object* v_r_2351_; 
v_fullness_boxed_2349_ = lean_unbox(v_fullness_2348_);
v_res_2350_ = l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(v_d_2347_, v_fullness_boxed_2349_);
lean_dec(v_d_2347_);
v_r_2351_ = lean_box(v_res_2350_);
return v_r_2351_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_hasContextDependentFailure(lean_object* v_00_u03c4_2352_, lean_object* v_d_2353_, uint8_t v_fullness_2354_){
_start:
{
uint8_t v___x_2355_; 
v___x_2355_ = l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(v_d_2353_, v_fullness_2354_);
return v___x_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hasContextDependentFailure___boxed(lean_object* v_00_u03c4_2356_, lean_object* v_d_2357_, lean_object* v_fullness_2358_){
_start:
{
uint8_t v_fullness_boxed_2359_; uint8_t v_res_2360_; lean_object* v_r_2361_; 
v_fullness_boxed_2359_ = lean_unbox(v_fullness_2358_);
v_res_2360_ = l_Lean_Fmt_Doc_hasContextDependentFailure(v_00_u03c4_2356_, v_d_2357_, v_fullness_boxed_2359_);
lean_dec(v_d_2357_);
v_r_2361_ = lean_box(v_res_2360_);
return v_r_2361_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(lean_object* v_d_2362_){
_start:
{
uint8_t v___x_2363_; 
v___x_2363_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2362_);
if (v___x_2363_ == 0)
{
uint8_t v___x_2364_; 
v___x_2364_ = 1;
return v___x_2364_;
}
else
{
uint8_t v___x_2365_; 
v___x_2365_ = 0;
return v___x_2365_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysEmpty___redArg___boxed(lean_object* v_d_2366_){
_start:
{
uint8_t v_res_2367_; lean_object* v_r_2368_; 
v_res_2367_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d_2366_);
lean_dec(v_d_2366_);
v_r_2368_ = lean_box(v_res_2367_);
return v_r_2368_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty(lean_object* v_00_u03c4_2369_, lean_object* v_d_2370_){
_start:
{
uint8_t v___x_2371_; 
v___x_2371_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d_2370_);
return v___x_2371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysEmpty___boxed(lean_object* v_00_u03c4_2372_, lean_object* v_d_2373_){
_start:
{
uint8_t v_res_2374_; lean_object* v_r_2375_; 
v_res_2374_ = l_Lean_Fmt_Doc_isAlwaysEmpty(v_00_u03c4_2372_, v_d_2373_);
lean_dec(v_d_2373_);
v_r_2375_ = lean_box(v_res_2374_);
return v_r_2375_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(lean_object* v_d_2376_){
_start:
{
uint8_t v___x_2377_; 
v___x_2377_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2376_);
if (v___x_2377_ == 0)
{
uint8_t v___x_2378_; 
v___x_2378_ = 1;
return v___x_2378_;
}
else
{
uint8_t v___x_2379_; 
v___x_2379_ = 0;
return v___x_2379_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg___boxed(lean_object* v_d_2380_){
_start:
{
uint8_t v_res_2381_; lean_object* v_r_2382_; 
v_res_2381_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(v_d_2380_);
lean_dec(v_d_2380_);
v_r_2382_ = lean_box(v_res_2381_);
return v_r_2382_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty(lean_object* v_00_u03c4_2383_, lean_object* v_d_2384_){
_start:
{
uint8_t v___x_2385_; 
v___x_2385_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(v_d_2384_);
return v___x_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysNonEmpty___boxed(lean_object* v_00_u03c4_2386_, lean_object* v_d_2387_){
_start:
{
uint8_t v_res_2388_; lean_object* v_r_2389_; 
v_res_2388_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty(v_00_u03c4_2386_, v_d_2387_);
lean_dec(v_d_2387_);
v_r_2389_ = lean_box(v_res_2388_);
return v_r_2389_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isCompoundAtomic___redArg(lean_object* v_d_2390_){
_start:
{
uint8_t v___x_2391_; 
v___x_2391_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2390_);
if (v___x_2391_ == 2)
{
uint8_t v___x_2392_; 
v___x_2392_ = 1;
return v___x_2392_;
}
else
{
if (v___x_2391_ == 0)
{
uint8_t v___x_2393_; 
v___x_2393_ = 1;
return v___x_2393_;
}
else
{
uint8_t v___x_2394_; 
v___x_2394_ = 0;
return v___x_2394_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isCompoundAtomic___redArg___boxed(lean_object* v_d_2395_){
_start:
{
uint8_t v_res_2396_; lean_object* v_r_2397_; 
v_res_2396_ = l_Lean_Fmt_Doc_isCompoundAtomic___redArg(v_d_2395_);
lean_dec(v_d_2395_);
v_r_2397_ = lean_box(v_res_2396_);
return v_r_2397_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isCompoundAtomic(lean_object* v_00_u03c4_2398_, lean_object* v_d_2399_){
_start:
{
uint8_t v___x_2400_; 
v___x_2400_ = l_Lean_Fmt_Doc_isCompoundAtomic___redArg(v_d_2399_);
return v___x_2400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isCompoundAtomic___boxed(lean_object* v_00_u03c4_2401_, lean_object* v_d_2402_){
_start:
{
uint8_t v_res_2403_; lean_object* v_r_2404_; 
v_res_2403_ = l_Lean_Fmt_Doc_isCompoundAtomic(v_00_u03c4_2401_, v_d_2402_);
lean_dec(v_d_2402_);
v_r_2404_ = lean_box(v_res_2403_);
return v_r_2404_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAtomic___redArg(lean_object* v_d_2405_){
_start:
{
uint8_t v___x_2406_; 
v___x_2406_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2405_);
if (v___x_2406_ == 0)
{
uint8_t v___x_2407_; 
v___x_2407_ = 1;
return v___x_2407_;
}
else
{
uint8_t v___x_2408_; 
v___x_2408_ = 0;
return v___x_2408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAtomic___redArg___boxed(lean_object* v_d_2409_){
_start:
{
uint8_t v_res_2410_; lean_object* v_r_2411_; 
v_res_2410_ = l_Lean_Fmt_Doc_isAtomic___redArg(v_d_2409_);
lean_dec(v_d_2409_);
v_r_2411_ = lean_box(v_res_2410_);
return v_r_2411_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAtomic(lean_object* v_00_u03c4_2412_, lean_object* v_d_2413_){
_start:
{
uint8_t v___x_2414_; 
v___x_2414_ = l_Lean_Fmt_Doc_isAtomic___redArg(v_d_2413_);
return v___x_2414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAtomic___boxed(lean_object* v_00_u03c4_2415_, lean_object* v_d_2416_){
_start:
{
uint8_t v_res_2417_; lean_object* v_r_2418_; 
v_res_2417_ = l_Lean_Fmt_Doc_isAtomic(v_00_u03c4_2415_, v_d_2416_);
lean_dec(v_d_2416_);
v_r_2418_ = lean_box(v_res_2417_);
return v_r_2418_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_empty___redArg___closed__1(void){
_start:
{
lean_object* v___x_2420_; lean_object* v___x_2421_; 
v___x_2420_ = ((lean_object*)(l_Lean_Fmt_Doc_empty___redArg___closed__0));
v___x_2421_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_2420_);
return v___x_2421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty___redArg(){
_start:
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_2423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty___redArg___boxed(lean_object* v___dummy_2424_){
_start:
{
lean_object* v_res_2425_; 
v_res_2425_ = l_Lean_Fmt_Doc_empty___redArg();
return v_res_2425_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_empty___closed__0(void){
_start:
{
lean_object* v___x_2426_; 
v___x_2426_ = l_Lean_Fmt_Doc_empty___redArg();
return v___x_2426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty(lean_object* v_00_u03c4_2427_){
_start:
{
lean_object* v___x_2428_; 
v___x_2428_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_2428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maybeFlattened___redArg(lean_object* v_d_2429_){
_start:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; 
lean_inc(v_d_2429_);
v___x_2430_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_d_2429_);
v___x_2431_ = l_Lean_Fmt_Doc_either___override___redArg(v_d_2429_, v___x_2430_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maybeFlattened(lean_object* v_00_u03c4_2432_, lean_object* v_d_2433_){
_start:
{
lean_object* v___x_2434_; 
v___x_2434_ = l_Lean_Fmt_Doc_maybeFlattened___redArg(v_d_2433_);
return v___x_2434_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_nl___redArg___closed__1(void){
_start:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2436_ = ((lean_object*)(l_Lean_Fmt_Doc_nl___redArg___closed__0));
v___x_2437_ = l_Lean_Fmt_Doc_newline___override___redArg(v___x_2436_);
return v___x_2437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl___redArg(){
_start:
{
lean_object* v___x_2439_; 
v___x_2439_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___redArg___closed__1, &l_Lean_Fmt_Doc_nl___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_nl___redArg___closed__1);
return v___x_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl___redArg___boxed(lean_object* v___dummy_2440_){
_start:
{
lean_object* v_res_2441_; 
v_res_2441_ = l_Lean_Fmt_Doc_nl___redArg();
return v_res_2441_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_nl___closed__0(void){
_start:
{
lean_object* v___x_2442_; 
v___x_2442_ = l_Lean_Fmt_Doc_nl___redArg();
return v___x_2442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl(lean_object* v_00_u03c4_2443_){
_start:
{
lean_object* v___x_2444_; 
v___x_2444_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
return v___x_2444_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_break___redArg___closed__0(void){
_start:
{
lean_object* v___x_2445_; lean_object* v___x_2446_; 
v___x_2445_ = ((lean_object*)(l_Lean_Fmt_Doc_empty___redArg___closed__0));
v___x_2446_ = l_Lean_Fmt_Doc_newline___override___redArg(v___x_2445_);
return v___x_2446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break___redArg(){
_start:
{
lean_object* v___x_2448_; 
v___x_2448_ = lean_obj_once(&l_Lean_Fmt_Doc_break___redArg___closed__0, &l_Lean_Fmt_Doc_break___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_break___redArg___closed__0);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break___redArg___boxed(lean_object* v___dummy_2449_){
_start:
{
lean_object* v_res_2450_; 
v_res_2450_ = l_Lean_Fmt_Doc_break___redArg();
return v_res_2450_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_break___closed__0(void){
_start:
{
lean_object* v___x_2451_; 
v___x_2451_ = l_Lean_Fmt_Doc_break___redArg();
return v___x_2451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break(lean_object* v_00_u03c4_2452_){
_start:
{
lean_object* v___x_2453_; 
v___x_2453_ = lean_obj_once(&l_Lean_Fmt_Doc_break___closed__0, &l_Lean_Fmt_Doc_break___closed__0_once, _init_l_Lean_Fmt_Doc_break___closed__0);
return v___x_2453_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_hardNl___redArg___closed__0(void){
_start:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; 
v___x_2454_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v___x_2455_ = l_Lean_Fmt_Doc_unflattenable___override___redArg(v___x_2454_);
return v___x_2455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl___redArg(){
_start:
{
lean_object* v___x_2457_; 
v___x_2457_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___redArg___closed__0, &l_Lean_Fmt_Doc_hardNl___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___redArg___closed__0);
return v___x_2457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl___redArg___boxed(lean_object* v___dummy_2458_){
_start:
{
lean_object* v_res_2459_; 
v_res_2459_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v_res_2459_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_hardNl___closed__0(void){
_start:
{
lean_object* v___x_2460_; 
v___x_2460_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_2460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl(lean_object* v_00_u03c4_2461_){
_start:
{
lean_object* v___x_2462_; 
v___x_2462_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
return v___x_2462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nested___redArg(lean_object* v_d_2463_){
_start:
{
lean_object* v___x_2464_; uint8_t v___x_2465_; lean_object* v___x_2466_; 
v___x_2464_ = lean_unsigned_to_nat(2u);
v___x_2465_ = 0;
v___x_2466_ = l_Lean_Fmt_Doc_indented___override___redArg(v___x_2464_, v___x_2465_, v_d_2463_);
return v___x_2466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nested(lean_object* v_00_u03c4_2467_, lean_object* v_d_2468_){
_start:
{
lean_object* v___x_2469_; 
v___x_2469_ = l_Lean_Fmt_Doc_nested___redArg(v_d_2468_);
return v___x_2469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNested___redArg(lean_object* v_d_2470_){
_start:
{
lean_object* v___x_2471_; uint8_t v___x_2472_; lean_object* v___x_2473_; 
v___x_2471_ = lean_unsigned_to_nat(2u);
v___x_2472_ = 1;
v___x_2473_ = l_Lean_Fmt_Doc_indented___override___redArg(v___x_2471_, v___x_2472_, v_d_2470_);
return v___x_2473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNested(lean_object* v_00_u03c4_2474_, lean_object* v_d_2475_){
_start:
{
lean_object* v___x_2476_; 
v___x_2476_ = l_Lean_Fmt_Doc_hardNested___redArg(v_d_2475_);
return v___x_2476_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(lean_object* v_a_2477_, lean_object* v_b_2478_){
_start:
{
lean_object* v_array_2479_; lean_object* v_start_2480_; lean_object* v_stop_2481_; lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2494_; 
v_array_2479_ = lean_ctor_get(v_a_2477_, 0);
v_start_2480_ = lean_ctor_get(v_a_2477_, 1);
v_stop_2481_ = lean_ctor_get(v_a_2477_, 2);
v_isSharedCheck_2494_ = !lean_is_exclusive(v_a_2477_);
if (v_isSharedCheck_2494_ == 0)
{
v___x_2483_ = v_a_2477_;
v_isShared_2484_ = v_isSharedCheck_2494_;
goto v_resetjp_2482_;
}
else
{
lean_inc(v_stop_2481_);
lean_inc(v_start_2480_);
lean_inc(v_array_2479_);
lean_dec(v_a_2477_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2494_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
uint8_t v___x_2485_; 
v___x_2485_ = lean_nat_dec_lt(v_start_2480_, v_stop_2481_);
if (v___x_2485_ == 0)
{
lean_del_object(v___x_2483_);
lean_dec(v_stop_2481_);
lean_dec(v_start_2480_);
lean_dec_ref(v_array_2479_);
return v_b_2478_;
}
else
{
lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2489_; 
v___x_2486_ = lean_unsigned_to_nat(1u);
v___x_2487_ = lean_nat_add(v_start_2480_, v___x_2486_);
lean_inc_ref(v_array_2479_);
if (v_isShared_2484_ == 0)
{
lean_ctor_set(v___x_2483_, 1, v___x_2487_);
v___x_2489_ = v___x_2483_;
goto v_reusejp_2488_;
}
else
{
lean_object* v_reuseFailAlloc_2493_; 
v_reuseFailAlloc_2493_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2493_, 0, v_array_2479_);
lean_ctor_set(v_reuseFailAlloc_2493_, 1, v___x_2487_);
lean_ctor_set(v_reuseFailAlloc_2493_, 2, v_stop_2481_);
v___x_2489_ = v_reuseFailAlloc_2493_;
goto v_reusejp_2488_;
}
v_reusejp_2488_:
{
lean_object* v___x_2490_; lean_object* v___x_2491_; 
v___x_2490_ = lean_array_fget(v_array_2479_, v_start_2480_);
lean_dec(v_start_2480_);
lean_dec_ref(v_array_2479_);
v___x_2491_ = l_Lean_Fmt_Doc_either___override___redArg(v_b_2478_, v___x_2490_);
v_a_2477_ = v___x_2489_;
v_b_2478_ = v___x_2491_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_oneOf___redArg(lean_object* v_ds_2495_){
_start:
{
lean_object* v___x_2496_; lean_object* v___x_2497_; uint8_t v___x_2498_; 
v___x_2496_ = lean_unsigned_to_nat(0u);
v___x_2497_ = lean_array_get_size(v_ds_2495_);
v___x_2498_ = lean_nat_dec_lt(v___x_2496_, v___x_2497_);
if (v___x_2498_ == 0)
{
lean_object* v___x_2499_; 
lean_dec_ref(v_ds_2495_);
v___x_2499_ = lean_box(0);
return v___x_2499_;
}
else
{
lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2500_ = lean_array_fget(v_ds_2495_, v___x_2496_);
v___x_2501_ = lean_unsigned_to_nat(1u);
v___x_2502_ = l_Array_toSubarray___redArg(v_ds_2495_, v___x_2501_, v___x_2497_);
v___x_2503_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(v___x_2502_, v___x_2500_);
return v___x_2503_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_oneOf(lean_object* v_00_u03c4_2504_, lean_object* v_ds_2505_){
_start:
{
lean_object* v___x_2506_; 
v___x_2506_ = l_Lean_Fmt_Doc_oneOf___redArg(v_ds_2505_);
return v___x_2506_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0(lean_object* v_00_u03c4_2507_, lean_object* v_inst_2508_, lean_object* v_R_2509_, lean_object* v_a_2510_, lean_object* v_b_2511_, lean_object* v_c_2512_){
_start:
{
lean_object* v___x_2513_; 
v___x_2513_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(v_a_2510_, v_b_2511_);
return v___x_2513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg___lam__0(lean_object* v_d1_2514_, lean_object* v_d2_2515_){
_start:
{
uint8_t v___x_2516_; 
v___x_2516_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d1_2514_);
if (v___x_2516_ == 0)
{
uint8_t v___x_2517_; 
v___x_2517_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d2_2515_);
if (v___x_2517_ == 0)
{
lean_object* v___x_2518_; 
v___x_2518_ = l_Lean_Fmt_Doc_append___override___redArg(v_d1_2514_, v_d2_2515_);
return v___x_2518_;
}
else
{
lean_dec(v_d2_2515_);
return v_d1_2514_;
}
}
else
{
lean_dec(v_d1_2514_);
return v_d2_2515_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg(){
_start:
{
lean_object* v___f_2521_; 
v___f_2521_ = ((lean_object*)(l_Lean_Fmt_instAppendDoc___redArg___closed__0));
return v___f_2521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg___boxed(lean_object* v___dummy_2522_){
_start:
{
lean_object* v_res_2523_; 
v_res_2523_ = l_Lean_Fmt_instAppendDoc___redArg();
return v_res_2523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc(lean_object* v_00_u03c4_2524_){
_start:
{
lean_object* v___f_2525_; 
v___f_2525_ = ((lean_object*)(l_Lean_Fmt_instAppendDoc___redArg___closed__0));
return v___f_2525_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(lean_object* v_a_2526_, lean_object* v_b_2527_){
_start:
{
lean_object* v_array_2528_; lean_object* v_start_2529_; lean_object* v_stop_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2547_; 
v_array_2528_ = lean_ctor_get(v_a_2526_, 0);
v_start_2529_ = lean_ctor_get(v_a_2526_, 1);
v_stop_2530_ = lean_ctor_get(v_a_2526_, 2);
v_isSharedCheck_2547_ = !lean_is_exclusive(v_a_2526_);
if (v_isSharedCheck_2547_ == 0)
{
v___x_2532_ = v_a_2526_;
v_isShared_2533_ = v_isSharedCheck_2547_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_stop_2530_);
lean_inc(v_start_2529_);
lean_inc(v_array_2528_);
lean_dec(v_a_2526_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2547_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
uint8_t v___x_2534_; 
v___x_2534_ = lean_nat_dec_lt(v_start_2529_, v_stop_2530_);
if (v___x_2534_ == 0)
{
lean_del_object(v___x_2532_);
lean_dec(v_stop_2530_);
lean_dec(v_start_2529_);
lean_dec_ref(v_array_2528_);
return v_b_2527_;
}
else
{
lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2538_; 
v___x_2535_ = lean_unsigned_to_nat(1u);
v___x_2536_ = lean_nat_add(v_start_2529_, v___x_2535_);
lean_inc_ref(v_array_2528_);
if (v_isShared_2533_ == 0)
{
lean_ctor_set(v___x_2532_, 1, v___x_2536_);
v___x_2538_ = v___x_2532_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v_array_2528_);
lean_ctor_set(v_reuseFailAlloc_2546_, 1, v___x_2536_);
lean_ctor_set(v_reuseFailAlloc_2546_, 2, v_stop_2530_);
v___x_2538_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
lean_object* v___x_2539_; uint8_t v___x_2540_; 
v___x_2539_ = lean_array_fget(v_array_2528_, v_start_2529_);
lean_dec(v_start_2529_);
lean_dec_ref(v_array_2528_);
v___x_2540_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_b_2527_);
if (v___x_2540_ == 0)
{
uint8_t v___x_2541_; 
v___x_2541_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___x_2539_);
if (v___x_2541_ == 0)
{
lean_object* v___x_2542_; 
v___x_2542_ = l_Lean_Fmt_Doc_append___override___redArg(v_b_2527_, v___x_2539_);
v_a_2526_ = v___x_2538_;
v_b_2527_ = v___x_2542_;
goto _start;
}
else
{
lean_dec(v___x_2539_);
v_a_2526_ = v___x_2538_;
goto _start;
}
}
else
{
lean_dec(v_b_2527_);
v_a_2526_ = v___x_2538_;
v_b_2527_ = v___x_2539_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_join___redArg(lean_object* v_ds_2548_){
_start:
{
lean_object* v___x_2549_; lean_object* v___x_2550_; uint8_t v___x_2551_; 
v___x_2549_ = lean_unsigned_to_nat(0u);
v___x_2550_ = lean_array_get_size(v_ds_2548_);
v___x_2551_ = lean_nat_dec_lt(v___x_2549_, v___x_2550_);
if (v___x_2551_ == 0)
{
lean_object* v___x_2552_; 
lean_dec_ref(v_ds_2548_);
v___x_2552_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_2552_;
}
else
{
lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v___x_2553_ = lean_array_fget(v_ds_2548_, v___x_2549_);
v___x_2554_ = lean_unsigned_to_nat(1u);
v___x_2555_ = l_Array_toSubarray___redArg(v_ds_2548_, v___x_2554_, v___x_2550_);
v___x_2556_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(v___x_2555_, v___x_2553_);
return v___x_2556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_join(lean_object* v_00_u03c4_2557_, lean_object* v_ds_2558_){
_start:
{
lean_object* v___x_2559_; 
v___x_2559_ = l_Lean_Fmt_Doc_join___redArg(v_ds_2558_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0(lean_object* v_00_u03c4_2560_, lean_object* v_inst_2561_, lean_object* v_R_2562_, lean_object* v_a_2563_, lean_object* v_b_2564_, lean_object* v_c_2565_){
_start:
{
lean_object* v___x_2566_; 
v___x_2566_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(v_a_2563_, v_b_2564_);
return v___x_2566_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(lean_object* v_sep_2567_, lean_object* v_a_2568_, lean_object* v_b_2569_){
_start:
{
lean_object* v_array_2570_; lean_object* v_start_2571_; lean_object* v_stop_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2594_; 
v_array_2570_ = lean_ctor_get(v_a_2568_, 0);
v_start_2571_ = lean_ctor_get(v_a_2568_, 1);
v_stop_2572_ = lean_ctor_get(v_a_2568_, 2);
v_isSharedCheck_2594_ = !lean_is_exclusive(v_a_2568_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2574_ = v_a_2568_;
v_isShared_2575_ = v_isSharedCheck_2594_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_stop_2572_);
lean_inc(v_start_2571_);
lean_inc(v_array_2570_);
lean_dec(v_a_2568_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2594_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
uint8_t v___x_2576_; 
v___x_2576_ = lean_nat_dec_lt(v_start_2571_, v_stop_2572_);
if (v___x_2576_ == 0)
{
lean_del_object(v___x_2574_);
lean_dec(v_stop_2572_);
lean_dec(v_start_2571_);
lean_dec_ref(v_array_2570_);
lean_dec(v_sep_2567_);
return v_b_2569_;
}
else
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2580_; 
v___x_2577_ = lean_unsigned_to_nat(1u);
v___x_2578_ = lean_nat_add(v_start_2571_, v___x_2577_);
lean_inc_ref(v_array_2570_);
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 1, v___x_2578_);
v___x_2580_ = v___x_2574_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_array_2570_);
lean_ctor_set(v_reuseFailAlloc_2593_, 1, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2593_, 2, v_stop_2572_);
v___x_2580_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
lean_object* v___x_2581_; lean_object* v___y_2583_; uint8_t v___x_2590_; 
v___x_2581_ = lean_array_fget(v_array_2570_, v_start_2571_);
lean_dec(v_start_2571_);
lean_dec_ref(v_array_2570_);
v___x_2590_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_b_2569_);
if (v___x_2590_ == 0)
{
uint8_t v___x_2591_; 
v___x_2591_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_sep_2567_);
if (v___x_2591_ == 0)
{
lean_object* v___x_2592_; 
lean_inc(v_sep_2567_);
v___x_2592_ = l_Lean_Fmt_Doc_append___override___redArg(v_b_2569_, v_sep_2567_);
v___y_2583_ = v___x_2592_;
goto v___jp_2582_;
}
else
{
v___y_2583_ = v_b_2569_;
goto v___jp_2582_;
}
}
else
{
lean_dec(v_b_2569_);
lean_inc(v_sep_2567_);
v___y_2583_ = v_sep_2567_;
goto v___jp_2582_;
}
v___jp_2582_:
{
uint8_t v___x_2584_; 
v___x_2584_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___y_2583_);
if (v___x_2584_ == 0)
{
uint8_t v___x_2585_; 
v___x_2585_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___x_2581_);
if (v___x_2585_ == 0)
{
lean_object* v___x_2586_; 
v___x_2586_ = l_Lean_Fmt_Doc_append___override___redArg(v___y_2583_, v___x_2581_);
v_a_2568_ = v___x_2580_;
v_b_2569_ = v___x_2586_;
goto _start;
}
else
{
lean_dec(v___x_2581_);
v_a_2568_ = v___x_2580_;
v_b_2569_ = v___y_2583_;
goto _start;
}
}
else
{
lean_dec(v___y_2583_);
v_a_2568_ = v___x_2580_;
v_b_2569_ = v___x_2581_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_joinUsing___redArg(lean_object* v_sep_2595_, lean_object* v_ds_2596_){
_start:
{
lean_object* v___x_2597_; lean_object* v___x_2598_; uint8_t v___x_2599_; 
v___x_2597_ = lean_unsigned_to_nat(0u);
v___x_2598_ = lean_array_get_size(v_ds_2596_);
v___x_2599_ = lean_nat_dec_lt(v___x_2597_, v___x_2598_);
if (v___x_2599_ == 0)
{
lean_object* v___x_2600_; 
lean_dec_ref(v_ds_2596_);
lean_dec(v_sep_2595_);
v___x_2600_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_2600_;
}
else
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; 
v___x_2601_ = lean_array_fget(v_ds_2596_, v___x_2597_);
v___x_2602_ = lean_unsigned_to_nat(1u);
v___x_2603_ = l_Array_toSubarray___redArg(v_ds_2596_, v___x_2602_, v___x_2598_);
v___x_2604_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(v_sep_2595_, v___x_2603_, v___x_2601_);
return v___x_2604_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_joinUsing(lean_object* v_00_u03c4_2605_, lean_object* v_sep_2606_, lean_object* v_ds_2607_){
_start:
{
lean_object* v___x_2608_; 
v___x_2608_ = l_Lean_Fmt_Doc_joinUsing___redArg(v_sep_2606_, v_ds_2607_);
return v___x_2608_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0(lean_object* v_00_u03c4_2609_, lean_object* v_sep_2610_, lean_object* v_inst_2611_, lean_object* v_R_2612_, lean_object* v_a_2613_, lean_object* v_b_2614_, lean_object* v_c_2615_){
_start:
{
lean_object* v___x_2616_; 
v___x_2616_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(v_sep_2610_, v_a_2613_, v_b_2614_);
return v___x_2616_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(lean_object* v_upperBound_2617_, lean_object* v_sep_2618_, lean_object* v_ds_2619_, lean_object* v_a_2620_, lean_object* v_b_2621_){
_start:
{
uint8_t v___x_2622_; 
v___x_2622_ = lean_nat_dec_lt(v_a_2620_, v_upperBound_2617_);
if (v___x_2622_ == 0)
{
lean_dec(v_a_2620_);
lean_dec_ref(v_sep_2618_);
return v_b_2621_;
}
else
{
lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v_flat_2626_; lean_object* v_broken_2627_; lean_object* v_fst_2628_; lean_object* v_snd_2629_; lean_object* v___x_2631_; uint8_t v_isShared_2632_; uint8_t v_isSharedCheck_2664_; 
v___x_2623_ = lean_unsigned_to_nat(1u);
v___x_2624_ = lean_nat_sub(v_a_2620_, v___x_2623_);
lean_inc_ref(v_sep_2618_);
v___x_2625_ = lean_apply_1(v_sep_2618_, v___x_2624_);
v_flat_2626_ = lean_ctor_get(v___x_2625_, 0);
lean_inc(v_flat_2626_);
v_broken_2627_ = lean_ctor_get(v___x_2625_, 1);
lean_inc(v_broken_2627_);
lean_dec_ref(v___x_2625_);
v_fst_2628_ = lean_ctor_get(v_b_2621_, 0);
v_snd_2629_ = lean_ctor_get(v_b_2621_, 1);
v_isSharedCheck_2664_ = !lean_is_exclusive(v_b_2621_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2631_ = v_b_2621_;
v_isShared_2632_ = v_isSharedCheck_2664_;
goto v_resetjp_2630_;
}
else
{
lean_inc(v_snd_2629_);
lean_inc(v_fst_2628_);
lean_dec(v_b_2621_);
v___x_2631_ = lean_box(0);
v_isShared_2632_ = v_isSharedCheck_2664_;
goto v_resetjp_2630_;
}
v_resetjp_2630_:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2660_; 
v___x_2633_ = lean_array_fget_borrowed(v_ds_2619_, v_a_2620_);
v___x_2634_ = lean_unsigned_to_nat(2u);
v___x_2635_ = lean_mk_empty_array_with_capacity(v___x_2634_);
lean_inc(v_fst_2628_);
lean_inc_ref(v___x_2635_);
v___x_2636_ = lean_array_push(v___x_2635_, v_fst_2628_);
v___x_2637_ = lean_array_push(v___x_2636_, v_snd_2629_);
v___x_2638_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_2637_);
lean_inc_n(v___x_2633_, 2);
v___x_2639_ = l_Lean_Fmt_Doc_flattened___override___redArg(v___x_2633_);
v___x_2640_ = lean_unsigned_to_nat(3u);
v___x_2641_ = lean_mk_empty_array_with_capacity(v___x_2640_);
v___x_2642_ = lean_array_push(v___x_2641_, v_fst_2628_);
v___x_2643_ = lean_array_push(v___x_2642_, v_flat_2626_);
lean_inc(v___x_2639_);
v___x_2644_ = lean_array_push(v___x_2643_, v___x_2639_);
v___x_2645_ = l_Lean_Fmt_Doc_join___redArg(v___x_2644_);
v___x_2646_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
v___x_2647_ = lean_unsigned_to_nat(4u);
v___x_2648_ = lean_mk_empty_array_with_capacity(v___x_2647_);
v___x_2649_ = lean_array_push(v___x_2648_, v___x_2638_);
v___x_2650_ = lean_array_push(v___x_2649_, v_broken_2627_);
v___x_2651_ = lean_array_push(v___x_2650_, v___x_2646_);
lean_inc_ref(v___x_2651_);
v___x_2652_ = lean_array_push(v___x_2651_, v___x_2639_);
v___x_2653_ = l_Lean_Fmt_Doc_join___redArg(v___x_2652_);
v___x_2654_ = lean_array_push(v___x_2635_, v___x_2645_);
v___x_2655_ = lean_array_push(v___x_2654_, v___x_2653_);
v___x_2656_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_2655_);
v___x_2657_ = lean_array_push(v___x_2651_, v___x_2633_);
v___x_2658_ = l_Lean_Fmt_Doc_join___redArg(v___x_2657_);
if (v_isShared_2632_ == 0)
{
lean_ctor_set(v___x_2631_, 1, v___x_2658_);
lean_ctor_set(v___x_2631_, 0, v___x_2656_);
v___x_2660_ = v___x_2631_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v___x_2656_);
lean_ctor_set(v_reuseFailAlloc_2663_, 1, v___x_2658_);
v___x_2660_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
lean_object* v___x_2661_; 
v___x_2661_ = lean_nat_add(v_a_2620_, v___x_2623_);
lean_dec(v_a_2620_);
v_a_2620_ = v___x_2661_;
v_b_2621_ = v___x_2660_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg___boxed(lean_object* v_upperBound_2665_, lean_object* v_sep_2666_, lean_object* v_ds_2667_, lean_object* v_a_2668_, lean_object* v_b_2669_){
_start:
{
lean_object* v_res_2670_; 
v_res_2670_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v_upperBound_2665_, v_sep_2666_, v_ds_2667_, v_a_2668_, v_b_2669_);
lean_dec_ref(v_ds_2667_);
lean_dec(v_upperBound_2665_);
return v_res_2670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___redArg(lean_object* v_ds_2671_, lean_object* v_sep_2672_){
_start:
{
lean_object* v___x_2673_; lean_object* v___x_2674_; uint8_t v___x_2675_; 
v___x_2673_ = lean_array_get_size(v_ds_2671_);
v___x_2674_ = lean_unsigned_to_nat(0u);
v___x_2675_ = lean_nat_dec_eq(v___x_2673_, v___x_2674_);
if (v___x_2675_ == 0)
{
lean_object* v___x_2676_; lean_object* v_lastNotFlattened_2677_; lean_object* v___x_2678_; uint8_t v___x_2679_; 
v___x_2676_ = lean_box(0);
v_lastNotFlattened_2677_ = lean_array_get_borrowed(v___x_2676_, v_ds_2671_, v___x_2674_);
v___x_2678_ = lean_unsigned_to_nat(1u);
v___x_2679_ = lean_nat_dec_eq(v___x_2673_, v___x_2678_);
if (v___x_2679_ == 0)
{
lean_object* v_lastFlattened_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v_fst_2683_; lean_object* v_snd_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; 
lean_inc_n(v_lastNotFlattened_2677_, 2);
v_lastFlattened_2680_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_lastNotFlattened_2677_);
v___x_2681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2681_, 0, v_lastFlattened_2680_);
lean_ctor_set(v___x_2681_, 1, v_lastNotFlattened_2677_);
v___x_2682_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v___x_2673_, v_sep_2672_, v_ds_2671_, v___x_2678_, v___x_2681_);
v_fst_2683_ = lean_ctor_get(v___x_2682_, 0);
lean_inc(v_fst_2683_);
v_snd_2684_ = lean_ctor_get(v___x_2682_, 1);
lean_inc(v_snd_2684_);
lean_dec_ref(v___x_2682_);
v___x_2685_ = lean_unsigned_to_nat(2u);
v___x_2686_ = lean_mk_empty_array_with_capacity(v___x_2685_);
v___x_2687_ = lean_array_push(v___x_2686_, v_fst_2683_);
v___x_2688_ = lean_array_push(v___x_2687_, v_snd_2684_);
v___x_2689_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_2688_);
return v___x_2689_;
}
else
{
lean_dec_ref(v_sep_2672_);
lean_inc(v_lastNotFlattened_2677_);
return v_lastNotFlattened_2677_;
}
}
else
{
lean_object* v___x_2690_; 
lean_dec_ref(v_sep_2672_);
v___x_2690_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_2690_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___redArg___boxed(lean_object* v_ds_2691_, lean_object* v_sep_2692_){
_start:
{
lean_object* v_res_2693_; 
v_res_2693_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_2691_, v_sep_2692_);
lean_dec_ref(v_ds_2691_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith(lean_object* v_00_u03c4_2694_, lean_object* v_ds_2695_, lean_object* v_sep_2696_){
_start:
{
lean_object* v___x_2697_; 
v___x_2697_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_2695_, v_sep_2696_);
return v___x_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___boxed(lean_object* v_00_u03c4_2698_, lean_object* v_ds_2699_, lean_object* v_sep_2700_){
_start:
{
lean_object* v_res_2701_; 
v_res_2701_ = l_Lean_Fmt_Doc_fillWith(v_00_u03c4_2698_, v_ds_2699_, v_sep_2700_);
lean_dec_ref(v_ds_2699_);
return v_res_2701_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0(lean_object* v_00_u03c4_2702_, lean_object* v_upperBound_2703_, lean_object* v_sep_2704_, lean_object* v_ds_2705_, lean_object* v_inst_2706_, lean_object* v_R_2707_, lean_object* v_a_2708_, lean_object* v_b_2709_, lean_object* v_c_2710_){
_start:
{
lean_object* v___x_2711_; 
v___x_2711_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v_upperBound_2703_, v_sep_2704_, v_ds_2705_, v_a_2708_, v_b_2709_);
return v___x_2711_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___boxed(lean_object* v_00_u03c4_2712_, lean_object* v_upperBound_2713_, lean_object* v_sep_2714_, lean_object* v_ds_2715_, lean_object* v_inst_2716_, lean_object* v_R_2717_, lean_object* v_a_2718_, lean_object* v_b_2719_, lean_object* v_c_2720_){
_start:
{
lean_object* v_res_2721_; 
v_res_2721_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0(v_00_u03c4_2712_, v_upperBound_2713_, v_sep_2714_, v_ds_2715_, v_inst_2716_, v_R_2717_, v_a_2718_, v_b_2719_, v_c_2720_);
lean_dec_ref(v_ds_2715_);
lean_dec(v_upperBound_2713_);
return v_res_2721_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2722_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_2723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2723_, 0, v___x_2722_);
lean_ctor_set(v___x_2723_, 1, v___x_2722_);
return v___x_2723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0(lean_object* v_x_2724_){
_start:
{
lean_object* v___x_2725_; 
v___x_2725_ = lean_obj_once(&l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0);
return v___x_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0___boxed(lean_object* v_x_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l_Lean_Fmt_Doc_fill___redArg___lam__0(v_x_2726_);
lean_dec(v_x_2726_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg(lean_object* v_ds_2729_){
_start:
{
lean_object* v___f_2730_; lean_object* v___x_2731_; 
v___f_2730_ = ((lean_object*)(l_Lean_Fmt_Doc_fill___redArg___closed__0));
v___x_2731_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_2729_, v___f_2730_);
return v___x_2731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___boxed(lean_object* v_ds_2732_){
_start:
{
lean_object* v_res_2733_; 
v_res_2733_ = l_Lean_Fmt_Doc_fill___redArg(v_ds_2732_);
lean_dec_ref(v_ds_2732_);
return v_res_2733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill(lean_object* v_00_u03c4_2734_, lean_object* v_ds_2735_){
_start:
{
lean_object* v___x_2736_; 
v___x_2736_ = l_Lean_Fmt_Doc_fill___redArg(v_ds_2735_);
return v___x_2736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___boxed(lean_object* v_00_u03c4_2737_, lean_object* v_ds_2738_){
_start:
{
lean_object* v_res_2739_; 
v_res_2739_ = l_Lean_Fmt_Doc_fill(v_00_u03c4_2737_, v_ds_2738_);
lean_dec_ref(v_ds_2738_);
return v_res_2739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___lam__0(lean_object* v_sep_2740_, lean_object* v_x_2741_){
_start:
{
lean_object* v___x_2742_; 
lean_inc(v_sep_2740_);
v___x_2742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2742_, 0, v_sep_2740_);
lean_ctor_set(v___x_2742_, 1, v_sep_2740_);
return v___x_2742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___lam__0___boxed(lean_object* v_sep_2743_, lean_object* v_x_2744_){
_start:
{
lean_object* v_res_2745_; 
v_res_2745_ = l_Lean_Fmt_Doc_fillUsing___redArg___lam__0(v_sep_2743_, v_x_2744_);
lean_dec(v_x_2744_);
return v_res_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg(lean_object* v_sep_2746_, lean_object* v_ds_2747_){
_start:
{
lean_object* v___f_2748_; lean_object* v___x_2749_; 
v___f_2748_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillUsing___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2748_, 0, v_sep_2746_);
v___x_2749_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_2747_, v___f_2748_);
return v___x_2749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___boxed(lean_object* v_sep_2750_, lean_object* v_ds_2751_){
_start:
{
lean_object* v_res_2752_; 
v_res_2752_ = l_Lean_Fmt_Doc_fillUsing___redArg(v_sep_2750_, v_ds_2751_);
lean_dec_ref(v_ds_2751_);
return v_res_2752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing(lean_object* v_00_u03c4_2753_, lean_object* v_sep_2754_, lean_object* v_ds_2755_){
_start:
{
lean_object* v___x_2756_; 
v___x_2756_ = l_Lean_Fmt_Doc_fillUsing___redArg(v_sep_2754_, v_ds_2755_);
return v___x_2756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___boxed(lean_object* v_00_u03c4_2757_, lean_object* v_sep_2758_, lean_object* v_ds_2759_){
_start:
{
lean_object* v_res_2760_; 
v_res_2760_ = l_Lean_Fmt_Doc_fillUsing(v_00_u03c4_2757_, v_sep_2758_, v_ds_2759_);
lean_dec_ref(v_ds_2759_);
return v_res_2760_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2761_; lean_object* v___x_2762_; 
v___x_2761_ = ((lean_object*)(l_Lean_Fmt_Doc_nl___redArg___closed__0));
v___x_2762_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_2761_);
return v___x_2762_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; 
v___x_2763_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_2764_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v___x_2765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2765_, 0, v___x_2764_);
lean_ctor_set(v___x_2765_, 1, v___x_2763_);
return v___x_2765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0(lean_object* v_x_2766_){
_start:
{
lean_object* v___x_2767_; 
v___x_2767_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1);
return v___x_2767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___boxed(lean_object* v_x_2768_){
_start:
{
lean_object* v_res_2769_; 
v_res_2769_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0(v_x_2768_);
lean_dec(v_x_2768_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg(lean_object* v_ds_2771_){
_start:
{
lean_object* v___f_2772_; lean_object* v___x_2773_; 
v___f_2772_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpace___redArg___closed__0));
v___x_2773_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_2771_, v___f_2772_);
return v___x_2773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___boxed(lean_object* v_ds_2774_){
_start:
{
lean_object* v_res_2775_; 
v_res_2775_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_ds_2774_);
lean_dec_ref(v_ds_2774_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace(lean_object* v_00_u03c4_2776_, lean_object* v_ds_2777_){
_start:
{
lean_object* v___x_2778_; 
v___x_2778_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_ds_2777_);
return v___x_2778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___boxed(lean_object* v_00_u03c4_2779_, lean_object* v_ds_2780_){
_start:
{
lean_object* v_res_2781_; 
v_res_2781_ = l_Lean_Fmt_Doc_fillUsingSpace(v_00_u03c4_2779_, v_ds_2780_);
lean_dec_ref(v_ds_2780_);
return v_res_2781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0(uint8_t v___x_2782_, lean_object* v___y_2783_, lean_object* v_sep_2784_, lean_object* v_boundarySep_2785_, lean_object* v_i_2786_){
_start:
{
lean_object* v___y_2788_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; uint8_t v___x_2795_; 
v___x_2791_ = lean_unsigned_to_nat(1u);
v___x_2792_ = lean_nat_add(v_i_2786_, v___x_2791_);
v___x_2793_ = lean_box(v___x_2782_);
v___x_2794_ = lean_array_get(v___x_2793_, v___y_2783_, v___x_2792_);
lean_dec(v___x_2792_);
lean_dec(v___x_2793_);
v___x_2795_ = lean_unbox(v___x_2794_);
lean_dec(v___x_2794_);
if (v___x_2795_ == 0)
{
lean_dec(v_boundarySep_2785_);
v___y_2788_ = v_sep_2784_;
goto v___jp_2787_;
}
else
{
lean_dec(v_sep_2784_);
v___y_2788_ = v_boundarySep_2785_;
goto v___jp_2787_;
}
v___jp_2787_:
{
lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2789_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_2790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2790_, 0, v___y_2788_);
lean_ctor_set(v___x_2790_, 1, v___x_2789_);
return v___x_2790_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0___boxed(lean_object* v___x_2796_, lean_object* v___y_2797_, lean_object* v_sep_2798_, lean_object* v_boundarySep_2799_, lean_object* v_i_2800_){
_start:
{
uint8_t v___x_353__boxed_2801_; lean_object* v_res_2802_; 
v___x_353__boxed_2801_ = lean_unbox(v___x_2796_);
v_res_2802_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0(v___x_353__boxed_2801_, v___y_2797_, v_sep_2798_, v_boundarySep_2799_, v_i_2800_);
lean_dec(v_i_2800_);
lean_dec_ref(v___y_2797_);
return v_res_2802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(size_t v_sz_2803_, size_t v_i_2804_, lean_object* v_bs_2805_){
_start:
{
uint8_t v___x_2806_; 
v___x_2806_ = lean_usize_dec_lt(v_i_2804_, v_sz_2803_);
if (v___x_2806_ == 0)
{
return v_bs_2805_;
}
else
{
lean_object* v___x_2807_; lean_object* v_bs_x27_2808_; lean_object* v___x_2809_; uint8_t v___x_2810_; size_t v___x_2811_; size_t v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; 
v___x_2807_ = lean_unsigned_to_nat(0u);
v_bs_x27_2808_ = lean_array_uset(v_bs_2805_, v_i_2804_, v___x_2807_);
v___x_2809_ = lean_usize_to_nat(v_i_2804_);
v___x_2810_ = lean_nat_dec_eq(v___x_2809_, v___x_2807_);
lean_dec(v___x_2809_);
v___x_2811_ = ((size_t)1ULL);
v___x_2812_ = lean_usize_add(v_i_2804_, v___x_2811_);
v___x_2813_ = lean_box(v___x_2810_);
v___x_2814_ = lean_array_uset(v_bs_x27_2808_, v_i_2804_, v___x_2813_);
v_i_2804_ = v___x_2812_;
v_bs_2805_ = v___x_2814_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg___boxed(lean_object* v_sz_2816_, lean_object* v_i_2817_, lean_object* v_bs_2818_){
_start:
{
size_t v_sz_boxed_2819_; size_t v_i_boxed_2820_; lean_object* v_res_2821_; 
v_sz_boxed_2819_ = lean_unbox_usize(v_sz_2816_);
lean_dec(v_sz_2816_);
v_i_boxed_2820_ = lean_unbox_usize(v_i_2817_);
lean_dec(v_i_2817_);
v_res_2821_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_boxed_2819_, v_i_boxed_2820_, v_bs_2818_);
return v_res_2821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(lean_object* v_as_2822_, size_t v_i_2823_, size_t v_stop_2824_, lean_object* v_b_2825_){
_start:
{
uint8_t v___x_2826_; 
v___x_2826_ = lean_usize_dec_eq(v_i_2823_, v_stop_2824_);
if (v___x_2826_ == 0)
{
lean_object* v___x_2827_; size_t v_sz_2828_; size_t v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; size_t v___x_2832_; size_t v___x_2833_; 
v___x_2827_ = lean_array_uget_borrowed(v_as_2822_, v_i_2823_);
v_sz_2828_ = lean_array_size(v___x_2827_);
v___x_2829_ = ((size_t)0ULL);
lean_inc(v___x_2827_);
v___x_2830_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_2828_, v___x_2829_, v___x_2827_);
v___x_2831_ = l_Array_append___redArg(v_b_2825_, v___x_2830_);
lean_dec_ref(v___x_2830_);
v___x_2832_ = ((size_t)1ULL);
v___x_2833_ = lean_usize_add(v_i_2823_, v___x_2832_);
v_i_2823_ = v___x_2833_;
v_b_2825_ = v___x_2831_;
goto _start;
}
else
{
return v_b_2825_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg___boxed(lean_object* v_as_2835_, lean_object* v_i_2836_, lean_object* v_stop_2837_, lean_object* v_b_2838_){
_start:
{
size_t v_i_boxed_2839_; size_t v_stop_boxed_2840_; lean_object* v_res_2841_; 
v_i_boxed_2839_ = lean_unbox_usize(v_i_2836_);
lean_dec(v_i_2836_);
v_stop_boxed_2840_ = lean_unbox_usize(v_stop_2837_);
lean_dec(v_stop_2837_);
v_res_2841_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_as_2835_, v_i_boxed_2839_, v_stop_boxed_2840_, v_b_2838_);
lean_dec_ref(v_as_2835_);
return v_res_2841_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(lean_object* v_as_2842_, size_t v_i_2843_, size_t v_stop_2844_, lean_object* v_b_2845_){
_start:
{
uint8_t v___x_2846_; 
v___x_2846_ = lean_usize_dec_eq(v_i_2843_, v_stop_2844_);
if (v___x_2846_ == 0)
{
lean_object* v___x_2847_; lean_object* v___x_2848_; size_t v___x_2849_; size_t v___x_2850_; 
v___x_2847_ = lean_array_uget_borrowed(v_as_2842_, v_i_2843_);
v___x_2848_ = l_Array_append___redArg(v_b_2845_, v___x_2847_);
v___x_2849_ = ((size_t)1ULL);
v___x_2850_ = lean_usize_add(v_i_2843_, v___x_2849_);
v_i_2843_ = v___x_2850_;
v_b_2845_ = v___x_2848_;
goto _start;
}
else
{
return v_b_2845_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg___boxed(lean_object* v_as_2852_, lean_object* v_i_2853_, lean_object* v_stop_2854_, lean_object* v_b_2855_){
_start:
{
size_t v_i_boxed_2856_; size_t v_stop_boxed_2857_; lean_object* v_res_2858_; 
v_i_boxed_2856_ = lean_unbox_usize(v_i_2853_);
lean_dec(v_i_2853_);
v_stop_boxed_2857_ = lean_unbox_usize(v_stop_2854_);
lean_dec(v_stop_2854_);
v_res_2858_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_as_2852_, v_i_boxed_2856_, v_stop_boxed_2857_, v_b_2855_);
lean_dec_ref(v_as_2852_);
return v_res_2858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(lean_object* v_boundaryPenalty_2863_, lean_object* v_dss_2864_){
_start:
{
uint8_t v___x_2865_; lean_object* v___y_2867_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; uint8_t v___x_2884_; 
v___x_2865_ = 0;
v___x_2881_ = lean_unsigned_to_nat(0u);
v___x_2882_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__1));
v___x_2883_ = lean_array_get_size(v_dss_2864_);
v___x_2884_ = lean_nat_dec_lt(v___x_2881_, v___x_2883_);
if (v___x_2884_ == 0)
{
v___y_2867_ = v___x_2882_;
goto v___jp_2866_;
}
else
{
size_t v___x_2885_; size_t v___x_2886_; lean_object* v___x_2887_; 
v___x_2885_ = ((size_t)0ULL);
v___x_2886_ = lean_usize_of_nat(v___x_2883_);
v___x_2887_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_dss_2864_, v___x_2885_, v___x_2886_, v___x_2882_);
v___y_2867_ = v___x_2887_;
goto v___jp_2866_;
}
v___jp_2866_:
{
lean_object* v_sep_2868_; lean_object* v_boundarySep_2869_; lean_object* v___x_2870_; lean_object* v___f_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; uint8_t v___x_2875_; 
v_sep_2868_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v_boundarySep_2869_ = l_Lean_Fmt_Doc_costing___override___redArg(v_boundaryPenalty_2863_, v_sep_2868_);
v___x_2870_ = lean_box(v___x_2865_);
v___f_2871_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2871_, 0, v___x_2870_);
lean_closure_set(v___f_2871_, 1, v___y_2867_);
lean_closure_set(v___f_2871_, 2, v_sep_2868_);
lean_closure_set(v___f_2871_, 3, v_boundarySep_2869_);
v___x_2872_ = lean_unsigned_to_nat(0u);
v___x_2873_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__0));
v___x_2874_ = lean_array_get_size(v_dss_2864_);
v___x_2875_ = lean_nat_dec_lt(v___x_2872_, v___x_2874_);
if (v___x_2875_ == 0)
{
lean_object* v___x_2876_; 
v___x_2876_ = l_Lean_Fmt_Doc_fillWith___redArg(v___x_2873_, v___f_2871_);
return v___x_2876_;
}
else
{
size_t v___x_2877_; size_t v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; 
v___x_2877_ = ((size_t)0ULL);
v___x_2878_ = lean_usize_of_nat(v___x_2874_);
v___x_2879_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_dss_2864_, v___x_2877_, v___x_2878_, v___x_2873_);
v___x_2880_ = l_Lean_Fmt_Doc_fillWith___redArg(v___x_2879_, v___f_2871_);
lean_dec_ref(v___x_2879_);
return v___x_2880_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___boxed(lean_object* v_boundaryPenalty_2888_, lean_object* v_dss_2889_){
_start:
{
lean_object* v_res_2890_; 
v_res_2890_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(v_boundaryPenalty_2888_, v_dss_2889_);
lean_dec_ref(v_dss_2889_);
return v_res_2890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries(lean_object* v_00_u03c4_2891_, lean_object* v_boundaryPenalty_2892_, lean_object* v_dss_2893_){
_start:
{
lean_object* v___x_2894_; 
v___x_2894_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(v_boundaryPenalty_2892_, v_dss_2893_);
return v___x_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___boxed(lean_object* v_00_u03c4_2895_, lean_object* v_boundaryPenalty_2896_, lean_object* v_dss_2897_){
_start:
{
lean_object* v_res_2898_; 
v_res_2898_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries(v_00_u03c4_2895_, v_boundaryPenalty_2896_, v_dss_2897_);
lean_dec_ref(v_dss_2897_);
return v_res_2898_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0(lean_object* v_00_u03c4_2899_, lean_object* v_as_2900_, size_t v_sz_2901_, size_t v_i_2902_, lean_object* v_bs_2903_){
_start:
{
lean_object* v___x_2904_; 
v___x_2904_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_2901_, v_i_2902_, v_bs_2903_);
return v___x_2904_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___boxed(lean_object* v_00_u03c4_2905_, lean_object* v_as_2906_, lean_object* v_sz_2907_, lean_object* v_i_2908_, lean_object* v_bs_2909_){
_start:
{
size_t v_sz_boxed_2910_; size_t v_i_boxed_2911_; lean_object* v_res_2912_; 
v_sz_boxed_2910_ = lean_unbox_usize(v_sz_2907_);
lean_dec(v_sz_2907_);
v_i_boxed_2911_ = lean_unbox_usize(v_i_2908_);
lean_dec(v_i_2908_);
v_res_2912_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0(v_00_u03c4_2905_, v_as_2906_, v_sz_boxed_2910_, v_i_boxed_2911_, v_bs_2909_);
lean_dec_ref(v_as_2906_);
return v_res_2912_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1(lean_object* v_00_u03c4_2913_, lean_object* v_as_2914_, size_t v_i_2915_, size_t v_stop_2916_, lean_object* v_b_2917_){
_start:
{
lean_object* v___x_2918_; 
v___x_2918_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_as_2914_, v_i_2915_, v_stop_2916_, v_b_2917_);
return v___x_2918_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___boxed(lean_object* v_00_u03c4_2919_, lean_object* v_as_2920_, lean_object* v_i_2921_, lean_object* v_stop_2922_, lean_object* v_b_2923_){
_start:
{
size_t v_i_boxed_2924_; size_t v_stop_boxed_2925_; lean_object* v_res_2926_; 
v_i_boxed_2924_ = lean_unbox_usize(v_i_2921_);
lean_dec(v_i_2921_);
v_stop_boxed_2925_ = lean_unbox_usize(v_stop_2922_);
lean_dec(v_stop_2922_);
v_res_2926_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1(v_00_u03c4_2919_, v_as_2920_, v_i_boxed_2924_, v_stop_boxed_2925_, v_b_2923_);
lean_dec_ref(v_as_2920_);
return v_res_2926_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2(lean_object* v_00_u03c4_2927_, lean_object* v_as_2928_, size_t v_i_2929_, size_t v_stop_2930_, lean_object* v_b_2931_){
_start:
{
lean_object* v___x_2932_; 
v___x_2932_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_as_2928_, v_i_2929_, v_stop_2930_, v_b_2931_);
return v___x_2932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___boxed(lean_object* v_00_u03c4_2933_, lean_object* v_as_2934_, lean_object* v_i_2935_, lean_object* v_stop_2936_, lean_object* v_b_2937_){
_start:
{
size_t v_i_boxed_2938_; size_t v_stop_boxed_2939_; lean_object* v_res_2940_; 
v_i_boxed_2938_ = lean_unbox_usize(v_i_2935_);
lean_dec(v_i_2935_);
v_stop_boxed_2939_ = lean_unbox_usize(v_stop_2936_);
lean_dec(v_stop_2936_);
v_res_2940_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2(v_00_u03c4_2933_, v_as_2934_, v_i_boxed_2938_, v_stop_boxed_2939_, v_b_2937_);
lean_dec_ref(v_as_2934_);
return v_res_2940_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
v___x_2941_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v___x_2942_ = lean_unsigned_to_nat(2u);
v___x_2943_ = lean_mk_empty_array_with_capacity(v___x_2942_);
v___x_2944_ = lean_array_push(v___x_2943_, v___x_2941_);
return v___x_2944_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; 
v___x_2945_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
v___x_2946_ = lean_unsigned_to_nat(2u);
v___x_2947_ = lean_mk_empty_array_with_capacity(v___x_2946_);
v___x_2948_ = lean_array_push(v___x_2947_, v___x_2945_);
return v___x_2948_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(lean_object* v_sep_2949_, lean_object* v_wrap_2950_, lean_object* v_as_2951_, size_t v_sz_2952_, size_t v_i_2953_, lean_object* v_b_2954_){
_start:
{
lean_object* v_a_2956_; uint8_t v___x_2960_; 
v___x_2960_ = lean_usize_dec_lt(v_i_2953_, v_sz_2952_);
if (v___x_2960_ == 0)
{
lean_dec_ref(v_wrap_2950_);
lean_dec_ref(v_sep_2949_);
return v_b_2954_;
}
else
{
lean_object* v_a_2961_; lean_object* v_fst_2962_; lean_object* v_snd_2963_; lean_object* v_fst_2964_; lean_object* v_snd_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_3013_; 
v_a_2961_ = lean_array_uget_borrowed(v_as_2951_, v_i_2953_);
v_fst_2962_ = lean_ctor_get(v_a_2961_, 0);
v_snd_2963_ = lean_ctor_get(v_a_2961_, 1);
v_fst_2964_ = lean_ctor_get(v_b_2954_, 0);
v_snd_2965_ = lean_ctor_get(v_b_2954_, 1);
v_isSharedCheck_3013_ = !lean_is_exclusive(v_b_2954_);
if (v_isSharedCheck_3013_ == 0)
{
v___x_2967_ = v_b_2954_;
v_isShared_2968_ = v_isSharedCheck_3013_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_snd_2965_);
lean_inc(v_fst_2964_);
lean_dec(v_b_2954_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_3013_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; 
v___x_2969_ = lean_unsigned_to_nat(2u);
v___x_2970_ = lean_mk_empty_array_with_capacity(v___x_2969_);
lean_inc(v_fst_2964_);
lean_inc_ref(v___x_2970_);
v___x_2971_ = lean_array_push(v___x_2970_, v_fst_2964_);
v___x_2972_ = lean_array_push(v___x_2971_, v_snd_2965_);
v___x_2973_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_2972_);
lean_inc_ref(v_sep_2949_);
lean_inc(v_snd_2963_);
v___x_2974_ = lean_apply_1(v_sep_2949_, v_snd_2963_);
if (!lean_is_scalar(v___x_2974_))
{
lean_object* v_val_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3011_; 
v_val_2989_ = lean_ctor_get(v___x_2974_, 0);
lean_inc(v_val_2989_);
lean_dec_ref_known(v___x_2974_, 1);
v___x_2990_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1);
v___x_2991_ = lean_array_push(v___x_2990_, v___x_2973_);
v___x_2992_ = l_Lean_Fmt_Doc_join___redArg(v___x_2991_);
lean_inc_ref_n(v_wrap_2950_, 2);
v___x_2993_ = lean_apply_1(v_wrap_2950_, v___x_2992_);
lean_inc_n(v_fst_2962_, 2);
v___x_2994_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_fst_2962_);
lean_inc_ref_n(v___x_2970_, 3);
v___x_2995_ = lean_array_push(v___x_2970_, v_val_2989_);
v___x_2996_ = lean_array_push(v___x_2995_, v_fst_2964_);
v___x_2997_ = l_Lean_Fmt_Doc_join___redArg(v___x_2996_);
v___x_2998_ = lean_apply_1(v_wrap_2950_, v___x_2997_);
v___x_2999_ = lean_array_push(v___x_2970_, v___x_2994_);
lean_inc_ref(v___x_2999_);
v___x_3000_ = lean_array_push(v___x_2999_, v___x_2998_);
v___x_3001_ = l_Lean_Fmt_Doc_join___redArg(v___x_3000_);
lean_inc(v___x_2993_);
v___x_3002_ = lean_array_push(v___x_2999_, v___x_2993_);
v___x_3003_ = l_Lean_Fmt_Doc_join___redArg(v___x_3002_);
v___x_3004_ = lean_array_push(v___x_2970_, v___x_3001_);
v___x_3005_ = lean_array_push(v___x_3004_, v___x_3003_);
v___x_3006_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3005_);
v___x_3007_ = lean_array_push(v___x_2970_, v_fst_2962_);
v___x_3008_ = lean_array_push(v___x_3007_, v___x_2993_);
v___x_3009_ = l_Lean_Fmt_Doc_join___redArg(v___x_3008_);
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 1, v___x_3009_);
lean_ctor_set(v___x_2967_, 0, v___x_3006_);
v___x_3011_ = v___x_2967_;
goto v_reusejp_3010_;
}
else
{
lean_object* v_reuseFailAlloc_3012_; 
v_reuseFailAlloc_3012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3012_, 0, v___x_3006_);
lean_ctor_set(v_reuseFailAlloc_3012_, 1, v___x_3009_);
v___x_3011_ = v_reuseFailAlloc_3012_;
goto v_reusejp_3010_;
}
v_reusejp_3010_:
{
v_a_2956_ = v___x_3011_;
goto v___jp_2955_;
}
}
else
{
lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2987_; 
lean_dec(v_fst_2964_);
v___x_2975_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0);
v___x_2976_ = lean_array_push(v___x_2975_, v___x_2973_);
v___x_2977_ = l_Lean_Fmt_Doc_join___redArg(v___x_2976_);
lean_inc_ref(v_wrap_2950_);
v___x_2978_ = lean_apply_1(v_wrap_2950_, v___x_2977_);
lean_inc_n(v_fst_2962_, 2);
v___x_2979_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_fst_2962_);
lean_inc_ref(v___x_2970_);
v___x_2980_ = lean_array_push(v___x_2970_, v___x_2979_);
lean_inc(v___x_2978_);
v___x_2981_ = lean_array_push(v___x_2980_, v___x_2978_);
v___x_2982_ = l_Lean_Fmt_Doc_join___redArg(v___x_2981_);
v___x_2983_ = lean_array_push(v___x_2970_, v_fst_2962_);
v___x_2984_ = lean_array_push(v___x_2983_, v___x_2978_);
v___x_2985_ = l_Lean_Fmt_Doc_join___redArg(v___x_2984_);
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 1, v___x_2985_);
lean_ctor_set(v___x_2967_, 0, v___x_2982_);
v___x_2987_ = v___x_2967_;
goto v_reusejp_2986_;
}
else
{
lean_object* v_reuseFailAlloc_2988_; 
v_reuseFailAlloc_2988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2988_, 0, v___x_2982_);
lean_ctor_set(v_reuseFailAlloc_2988_, 1, v___x_2985_);
v___x_2987_ = v_reuseFailAlloc_2988_;
goto v_reusejp_2986_;
}
v_reusejp_2986_:
{
v_a_2956_ = v___x_2987_;
goto v___jp_2955_;
}
}
}
}
v___jp_2955_:
{
size_t v___x_2957_; size_t v___x_2958_; 
v___x_2957_ = ((size_t)1ULL);
v___x_2958_ = lean_usize_add(v_i_2953_, v___x_2957_);
v_i_2953_ = v___x_2958_;
v_b_2954_ = v_a_2956_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___boxed(lean_object* v_sep_3014_, lean_object* v_wrap_3015_, lean_object* v_as_3016_, lean_object* v_sz_3017_, lean_object* v_i_3018_, lean_object* v_b_3019_){
_start:
{
size_t v_sz_boxed_3020_; size_t v_i_boxed_3021_; lean_object* v_res_3022_; 
v_sz_boxed_3020_ = lean_unbox_usize(v_sz_3017_);
lean_dec(v_sz_3017_);
v_i_boxed_3021_ = lean_unbox_usize(v_i_3018_);
lean_dec(v_i_3018_);
v_res_3022_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3014_, v_wrap_3015_, v_as_3016_, v_sz_boxed_3020_, v_i_boxed_3021_, v_b_3019_);
lean_dec_ref(v_as_3016_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrappingWith___redArg(lean_object* v_ds_3023_, lean_object* v_wrap_3024_, lean_object* v_sep_3025_){
_start:
{
lean_object* v___x_3026_; lean_object* v___x_3027_; uint8_t v___x_3028_; 
v___x_3026_ = lean_array_get_size(v_ds_3023_);
v___x_3027_ = lean_unsigned_to_nat(0u);
v___x_3028_ = lean_nat_dec_eq(v___x_3026_, v___x_3027_);
if (v___x_3028_ == 0)
{
lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v_restNotFlattened_3032_; uint8_t v___x_3033_; 
v___x_3029_ = lean_box(0);
v___x_3030_ = lean_unsigned_to_nat(1u);
v___x_3031_ = lean_nat_sub(v___x_3026_, v___x_3030_);
v_restNotFlattened_3032_ = lean_array_get(v___x_3029_, v_ds_3023_, v___x_3031_);
lean_dec(v___x_3031_);
v___x_3033_ = lean_nat_dec_eq(v___x_3026_, v___x_3030_);
if (v___x_3033_ == 0)
{
lean_object* v_restFlattened_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; size_t v_sz_3039_; size_t v___x_3040_; lean_object* v___x_3041_; lean_object* v_fst_3042_; lean_object* v_snd_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; 
lean_inc(v_restNotFlattened_3032_);
v_restFlattened_3034_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_restNotFlattened_3032_);
v___x_3035_ = lean_array_pop(v_ds_3023_);
v___x_3036_ = l_Array_zipIdx___redArg(v___x_3035_, v___x_3027_);
v___x_3037_ = l_Array_reverse___redArg(v___x_3036_);
v___x_3038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3038_, 0, v_restFlattened_3034_);
lean_ctor_set(v___x_3038_, 1, v_restNotFlattened_3032_);
v_sz_3039_ = lean_array_size(v___x_3037_);
v___x_3040_ = ((size_t)0ULL);
v___x_3041_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3025_, v_wrap_3024_, v___x_3037_, v_sz_3039_, v___x_3040_, v___x_3038_);
lean_dec_ref(v___x_3037_);
v_fst_3042_ = lean_ctor_get(v___x_3041_, 0);
lean_inc(v_fst_3042_);
v_snd_3043_ = lean_ctor_get(v___x_3041_, 1);
lean_inc(v_snd_3043_);
lean_dec_ref(v___x_3041_);
v___x_3044_ = lean_unsigned_to_nat(2u);
v___x_3045_ = lean_mk_empty_array_with_capacity(v___x_3044_);
v___x_3046_ = lean_array_push(v___x_3045_, v_fst_3042_);
v___x_3047_ = lean_array_push(v___x_3046_, v_snd_3043_);
v___x_3048_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3047_);
return v___x_3048_;
}
else
{
lean_dec_ref(v_sep_3025_);
lean_dec_ref(v_wrap_3024_);
lean_dec_ref(v_ds_3023_);
return v_restNotFlattened_3032_;
}
}
else
{
lean_object* v___x_3049_; 
lean_dec_ref(v_sep_3025_);
lean_dec_ref(v_wrap_3024_);
lean_dec_ref(v_ds_3023_);
v___x_3049_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_3049_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrappingWith(lean_object* v_00_u03c4_3050_, lean_object* v_ds_3051_, lean_object* v_wrap_3052_, lean_object* v_sep_3053_){
_start:
{
lean_object* v___x_3054_; 
v___x_3054_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3051_, v_wrap_3052_, v_sep_3053_);
return v___x_3054_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0(lean_object* v_00_u03c4_3055_, lean_object* v_sep_3056_, lean_object* v_wrap_3057_, lean_object* v_as_3058_, size_t v_sz_3059_, size_t v_i_3060_, lean_object* v_b_3061_){
_start:
{
lean_object* v___x_3062_; 
v___x_3062_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3056_, v_wrap_3057_, v_as_3058_, v_sz_3059_, v_i_3060_, v_b_3061_);
return v___x_3062_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___boxed(lean_object* v_00_u03c4_3063_, lean_object* v_sep_3064_, lean_object* v_wrap_3065_, lean_object* v_as_3066_, lean_object* v_sz_3067_, lean_object* v_i_3068_, lean_object* v_b_3069_){
_start:
{
size_t v_sz_boxed_3070_; size_t v_i_boxed_3071_; lean_object* v_res_3072_; 
v_sz_boxed_3070_ = lean_unbox_usize(v_sz_3067_);
lean_dec(v_sz_3067_);
v_i_boxed_3071_ = lean_unbox_usize(v_i_3068_);
lean_dec(v_i_3068_);
v_res_3072_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0(v_00_u03c4_3063_, v_sep_3064_, v_wrap_3065_, v_as_3066_, v_sz_boxed_3070_, v_i_boxed_3071_, v_b_3069_);
lean_dec_ref(v_as_3066_);
return v_res_3072_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3073_; lean_object* v___x_3074_; 
v___x_3073_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3074_, 0, v___x_3073_);
return v___x_3074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0(lean_object* v_x_3075_){
_start:
{
lean_object* v___x_3076_; 
v___x_3076_ = lean_obj_once(&l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0);
return v___x_3076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___boxed(lean_object* v_x_3077_){
_start:
{
lean_object* v_res_3078_; 
v_res_3078_ = l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0(v_x_3077_);
lean_dec(v_x_3077_);
return v_res_3078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg(lean_object* v_ds_3080_, lean_object* v_wrap_3081_){
_start:
{
lean_object* v___f_3082_; lean_object* v___x_3083_; 
v___f_3082_ = ((lean_object*)(l_Lean_Fmt_Doc_fillWrapping___redArg___closed__0));
v___x_3083_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3080_, v_wrap_3081_, v___f_3082_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping(lean_object* v_00_u03c4_3084_, lean_object* v_ds_3085_, lean_object* v_wrap_3086_){
_start:
{
lean_object* v___x_3087_; 
v___x_3087_ = l_Lean_Fmt_Doc_fillWrapping___redArg(v_ds_3085_, v_wrap_3086_);
return v___x_3087_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3088_; lean_object* v___x_3089_; 
v___x_3088_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v___x_3089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3089_, 0, v___x_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0(lean_object* v_x_3090_){
_start:
{
lean_object* v___x_3091_; 
v___x_3091_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___boxed(lean_object* v_x_3092_){
_start:
{
lean_object* v_res_3093_; 
v_res_3093_ = l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0(v_x_3092_);
lean_dec(v_x_3092_);
return v_res_3093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(lean_object* v_ds_3095_, lean_object* v_wrap_3096_){
_start:
{
lean_object* v___f_3097_; lean_object* v___x_3098_; 
v___f_3097_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___closed__0));
v___x_3098_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3095_, v_wrap_3096_, v___f_3097_);
return v___x_3098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping(lean_object* v_00_u03c4_3099_, lean_object* v_ds_3100_, lean_object* v_wrap_3101_){
_start:
{
lean_object* v___x_3102_; 
v___x_3102_ = l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(v_ds_3100_, v_wrap_3101_);
return v___x_3102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable_default___redArg(lean_object* v_inst_3103_){
_start:
{
uint8_t v___x_3104_; lean_object* v___x_3105_; 
v___x_3104_ = 0;
v___x_3105_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3105_, 0, v_inst_3103_);
lean_ctor_set_uint8(v___x_3105_, sizeof(void*)*1, v___x_3104_);
return v___x_3105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable_default(lean_object* v_00_u03b1_3106_, lean_object* v_inst_3107_){
_start:
{
lean_object* v___x_3108_; 
v___x_3108_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3107_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable___redArg(lean_object* v_inst_3109_){
_start:
{
lean_object* v___x_3110_; 
v___x_3110_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3109_);
return v___x_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable(lean_object* v_a_3111_, lean_object* v_inst_3112_){
_start:
{
lean_object* v___x_3113_; 
v___x_3113_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3112_);
return v___x_3113_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(size_t v_sz_3114_, size_t v_i_3115_, lean_object* v_bs_3116_){
_start:
{
uint8_t v___x_3117_; 
v___x_3117_ = lean_usize_dec_lt(v_i_3115_, v_sz_3114_);
if (v___x_3117_ == 0)
{
return v_bs_3116_;
}
else
{
lean_object* v_v_3118_; lean_object* v_v_3119_; lean_object* v___x_3120_; lean_object* v_bs_x27_3121_; size_t v___x_3122_; size_t v___x_3123_; lean_object* v___x_3124_; 
v_v_3118_ = lean_array_uget_borrowed(v_bs_3116_, v_i_3115_);
v_v_3119_ = lean_ctor_get(v_v_3118_, 0);
lean_inc(v_v_3119_);
v___x_3120_ = lean_unsigned_to_nat(0u);
v_bs_x27_3121_ = lean_array_uset(v_bs_3116_, v_i_3115_, v___x_3120_);
v___x_3122_ = ((size_t)1ULL);
v___x_3123_ = lean_usize_add(v_i_3115_, v___x_3122_);
v___x_3124_ = lean_array_uset(v_bs_x27_3121_, v_i_3115_, v_v_3119_);
v_i_3115_ = v___x_3123_;
v_bs_3116_ = v___x_3124_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg___boxed(lean_object* v_sz_3126_, lean_object* v_i_3127_, lean_object* v_bs_3128_){
_start:
{
size_t v_sz_boxed_3129_; size_t v_i_boxed_3130_; lean_object* v_res_3131_; 
v_sz_boxed_3129_ = lean_unbox_usize(v_sz_3126_);
lean_dec(v_sz_3126_);
v_i_boxed_3130_ = lean_unbox_usize(v_i_3127_);
lean_dec(v_i_3127_);
v_res_3131_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_boxed_3129_, v_i_boxed_3130_, v_bs_3128_);
return v_res_3131_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(size_t v_sz_3132_, size_t v_i_3133_, lean_object* v_bs_3134_){
_start:
{
uint8_t v___x_3135_; 
v___x_3135_ = lean_usize_dec_lt(v_i_3133_, v_sz_3132_);
if (v___x_3135_ == 0)
{
return v_bs_3134_;
}
else
{
lean_object* v_v_3136_; lean_object* v___x_3137_; lean_object* v_bs_x27_3138_; size_t v_sz_3139_; size_t v___x_3140_; lean_object* v___x_3141_; size_t v___x_3142_; size_t v___x_3143_; lean_object* v___x_3144_; 
v_v_3136_ = lean_array_uget(v_bs_3134_, v_i_3133_);
v___x_3137_ = lean_unsigned_to_nat(0u);
v_bs_x27_3138_ = lean_array_uset(v_bs_3134_, v_i_3133_, v___x_3137_);
v_sz_3139_ = lean_array_size(v_v_3136_);
v___x_3140_ = ((size_t)0ULL);
v___x_3141_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_3139_, v___x_3140_, v_v_3136_);
v___x_3142_ = ((size_t)1ULL);
v___x_3143_ = lean_usize_add(v_i_3133_, v___x_3142_);
v___x_3144_ = lean_array_uset(v_bs_x27_3138_, v_i_3133_, v___x_3141_);
v_i_3133_ = v___x_3143_;
v_bs_3134_ = v___x_3144_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg___boxed(lean_object* v_sz_3146_, lean_object* v_i_3147_, lean_object* v_bs_3148_){
_start:
{
size_t v_sz_boxed_3149_; size_t v_i_boxed_3150_; lean_object* v_res_3151_; 
v_sz_boxed_3149_ = lean_unbox_usize(v_sz_3146_);
lean_dec(v_sz_3146_);
v_i_boxed_3150_ = lean_unbox_usize(v_i_3147_);
lean_dec(v_i_3147_);
v_res_3151_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_boxed_3149_, v_i_boxed_3150_, v_bs_3148_);
return v_res_3151_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(lean_object* v_a_3152_, lean_object* v_a_3153_){
_start:
{
if (!lean_is_scalar(v_a_3152_))
{
lean_object* v_head_3155_; lean_object* v_tail_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3165_; 
v_head_3155_ = lean_ctor_get(v_a_3152_, 0);
v_tail_3156_ = lean_ctor_get(v_a_3152_, 1);
v_isSharedCheck_3165_ = !lean_is_exclusive(v_a_3152_);
if (v_isSharedCheck_3165_ == 0)
{
v___x_3158_ = v_a_3152_;
v_isShared_3159_ = v_isSharedCheck_3165_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_tail_3156_);
lean_inc(v_head_3155_);
lean_dec(v_a_3152_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3165_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v___x_3160_; lean_object* v___x_3162_; 
v___x_3160_ = lean_array_mk(v_head_3155_);
if (v_isShared_3159_ == 0)
{
lean_ctor_set(v___x_3158_, 1, v_a_3153_);
lean_ctor_set(v___x_3158_, 0, v___x_3160_);
v___x_3162_ = v___x_3158_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3164_; 
v_reuseFailAlloc_3164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3164_, 0, v___x_3160_);
lean_ctor_set(v_reuseFailAlloc_3164_, 1, v_a_3153_);
v___x_3162_ = v_reuseFailAlloc_3164_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
v_a_3152_ = v_tail_3156_;
v_a_3153_ = v___x_3162_;
goto _start;
}
}
}
else
{
lean_object* v___x_3154_; 
v___x_3154_ = l_List_reverse___redArg(v_a_3153_);
return v___x_3154_;
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_){
_start:
{
if (!lean_is_scalar(v_a_3166_))
{
lean_object* v_head_3174_; lean_object* v_tail_3175_; lean_object* v___x_3177_; uint8_t v_isShared_3178_; uint8_t v_isSharedCheck_3191_; 
v_head_3174_ = lean_ctor_get(v_a_3166_, 0);
v_tail_3175_ = lean_ctor_get(v_a_3166_, 1);
v_isSharedCheck_3191_ = !lean_is_exclusive(v_a_3166_);
if (v_isSharedCheck_3191_ == 0)
{
v___x_3177_ = v_a_3166_;
v_isShared_3178_ = v_isSharedCheck_3191_;
goto v_resetjp_3176_;
}
else
{
lean_inc(v_tail_3175_);
lean_inc(v_head_3174_);
lean_dec(v_a_3166_);
v___x_3177_ = lean_box(0);
v_isShared_3178_ = v_isSharedCheck_3191_;
goto v_resetjp_3176_;
}
v_resetjp_3176_:
{
uint8_t v_allowFill_3187_; 
v_allowFill_3187_ = lean_ctor_get_uint8(v_a_3167_, sizeof(void*)*1);
if (v_allowFill_3187_ == 0)
{
goto v___jp_3179_;
}
else
{
uint8_t v_allowFill_3188_; 
v_allowFill_3188_ = lean_ctor_get_uint8(v_head_3174_, sizeof(void*)*1);
if (v_allowFill_3188_ == 0)
{
goto v___jp_3179_;
}
else
{
lean_object* v___x_3189_; 
lean_del_object(v___x_3177_);
v___x_3189_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3189_, 0, v_a_3167_);
lean_ctor_set(v___x_3189_, 1, v_a_3168_);
v_a_3166_ = v_tail_3175_;
v_a_3167_ = v_head_3174_;
v_a_3168_ = v___x_3189_;
goto _start;
}
}
v___jp_3179_:
{
lean_object* v___x_3180_; lean_object* v___x_3182_; 
v___x_3180_ = lean_box(0);
if (v_isShared_3178_ == 0)
{
lean_ctor_set(v___x_3177_, 1, v_a_3168_);
lean_ctor_set(v___x_3177_, 0, v_a_3167_);
v___x_3182_ = v___x_3177_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v_a_3167_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v_a_3168_);
v___x_3182_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; 
v___x_3183_ = l_List_reverse___redArg(v___x_3182_);
v___x_3184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3184_, 0, v___x_3183_);
lean_ctor_set(v___x_3184_, 1, v_a_3169_);
v_a_3166_ = v_tail_3175_;
v_a_3167_ = v_head_3174_;
v_a_3168_ = v___x_3180_;
v_a_3169_ = v___x_3184_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; 
v___x_3170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3170_, 0, v_a_3167_);
lean_ctor_set(v___x_3170_, 1, v_a_3168_);
v___x_3171_ = l_List_reverse___redArg(v___x_3170_);
v___x_3172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3172_, 0, v___x_3171_);
lean_ctor_set(v___x_3172_, 1, v_a_3169_);
v___x_3173_ = l_List_reverse___redArg(v___x_3172_);
return v___x_3173_;
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(lean_object* v_x_3192_){
_start:
{
if (!lean_is_scalar(v_x_3192_))
{
lean_object* v_head_3194_; lean_object* v_tail_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; 
v_head_3194_ = lean_ctor_get(v_x_3192_, 0);
lean_inc(v_head_3194_);
v_tail_3195_ = lean_ctor_get(v_x_3192_, 1);
lean_inc(v_tail_3195_);
lean_dec_ref_known(v_x_3192_, 2);
v___x_3196_ = lean_box(0);
v___x_3197_ = l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(v_tail_3195_, v_head_3194_, v___x_3196_, v___x_3196_);
return v___x_3197_;
}
else
{
lean_object* v___x_3193_; 
v___x_3193_ = lean_box(0);
return v___x_3193_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_splitFillGroups___redArg(lean_object* v_ds_3198_){
_start:
{
lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; size_t v_sz_3204_; size_t v___x_3205_; lean_object* v___x_3206_; 
v___x_3199_ = lean_array_to_list(v_ds_3198_);
v___x_3200_ = l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(v___x_3199_);
v___x_3201_ = lean_box(0);
v___x_3202_ = l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(v___x_3200_, v___x_3201_);
v___x_3203_ = lean_array_mk(v___x_3202_);
v_sz_3204_ = lean_array_size(v___x_3203_);
v___x_3205_ = ((size_t)0ULL);
v___x_3206_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_3204_, v___x_3205_, v___x_3203_);
return v___x_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_splitFillGroups(lean_object* v_00_u03c4_3207_, lean_object* v_ds_3208_){
_start:
{
lean_object* v___x_3209_; 
v___x_3209_ = l_Lean_Fmt_Doc_splitFillGroups___redArg(v_ds_3208_);
return v___x_3209_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0(lean_object* v_00_u03c4_3210_, size_t v_sz_3211_, size_t v_i_3212_, lean_object* v_bs_3213_){
_start:
{
lean_object* v___x_3214_; 
v___x_3214_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_3211_, v_i_3212_, v_bs_3213_);
return v___x_3214_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___boxed(lean_object* v_00_u03c4_3215_, lean_object* v_sz_3216_, lean_object* v_i_3217_, lean_object* v_bs_3218_){
_start:
{
size_t v_sz_boxed_3219_; size_t v_i_boxed_3220_; lean_object* v_res_3221_; 
v_sz_boxed_3219_ = lean_unbox_usize(v_sz_3216_);
lean_dec(v_sz_3216_);
v_i_boxed_3220_ = lean_unbox_usize(v_i_3217_);
lean_dec(v_i_3217_);
v_res_3221_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0(v_00_u03c4_3215_, v_sz_boxed_3219_, v_i_boxed_3220_, v_bs_3218_);
return v_res_3221_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1(lean_object* v_00_u03c4_3222_, lean_object* v_x_3223_){
_start:
{
lean_object* v___x_3224_; 
v___x_3224_ = l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(v_x_3223_);
return v___x_3224_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2(lean_object* v_00_u03c4_3225_, lean_object* v_a_3226_, lean_object* v_a_3227_){
_start:
{
lean_object* v___x_3228_; 
v___x_3228_ = l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(v_a_3226_, v_a_3227_);
return v___x_3228_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3(lean_object* v_00_u03c4_3229_, size_t v_sz_3230_, size_t v_i_3231_, lean_object* v_bs_3232_){
_start:
{
lean_object* v___x_3233_; 
v___x_3233_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_3230_, v_i_3231_, v_bs_3232_);
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___boxed(lean_object* v_00_u03c4_3234_, lean_object* v_sz_3235_, lean_object* v_i_3236_, lean_object* v_bs_3237_){
_start:
{
size_t v_sz_boxed_3238_; size_t v_i_boxed_3239_; lean_object* v_res_3240_; 
v_sz_boxed_3238_ = lean_unbox_usize(v_sz_3235_);
lean_dec(v_sz_3235_);
v_i_boxed_3239_ = lean_unbox_usize(v_i_3236_);
lean_dec(v_i_3236_);
v_res_3240_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3(v_00_u03c4_3234_, v_sz_boxed_3238_, v_i_boxed_3239_, v_bs_3237_);
return v_res_3240_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1(lean_object* v_00_u03c4_3241_, lean_object* v_a_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_){
_start:
{
lean_object* v___x_3246_; 
v___x_3246_ = l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(v_a_3242_, v_a_3243_, v_a_3244_, v_a_3245_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(size_t v_sz_3247_, size_t v_i_3248_, lean_object* v_bs_3249_){
_start:
{
uint8_t v___x_3250_; 
v___x_3250_ = lean_usize_dec_lt(v_i_3248_, v_sz_3247_);
if (v___x_3250_ == 0)
{
return v_bs_3249_;
}
else
{
lean_object* v_v_3251_; lean_object* v___x_3252_; lean_object* v_bs_x27_3253_; lean_object* v___x_3254_; size_t v___x_3255_; size_t v___x_3256_; lean_object* v___x_3257_; 
v_v_3251_ = lean_array_uget(v_bs_3249_, v_i_3248_);
v___x_3252_ = lean_unsigned_to_nat(0u);
v_bs_x27_3253_ = lean_array_uset(v_bs_3249_, v_i_3248_, v___x_3252_);
v___x_3254_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_v_3251_);
lean_dec(v_v_3251_);
v___x_3255_ = ((size_t)1ULL);
v___x_3256_ = lean_usize_add(v_i_3248_, v___x_3255_);
v___x_3257_ = lean_array_uset(v_bs_x27_3253_, v_i_3248_, v___x_3254_);
v_i_3248_ = v___x_3256_;
v_bs_3249_ = v___x_3257_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg___boxed(lean_object* v_sz_3259_, lean_object* v_i_3260_, lean_object* v_bs_3261_){
_start:
{
size_t v_sz_boxed_3262_; size_t v_i_boxed_3263_; lean_object* v_res_3264_; 
v_sz_boxed_3262_ = lean_unbox_usize(v_sz_3259_);
lean_dec(v_sz_3259_);
v_i_boxed_3263_ = lean_unbox_usize(v_i_3260_);
lean_dec(v_i_3260_);
v_res_3264_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_boxed_3262_, v_i_boxed_3263_, v_bs_3261_);
return v_res_3264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(lean_object* v_ds_3265_){
_start:
{
lean_object* v_fillGroups_3266_; lean_object* v___x_3267_; size_t v_sz_3268_; size_t v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; 
v_fillGroups_3266_ = l_Lean_Fmt_Doc_splitFillGroups___redArg(v_ds_3265_);
v___x_3267_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v_sz_3268_ = lean_array_size(v_fillGroups_3266_);
v___x_3269_ = ((size_t)0ULL);
v___x_3270_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_3268_, v___x_3269_, v_fillGroups_3266_);
v___x_3271_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_3267_, v___x_3270_);
return v___x_3271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace(lean_object* v_00_u03c4_3272_, lean_object* v_ds_3273_){
_start:
{
lean_object* v___x_3274_; 
v___x_3274_ = l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(v_ds_3273_);
return v___x_3274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0(lean_object* v_00_u03c4_3275_, size_t v_sz_3276_, size_t v_i_3277_, lean_object* v_bs_3278_){
_start:
{
lean_object* v___x_3279_; 
v___x_3279_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_3276_, v_i_3277_, v_bs_3278_);
return v___x_3279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___boxed(lean_object* v_00_u03c4_3280_, lean_object* v_sz_3281_, lean_object* v_i_3282_, lean_object* v_bs_3283_){
_start:
{
size_t v_sz_boxed_3284_; size_t v_i_boxed_3285_; lean_object* v_res_3286_; 
v_sz_boxed_3284_ = lean_unbox_usize(v_sz_3281_);
lean_dec(v_sz_3281_);
v_i_boxed_3285_ = lean_unbox_usize(v_i_3282_);
lean_dec(v_i_3282_);
v_res_3286_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0(v_00_u03c4_3280_, v_sz_boxed_3284_, v_i_boxed_3285_, v_bs_3283_);
return v_res_3286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0(lean_object* v___x_3287_, lean_object* v_ds_3288_, lean_object* v_i_3289_){
_start:
{
lean_object* v___x_3290_; uint8_t v_allowFill_3291_; 
v___x_3290_ = lean_array_get_borrowed(v___x_3287_, v_ds_3288_, v_i_3289_);
v_allowFill_3291_ = lean_ctor_get_uint8(v___x_3290_, sizeof(void*)*1);
if (v_allowFill_3291_ == 0)
{
lean_object* v___x_3292_; 
v___x_3292_ = lean_box(0);
return v___x_3292_;
}
else
{
lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; uint8_t v_allowFill_3296_; 
v___x_3293_ = lean_unsigned_to_nat(1u);
v___x_3294_ = lean_nat_add(v_i_3289_, v___x_3293_);
v___x_3295_ = lean_array_get_borrowed(v___x_3287_, v_ds_3288_, v___x_3294_);
lean_dec(v___x_3294_);
v_allowFill_3296_ = lean_ctor_get_uint8(v___x_3295_, sizeof(void*)*1);
if (v_allowFill_3296_ == 0)
{
lean_object* v___x_3297_; 
v___x_3297_ = lean_box(0);
return v___x_3297_;
}
else
{
lean_object* v___x_3298_; 
v___x_3298_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0);
return v___x_3298_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0___boxed(lean_object* v___x_3299_, lean_object* v_ds_3300_, lean_object* v_i_3301_){
_start:
{
lean_object* v_res_3302_; 
v_res_3302_ = l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0(v___x_3299_, v_ds_3300_, v_i_3301_);
lean_dec(v_i_3301_);
lean_dec_ref(v_ds_3300_);
lean_dec_ref(v___x_3299_);
return v_res_3302_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0(void){
_start:
{
lean_object* v___x_3303_; lean_object* v___x_3304_; 
v___x_3303_ = lean_box(0);
v___x_3304_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v___x_3303_);
return v___x_3304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(lean_object* v_ds_3305_, lean_object* v_wrap_3306_){
_start:
{
lean_object* v___x_3307_; lean_object* v___f_3308_; size_t v_sz_3309_; size_t v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; 
v___x_3307_ = lean_obj_once(&l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0, &l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0);
lean_inc_ref(v_ds_3305_);
v___f_3308_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3308_, 0, v___x_3307_);
lean_closure_set(v___f_3308_, 1, v_ds_3305_);
v_sz_3309_ = lean_array_size(v_ds_3305_);
v___x_3310_ = ((size_t)0ULL);
v___x_3311_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_3309_, v___x_3310_, v_ds_3305_);
v___x_3312_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v___x_3311_, v_wrap_3306_, v___f_3308_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping(lean_object* v_00_u03c4_3313_, lean_object* v_ds_3314_, lean_object* v_wrap_3315_){
_start:
{
lean_object* v___x_3316_; 
v___x_3316_ = l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(v_ds_3314_, v_wrap_3315_);
return v___x_3316_;
}
}
static size_t _init_l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_3317_; size_t v___x_3318_; 
v___x_3317_ = lean_unsigned_to_nat(0u);
v___x_3318_ = lean_usize_of_nat(v___x_3317_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey_default___redArg(lean_object* v_inst_3319_){
_start:
{
size_t v___x_3320_; lean_object* v___x_3321_; 
v___x_3320_ = lean_usize_once(&l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0, &l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0_once, _init_l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0);
v___x_3321_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_3321_, 0, v_inst_3319_);
lean_ctor_set_usize(v___x_3321_, 1, v___x_3320_);
return v___x_3321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey_default(lean_object* v_00_u03b1_3322_, lean_object* v_inst_3323_){
_start:
{
lean_object* v___x_3324_; 
v___x_3324_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_3323_);
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey___redArg(lean_object* v_inst_3325_){
_start:
{
lean_object* v___x_3326_; 
v___x_3326_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_3325_);
return v___x_3326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey(lean_object* v_a_3327_, lean_object* v_inst_3328_){
_start:
{
lean_object* v___x_3329_; 
v___x_3329_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_3328_);
return v___x_3329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_PtrKey_ofKey___redArg(lean_object* v_v_3330_){
_start:
{
size_t v___x_3331_; lean_object* v___x_3332_; 
v___x_3331_ = lean_ptr_addr(v_v_3330_);
v___x_3332_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_3332_, 0, v_v_3330_);
lean_ctor_set_usize(v___x_3332_, 1, v___x_3331_);
return v___x_3332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_PtrKey_ofKey(lean_object* v_00_u03b1_3333_, lean_object* v_v_3334_){
_start:
{
lean_object* v___x_3335_; 
v___x_3335_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_3334_);
return v___x_3335_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqPtrKey___redArg___lam__0(lean_object* v_v1_3336_, lean_object* v_v2_3337_){
_start:
{
size_t v_ptr_3338_; size_t v_ptr_3339_; uint8_t v___x_3340_; 
v_ptr_3338_ = lean_ctor_get_usize(v_v1_3336_, 1);
v_ptr_3339_ = lean_ctor_get_usize(v_v2_3337_, 1);
v___x_3340_ = lean_usize_dec_eq(v_ptr_3338_, v_ptr_3339_);
return v___x_3340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___lam__0___boxed(lean_object* v_v1_3341_, lean_object* v_v2_3342_){
_start:
{
uint8_t v_res_3343_; lean_object* v_r_3344_; 
v_res_3343_ = l_Lean_Fmt_instBEqPtrKey___redArg___lam__0(v_v1_3341_, v_v2_3342_);
lean_dec_ref(v_v2_3342_);
lean_dec_ref(v_v1_3341_);
v_r_3344_ = lean_box(v_res_3343_);
return v_r_3344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg(){
_start:
{
lean_object* v___f_3347_; 
v___f_3347_ = ((lean_object*)(l_Lean_Fmt_instBEqPtrKey___redArg___closed__0));
return v___f_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___boxed(lean_object* v___dummy_3348_){
_start:
{
lean_object* v_res_3349_; 
v_res_3349_ = l_Lean_Fmt_instBEqPtrKey___redArg();
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey(lean_object* v_00_u03b1_3350_){
_start:
{
lean_object* v___f_3351_; 
v___f_3351_ = ((lean_object*)(l_Lean_Fmt_instBEqPtrKey___redArg___closed__0));
return v___f_3351_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashablePtrKey___redArg___lam__0(lean_object* v_v_3352_){
_start:
{
size_t v_ptr_3353_; uint64_t v___x_3354_; 
v_ptr_3353_ = lean_ctor_get_usize(v_v_3352_, 1);
v___x_3354_ = lean_usize_to_uint64(v_ptr_3353_);
return v___x_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___lam__0___boxed(lean_object* v_v_3355_){
_start:
{
uint64_t v_res_3356_; lean_object* v_r_3357_; 
v_res_3356_ = l_Lean_Fmt_instHashablePtrKey___redArg___lam__0(v_v_3355_);
lean_dec_ref(v_v_3355_);
v_r_3357_ = lean_box_uint64(v_res_3356_);
return v_r_3357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg(){
_start:
{
lean_object* v___f_3360_; 
v___f_3360_ = ((lean_object*)(l_Lean_Fmt_instHashablePtrKey___redArg___closed__0));
return v___f_3360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___boxed(lean_object* v___dummy_3361_){
_start:
{
lean_object* v_res_3362_; 
v_res_3362_ = l_Lean_Fmt_instHashablePtrKey___redArg();
return v_res_3362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey(lean_object* v_00_u03b1_3363_){
_start:
{
lean_object* v___f_3364_; 
v___f_3364_ = ((lean_object*)(l_Lean_Fmt_instHashablePtrKey___redArg___closed__0));
return v___f_3364_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(lean_object* v_x_3365_, lean_object* v_x_3366_){
_start:
{
lean_object* v_aPtr_3367_; lean_object* v_aPtr_3368_; lean_object* v_bPtr_3369_; lean_object* v_bPtr_3370_; size_t v_ptr_3371_; size_t v_ptr_3372_; uint8_t v___x_3373_; 
v_aPtr_3367_ = lean_ctor_get(v_x_3365_, 0);
v_aPtr_3368_ = lean_ctor_get(v_x_3366_, 0);
v_bPtr_3369_ = lean_ctor_get(v_x_3365_, 1);
v_bPtr_3370_ = lean_ctor_get(v_x_3366_, 1);
v_ptr_3371_ = lean_ctor_get_usize(v_aPtr_3367_, 1);
v_ptr_3372_ = lean_ctor_get_usize(v_aPtr_3368_, 1);
v___x_3373_ = lean_usize_dec_eq(v_ptr_3371_, v_ptr_3372_);
if (v___x_3373_ == 0)
{
return v___x_3373_;
}
else
{
size_t v_ptr_3374_; size_t v_ptr_3375_; uint8_t v___x_3376_; 
v_ptr_3374_ = lean_ctor_get_usize(v_bPtr_3369_, 1);
v_ptr_3375_ = lean_ctor_get_usize(v_bPtr_3370_, 1);
v___x_3376_ = lean_usize_dec_eq(v_ptr_3374_, v_ptr_3375_);
return v___x_3376_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg___boxed(lean_object* v_x_3377_, lean_object* v_x_3378_){
_start:
{
uint8_t v_res_3379_; lean_object* v_r_3380_; 
v_res_3379_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(v_x_3377_, v_x_3378_);
lean_dec_ref(v_x_3378_);
lean_dec_ref(v_x_3377_);
v_r_3380_ = lean_box(v_res_3379_);
return v_r_3380_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq(lean_object* v_00_u03c4_3381_, lean_object* v_inst_3382_, lean_object* v_x_3383_, lean_object* v_x_3384_){
_start:
{
uint8_t v___x_3385_; 
v___x_3385_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(v_x_3383_, v_x_3384_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed(lean_object* v_00_u03c4_3386_, lean_object* v_inst_3387_, lean_object* v_x_3388_, lean_object* v_x_3389_){
_start:
{
uint8_t v_res_3390_; lean_object* v_r_3391_; 
v_res_3390_ = l_Lean_Fmt_instBEqBEqCacheKey_beq(v_00_u03c4_3386_, v_inst_3387_, v_x_3388_, v_x_3389_);
lean_dec_ref(v_x_3389_);
lean_dec_ref(v_x_3388_);
lean_dec_ref(v_inst_3387_);
v_r_3391_ = lean_box(v_res_3390_);
return v_r_3391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey___redArg(lean_object* v_inst_3392_){
_start:
{
lean_object* v___x_3393_; 
v___x_3393_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_3393_, 0, lean_box(0));
lean_closure_set(v___x_3393_, 1, v_inst_3392_);
return v___x_3393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey(lean_object* v_00_u03c4_3394_, lean_object* v_inst_3395_){
_start:
{
lean_object* v___x_3396_; 
v___x_3396_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_3396_, 0, lean_box(0));
lean_closure_set(v___x_3396_, 1, v_inst_3395_);
return v___x_3396_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(lean_object* v_t_3397_){
_start:
{
lean_object* v_aPtr_3398_; lean_object* v_bPtr_3399_; size_t v_ptr_3400_; size_t v_ptr_3401_; uint64_t v___x_3402_; uint64_t v___x_3403_; uint64_t v___x_3404_; 
v_aPtr_3398_ = lean_ctor_get(v_t_3397_, 0);
v_bPtr_3399_ = lean_ctor_get(v_t_3397_, 1);
v_ptr_3400_ = lean_ctor_get_usize(v_aPtr_3398_, 1);
v_ptr_3401_ = lean_ctor_get_usize(v_bPtr_3399_, 1);
v___x_3402_ = lean_usize_to_uint64(v_ptr_3400_);
v___x_3403_ = lean_usize_to_uint64(v_ptr_3401_);
v___x_3404_ = lean_uint64_mix_hash(v___x_3402_, v___x_3403_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg___boxed(lean_object* v_t_3405_){
_start:
{
uint64_t v_res_3406_; lean_object* v_r_3407_; 
v_res_3406_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_t_3405_);
lean_dec_ref(v_t_3405_);
v_r_3407_ = lean_box_uint64(v_res_3406_);
return v_r_3407_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash(lean_object* v_00_u03c4_3408_, lean_object* v_t_3409_){
_start:
{
uint64_t v___x_3410_; 
v___x_3410_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_t_3409_);
return v___x_3410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey_hash___boxed(lean_object* v_00_u03c4_3411_, lean_object* v_t_3412_){
_start:
{
uint64_t v_res_3413_; lean_object* v_r_3414_; 
v_res_3413_ = l_Lean_Fmt_instHashableBEqCacheKey_hash(v_00_u03c4_3411_, v_t_3412_);
lean_dec_ref(v_t_3412_);
v_r_3414_ = lean_box_uint64(v_res_3413_);
return v_r_3414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg(){
_start:
{
lean_object* v___x_3417_; 
v___x_3417_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
return v___x_3417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg___boxed(lean_object* v___dummy_3418_){
_start:
{
lean_object* v_res_3419_; 
v_res_3419_ = l_Lean_Fmt_instHashableBEqCacheKey___redArg();
return v_res_3419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey(lean_object* v_00_u03c4_3420_){
_start:
{
lean_object* v___x_3421_; 
v___x_3421_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
return v___x_3421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__1___redArg(lean_object* v_a_3422_){
_start:
{
lean_object* v___x_3423_; 
v___x_3423_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_3422_);
return v___x_3423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__1(lean_object* v_00_u03c4_3424_, lean_object* v_a_3425_){
_start:
{
lean_object* v___x_3426_; 
v___x_3426_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_3425_);
return v___x_3426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__4___redArg(lean_object* v_b_3427_){
_start:
{
lean_object* v___x_3428_; 
v___x_3428_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_3427_);
return v___x_3428_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__4(lean_object* v_00_u03c4_3429_, lean_object* v_b_3430_){
_start:
{
lean_object* v___x_3431_; 
v___x_3431_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_3430_);
return v___x_3431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(lean_object* v_inst_3432_, lean_object* v_inst_3433_, lean_object* v_a_3434_, lean_object* v_b_3435_, lean_object* v_a_3436_){
_start:
{
lean_object* v___y_3438_; lean_object* v_da1_3443_; lean_object* v_da2_3444_; lean_object* v_db1_3445_; lean_object* v_db2_3446_; lean_object* v___y_3447_; lean_object* v_sa_3454_; lean_object* v_sb_3455_; lean_object* v___y_3456_; 
switch(lean_obj_tag(v_a_3434_))
{
case 0:
{
lean_dec_ref(v_inst_3432_);
if (lean_obj_tag(v_b_3435_) == 0)
{
uint8_t v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; 
v___x_3464_ = 1;
v___x_3465_ = lean_box(v___x_3464_);
v___x_3466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3466_, 0, v___x_3465_);
lean_ctor_set(v___x_3466_, 1, v_a_3436_);
return v___x_3466_;
}
else
{
lean_dec(v_b_3435_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 1:
{
lean_dec_ref(v_inst_3432_);
if (lean_obj_tag(v_b_3435_) == 1)
{
lean_object* v_f_3467_; lean_object* v_f_3468_; 
v_f_3467_ = lean_ctor_get(v_a_3434_, 1);
lean_inc_ref(v_f_3467_);
lean_dec_ref_known(v_a_3434_, 2);
v_f_3468_ = lean_ctor_get(v_b_3435_, 1);
lean_inc_ref(v_f_3468_);
lean_dec_ref_known(v_b_3435_, 2);
v_sa_3454_ = v_f_3467_;
v_sb_3455_ = v_f_3468_;
v___y_3456_ = v_a_3436_;
goto v___jp_3453_;
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 2:
{
lean_dec_ref(v_inst_3432_);
if (lean_obj_tag(v_b_3435_) == 2)
{
lean_object* v_s_3469_; lean_object* v_s_3470_; 
v_s_3469_ = lean_ctor_get(v_a_3434_, 1);
lean_inc_ref(v_s_3469_);
lean_dec_ref_known(v_a_3434_, 2);
v_s_3470_ = lean_ctor_get(v_b_3435_, 1);
lean_inc_ref(v_s_3470_);
lean_dec_ref_known(v_b_3435_, 2);
v_sa_3454_ = v_s_3469_;
v_sb_3455_ = v_s_3470_;
v___y_3456_ = v_a_3436_;
goto v___jp_3453_;
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 3:
{
if (lean_obj_tag(v_b_3435_) == 3)
{
lean_object* v_id_3471_; lean_object* v_d_3472_; lean_object* v_id_3473_; lean_object* v_d_3474_; uint8_t v___x_3475_; 
v_id_3471_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_id_3471_);
v_d_3472_ = lean_ctor_get(v_a_3434_, 2);
lean_inc(v_d_3472_);
lean_dec_ref_known(v_a_3434_, 3);
v_id_3473_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_id_3473_);
v_d_3474_ = lean_ctor_get(v_b_3435_, 2);
lean_inc(v_d_3474_);
lean_dec_ref_known(v_b_3435_, 3);
v___x_3475_ = lean_nat_dec_eq(v_id_3471_, v_id_3473_);
lean_dec(v_id_3473_);
lean_dec(v_id_3471_);
if (v___x_3475_ == 0)
{
lean_object* v___x_3476_; lean_object* v___x_3477_; 
lean_dec(v_d_3474_);
lean_dec(v_d_3472_);
lean_dec_ref(v_inst_3432_);
v___x_3476_ = lean_box(v___x_3475_);
v___x_3477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3477_, 0, v___x_3476_);
lean_ctor_set(v___x_3477_, 1, v_a_3436_);
return v___x_3477_;
}
else
{
lean_object* v___x_3478_; 
v___x_3478_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3472_, v_d_3474_, v_a_3436_);
return v___x_3478_;
}
}
else
{
lean_dec_ref_known(v_a_3434_, 3);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 4:
{
if (lean_obj_tag(v_b_3435_) == 4)
{
lean_object* v_d_3479_; lean_object* v_d_3480_; lean_object* v___x_3481_; 
v_d_3479_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_d_3479_);
lean_dec_ref_known(v_a_3434_, 2);
v_d_3480_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_d_3480_);
lean_dec_ref_known(v_b_3435_, 2);
v___x_3481_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3479_, v_d_3480_, v_a_3436_);
return v___x_3481_;
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 5:
{
if (lean_obj_tag(v_b_3435_) == 5)
{
lean_object* v_d_3482_; lean_object* v_d_3483_; lean_object* v___x_3484_; 
v_d_3482_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_d_3482_);
lean_dec_ref_known(v_a_3434_, 2);
v_d_3483_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_d_3483_);
lean_dec_ref_known(v_b_3435_, 2);
v___x_3484_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3482_, v_d_3483_, v_a_3436_);
return v___x_3484_;
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 6:
{
if (lean_obj_tag(v_b_3435_) == 6)
{
lean_object* v_n_3485_; uint8_t v_isCumulative_3486_; lean_object* v_d_3487_; lean_object* v_n_3488_; uint8_t v_isCumulative_3489_; lean_object* v_d_3490_; uint8_t v___x_3491_; 
v_n_3485_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_n_3485_);
v_isCumulative_3486_ = lean_ctor_get_uint8(v_a_3434_, sizeof(void*)*3 + 8);
v_d_3487_ = lean_ctor_get(v_a_3434_, 2);
lean_inc(v_d_3487_);
lean_dec_ref_known(v_a_3434_, 3);
v_n_3488_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_n_3488_);
v_isCumulative_3489_ = lean_ctor_get_uint8(v_b_3435_, sizeof(void*)*3 + 8);
v_d_3490_ = lean_ctor_get(v_b_3435_, 2);
lean_inc(v_d_3490_);
lean_dec_ref_known(v_b_3435_, 3);
v___x_3491_ = lean_nat_dec_eq(v_n_3485_, v_n_3488_);
lean_dec(v_n_3488_);
lean_dec(v_n_3485_);
if (v___x_3491_ == 0)
{
lean_dec(v_d_3490_);
lean_dec(v_d_3487_);
lean_dec_ref(v_inst_3432_);
goto v___jp_3460_;
}
else
{
if (v_isCumulative_3489_ == 0)
{
if (v_isCumulative_3486_ == 0)
{
lean_object* v___x_3492_; 
v___x_3492_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3487_, v_d_3490_, v_a_3436_);
return v___x_3492_;
}
else
{
lean_dec(v_d_3490_);
lean_dec(v_d_3487_);
lean_dec_ref(v_inst_3432_);
goto v___jp_3460_;
}
}
else
{
if (v_isCumulative_3486_ == 0)
{
lean_dec(v_d_3490_);
lean_dec(v_d_3487_);
lean_dec_ref(v_inst_3432_);
goto v___jp_3460_;
}
else
{
lean_object* v___x_3493_; 
v___x_3493_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3487_, v_d_3490_, v_a_3436_);
return v___x_3493_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_3434_, 3);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 7:
{
if (lean_obj_tag(v_b_3435_) == 7)
{
lean_object* v_d_3494_; lean_object* v_d_3495_; lean_object* v___x_3496_; 
v_d_3494_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_d_3494_);
lean_dec_ref_known(v_a_3434_, 2);
v_d_3495_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_d_3495_);
lean_dec_ref_known(v_b_3435_, 2);
v___x_3496_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3494_, v_d_3495_, v_a_3436_);
return v___x_3496_;
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 8:
{
if (lean_obj_tag(v_b_3435_) == 8)
{
uint8_t v_onlyNonCumulative_3497_; 
v_onlyNonCumulative_3497_ = lean_ctor_get_uint8(v_b_3435_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_3497_ == 0)
{
uint8_t v_onlyNonCumulative_3498_; 
v_onlyNonCumulative_3498_ = lean_ctor_get_uint8(v_a_3434_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_3498_ == 0)
{
lean_object* v_d_3499_; lean_object* v_d_3500_; lean_object* v___x_3501_; 
v_d_3499_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_d_3499_);
lean_dec_ref_known(v_a_3434_, 2);
v_d_3500_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_d_3500_);
lean_dec_ref_known(v_b_3435_, 2);
v___x_3501_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3499_, v_d_3500_, v_a_3436_);
return v___x_3501_;
}
else
{
lean_object* v___x_3502_; lean_object* v___x_3503_; 
lean_dec_ref_known(v_b_3435_, 2);
lean_dec_ref_known(v_a_3434_, 2);
lean_dec_ref(v_inst_3432_);
v___x_3502_ = lean_box(v_onlyNonCumulative_3497_);
v___x_3503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3503_, 0, v___x_3502_);
lean_ctor_set(v___x_3503_, 1, v_a_3436_);
return v___x_3503_;
}
}
else
{
uint8_t v_onlyNonCumulative_3504_; 
v_onlyNonCumulative_3504_ = lean_ctor_get_uint8(v_a_3434_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_3504_ == 0)
{
lean_object* v___x_3505_; lean_object* v___x_3506_; 
lean_dec_ref_known(v_b_3435_, 2);
lean_dec_ref_known(v_a_3434_, 2);
lean_dec_ref(v_inst_3432_);
v___x_3505_ = lean_box(v_onlyNonCumulative_3504_);
v___x_3506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3506_, 0, v___x_3505_);
lean_ctor_set(v___x_3506_, 1, v_a_3436_);
return v___x_3506_;
}
else
{
lean_object* v_d_3507_; lean_object* v_d_3508_; lean_object* v___x_3509_; 
v_d_3507_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_d_3507_);
lean_dec_ref_known(v_a_3434_, 2);
v_d_3508_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_d_3508_);
lean_dec_ref_known(v_b_3435_, 2);
v___x_3509_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3507_, v_d_3508_, v_a_3436_);
return v___x_3509_;
}
}
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 9:
{
if (lean_obj_tag(v_b_3435_) == 9)
{
lean_object* v_d_3510_; lean_object* v_d_3511_; lean_object* v___x_3512_; 
v_d_3510_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_d_3510_);
lean_dec_ref_known(v_a_3434_, 2);
v_d_3511_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_d_3511_);
lean_dec_ref_known(v_b_3435_, 2);
v___x_3512_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3510_, v_d_3511_, v_a_3436_);
return v___x_3512_;
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 10:
{
if (lean_obj_tag(v_b_3435_) == 10)
{
lean_object* v_d_3513_; lean_object* v_d_3514_; lean_object* v___x_3515_; 
v_d_3513_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_d_3513_);
lean_dec_ref_known(v_a_3434_, 2);
v_d_3514_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_d_3514_);
lean_dec_ref_known(v_b_3435_, 2);
v___x_3515_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3513_, v_d_3514_, v_a_3436_);
return v___x_3515_;
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 11:
{
if (lean_obj_tag(v_b_3435_) == 11)
{
lean_object* v_d_3516_; lean_object* v_d_3517_; lean_object* v___x_3518_; 
v_d_3516_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_d_3516_);
lean_dec_ref_known(v_a_3434_, 2);
v_d_3517_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_d_3517_);
lean_dec_ref_known(v_b_3435_, 2);
v___x_3518_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3516_, v_d_3517_, v_a_3436_);
return v___x_3518_;
}
else
{
lean_dec_ref_known(v_a_3434_, 2);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 12:
{
if (lean_obj_tag(v_b_3435_) == 12)
{
lean_object* v_p_3519_; lean_object* v_p_3520_; lean_object* v_d_3521_; lean_object* v_d_3522_; lean_object* v_id_3523_; lean_object* v_id_3524_; lean_object* v___x_3526_; uint8_t v_isShared_3527_; uint8_t v_isSharedCheck_3534_; 
v_p_3519_ = lean_ctor_get(v_a_3434_, 1);
lean_inc_ref(v_p_3519_);
v_p_3520_ = lean_ctor_get(v_b_3435_, 1);
lean_inc_ref(v_p_3520_);
v_d_3521_ = lean_ctor_get(v_a_3434_, 2);
lean_inc(v_d_3521_);
lean_dec_ref_known(v_a_3434_, 3);
v_d_3522_ = lean_ctor_get(v_b_3435_, 2);
lean_inc(v_d_3522_);
lean_dec_ref_known(v_b_3435_, 3);
v_id_3523_ = lean_ctor_get(v_p_3519_, 1);
lean_inc(v_id_3523_);
lean_dec_ref(v_p_3519_);
v_id_3524_ = lean_ctor_get(v_p_3520_, 1);
v_isSharedCheck_3534_ = !lean_is_exclusive(v_p_3520_);
if (v_isSharedCheck_3534_ == 0)
{
lean_object* v_unused_3535_; 
v_unused_3535_ = lean_ctor_get(v_p_3520_, 0);
lean_dec(v_unused_3535_);
v___x_3526_ = v_p_3520_;
v_isShared_3527_ = v_isSharedCheck_3534_;
goto v_resetjp_3525_;
}
else
{
lean_inc(v_id_3524_);
lean_dec(v_p_3520_);
v___x_3526_ = lean_box(0);
v_isShared_3527_ = v_isSharedCheck_3534_;
goto v_resetjp_3525_;
}
v_resetjp_3525_:
{
uint8_t v___x_3528_; 
v___x_3528_ = lean_name_eq(v_id_3523_, v_id_3524_);
lean_dec(v_id_3524_);
lean_dec(v_id_3523_);
if (v___x_3528_ == 0)
{
lean_object* v___x_3529_; lean_object* v___x_3531_; 
lean_dec(v_d_3522_);
lean_dec(v_d_3521_);
lean_dec_ref(v_inst_3432_);
v___x_3529_ = lean_box(v___x_3528_);
if (v_isShared_3527_ == 0)
{
lean_ctor_set(v___x_3526_, 1, v_a_3436_);
lean_ctor_set(v___x_3526_, 0, v___x_3529_);
v___x_3531_ = v___x_3526_;
goto v_reusejp_3530_;
}
else
{
lean_object* v_reuseFailAlloc_3532_; 
v_reuseFailAlloc_3532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3532_, 0, v___x_3529_);
lean_ctor_set(v_reuseFailAlloc_3532_, 1, v_a_3436_);
v___x_3531_ = v_reuseFailAlloc_3532_;
goto v_reusejp_3530_;
}
v_reusejp_3530_:
{
return v___x_3531_;
}
}
else
{
lean_object* v___x_3533_; 
lean_del_object(v___x_3526_);
v___x_3533_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3521_, v_d_3522_, v_a_3436_);
return v___x_3533_;
}
}
}
else
{
lean_dec_ref_known(v_a_3434_, 3);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 13:
{
if (lean_obj_tag(v_b_3435_) == 13)
{
lean_object* v_cost_3536_; lean_object* v_d_3537_; lean_object* v_cost_3538_; lean_object* v_d_3539_; lean_object* v___x_3540_; uint8_t v___x_3541_; 
v_cost_3536_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_cost_3536_);
v_d_3537_ = lean_ctor_get(v_a_3434_, 2);
lean_inc(v_d_3537_);
lean_dec_ref_known(v_a_3434_, 3);
v_cost_3538_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_cost_3538_);
v_d_3539_ = lean_ctor_get(v_b_3435_, 2);
lean_inc(v_d_3539_);
lean_dec_ref_known(v_b_3435_, 3);
lean_inc_ref(v_inst_3432_);
v___x_3540_ = lean_apply_2(v_inst_3432_, v_cost_3536_, v_cost_3538_);
v___x_3541_ = lean_unbox(v___x_3540_);
if (v___x_3541_ == 0)
{
lean_object* v___x_3542_; 
lean_dec(v_d_3539_);
lean_dec(v_d_3537_);
lean_dec_ref(v_inst_3432_);
v___x_3542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3542_, 0, v___x_3540_);
lean_ctor_set(v___x_3542_, 1, v_a_3436_);
return v___x_3542_;
}
else
{
lean_object* v___x_3543_; 
v___x_3543_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_d_3537_, v_d_3539_, v_a_3436_);
return v___x_3543_;
}
}
else
{
lean_dec_ref_known(v_a_3434_, 3);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 14:
{
if (lean_obj_tag(v_b_3435_) == 14)
{
lean_object* v_a_3544_; lean_object* v_b_3545_; lean_object* v_a_3546_; lean_object* v_b_3547_; 
v_a_3544_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_a_3544_);
v_b_3545_ = lean_ctor_get(v_a_3434_, 2);
lean_inc(v_b_3545_);
lean_dec_ref_known(v_a_3434_, 3);
v_a_3546_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_a_3546_);
v_b_3547_ = lean_ctor_get(v_b_3435_, 2);
lean_inc(v_b_3547_);
lean_dec_ref_known(v_b_3435_, 3);
v_da1_3443_ = v_a_3544_;
v_da2_3444_ = v_b_3545_;
v_db1_3445_ = v_a_3546_;
v_db2_3446_ = v_b_3547_;
v___y_3447_ = v_a_3436_;
goto v___jp_3442_;
}
else
{
lean_dec_ref_known(v_a_3434_, 3);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
case 15:
{
if (lean_obj_tag(v_b_3435_) == 15)
{
lean_object* v_a_3548_; lean_object* v_b_3549_; lean_object* v_a_3550_; lean_object* v_b_3551_; 
v_a_3548_ = lean_ctor_get(v_a_3434_, 1);
lean_inc(v_a_3548_);
v_b_3549_ = lean_ctor_get(v_a_3434_, 2);
lean_inc(v_b_3549_);
lean_dec_ref_known(v_a_3434_, 3);
v_a_3550_ = lean_ctor_get(v_b_3435_, 1);
lean_inc(v_a_3550_);
v_b_3551_ = lean_ctor_get(v_b_3435_, 2);
lean_inc(v_b_3551_);
lean_dec_ref_known(v_b_3435_, 3);
v_da1_3443_ = v_a_3548_;
v_da2_3444_ = v_b_3549_;
v_db1_3445_ = v_a_3550_;
v_db2_3446_ = v_b_3551_;
v___y_3447_ = v_a_3436_;
goto v___jp_3442_;
}
else
{
lean_dec_ref_known(v_a_3434_, 3);
lean_dec(v_b_3435_);
lean_dec_ref(v_inst_3432_);
v___y_3438_ = v_a_3436_;
goto v___jp_3437_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3437_:
{
uint8_t v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; 
v___x_3439_ = 0;
v___x_3440_ = lean_box(v___x_3439_);
v___x_3441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3441_, 0, v___x_3440_);
lean_ctor_set(v___x_3441_, 1, v___y_3438_);
return v___x_3441_;
}
v___jp_3442_:
{
lean_object* v___x_3448_; lean_object* v_fst_3449_; uint8_t v___x_3450_; 
lean_inc_ref(v_inst_3432_);
v___x_3448_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_da1_3443_, v_db1_3445_, v___y_3447_);
v_fst_3449_ = lean_ctor_get(v___x_3448_, 0);
v___x_3450_ = lean_unbox(v_fst_3449_);
if (v___x_3450_ == 0)
{
lean_dec(v_db2_3446_);
lean_dec(v_da2_3444_);
lean_dec_ref(v_inst_3432_);
return v___x_3448_;
}
else
{
lean_object* v_snd_3451_; lean_object* v___x_3452_; 
v_snd_3451_ = lean_ctor_get(v___x_3448_, 1);
lean_inc(v_snd_3451_);
lean_dec_ref(v___x_3448_);
v___x_3452_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3432_, v_inst_3433_, v_da2_3444_, v_db2_3446_, v_snd_3451_);
return v___x_3452_;
}
}
v___jp_3453_:
{
uint8_t v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; 
v___x_3457_ = lean_string_dec_eq(v_sa_3454_, v_sb_3455_);
lean_dec_ref(v_sb_3455_);
lean_dec_ref(v_sa_3454_);
v___x_3458_ = lean_box(v___x_3457_);
v___x_3459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3459_, 0, v___x_3458_);
lean_ctor_set(v___x_3459_, 1, v___y_3456_);
return v___x_3459_;
}
v___jp_3460_:
{
uint8_t v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; 
v___x_3461_ = 0;
v___x_3462_ = lean_box(v___x_3461_);
v___x_3463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3463_, 0, v___x_3462_);
lean_ctor_set(v___x_3463_, 1, v_a_3436_);
return v___x_3463_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(lean_object* v_inst_3552_, lean_object* v_inst_3553_, lean_object* v_a_3554_, lean_object* v_b_3555_, lean_object* v_a_3556_){
_start:
{
lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v_cacheKey_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; 
lean_inc(v_a_3554_);
v___x_3557_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_3554_);
lean_inc(v_b_3555_);
v___x_3558_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_3555_);
v_cacheKey_3559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cacheKey_3559_, 0, v___x_3557_);
lean_ctor_set(v_cacheKey_3559_, 1, v___x_3558_);
lean_inc_ref(v_inst_3552_);
v___x_3560_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_3560_, 0, lean_box(0));
lean_closure_set(v___x_3560_, 1, v_inst_3552_);
v___x_3561_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
lean_inc_ref(v_cacheKey_3559_);
lean_inc_ref(v___x_3560_);
v___x_3562_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_3560_, v___x_3561_, v_a_3556_, v_cacheKey_3559_);
if (lean_obj_tag(v___x_3562_) == 1)
{
lean_object* v_val_3563_; lean_object* v___x_3564_; 
lean_dec_ref(v___x_3560_);
lean_dec_ref_known(v_cacheKey_3559_, 2);
lean_dec(v_b_3555_);
lean_dec(v_a_3554_);
lean_dec_ref(v_inst_3552_);
v_val_3563_ = lean_ctor_get(v___x_3562_, 0);
lean_inc(v_val_3563_);
lean_dec_ref_known(v___x_3562_, 1);
v___x_3564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3564_, 0, v_val_3563_);
lean_ctor_set(v___x_3564_, 1, v_a_3556_);
return v___x_3564_;
}
else
{
lean_object* v___x_3565_; lean_object* v_fst_3566_; lean_object* v_snd_3567_; lean_object* v___x_3569_; uint8_t v_isShared_3570_; uint8_t v_isSharedCheck_3575_; 
lean_dec(v___x_3562_);
v___x_3565_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_3552_, v_inst_3553_, v_a_3554_, v_b_3555_, v_a_3556_);
v_fst_3566_ = lean_ctor_get(v___x_3565_, 0);
v_snd_3567_ = lean_ctor_get(v___x_3565_, 1);
v_isSharedCheck_3575_ = !lean_is_exclusive(v___x_3565_);
if (v_isSharedCheck_3575_ == 0)
{
v___x_3569_ = v___x_3565_;
v_isShared_3570_ = v_isSharedCheck_3575_;
goto v_resetjp_3568_;
}
else
{
lean_inc(v_snd_3567_);
lean_inc(v_fst_3566_);
lean_dec(v___x_3565_);
v___x_3569_ = lean_box(0);
v_isShared_3570_ = v_isSharedCheck_3575_;
goto v_resetjp_3568_;
}
v_resetjp_3568_:
{
lean_object* v___x_3571_; lean_object* v___x_3573_; 
lean_inc(v_fst_3566_);
v___x_3571_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_3560_, v___x_3561_, v_snd_3567_, v_cacheKey_3559_, v_fst_3566_);
if (v_isShared_3570_ == 0)
{
lean_ctor_set(v___x_3569_, 1, v___x_3571_);
v___x_3573_ = v___x_3569_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v_fst_3566_);
lean_ctor_set(v_reuseFailAlloc_3574_, 1, v___x_3571_);
v___x_3573_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
return v___x_3573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg___boxed(lean_object* v_inst_3576_, lean_object* v_inst_3577_, lean_object* v_a_3578_, lean_object* v_b_3579_, lean_object* v_a_3580_){
_start:
{
lean_object* v_res_3581_; 
v_res_3581_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3576_, v_inst_3577_, v_a_3578_, v_b_3579_, v_a_3580_);
lean_dec_ref(v_inst_3577_);
return v_res_3581_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg___boxed(lean_object* v_inst_3582_, lean_object* v_inst_3583_, lean_object* v_a_3584_, lean_object* v_b_3585_, lean_object* v_a_3586_){
_start:
{
lean_object* v_res_3587_; 
v_res_3587_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_3582_, v_inst_3583_, v_a_3584_, v_b_3585_, v_a_3586_);
lean_dec_ref(v_inst_3583_);
return v_res_3587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized(lean_object* v_00_u03c4_3588_, lean_object* v_inst_3589_, lean_object* v_inst_3590_, lean_object* v_a_3591_, lean_object* v_b_3592_, lean_object* v_a_3593_){
_start:
{
lean_object* v___x_3594_; 
v___x_3594_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3589_, v_inst_3590_, v_a_3591_, v_b_3592_, v_a_3593_);
return v___x_3594_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___boxed(lean_object* v_00_u03c4_3595_, lean_object* v_inst_3596_, lean_object* v_inst_3597_, lean_object* v_a_3598_, lean_object* v_b_3599_, lean_object* v_a_3600_){
_start:
{
lean_object* v_res_3601_; 
v_res_3601_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized(v_00_u03c4_3595_, v_inst_3596_, v_inst_3597_, v_a_3598_, v_b_3599_, v_a_3600_);
lean_dec_ref(v_inst_3597_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go(lean_object* v_00_u03c4_3602_, lean_object* v_inst_3603_, lean_object* v_inst_3604_, lean_object* v_a_3605_, lean_object* v_b_3606_, lean_object* v_a_3607_){
_start:
{
lean_object* v___x_3608_; 
v___x_3608_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_3603_, v_inst_3604_, v_a_3605_, v_b_3606_, v_a_3607_);
return v___x_3608_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___boxed(lean_object* v_00_u03c4_3609_, lean_object* v_inst_3610_, lean_object* v_inst_3611_, lean_object* v_a_3612_, lean_object* v_b_3613_, lean_object* v_a_3614_){
_start:
{
lean_object* v_res_3615_; 
v_res_3615_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go(v_00_u03c4_3609_, v_inst_3610_, v_inst_3611_, v_a_3612_, v_b_3613_, v_a_3614_);
lean_dec_ref(v_inst_3611_);
return v_res_3615_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___redArg___closed__0(void){
_start:
{
lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; 
v___x_3616_ = lean_box(0);
v___x_3617_ = lean_unsigned_to_nat(16u);
v___x_3618_ = lean_mk_array(v___x_3617_, v___x_3616_);
return v___x_3618_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___redArg___closed__1(void){
_start:
{
lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3619_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___redArg___closed__0, &l_Lean_Fmt_Doc_beq___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_beq___redArg___closed__0);
v___x_3620_ = lean_unsigned_to_nat(0u);
v___x_3621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3621_, 0, v___x_3620_);
lean_ctor_set(v___x_3621_, 1, v___x_3619_);
return v___x_3621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___redArg(lean_object* v_inst_3622_, lean_object* v_inst_3623_, lean_object* v_a_3624_, lean_object* v_b_3625_){
_start:
{
lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v_fst_3628_; 
v___x_3626_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___redArg___closed__1, &l_Lean_Fmt_Doc_beq___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_beq___redArg___closed__1);
v___x_3627_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_3622_, v_inst_3623_, v_a_3624_, v_b_3625_, v___x_3626_);
v_fst_3628_ = lean_ctor_get(v___x_3627_, 0);
lean_inc(v_fst_3628_);
lean_dec_ref(v___x_3627_);
return v_fst_3628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___redArg___boxed(lean_object* v_inst_3629_, lean_object* v_inst_3630_, lean_object* v_a_3631_, lean_object* v_b_3632_){
_start:
{
lean_object* v_res_3633_; 
v_res_3633_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_3629_, v_inst_3630_, v_a_3631_, v_b_3632_);
lean_dec_ref(v_inst_3630_);
return v_res_3633_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq(lean_object* v_00_u03c4_3634_, lean_object* v_inst_3635_, lean_object* v_inst_3636_, lean_object* v_a_3637_, lean_object* v_b_3638_){
_start:
{
lean_object* v___x_3639_; uint8_t v___x_3640_; 
v___x_3639_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_3635_, v_inst_3636_, v_a_3637_, v_b_3638_);
v___x_3640_ = lean_unbox(v___x_3639_);
lean_dec(v___x_3639_);
return v___x_3640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___boxed(lean_object* v_00_u03c4_3641_, lean_object* v_inst_3642_, lean_object* v_inst_3643_, lean_object* v_a_3644_, lean_object* v_b_3645_){
_start:
{
uint8_t v_res_3646_; lean_object* v_r_3647_; 
v_res_3646_ = l_Lean_Fmt_Doc_beq(v_00_u03c4_3641_, v_inst_3642_, v_inst_3643_, v_a_3644_, v_b_3645_);
lean_dec_ref(v_inst_3643_);
v_r_3647_ = lean_box(v_res_3646_);
return v_r_3647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0(lean_object* v_inst_3648_, lean_object* v_inst_3649_, lean_object* v_a_3650_, lean_object* v_b_3651_){
_start:
{
lean_object* v___x_3652_; 
v___x_3652_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_3648_, v_inst_3649_, v_a_3650_, v_b_3651_);
return v___x_3652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed(lean_object* v_inst_3653_, lean_object* v_inst_3654_, lean_object* v_a_3655_, lean_object* v_b_3656_){
_start:
{
lean_object* v_res_3657_; 
v_res_3657_ = l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0(v_inst_3653_, v_inst_3654_, v_a_3655_, v_b_3656_);
lean_dec_ref(v_inst_3654_);
return v_res_3657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg(lean_object* v_inst_3658_, lean_object* v_inst_3659_){
_start:
{
lean_object* v___f_3660_; 
v___f_3660_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3660_, 0, v_inst_3658_);
lean_closure_set(v___f_3660_, 1, v_inst_3659_);
return v___f_3660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable(lean_object* v_00_u03c4_3661_, lean_object* v_inst_3662_, lean_object* v_inst_3663_){
_start:
{
lean_object* v___f_3664_; 
v___f_3664_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_3664_, 0, v_inst_3662_);
lean_closure_set(v___f_3664_, 1, v_inst_3663_);
return v___f_3664_;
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
