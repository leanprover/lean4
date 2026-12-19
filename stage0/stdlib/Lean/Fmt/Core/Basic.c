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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_failureSet_match__1_splitter___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_maxNewlineCount_x3f_match__1_splitter___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter___boxed(lean_object**);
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter___redArg(lean_object* v_x_1276_, lean_object* v_h__1_1277_, lean_object* v_h__2_1278_, lean_object* v_h__3_1279_, lean_object* v_h__4_1280_, lean_object* v_h__5_1281_, lean_object* v_h__6_1282_, lean_object* v_h__7_1283_, lean_object* v_h__8_1284_, lean_object* v_h__9_1285_, lean_object* v_h__10_1286_, lean_object* v_h__11_1287_, lean_object* v_h__12_1288_, lean_object* v_h__13_1289_, lean_object* v_h__14_1290_, lean_object* v_h__15_1291_, lean_object* v_h__16_1292_){
_start:
{
switch(lean_obj_tag(v_x_1276_))
{
case 0:
{
lean_object* v___x_1293_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
v___x_1293_ = lean_apply_1(v_h__1_1277_, lean_box(0));
return v___x_1293_;
}
case 1:
{
lean_object* v_f_1294_; lean_object* v___x_1295_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_f_1294_ = lean_ctor_get(v_x_1276_, 0);
lean_inc_ref(v_f_1294_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1295_ = lean_apply_2(v_h__3_1279_, lean_box(0), v_f_1294_);
return v___x_1295_;
}
case 2:
{
lean_object* v_s_1296_; lean_object* v___x_1297_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__1_1277_);
v_s_1296_ = lean_ctor_get(v_x_1276_, 0);
lean_inc_ref(v_s_1296_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1297_ = lean_apply_2(v_h__2_1278_, lean_box(0), v_s_1296_);
return v___x_1297_;
}
case 3:
{
lean_object* v_id_1298_; lean_object* v_d_1299_; lean_object* v___x_1300_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_id_1298_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_id_1298_);
v_d_1299_ = lean_ctor_get(v_x_1276_, 1);
lean_inc(v_d_1299_);
lean_dec_ref_known(v_x_1276_, 2);
v___x_1300_ = lean_apply_3(v_h__6_1282_, lean_box(0), v_id_1298_, v_d_1299_);
return v___x_1300_;
}
case 4:
{
lean_object* v_d_1301_; lean_object* v___x_1302_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_d_1301_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_d_1301_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1302_ = lean_apply_2(v_h__4_1280_, lean_box(0), v_d_1301_);
return v___x_1302_;
}
case 5:
{
lean_object* v_d_1303_; lean_object* v___x_1304_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_d_1303_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_d_1303_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1304_ = lean_apply_2(v_h__5_1281_, lean_box(0), v_d_1303_);
return v___x_1304_;
}
case 6:
{
lean_object* v_n_1305_; uint8_t v_isCumulative_1306_; lean_object* v_d_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_n_1305_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_n_1305_);
v_isCumulative_1306_ = lean_ctor_get_uint8(v_x_1276_, sizeof(void*)*2);
v_d_1307_ = lean_ctor_get(v_x_1276_, 1);
lean_inc(v_d_1307_);
lean_dec_ref_known(v_x_1276_, 2);
v___x_1308_ = lean_box(v_isCumulative_1306_);
v___x_1309_ = lean_apply_4(v_h__7_1283_, lean_box(0), v_n_1305_, v___x_1308_, v_d_1307_);
return v___x_1309_;
}
case 7:
{
lean_object* v_d_1310_; lean_object* v___x_1311_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_d_1310_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_d_1310_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1311_ = lean_apply_2(v_h__8_1284_, lean_box(0), v_d_1310_);
return v___x_1311_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1312_; lean_object* v_d_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_onlyNonCumulative_1312_ = lean_ctor_get_uint8(v_x_1276_, sizeof(void*)*1);
v_d_1313_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_d_1313_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1314_ = lean_box(v_onlyNonCumulative_1312_);
v___x_1315_ = lean_apply_3(v_h__9_1285_, lean_box(0), v___x_1314_, v_d_1313_);
return v___x_1315_;
}
case 9:
{
lean_object* v_d_1316_; lean_object* v___x_1317_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_d_1316_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_d_1316_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1317_ = lean_apply_2(v_h__10_1286_, lean_box(0), v_d_1316_);
return v___x_1317_;
}
case 10:
{
lean_object* v_d_1318_; lean_object* v___x_1319_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_d_1318_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_d_1318_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1319_ = lean_apply_2(v_h__11_1287_, lean_box(0), v_d_1318_);
return v___x_1319_;
}
case 11:
{
lean_object* v_d_1320_; lean_object* v___x_1321_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_d_1320_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_d_1320_);
lean_dec_ref_known(v_x_1276_, 1);
v___x_1321_ = lean_apply_2(v_h__12_1288_, lean_box(0), v_d_1320_);
return v___x_1321_;
}
case 12:
{
lean_object* v_p_1322_; lean_object* v_d_1323_; lean_object* v___x_1324_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_p_1322_ = lean_ctor_get(v_x_1276_, 0);
lean_inc_ref(v_p_1322_);
v_d_1323_ = lean_ctor_get(v_x_1276_, 1);
lean_inc(v_d_1323_);
lean_dec_ref_known(v_x_1276_, 2);
v___x_1324_ = lean_apply_3(v_h__13_1289_, lean_box(0), v_p_1322_, v_d_1323_);
return v___x_1324_;
}
case 13:
{
lean_object* v_cost_1325_; lean_object* v_d_1326_; lean_object* v___x_1327_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__15_1291_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_cost_1325_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_cost_1325_);
v_d_1326_ = lean_ctor_get(v_x_1276_, 1);
lean_inc(v_d_1326_);
lean_dec_ref_known(v_x_1276_, 2);
v___x_1327_ = lean_apply_3(v_h__14_1290_, lean_box(0), v_cost_1325_, v_d_1326_);
return v___x_1327_;
}
case 14:
{
lean_object* v_a_1328_; lean_object* v_b_1329_; lean_object* v___x_1330_; 
lean_dec(v_h__16_1292_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_a_1328_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_a_1328_);
v_b_1329_ = lean_ctor_get(v_x_1276_, 1);
lean_inc(v_b_1329_);
lean_dec_ref_known(v_x_1276_, 2);
v___x_1330_ = lean_apply_3(v_h__15_1291_, lean_box(0), v_a_1328_, v_b_1329_);
return v___x_1330_;
}
default: 
{
lean_object* v_a_1331_; lean_object* v_b_1332_; lean_object* v___x_1333_; 
lean_dec(v_h__15_1291_);
lean_dec(v_h__14_1290_);
lean_dec(v_h__13_1289_);
lean_dec(v_h__12_1288_);
lean_dec(v_h__11_1287_);
lean_dec(v_h__10_1286_);
lean_dec(v_h__9_1285_);
lean_dec(v_h__8_1284_);
lean_dec(v_h__7_1283_);
lean_dec(v_h__6_1282_);
lean_dec(v_h__5_1281_);
lean_dec(v_h__4_1280_);
lean_dec(v_h__3_1279_);
lean_dec(v_h__2_1278_);
lean_dec(v_h__1_1277_);
v_a_1331_ = lean_ctor_get(v_x_1276_, 0);
lean_inc(v_a_1331_);
v_b_1332_ = lean_ctor_get(v_x_1276_, 1);
lean_inc(v_b_1332_);
lean_dec_ref_known(v_x_1276_, 2);
v___x_1333_ = lean_apply_3(v_h__16_1292_, lean_box(0), v_a_1331_, v_b_1332_);
return v___x_1333_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter___redArg___boxed(lean_object** _args){
lean_object* v_x_1334_ = _args[0];
lean_object* v_h__1_1335_ = _args[1];
lean_object* v_h__2_1336_ = _args[2];
lean_object* v_h__3_1337_ = _args[3];
lean_object* v_h__4_1338_ = _args[4];
lean_object* v_h__5_1339_ = _args[5];
lean_object* v_h__6_1340_ = _args[6];
lean_object* v_h__7_1341_ = _args[7];
lean_object* v_h__8_1342_ = _args[8];
lean_object* v_h__9_1343_ = _args[9];
lean_object* v_h__10_1344_ = _args[10];
lean_object* v_h__11_1345_ = _args[11];
lean_object* v_h__12_1346_ = _args[12];
lean_object* v_h__13_1347_ = _args[13];
lean_object* v_h__14_1348_ = _args[14];
lean_object* v_h__15_1349_ = _args[15];
lean_object* v_h__16_1350_ = _args[16];
_start:
{
lean_object* v_res_1351_; 
v_res_1351_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter___redArg(v_x_1334_, v_h__1_1335_, v_h__2_1336_, v_h__3_1337_, v_h__4_1338_, v_h__5_1339_, v_h__6_1340_, v_h__7_1341_, v_h__8_1342_, v_h__9_1343_, v_h__10_1344_, v_h__11_1345_, v_h__12_1346_, v_h__13_1347_, v_h__14_1348_, v_h__15_1349_, v_h__16_1350_);
return v_res_1351_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter(lean_object* v_motive_1352_, lean_object* v_x_1353_, lean_object* v_x_1354_, lean_object* v_h__1_1355_, lean_object* v_h__2_1356_, lean_object* v_h__3_1357_, lean_object* v_h__4_1358_, lean_object* v_h__5_1359_, lean_object* v_h__6_1360_, lean_object* v_h__7_1361_, lean_object* v_h__8_1362_, lean_object* v_h__9_1363_, lean_object* v_h__10_1364_, lean_object* v_h__11_1365_, lean_object* v_h__12_1366_, lean_object* v_h__13_1367_, lean_object* v_h__14_1368_, lean_object* v_h__15_1369_, lean_object* v_h__16_1370_){
_start:
{
switch(lean_obj_tag(v_x_1354_))
{
case 0:
{
lean_object* v___x_1371_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
v___x_1371_ = lean_apply_1(v_h__1_1355_, lean_box(0));
return v___x_1371_;
}
case 1:
{
lean_object* v_f_1372_; lean_object* v___x_1373_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_f_1372_ = lean_ctor_get(v_x_1354_, 0);
lean_inc_ref(v_f_1372_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1373_ = lean_apply_2(v_h__3_1357_, lean_box(0), v_f_1372_);
return v___x_1373_;
}
case 2:
{
lean_object* v_s_1374_; lean_object* v___x_1375_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__1_1355_);
v_s_1374_ = lean_ctor_get(v_x_1354_, 0);
lean_inc_ref(v_s_1374_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1375_ = lean_apply_2(v_h__2_1356_, lean_box(0), v_s_1374_);
return v___x_1375_;
}
case 3:
{
lean_object* v_id_1376_; lean_object* v_d_1377_; lean_object* v___x_1378_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_id_1376_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_id_1376_);
v_d_1377_ = lean_ctor_get(v_x_1354_, 1);
lean_inc(v_d_1377_);
lean_dec_ref_known(v_x_1354_, 2);
v___x_1378_ = lean_apply_3(v_h__6_1360_, lean_box(0), v_id_1376_, v_d_1377_);
return v___x_1378_;
}
case 4:
{
lean_object* v_d_1379_; lean_object* v___x_1380_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_d_1379_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_d_1379_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1380_ = lean_apply_2(v_h__4_1358_, lean_box(0), v_d_1379_);
return v___x_1380_;
}
case 5:
{
lean_object* v_d_1381_; lean_object* v___x_1382_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_d_1381_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_d_1381_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1382_ = lean_apply_2(v_h__5_1359_, lean_box(0), v_d_1381_);
return v___x_1382_;
}
case 6:
{
lean_object* v_n_1383_; uint8_t v_isCumulative_1384_; lean_object* v_d_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_n_1383_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_n_1383_);
v_isCumulative_1384_ = lean_ctor_get_uint8(v_x_1354_, sizeof(void*)*2);
v_d_1385_ = lean_ctor_get(v_x_1354_, 1);
lean_inc(v_d_1385_);
lean_dec_ref_known(v_x_1354_, 2);
v___x_1386_ = lean_box(v_isCumulative_1384_);
v___x_1387_ = lean_apply_4(v_h__7_1361_, lean_box(0), v_n_1383_, v___x_1386_, v_d_1385_);
return v___x_1387_;
}
case 7:
{
lean_object* v_d_1388_; lean_object* v___x_1389_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_d_1388_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_d_1388_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1389_ = lean_apply_2(v_h__8_1362_, lean_box(0), v_d_1388_);
return v___x_1389_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1390_; lean_object* v_d_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_onlyNonCumulative_1390_ = lean_ctor_get_uint8(v_x_1354_, sizeof(void*)*1);
v_d_1391_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_d_1391_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1392_ = lean_box(v_onlyNonCumulative_1390_);
v___x_1393_ = lean_apply_3(v_h__9_1363_, lean_box(0), v___x_1392_, v_d_1391_);
return v___x_1393_;
}
case 9:
{
lean_object* v_d_1394_; lean_object* v___x_1395_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_d_1394_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_d_1394_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1395_ = lean_apply_2(v_h__10_1364_, lean_box(0), v_d_1394_);
return v___x_1395_;
}
case 10:
{
lean_object* v_d_1396_; lean_object* v___x_1397_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_d_1396_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_d_1396_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1397_ = lean_apply_2(v_h__11_1365_, lean_box(0), v_d_1396_);
return v___x_1397_;
}
case 11:
{
lean_object* v_d_1398_; lean_object* v___x_1399_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_d_1398_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_d_1398_);
lean_dec_ref_known(v_x_1354_, 1);
v___x_1399_ = lean_apply_2(v_h__12_1366_, lean_box(0), v_d_1398_);
return v___x_1399_;
}
case 12:
{
lean_object* v_p_1400_; lean_object* v_d_1401_; lean_object* v___x_1402_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_p_1400_ = lean_ctor_get(v_x_1354_, 0);
lean_inc_ref(v_p_1400_);
v_d_1401_ = lean_ctor_get(v_x_1354_, 1);
lean_inc(v_d_1401_);
lean_dec_ref_known(v_x_1354_, 2);
v___x_1402_ = lean_apply_3(v_h__13_1367_, lean_box(0), v_p_1400_, v_d_1401_);
return v___x_1402_;
}
case 13:
{
lean_object* v_cost_1403_; lean_object* v_d_1404_; lean_object* v___x_1405_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__15_1369_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_cost_1403_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_cost_1403_);
v_d_1404_ = lean_ctor_get(v_x_1354_, 1);
lean_inc(v_d_1404_);
lean_dec_ref_known(v_x_1354_, 2);
v___x_1405_ = lean_apply_3(v_h__14_1368_, lean_box(0), v_cost_1403_, v_d_1404_);
return v___x_1405_;
}
case 14:
{
lean_object* v_a_1406_; lean_object* v_b_1407_; lean_object* v___x_1408_; 
lean_dec(v_h__16_1370_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_a_1406_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_a_1406_);
v_b_1407_ = lean_ctor_get(v_x_1354_, 1);
lean_inc(v_b_1407_);
lean_dec_ref_known(v_x_1354_, 2);
v___x_1408_ = lean_apply_3(v_h__15_1369_, lean_box(0), v_a_1406_, v_b_1407_);
return v___x_1408_;
}
default: 
{
lean_object* v_a_1409_; lean_object* v_b_1410_; lean_object* v___x_1411_; 
lean_dec(v_h__15_1369_);
lean_dec(v_h__14_1368_);
lean_dec(v_h__13_1367_);
lean_dec(v_h__12_1366_);
lean_dec(v_h__11_1365_);
lean_dec(v_h__10_1364_);
lean_dec(v_h__9_1363_);
lean_dec(v_h__8_1362_);
lean_dec(v_h__7_1361_);
lean_dec(v_h__6_1360_);
lean_dec(v_h__5_1359_);
lean_dec(v_h__4_1358_);
lean_dec(v_h__3_1357_);
lean_dec(v_h__2_1356_);
lean_dec(v_h__1_1355_);
v_a_1409_ = lean_ctor_get(v_x_1354_, 0);
lean_inc(v_a_1409_);
v_b_1410_ = lean_ctor_get(v_x_1354_, 1);
lean_inc(v_b_1410_);
lean_dec_ref_known(v_x_1354_, 2);
v___x_1411_ = lean_apply_3(v_h__16_1370_, lean_box(0), v_a_1409_, v_b_1410_);
return v___x_1411_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter___boxed(lean_object** _args){
lean_object* v_motive_1412_ = _args[0];
lean_object* v_x_1413_ = _args[1];
lean_object* v_x_1414_ = _args[2];
lean_object* v_h__1_1415_ = _args[3];
lean_object* v_h__2_1416_ = _args[4];
lean_object* v_h__3_1417_ = _args[5];
lean_object* v_h__4_1418_ = _args[6];
lean_object* v_h__5_1419_ = _args[7];
lean_object* v_h__6_1420_ = _args[8];
lean_object* v_h__7_1421_ = _args[9];
lean_object* v_h__8_1422_ = _args[10];
lean_object* v_h__9_1423_ = _args[11];
lean_object* v_h__10_1424_ = _args[12];
lean_object* v_h__11_1425_ = _args[13];
lean_object* v_h__12_1426_ = _args[14];
lean_object* v_h__13_1427_ = _args[15];
lean_object* v_h__14_1428_ = _args[16];
lean_object* v_h__15_1429_ = _args[17];
lean_object* v_h__16_1430_ = _args[18];
_start:
{
lean_object* v_res_1431_; 
v_res_1431_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_atomicness_match__4_splitter(v_motive_1412_, v_x_1413_, v_x_1414_, v_h__1_1415_, v_h__2_1416_, v_h__3_1417_, v_h__4_1418_, v_h__5_1419_, v_h__6_1420_, v_h__7_1421_, v_h__8_1422_, v_h__9_1423_, v_h__10_1424_, v_h__11_1425_, v_h__12_1426_, v_h__13_1427_, v_h__14_1428_, v_h__15_1429_, v_h__16_1430_);
return v_res_1431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___redArg(lean_object* v_x_1432_, lean_object* v_h__1_1433_, lean_object* v_h__2_1434_, lean_object* v_h__3_1435_, lean_object* v_h__4_1436_, lean_object* v_h__5_1437_, lean_object* v_h__6_1438_, lean_object* v_h__7_1439_, lean_object* v_h__8_1440_, lean_object* v_h__9_1441_, lean_object* v_h__10_1442_, lean_object* v_h__11_1443_, lean_object* v_h__12_1444_, lean_object* v_h__13_1445_, lean_object* v_h__14_1446_, lean_object* v_h__15_1447_, lean_object* v_h__16_1448_){
_start:
{
switch(lean_obj_tag(v_x_1432_))
{
case 0:
{
lean_object* v___x_1449_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__1_1433_);
v___x_1449_ = lean_apply_1(v_h__2_1434_, lean_box(0));
return v___x_1449_;
}
case 1:
{
lean_object* v_f_1450_; lean_object* v___x_1451_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_f_1450_ = lean_ctor_get(v_x_1432_, 0);
lean_inc_ref(v_f_1450_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1451_ = lean_apply_2(v_h__3_1435_, lean_box(0), v_f_1450_);
return v___x_1451_;
}
case 2:
{
lean_object* v_s_1452_; lean_object* v___x_1453_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_s_1452_ = lean_ctor_get(v_x_1432_, 0);
lean_inc_ref(v_s_1452_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1453_ = lean_apply_2(v_h__4_1436_, lean_box(0), v_s_1452_);
return v___x_1453_;
}
case 3:
{
lean_object* v_id_1454_; lean_object* v_d_1455_; lean_object* v___x_1456_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_id_1454_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_id_1454_);
v_d_1455_ = lean_ctor_get(v_x_1432_, 1);
lean_inc(v_d_1455_);
lean_dec_ref_known(v_x_1432_, 2);
v___x_1456_ = lean_apply_3(v_h__5_1437_, lean_box(0), v_id_1454_, v_d_1455_);
return v___x_1456_;
}
case 4:
{
lean_object* v_d_1457_; lean_object* v___x_1458_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_d_1457_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_d_1457_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1458_ = lean_apply_2(v_h__6_1438_, lean_box(0), v_d_1457_);
return v___x_1458_;
}
case 5:
{
lean_object* v_d_1459_; lean_object* v___x_1460_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_d_1459_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_d_1459_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1460_ = lean_apply_2(v_h__7_1439_, lean_box(0), v_d_1459_);
return v___x_1460_;
}
case 6:
{
lean_object* v_n_1461_; uint8_t v_isCumulative_1462_; lean_object* v_d_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_n_1461_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_n_1461_);
v_isCumulative_1462_ = lean_ctor_get_uint8(v_x_1432_, sizeof(void*)*2);
v_d_1463_ = lean_ctor_get(v_x_1432_, 1);
lean_inc(v_d_1463_);
lean_dec_ref_known(v_x_1432_, 2);
v___x_1464_ = lean_box(v_isCumulative_1462_);
v___x_1465_ = lean_apply_4(v_h__8_1440_, lean_box(0), v_n_1461_, v___x_1464_, v_d_1463_);
return v___x_1465_;
}
case 7:
{
lean_object* v_d_1466_; lean_object* v___x_1467_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_d_1466_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_d_1466_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1467_ = lean_apply_2(v_h__9_1441_, lean_box(0), v_d_1466_);
return v___x_1467_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1468_; lean_object* v_d_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_onlyNonCumulative_1468_ = lean_ctor_get_uint8(v_x_1432_, sizeof(void*)*1);
v_d_1469_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_d_1469_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1470_ = lean_box(v_onlyNonCumulative_1468_);
v___x_1471_ = lean_apply_3(v_h__10_1442_, lean_box(0), v___x_1470_, v_d_1469_);
return v___x_1471_;
}
case 9:
{
lean_object* v_d_1472_; lean_object* v___x_1473_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_d_1472_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_d_1472_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1473_ = lean_apply_2(v_h__11_1443_, lean_box(0), v_d_1472_);
return v___x_1473_;
}
case 10:
{
lean_object* v_d_1474_; lean_object* v___x_1475_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_d_1474_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_d_1474_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1475_ = lean_apply_2(v_h__12_1444_, lean_box(0), v_d_1474_);
return v___x_1475_;
}
case 11:
{
lean_object* v_d_1476_; lean_object* v___x_1477_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_d_1476_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_d_1476_);
lean_dec_ref_known(v_x_1432_, 1);
v___x_1477_ = lean_apply_2(v_h__13_1445_, lean_box(0), v_d_1476_);
return v___x_1477_;
}
case 12:
{
lean_object* v_p_1478_; lean_object* v_d_1479_; lean_object* v___x_1480_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
v_p_1478_ = lean_ctor_get(v_x_1432_, 0);
lean_inc_ref(v_p_1478_);
v_d_1479_ = lean_ctor_get(v_x_1432_, 1);
lean_inc(v_d_1479_);
lean_dec_ref_known(v_x_1432_, 2);
v___x_1480_ = lean_apply_3(v_h__1_1433_, lean_box(0), v_p_1478_, v_d_1479_);
return v___x_1480_;
}
case 13:
{
lean_object* v_cost_1481_; lean_object* v_d_1482_; lean_object* v___x_1483_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__15_1447_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_cost_1481_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_cost_1481_);
v_d_1482_ = lean_ctor_get(v_x_1432_, 1);
lean_inc(v_d_1482_);
lean_dec_ref_known(v_x_1432_, 2);
v___x_1483_ = lean_apply_3(v_h__14_1446_, lean_box(0), v_cost_1481_, v_d_1482_);
return v___x_1483_;
}
case 14:
{
lean_object* v_a_1484_; lean_object* v_b_1485_; lean_object* v___x_1486_; 
lean_dec(v_h__16_1448_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_a_1484_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_a_1484_);
v_b_1485_ = lean_ctor_get(v_x_1432_, 1);
lean_inc(v_b_1485_);
lean_dec_ref_known(v_x_1432_, 2);
v___x_1486_ = lean_apply_3(v_h__15_1447_, lean_box(0), v_a_1484_, v_b_1485_);
return v___x_1486_;
}
default: 
{
lean_object* v_a_1487_; lean_object* v_b_1488_; lean_object* v___x_1489_; 
lean_dec(v_h__15_1447_);
lean_dec(v_h__14_1446_);
lean_dec(v_h__13_1445_);
lean_dec(v_h__12_1444_);
lean_dec(v_h__11_1443_);
lean_dec(v_h__10_1442_);
lean_dec(v_h__9_1441_);
lean_dec(v_h__8_1440_);
lean_dec(v_h__7_1439_);
lean_dec(v_h__6_1438_);
lean_dec(v_h__5_1437_);
lean_dec(v_h__4_1436_);
lean_dec(v_h__3_1435_);
lean_dec(v_h__2_1434_);
lean_dec(v_h__1_1433_);
v_a_1487_ = lean_ctor_get(v_x_1432_, 0);
lean_inc(v_a_1487_);
v_b_1488_ = lean_ctor_get(v_x_1432_, 1);
lean_inc(v_b_1488_);
lean_dec_ref_known(v_x_1432_, 2);
v___x_1489_ = lean_apply_3(v_h__16_1448_, lean_box(0), v_a_1487_, v_b_1488_);
return v___x_1489_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___redArg___boxed(lean_object** _args){
lean_object* v_x_1490_ = _args[0];
lean_object* v_h__1_1491_ = _args[1];
lean_object* v_h__2_1492_ = _args[2];
lean_object* v_h__3_1493_ = _args[3];
lean_object* v_h__4_1494_ = _args[4];
lean_object* v_h__5_1495_ = _args[5];
lean_object* v_h__6_1496_ = _args[6];
lean_object* v_h__7_1497_ = _args[7];
lean_object* v_h__8_1498_ = _args[8];
lean_object* v_h__9_1499_ = _args[9];
lean_object* v_h__10_1500_ = _args[10];
lean_object* v_h__11_1501_ = _args[11];
lean_object* v_h__12_1502_ = _args[12];
lean_object* v_h__13_1503_ = _args[13];
lean_object* v_h__14_1504_ = _args[14];
lean_object* v_h__15_1505_ = _args[15];
lean_object* v_h__16_1506_ = _args[16];
_start:
{
lean_object* v_res_1507_; 
v_res_1507_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___redArg(v_x_1490_, v_h__1_1491_, v_h__2_1492_, v_h__3_1493_, v_h__4_1494_, v_h__5_1495_, v_h__6_1496_, v_h__7_1497_, v_h__8_1498_, v_h__9_1499_, v_h__10_1500_, v_h__11_1501_, v_h__12_1502_, v_h__13_1503_, v_h__14_1504_, v_h__15_1505_, v_h__16_1506_);
return v_res_1507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter(lean_object* v_motive_1508_, lean_object* v_x_1509_, lean_object* v_x_1510_, lean_object* v_h__1_1511_, lean_object* v_h__2_1512_, lean_object* v_h__3_1513_, lean_object* v_h__4_1514_, lean_object* v_h__5_1515_, lean_object* v_h__6_1516_, lean_object* v_h__7_1517_, lean_object* v_h__8_1518_, lean_object* v_h__9_1519_, lean_object* v_h__10_1520_, lean_object* v_h__11_1521_, lean_object* v_h__12_1522_, lean_object* v_h__13_1523_, lean_object* v_h__14_1524_, lean_object* v_h__15_1525_, lean_object* v_h__16_1526_){
_start:
{
switch(lean_obj_tag(v_x_1510_))
{
case 0:
{
lean_object* v___x_1527_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__1_1511_);
v___x_1527_ = lean_apply_1(v_h__2_1512_, lean_box(0));
return v___x_1527_;
}
case 1:
{
lean_object* v_f_1528_; lean_object* v___x_1529_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_f_1528_ = lean_ctor_get(v_x_1510_, 0);
lean_inc_ref(v_f_1528_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1529_ = lean_apply_2(v_h__3_1513_, lean_box(0), v_f_1528_);
return v___x_1529_;
}
case 2:
{
lean_object* v_s_1530_; lean_object* v___x_1531_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_s_1530_ = lean_ctor_get(v_x_1510_, 0);
lean_inc_ref(v_s_1530_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1531_ = lean_apply_2(v_h__4_1514_, lean_box(0), v_s_1530_);
return v___x_1531_;
}
case 3:
{
lean_object* v_id_1532_; lean_object* v_d_1533_; lean_object* v___x_1534_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_id_1532_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_id_1532_);
v_d_1533_ = lean_ctor_get(v_x_1510_, 1);
lean_inc(v_d_1533_);
lean_dec_ref_known(v_x_1510_, 2);
v___x_1534_ = lean_apply_3(v_h__5_1515_, lean_box(0), v_id_1532_, v_d_1533_);
return v___x_1534_;
}
case 4:
{
lean_object* v_d_1535_; lean_object* v___x_1536_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_d_1535_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_d_1535_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1536_ = lean_apply_2(v_h__6_1516_, lean_box(0), v_d_1535_);
return v___x_1536_;
}
case 5:
{
lean_object* v_d_1537_; lean_object* v___x_1538_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_d_1537_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_d_1537_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1538_ = lean_apply_2(v_h__7_1517_, lean_box(0), v_d_1537_);
return v___x_1538_;
}
case 6:
{
lean_object* v_n_1539_; uint8_t v_isCumulative_1540_; lean_object* v_d_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_n_1539_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_n_1539_);
v_isCumulative_1540_ = lean_ctor_get_uint8(v_x_1510_, sizeof(void*)*2);
v_d_1541_ = lean_ctor_get(v_x_1510_, 1);
lean_inc(v_d_1541_);
lean_dec_ref_known(v_x_1510_, 2);
v___x_1542_ = lean_box(v_isCumulative_1540_);
v___x_1543_ = lean_apply_4(v_h__8_1518_, lean_box(0), v_n_1539_, v___x_1542_, v_d_1541_);
return v___x_1543_;
}
case 7:
{
lean_object* v_d_1544_; lean_object* v___x_1545_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_d_1544_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_d_1544_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1545_ = lean_apply_2(v_h__9_1519_, lean_box(0), v_d_1544_);
return v___x_1545_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1546_; lean_object* v_d_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_onlyNonCumulative_1546_ = lean_ctor_get_uint8(v_x_1510_, sizeof(void*)*1);
v_d_1547_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_d_1547_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1548_ = lean_box(v_onlyNonCumulative_1546_);
v___x_1549_ = lean_apply_3(v_h__10_1520_, lean_box(0), v___x_1548_, v_d_1547_);
return v___x_1549_;
}
case 9:
{
lean_object* v_d_1550_; lean_object* v___x_1551_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_d_1550_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_d_1550_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1551_ = lean_apply_2(v_h__11_1521_, lean_box(0), v_d_1550_);
return v___x_1551_;
}
case 10:
{
lean_object* v_d_1552_; lean_object* v___x_1553_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_d_1552_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_d_1552_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1553_ = lean_apply_2(v_h__12_1522_, lean_box(0), v_d_1552_);
return v___x_1553_;
}
case 11:
{
lean_object* v_d_1554_; lean_object* v___x_1555_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_d_1554_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_d_1554_);
lean_dec_ref_known(v_x_1510_, 1);
v___x_1555_ = lean_apply_2(v_h__13_1523_, lean_box(0), v_d_1554_);
return v___x_1555_;
}
case 12:
{
lean_object* v_p_1556_; lean_object* v_d_1557_; lean_object* v___x_1558_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
v_p_1556_ = lean_ctor_get(v_x_1510_, 0);
lean_inc_ref(v_p_1556_);
v_d_1557_ = lean_ctor_get(v_x_1510_, 1);
lean_inc(v_d_1557_);
lean_dec_ref_known(v_x_1510_, 2);
v___x_1558_ = lean_apply_3(v_h__1_1511_, lean_box(0), v_p_1556_, v_d_1557_);
return v___x_1558_;
}
case 13:
{
lean_object* v_cost_1559_; lean_object* v_d_1560_; lean_object* v___x_1561_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__15_1525_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_cost_1559_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_cost_1559_);
v_d_1560_ = lean_ctor_get(v_x_1510_, 1);
lean_inc(v_d_1560_);
lean_dec_ref_known(v_x_1510_, 2);
v___x_1561_ = lean_apply_3(v_h__14_1524_, lean_box(0), v_cost_1559_, v_d_1560_);
return v___x_1561_;
}
case 14:
{
lean_object* v_a_1562_; lean_object* v_b_1563_; lean_object* v___x_1564_; 
lean_dec(v_h__16_1526_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_a_1562_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_a_1562_);
v_b_1563_ = lean_ctor_get(v_x_1510_, 1);
lean_inc(v_b_1563_);
lean_dec_ref_known(v_x_1510_, 2);
v___x_1564_ = lean_apply_3(v_h__15_1525_, lean_box(0), v_a_1562_, v_b_1563_);
return v___x_1564_;
}
default: 
{
lean_object* v_a_1565_; lean_object* v_b_1566_; lean_object* v___x_1567_; 
lean_dec(v_h__15_1525_);
lean_dec(v_h__14_1524_);
lean_dec(v_h__13_1523_);
lean_dec(v_h__12_1522_);
lean_dec(v_h__11_1521_);
lean_dec(v_h__10_1520_);
lean_dec(v_h__9_1519_);
lean_dec(v_h__8_1518_);
lean_dec(v_h__7_1517_);
lean_dec(v_h__6_1516_);
lean_dec(v_h__5_1515_);
lean_dec(v_h__4_1514_);
lean_dec(v_h__3_1513_);
lean_dec(v_h__2_1512_);
lean_dec(v_h__1_1511_);
v_a_1565_ = lean_ctor_get(v_x_1510_, 0);
lean_inc(v_a_1565_);
v_b_1566_ = lean_ctor_get(v_x_1510_, 1);
lean_inc(v_b_1566_);
lean_dec_ref_known(v_x_1510_, 2);
v___x_1567_ = lean_apply_3(v_h__16_1526_, lean_box(0), v_a_1565_, v_b_1566_);
return v___x_1567_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter___boxed(lean_object** _args){
lean_object* v_motive_1568_ = _args[0];
lean_object* v_x_1569_ = _args[1];
lean_object* v_x_1570_ = _args[2];
lean_object* v_h__1_1571_ = _args[3];
lean_object* v_h__2_1572_ = _args[4];
lean_object* v_h__3_1573_ = _args[5];
lean_object* v_h__4_1574_ = _args[6];
lean_object* v_h__5_1575_ = _args[7];
lean_object* v_h__6_1576_ = _args[8];
lean_object* v_h__7_1577_ = _args[9];
lean_object* v_h__8_1578_ = _args[10];
lean_object* v_h__9_1579_ = _args[11];
lean_object* v_h__10_1580_ = _args[12];
lean_object* v_h__11_1581_ = _args[13];
lean_object* v_h__12_1582_ = _args[14];
lean_object* v_h__13_1583_ = _args[15];
lean_object* v_h__14_1584_ = _args[16];
lean_object* v_h__15_1585_ = _args[17];
lean_object* v_h__16_1586_ = _args[18];
_start:
{
lean_object* v_res_1587_; 
v_res_1587_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_containsGuarded_match__1_splitter(v_motive_1568_, v_x_1569_, v_x_1570_, v_h__1_1571_, v_h__2_1572_, v_h__3_1573_, v_h__4_1574_, v_h__5_1575_, v_h__6_1576_, v_h__7_1577_, v_h__8_1578_, v_h__9_1579_, v_h__10_1580_, v_h__11_1581_, v_h__12_1582_, v_h__13_1583_, v_h__14_1584_, v_h__15_1585_, v_h__16_1586_);
return v_res_1587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___redArg(lean_object* v_t_1588_, lean_object* v_failure_1589_, lean_object* v_newline_1590_, lean_object* v_text_1591_, lean_object* v_tagged_1592_, lean_object* v_flattened_1593_, lean_object* v_unflattenable_1594_, lean_object* v_indented_1595_, lean_object* v_aligned_1596_, lean_object* v_unindented_1597_, lean_object* v_final_1598_, lean_object* v_initial_1599_, lean_object* v_free_1600_, lean_object* v_guarded_1601_, lean_object* v_costing_1602_, lean_object* v_either_1603_, lean_object* v_append_1604_){
_start:
{
switch(lean_obj_tag(v_t_1588_))
{
case 0:
{
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
lean_inc(v_failure_1589_);
return v_failure_1589_;
}
case 1:
{
lean_object* v_f_1605_; lean_object* v___x_1606_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
v_f_1605_ = lean_ctor_get(v_t_1588_, 1);
lean_inc_ref(v_f_1605_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1606_ = lean_apply_1(v_newline_1590_, v_f_1605_);
return v___x_1606_;
}
case 2:
{
lean_object* v_s_1607_; lean_object* v___x_1608_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_newline_1590_);
v_s_1607_ = lean_ctor_get(v_t_1588_, 1);
lean_inc_ref(v_s_1607_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1608_ = lean_apply_1(v_text_1591_, v_s_1607_);
return v___x_1608_;
}
case 3:
{
lean_object* v_id_1609_; lean_object* v_d_1610_; lean_object* v___x_1611_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_id_1609_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_id_1609_);
v_d_1610_ = lean_ctor_get(v_t_1588_, 2);
lean_inc(v_d_1610_);
lean_dec_ref_known(v_t_1588_, 3);
v___x_1611_ = lean_apply_2(v_tagged_1592_, v_id_1609_, v_d_1610_);
return v___x_1611_;
}
case 4:
{
lean_object* v_d_1612_; lean_object* v___x_1613_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_d_1612_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_d_1612_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1613_ = lean_apply_1(v_flattened_1593_, v_d_1612_);
return v___x_1613_;
}
case 5:
{
lean_object* v_d_1614_; lean_object* v___x_1615_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_d_1614_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_d_1614_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1615_ = lean_apply_1(v_unflattenable_1594_, v_d_1614_);
return v___x_1615_;
}
case 6:
{
lean_object* v_n_1616_; uint8_t v_isCumulative_1617_; lean_object* v_d_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_n_1616_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_n_1616_);
v_isCumulative_1617_ = lean_ctor_get_uint8(v_t_1588_, sizeof(void*)*3 + 8);
v_d_1618_ = lean_ctor_get(v_t_1588_, 2);
lean_inc(v_d_1618_);
lean_dec_ref_known(v_t_1588_, 3);
v___x_1619_ = lean_box(v_isCumulative_1617_);
v___x_1620_ = lean_apply_3(v_indented_1595_, v_n_1616_, v___x_1619_, v_d_1618_);
return v___x_1620_;
}
case 7:
{
lean_object* v_d_1621_; lean_object* v___x_1622_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_d_1621_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_d_1621_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1622_ = lean_apply_1(v_aligned_1596_, v_d_1621_);
return v___x_1622_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1623_; lean_object* v_d_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_onlyNonCumulative_1623_ = lean_ctor_get_uint8(v_t_1588_, sizeof(void*)*2 + 8);
v_d_1624_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_d_1624_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1625_ = lean_box(v_onlyNonCumulative_1623_);
v___x_1626_ = lean_apply_2(v_unindented_1597_, v___x_1625_, v_d_1624_);
return v___x_1626_;
}
case 9:
{
lean_object* v_d_1627_; lean_object* v___x_1628_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_d_1627_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_d_1627_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1628_ = lean_apply_1(v_final_1598_, v_d_1627_);
return v___x_1628_;
}
case 10:
{
lean_object* v_d_1629_; lean_object* v___x_1630_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_d_1629_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_d_1629_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1630_ = lean_apply_1(v_initial_1599_, v_d_1629_);
return v___x_1630_;
}
case 11:
{
lean_object* v_d_1631_; lean_object* v___x_1632_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_d_1631_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_d_1631_);
lean_dec_ref_known(v_t_1588_, 2);
v___x_1632_ = lean_apply_1(v_free_1600_, v_d_1631_);
return v___x_1632_;
}
case 12:
{
lean_object* v_p_1633_; lean_object* v_d_1634_; lean_object* v___x_1635_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_p_1633_ = lean_ctor_get(v_t_1588_, 1);
lean_inc_ref(v_p_1633_);
v_d_1634_ = lean_ctor_get(v_t_1588_, 2);
lean_inc(v_d_1634_);
lean_dec_ref_known(v_t_1588_, 3);
v___x_1635_ = lean_apply_2(v_guarded_1601_, v_p_1633_, v_d_1634_);
return v___x_1635_;
}
case 13:
{
lean_object* v_cost_1636_; lean_object* v_d_1637_; lean_object* v___x_1638_; 
lean_dec(v_append_1604_);
lean_dec(v_either_1603_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_cost_1636_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_cost_1636_);
v_d_1637_ = lean_ctor_get(v_t_1588_, 2);
lean_inc(v_d_1637_);
lean_dec_ref_known(v_t_1588_, 3);
v___x_1638_ = lean_apply_2(v_costing_1602_, v_cost_1636_, v_d_1637_);
return v___x_1638_;
}
case 14:
{
lean_object* v_a_1639_; lean_object* v_b_1640_; lean_object* v___x_1641_; 
lean_dec(v_append_1604_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_a_1639_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_a_1639_);
v_b_1640_ = lean_ctor_get(v_t_1588_, 2);
lean_inc(v_b_1640_);
lean_dec_ref_known(v_t_1588_, 3);
v___x_1641_ = lean_apply_2(v_either_1603_, v_a_1639_, v_b_1640_);
return v___x_1641_;
}
default: 
{
lean_object* v_a_1642_; lean_object* v_b_1643_; lean_object* v___x_1644_; 
lean_dec(v_either_1603_);
lean_dec(v_costing_1602_);
lean_dec(v_guarded_1601_);
lean_dec(v_free_1600_);
lean_dec(v_initial_1599_);
lean_dec(v_final_1598_);
lean_dec(v_unindented_1597_);
lean_dec(v_aligned_1596_);
lean_dec(v_indented_1595_);
lean_dec(v_unflattenable_1594_);
lean_dec(v_flattened_1593_);
lean_dec(v_tagged_1592_);
lean_dec(v_text_1591_);
lean_dec(v_newline_1590_);
v_a_1642_ = lean_ctor_get(v_t_1588_, 1);
lean_inc(v_a_1642_);
v_b_1643_ = lean_ctor_get(v_t_1588_, 2);
lean_inc(v_b_1643_);
lean_dec_ref_known(v_t_1588_, 3);
v___x_1644_ = lean_apply_2(v_append_1604_, v_a_1642_, v_b_1643_);
return v___x_1644_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___redArg___boxed(lean_object** _args){
lean_object* v_t_1645_ = _args[0];
lean_object* v_failure_1646_ = _args[1];
lean_object* v_newline_1647_ = _args[2];
lean_object* v_text_1648_ = _args[3];
lean_object* v_tagged_1649_ = _args[4];
lean_object* v_flattened_1650_ = _args[5];
lean_object* v_unflattenable_1651_ = _args[6];
lean_object* v_indented_1652_ = _args[7];
lean_object* v_aligned_1653_ = _args[8];
lean_object* v_unindented_1654_ = _args[9];
lean_object* v_final_1655_ = _args[10];
lean_object* v_initial_1656_ = _args[11];
lean_object* v_free_1657_ = _args[12];
lean_object* v_guarded_1658_ = _args[13];
lean_object* v_costing_1659_ = _args[14];
lean_object* v_either_1660_ = _args[15];
lean_object* v_append_1661_ = _args[16];
_start:
{
lean_object* v_res_1662_; 
v_res_1662_ = l_Lean_Fmt_Doc_casesOn___override___redArg(v_t_1645_, v_failure_1646_, v_newline_1647_, v_text_1648_, v_tagged_1649_, v_flattened_1650_, v_unflattenable_1651_, v_indented_1652_, v_aligned_1653_, v_unindented_1654_, v_final_1655_, v_initial_1656_, v_free_1657_, v_guarded_1658_, v_costing_1659_, v_either_1660_, v_append_1661_);
lean_dec(v_failure_1646_);
return v_res_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override(lean_object* v_00_u03c4_1663_, lean_object* v_motive_1664_, lean_object* v_t_1665_, lean_object* v_failure_1666_, lean_object* v_newline_1667_, lean_object* v_text_1668_, lean_object* v_tagged_1669_, lean_object* v_flattened_1670_, lean_object* v_unflattenable_1671_, lean_object* v_indented_1672_, lean_object* v_aligned_1673_, lean_object* v_unindented_1674_, lean_object* v_final_1675_, lean_object* v_initial_1676_, lean_object* v_free_1677_, lean_object* v_guarded_1678_, lean_object* v_costing_1679_, lean_object* v_either_1680_, lean_object* v_append_1681_){
_start:
{
switch(lean_obj_tag(v_t_1665_))
{
case 0:
{
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
lean_inc(v_failure_1666_);
return v_failure_1666_;
}
case 1:
{
lean_object* v_f_1682_; lean_object* v___x_1683_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
v_f_1682_ = lean_ctor_get(v_t_1665_, 1);
lean_inc_ref(v_f_1682_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1683_ = lean_apply_1(v_newline_1667_, v_f_1682_);
return v___x_1683_;
}
case 2:
{
lean_object* v_s_1684_; lean_object* v___x_1685_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_newline_1667_);
v_s_1684_ = lean_ctor_get(v_t_1665_, 1);
lean_inc_ref(v_s_1684_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1685_ = lean_apply_1(v_text_1668_, v_s_1684_);
return v___x_1685_;
}
case 3:
{
lean_object* v_id_1686_; lean_object* v_d_1687_; lean_object* v___x_1688_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_id_1686_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_id_1686_);
v_d_1687_ = lean_ctor_get(v_t_1665_, 2);
lean_inc(v_d_1687_);
lean_dec_ref_known(v_t_1665_, 3);
v___x_1688_ = lean_apply_2(v_tagged_1669_, v_id_1686_, v_d_1687_);
return v___x_1688_;
}
case 4:
{
lean_object* v_d_1689_; lean_object* v___x_1690_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_d_1689_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_d_1689_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1690_ = lean_apply_1(v_flattened_1670_, v_d_1689_);
return v___x_1690_;
}
case 5:
{
lean_object* v_d_1691_; lean_object* v___x_1692_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_d_1691_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_d_1691_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1692_ = lean_apply_1(v_unflattenable_1671_, v_d_1691_);
return v___x_1692_;
}
case 6:
{
lean_object* v_n_1693_; uint8_t v_isCumulative_1694_; lean_object* v_d_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_n_1693_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_n_1693_);
v_isCumulative_1694_ = lean_ctor_get_uint8(v_t_1665_, sizeof(void*)*3 + 8);
v_d_1695_ = lean_ctor_get(v_t_1665_, 2);
lean_inc(v_d_1695_);
lean_dec_ref_known(v_t_1665_, 3);
v___x_1696_ = lean_box(v_isCumulative_1694_);
v___x_1697_ = lean_apply_3(v_indented_1672_, v_n_1693_, v___x_1696_, v_d_1695_);
return v___x_1697_;
}
case 7:
{
lean_object* v_d_1698_; lean_object* v___x_1699_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_d_1698_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_d_1698_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1699_ = lean_apply_1(v_aligned_1673_, v_d_1698_);
return v___x_1699_;
}
case 8:
{
uint8_t v_onlyNonCumulative_1700_; lean_object* v_d_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_onlyNonCumulative_1700_ = lean_ctor_get_uint8(v_t_1665_, sizeof(void*)*2 + 8);
v_d_1701_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_d_1701_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1702_ = lean_box(v_onlyNonCumulative_1700_);
v___x_1703_ = lean_apply_2(v_unindented_1674_, v___x_1702_, v_d_1701_);
return v___x_1703_;
}
case 9:
{
lean_object* v_d_1704_; lean_object* v___x_1705_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_d_1704_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_d_1704_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1705_ = lean_apply_1(v_final_1675_, v_d_1704_);
return v___x_1705_;
}
case 10:
{
lean_object* v_d_1706_; lean_object* v___x_1707_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_d_1706_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_d_1706_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1707_ = lean_apply_1(v_initial_1676_, v_d_1706_);
return v___x_1707_;
}
case 11:
{
lean_object* v_d_1708_; lean_object* v___x_1709_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_d_1708_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_d_1708_);
lean_dec_ref_known(v_t_1665_, 2);
v___x_1709_ = lean_apply_1(v_free_1677_, v_d_1708_);
return v___x_1709_;
}
case 12:
{
lean_object* v_p_1710_; lean_object* v_d_1711_; lean_object* v___x_1712_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_p_1710_ = lean_ctor_get(v_t_1665_, 1);
lean_inc_ref(v_p_1710_);
v_d_1711_ = lean_ctor_get(v_t_1665_, 2);
lean_inc(v_d_1711_);
lean_dec_ref_known(v_t_1665_, 3);
v___x_1712_ = lean_apply_2(v_guarded_1678_, v_p_1710_, v_d_1711_);
return v___x_1712_;
}
case 13:
{
lean_object* v_cost_1713_; lean_object* v_d_1714_; lean_object* v___x_1715_; 
lean_dec(v_append_1681_);
lean_dec(v_either_1680_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_cost_1713_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_cost_1713_);
v_d_1714_ = lean_ctor_get(v_t_1665_, 2);
lean_inc(v_d_1714_);
lean_dec_ref_known(v_t_1665_, 3);
v___x_1715_ = lean_apply_2(v_costing_1679_, v_cost_1713_, v_d_1714_);
return v___x_1715_;
}
case 14:
{
lean_object* v_a_1716_; lean_object* v_b_1717_; lean_object* v___x_1718_; 
lean_dec(v_append_1681_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_a_1716_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_a_1716_);
v_b_1717_ = lean_ctor_get(v_t_1665_, 2);
lean_inc(v_b_1717_);
lean_dec_ref_known(v_t_1665_, 3);
v___x_1718_ = lean_apply_2(v_either_1680_, v_a_1716_, v_b_1717_);
return v___x_1718_;
}
default: 
{
lean_object* v_a_1719_; lean_object* v_b_1720_; lean_object* v___x_1721_; 
lean_dec(v_either_1680_);
lean_dec(v_costing_1679_);
lean_dec(v_guarded_1678_);
lean_dec(v_free_1677_);
lean_dec(v_initial_1676_);
lean_dec(v_final_1675_);
lean_dec(v_unindented_1674_);
lean_dec(v_aligned_1673_);
lean_dec(v_indented_1672_);
lean_dec(v_unflattenable_1671_);
lean_dec(v_flattened_1670_);
lean_dec(v_tagged_1669_);
lean_dec(v_text_1668_);
lean_dec(v_newline_1667_);
v_a_1719_ = lean_ctor_get(v_t_1665_, 1);
lean_inc(v_a_1719_);
v_b_1720_ = lean_ctor_get(v_t_1665_, 2);
lean_inc(v_b_1720_);
lean_dec_ref_known(v_t_1665_, 3);
v___x_1721_ = lean_apply_2(v_append_1681_, v_a_1719_, v_b_1720_);
return v___x_1721_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_casesOn___override___boxed(lean_object** _args){
lean_object* v_00_u03c4_1722_ = _args[0];
lean_object* v_motive_1723_ = _args[1];
lean_object* v_t_1724_ = _args[2];
lean_object* v_failure_1725_ = _args[3];
lean_object* v_newline_1726_ = _args[4];
lean_object* v_text_1727_ = _args[5];
lean_object* v_tagged_1728_ = _args[6];
lean_object* v_flattened_1729_ = _args[7];
lean_object* v_unflattenable_1730_ = _args[8];
lean_object* v_indented_1731_ = _args[9];
lean_object* v_aligned_1732_ = _args[10];
lean_object* v_unindented_1733_ = _args[11];
lean_object* v_final_1734_ = _args[12];
lean_object* v_initial_1735_ = _args[13];
lean_object* v_free_1736_ = _args[14];
lean_object* v_guarded_1737_ = _args[15];
lean_object* v_costing_1738_ = _args[16];
lean_object* v_either_1739_ = _args[17];
lean_object* v_append_1740_ = _args[18];
_start:
{
lean_object* v_res_1741_; 
v_res_1741_ = l_Lean_Fmt_Doc_casesOn___override(v_00_u03c4_1722_, v_motive_1723_, v_t_1724_, v_failure_1725_, v_newline_1726_, v_text_1727_, v_tagged_1728_, v_flattened_1729_, v_unflattenable_1730_, v_indented_1731_, v_aligned_1732_, v_unindented_1733_, v_final_1734_, v_initial_1735_, v_free_1736_, v_guarded_1737_, v_costing_1738_, v_either_1739_, v_append_1740_);
lean_dec(v_failure_1725_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override___redArg(){
_start:
{
lean_object* v___x_1743_; 
v___x_1743_ = lean_box(0);
return v___x_1743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override___redArg___boxed(lean_object* v___dummy_1744_){
_start:
{
lean_object* v_res_1745_; 
v_res_1745_ = l_Lean_Fmt_Doc_failure___override___redArg();
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failure___override(lean_object* v_00_u03c4_1746_){
_start:
{
lean_object* v___x_1747_; 
v___x_1747_ = lean_box(0);
return v___x_1747_;
}
}
static uint16_t _init_l_Lean_Fmt_Doc_newline___override___redArg___closed__1(void){
_start:
{
uint16_t v___x_1750_; uint16_t v___x_1751_; 
v___x_1750_ = l_Lean_Fmt_newlineFailureSet;
v___x_1751_ = lean_uint16_complement(v___x_1750_);
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline___override___redArg(lean_object* v_f_1752_){
_start:
{
uint16_t v___x_1753_; lean_object* v___x_1754_; uint8_t v___y_1756_; uint8_t v___y_1757_; lean_object* v___x_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; uint8_t v___y_1766_; 
v___x_1753_ = l_Lean_Fmt_newlineFailureSet;
v___x_1754_ = ((lean_object*)(l_Lean_Fmt_Doc_newline___override___redArg___closed__0));
v___x_1762_ = lean_string_utf8_byte_size(v_f_1752_);
v___x_1763_ = lean_unsigned_to_nat(0u);
v___x_1764_ = lean_nat_dec_eq(v___x_1762_, v___x_1763_);
if (v___x_1764_ == 0)
{
uint8_t v___x_1769_; 
v___x_1769_ = 2;
v___y_1766_ = v___x_1769_;
goto v___jp_1765_;
}
else
{
uint8_t v___x_1770_; 
v___x_1770_ = 1;
v___y_1766_ = v___x_1770_;
goto v___jp_1765_;
}
v___jp_1755_:
{
uint8_t v___x_1758_; uint16_t v___x_1759_; uint8_t v___x_1760_; lean_object* v___x_1761_; 
v___x_1758_ = 1;
v___x_1759_ = lean_uint16_once(&l_Lean_Fmt_Doc_newline___override___redArg___closed__1, &l_Lean_Fmt_Doc_newline___override___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_newline___override___redArg___closed__1);
v___x_1760_ = 0;
v___x_1761_ = lean_alloc_ctor(1, 2, 8);
lean_ctor_set(v___x_1761_, 0, v___x_1754_);
lean_ctor_set(v___x_1761_, 1, v_f_1752_);
lean_ctor_set_uint16(v___x_1761_, sizeof(void*)*2, v___x_1753_);
lean_ctor_set_uint8(v___x_1761_, sizeof(void*)*2 + 4, v___y_1756_);
lean_ctor_set_uint8(v___x_1761_, sizeof(void*)*2 + 5, v___y_1757_);
lean_ctor_set_uint8(v___x_1761_, sizeof(void*)*2 + 6, v___x_1758_);
lean_ctor_set_uint16(v___x_1761_, sizeof(void*)*2 + 2, v___x_1759_);
lean_ctor_set_uint8(v___x_1761_, sizeof(void*)*2 + 7, v___x_1760_);
return v___x_1761_;
}
v___jp_1765_:
{
if (v___x_1764_ == 0)
{
uint8_t v___x_1767_; 
v___x_1767_ = 0;
v___y_1756_ = v___y_1766_;
v___y_1757_ = v___x_1767_;
goto v___jp_1755_;
}
else
{
uint8_t v___x_1768_; 
v___x_1768_ = 1;
v___y_1756_ = v___y_1766_;
v___y_1757_ = v___x_1768_;
goto v___jp_1755_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_newline___override(lean_object* v_00_u03c4_1771_, lean_object* v_f_1772_){
_start:
{
lean_object* v___x_1773_; 
v___x_1773_ = l_Lean_Fmt_Doc_newline___override___redArg(v_f_1772_);
return v___x_1773_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_atomicness___override___redArg(lean_object* v_x_1774_){
_start:
{
switch(lean_obj_tag(v_x_1774_))
{
case 0:
{
uint8_t v___x_1775_; 
v___x_1775_ = 0;
return v___x_1775_;
}
case 3:
{
uint8_t v_atomicness_1776_; 
v_atomicness_1776_ = lean_ctor_get_uint8(v_x_1774_, sizeof(void*)*3 + 6);
return v_atomicness_1776_;
}
case 6:
{
uint8_t v_atomicness_1777_; 
v_atomicness_1777_ = lean_ctor_get_uint8(v_x_1774_, sizeof(void*)*3 + 6);
return v_atomicness_1777_;
}
case 12:
{
uint8_t v_atomicness_1778_; 
v_atomicness_1778_ = lean_ctor_get_uint8(v_x_1774_, sizeof(void*)*3 + 6);
return v_atomicness_1778_;
}
case 13:
{
uint8_t v_atomicness_1779_; 
v_atomicness_1779_ = lean_ctor_get_uint8(v_x_1774_, sizeof(void*)*3 + 6);
return v_atomicness_1779_;
}
case 14:
{
uint8_t v_atomicness_1780_; 
v_atomicness_1780_ = lean_ctor_get_uint8(v_x_1774_, sizeof(void*)*3 + 6);
return v_atomicness_1780_;
}
case 15:
{
uint8_t v_atomicness_1781_; 
v_atomicness_1781_ = lean_ctor_get_uint8(v_x_1774_, sizeof(void*)*3 + 6);
return v_atomicness_1781_;
}
default: 
{
uint8_t v_atomicness_1782_; 
v_atomicness_1782_ = lean_ctor_get_uint8(v_x_1774_, sizeof(void*)*2 + 6);
return v_atomicness_1782_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_atomicness___override___redArg___boxed(lean_object* v_x_1783_){
_start:
{
uint8_t v_res_1784_; lean_object* v_r_1785_; 
v_res_1784_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_x_1783_);
lean_dec(v_x_1783_);
v_r_1785_ = lean_box(v_res_1784_);
return v_r_1785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(lean_object* v_x_1786_){
_start:
{
if (lean_obj_tag(v_x_1786_) == 0)
{
lean_object* v___x_1787_; 
v___x_1787_ = lean_box(0);
return v___x_1787_;
}
else
{
lean_object* v_maxNewlineCount_x3f_1788_; 
v_maxNewlineCount_x3f_1788_ = lean_ctor_get(v_x_1786_, 0);
lean_inc(v_maxNewlineCount_x3f_1788_);
return v_maxNewlineCount_x3f_1788_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg___boxed(lean_object* v_x_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_x_1789_);
lean_dec(v_x_1789_);
return v_res_1790_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(lean_object* v_x_1791_){
_start:
{
switch(lean_obj_tag(v_x_1791_))
{
case 0:
{
uint8_t v___x_1792_; 
v___x_1792_ = 1;
return v___x_1792_;
}
case 3:
{
uint8_t v_alwaysNonEmptiness_1793_; 
v_alwaysNonEmptiness_1793_ = lean_ctor_get_uint8(v_x_1791_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1793_;
}
case 6:
{
uint8_t v_alwaysNonEmptiness_1794_; 
v_alwaysNonEmptiness_1794_ = lean_ctor_get_uint8(v_x_1791_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1794_;
}
case 12:
{
uint8_t v_alwaysNonEmptiness_1795_; 
v_alwaysNonEmptiness_1795_ = lean_ctor_get_uint8(v_x_1791_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1795_;
}
case 13:
{
uint8_t v_alwaysNonEmptiness_1796_; 
v_alwaysNonEmptiness_1796_ = lean_ctor_get_uint8(v_x_1791_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1796_;
}
case 14:
{
uint8_t v_alwaysNonEmptiness_1797_; 
v_alwaysNonEmptiness_1797_ = lean_ctor_get_uint8(v_x_1791_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1797_;
}
case 15:
{
uint8_t v_alwaysNonEmptiness_1798_; 
v_alwaysNonEmptiness_1798_ = lean_ctor_get_uint8(v_x_1791_, sizeof(void*)*3 + 5);
return v_alwaysNonEmptiness_1798_;
}
default: 
{
uint8_t v_alwaysNonEmptiness_1799_; 
v_alwaysNonEmptiness_1799_ = lean_ctor_get_uint8(v_x_1791_, sizeof(void*)*2 + 5);
return v_alwaysNonEmptiness_1799_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg___boxed(lean_object* v_x_1800_){
_start:
{
uint8_t v_res_1801_; lean_object* v_r_1802_; 
v_res_1801_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_x_1800_);
lean_dec(v_x_1800_);
v_r_1802_ = lean_box(v_res_1801_);
return v_r_1802_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_neverFailsSet___override___redArg(lean_object* v_x_1803_){
_start:
{
switch(lean_obj_tag(v_x_1803_))
{
case 0:
{
uint16_t v___x_1804_; 
v___x_1804_ = 0;
return v___x_1804_;
}
case 3:
{
uint16_t v_neverFailsSet_1805_; 
v_neverFailsSet_1805_ = lean_ctor_get_uint16(v_x_1803_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1805_;
}
case 6:
{
uint16_t v_neverFailsSet_1806_; 
v_neverFailsSet_1806_ = lean_ctor_get_uint16(v_x_1803_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1806_;
}
case 12:
{
uint16_t v_neverFailsSet_1807_; 
v_neverFailsSet_1807_ = lean_ctor_get_uint16(v_x_1803_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1807_;
}
case 13:
{
uint16_t v_neverFailsSet_1808_; 
v_neverFailsSet_1808_ = lean_ctor_get_uint16(v_x_1803_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1808_;
}
case 14:
{
uint16_t v_neverFailsSet_1809_; 
v_neverFailsSet_1809_ = lean_ctor_get_uint16(v_x_1803_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1809_;
}
case 15:
{
uint16_t v_neverFailsSet_1810_; 
v_neverFailsSet_1810_ = lean_ctor_get_uint16(v_x_1803_, sizeof(void*)*3 + 2);
return v_neverFailsSet_1810_;
}
default: 
{
uint16_t v_neverFailsSet_1811_; 
v_neverFailsSet_1811_ = lean_ctor_get_uint16(v_x_1803_, sizeof(void*)*2 + 2);
return v_neverFailsSet_1811_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFailsSet___override___redArg___boxed(lean_object* v_x_1812_){
_start:
{
uint16_t v_res_1813_; lean_object* v_r_1814_; 
v_res_1813_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_x_1812_);
lean_dec(v_x_1812_);
v_r_1814_ = lean_box(v_res_1813_);
return v_r_1814_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_containsGuarded___override___redArg(lean_object* v_x_1815_){
_start:
{
switch(lean_obj_tag(v_x_1815_))
{
case 0:
{
uint8_t v___x_1816_; 
v___x_1816_ = 0;
return v___x_1816_;
}
case 3:
{
uint8_t v_containsGuarded_1817_; 
v_containsGuarded_1817_ = lean_ctor_get_uint8(v_x_1815_, sizeof(void*)*3 + 7);
return v_containsGuarded_1817_;
}
case 6:
{
uint8_t v_containsGuarded_1818_; 
v_containsGuarded_1818_ = lean_ctor_get_uint8(v_x_1815_, sizeof(void*)*3 + 7);
return v_containsGuarded_1818_;
}
case 12:
{
uint8_t v_containsGuarded_1819_; 
v_containsGuarded_1819_ = lean_ctor_get_uint8(v_x_1815_, sizeof(void*)*3 + 7);
return v_containsGuarded_1819_;
}
case 13:
{
uint8_t v_containsGuarded_1820_; 
v_containsGuarded_1820_ = lean_ctor_get_uint8(v_x_1815_, sizeof(void*)*3 + 7);
return v_containsGuarded_1820_;
}
case 14:
{
uint8_t v_containsGuarded_1821_; 
v_containsGuarded_1821_ = lean_ctor_get_uint8(v_x_1815_, sizeof(void*)*3 + 7);
return v_containsGuarded_1821_;
}
case 15:
{
uint8_t v_containsGuarded_1822_; 
v_containsGuarded_1822_ = lean_ctor_get_uint8(v_x_1815_, sizeof(void*)*3 + 7);
return v_containsGuarded_1822_;
}
default: 
{
uint8_t v_containsGuarded_1823_; 
v_containsGuarded_1823_ = lean_ctor_get_uint8(v_x_1815_, sizeof(void*)*2 + 7);
return v_containsGuarded_1823_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_containsGuarded___override___redArg___boxed(lean_object* v_x_1824_){
_start:
{
uint8_t v_res_1825_; lean_object* v_r_1826_; 
v_res_1825_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_x_1824_);
lean_dec(v_x_1824_);
v_r_1826_ = lean_box(v_res_1825_);
return v_r_1826_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(lean_object* v_x_1827_){
_start:
{
switch(lean_obj_tag(v_x_1827_))
{
case 0:
{
uint8_t v___x_1828_; 
v___x_1828_ = 2;
return v___x_1828_;
}
case 3:
{
uint8_t v_alwaysEmptiness_1829_; 
v_alwaysEmptiness_1829_ = lean_ctor_get_uint8(v_x_1827_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1829_;
}
case 6:
{
uint8_t v_alwaysEmptiness_1830_; 
v_alwaysEmptiness_1830_ = lean_ctor_get_uint8(v_x_1827_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1830_;
}
case 12:
{
uint8_t v_alwaysEmptiness_1831_; 
v_alwaysEmptiness_1831_ = lean_ctor_get_uint8(v_x_1827_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1831_;
}
case 13:
{
uint8_t v_alwaysEmptiness_1832_; 
v_alwaysEmptiness_1832_ = lean_ctor_get_uint8(v_x_1827_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1832_;
}
case 14:
{
uint8_t v_alwaysEmptiness_1833_; 
v_alwaysEmptiness_1833_ = lean_ctor_get_uint8(v_x_1827_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1833_;
}
case 15:
{
uint8_t v_alwaysEmptiness_1834_; 
v_alwaysEmptiness_1834_ = lean_ctor_get_uint8(v_x_1827_, sizeof(void*)*3 + 4);
return v_alwaysEmptiness_1834_;
}
default: 
{
uint8_t v_alwaysEmptiness_1835_; 
v_alwaysEmptiness_1835_ = lean_ctor_get_uint8(v_x_1827_, sizeof(void*)*2 + 4);
return v_alwaysEmptiness_1835_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg___boxed(lean_object* v_x_1836_){
_start:
{
uint8_t v_res_1837_; lean_object* v_r_1838_; 
v_res_1837_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_x_1836_);
lean_dec(v_x_1836_);
v_r_1838_ = lean_box(v_res_1837_);
return v_r_1838_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_failureSet___override___redArg(lean_object* v_x_1839_){
_start:
{
switch(lean_obj_tag(v_x_1839_))
{
case 0:
{
uint16_t v___x_1840_; 
v___x_1840_ = 65535;
return v___x_1840_;
}
case 3:
{
uint16_t v_failureSet_1841_; 
v_failureSet_1841_ = lean_ctor_get_uint16(v_x_1839_, sizeof(void*)*3);
return v_failureSet_1841_;
}
case 6:
{
uint16_t v_failureSet_1842_; 
v_failureSet_1842_ = lean_ctor_get_uint16(v_x_1839_, sizeof(void*)*3);
return v_failureSet_1842_;
}
case 12:
{
uint16_t v_failureSet_1843_; 
v_failureSet_1843_ = lean_ctor_get_uint16(v_x_1839_, sizeof(void*)*3);
return v_failureSet_1843_;
}
case 13:
{
uint16_t v_failureSet_1844_; 
v_failureSet_1844_ = lean_ctor_get_uint16(v_x_1839_, sizeof(void*)*3);
return v_failureSet_1844_;
}
case 14:
{
uint16_t v_failureSet_1845_; 
v_failureSet_1845_ = lean_ctor_get_uint16(v_x_1839_, sizeof(void*)*3);
return v_failureSet_1845_;
}
case 15:
{
uint16_t v_failureSet_1846_; 
v_failureSet_1846_ = lean_ctor_get_uint16(v_x_1839_, sizeof(void*)*3);
return v_failureSet_1846_;
}
default: 
{
uint16_t v_failureSet_1847_; 
v_failureSet_1847_ = lean_ctor_get_uint16(v_x_1839_, sizeof(void*)*2);
return v_failureSet_1847_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failureSet___override___redArg___boxed(lean_object* v_x_1848_){
_start:
{
uint16_t v_res_1849_; lean_object* v_r_1850_; 
v_res_1849_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_x_1848_);
lean_dec(v_x_1848_);
v_r_1850_ = lean_box(v_res_1849_);
return v_r_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged___override___redArg(lean_object* v_id_1851_, lean_object* v_d_1852_){
_start:
{
uint16_t v___x_1853_; lean_object* v___x_1854_; uint8_t v___x_1855_; uint8_t v___x_1856_; uint8_t v___x_1857_; uint16_t v___x_1858_; uint8_t v___x_1859_; lean_object* v___x_1860_; 
v___x_1853_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1852_);
v___x_1854_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1852_);
v___x_1855_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1852_);
v___x_1856_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1852_);
v___x_1857_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1852_);
v___x_1858_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1852_);
v___x_1859_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1852_);
v___x_1860_ = lean_alloc_ctor(3, 3, 8);
lean_ctor_set(v___x_1860_, 0, v___x_1854_);
lean_ctor_set(v___x_1860_, 1, v_id_1851_);
lean_ctor_set(v___x_1860_, 2, v_d_1852_);
lean_ctor_set_uint16(v___x_1860_, sizeof(void*)*3, v___x_1853_);
lean_ctor_set_uint8(v___x_1860_, sizeof(void*)*3 + 4, v___x_1855_);
lean_ctor_set_uint8(v___x_1860_, sizeof(void*)*3 + 5, v___x_1856_);
lean_ctor_set_uint8(v___x_1860_, sizeof(void*)*3 + 6, v___x_1857_);
lean_ctor_set_uint16(v___x_1860_, sizeof(void*)*3 + 2, v___x_1858_);
lean_ctor_set_uint8(v___x_1860_, sizeof(void*)*3 + 7, v___x_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_tagged___override(lean_object* v_00_u03c4_1861_, lean_object* v_id_1862_, lean_object* v_d_1863_){
_start:
{
lean_object* v___x_1864_; 
v___x_1864_ = l_Lean_Fmt_Doc_tagged___override___redArg(v_id_1862_, v_d_1863_);
return v___x_1864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened___override___redArg(lean_object* v_d_1867_){
_start:
{
uint16_t v___x_1868_; lean_object* v___x_1869_; uint8_t v___y_1871_; uint8_t v___y_1872_; uint8_t v___y_1873_; uint8_t v___y_1877_; uint8_t v___x_1882_; 
v___x_1868_ = 0;
v___x_1869_ = ((lean_object*)(l_Lean_Fmt_Doc_flattened___override___redArg___closed__0));
v___x_1882_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1867_);
if (v___x_1882_ == 1)
{
uint8_t v___x_1883_; 
v___x_1883_ = 0;
v___y_1877_ = v___x_1883_;
goto v___jp_1876_;
}
else
{
v___y_1877_ = v___x_1882_;
goto v___jp_1876_;
}
v___jp_1870_:
{
uint8_t v___x_1874_; lean_object* v___x_1875_; 
v___x_1874_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1867_);
v___x_1875_ = lean_alloc_ctor(4, 2, 8);
lean_ctor_set(v___x_1875_, 0, v___x_1869_);
lean_ctor_set(v___x_1875_, 1, v_d_1867_);
lean_ctor_set_uint16(v___x_1875_, sizeof(void*)*2, v___x_1868_);
lean_ctor_set_uint8(v___x_1875_, sizeof(void*)*2 + 4, v___y_1871_);
lean_ctor_set_uint8(v___x_1875_, sizeof(void*)*2 + 5, v___y_1872_);
lean_ctor_set_uint8(v___x_1875_, sizeof(void*)*2 + 6, v___y_1873_);
lean_ctor_set_uint16(v___x_1875_, sizeof(void*)*2 + 2, v___x_1868_);
lean_ctor_set_uint8(v___x_1875_, sizeof(void*)*2 + 7, v___x_1874_);
return v___x_1875_;
}
v___jp_1876_:
{
uint8_t v___x_1878_; uint8_t v___x_1879_; 
v___x_1878_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1867_);
v___x_1879_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1867_);
switch(v___x_1879_)
{
case 1:
{
uint8_t v___x_1880_; 
v___x_1880_ = 0;
v___y_1871_ = v___y_1877_;
v___y_1872_ = v___x_1878_;
v___y_1873_ = v___x_1880_;
goto v___jp_1870_;
}
case 3:
{
uint8_t v___x_1881_; 
v___x_1881_ = 2;
v___y_1871_ = v___y_1877_;
v___y_1872_ = v___x_1878_;
v___y_1873_ = v___x_1881_;
goto v___jp_1870_;
}
default: 
{
v___y_1871_ = v___y_1877_;
v___y_1872_ = v___x_1878_;
v___y_1873_ = v___x_1879_;
goto v___jp_1870_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_flattened___override(lean_object* v_00_u03c4_1884_, lean_object* v_d_1885_){
_start:
{
lean_object* v___x_1886_; 
v___x_1886_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_d_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable___override___redArg(lean_object* v_d_1887_){
_start:
{
uint16_t v___x_1888_; uint8_t v___y_1890_; uint8_t v___y_1891_; lean_object* v___y_1892_; uint8_t v___y_1893_; lean_object* v___y_1897_; uint8_t v___y_1898_; lean_object* v___y_1904_; lean_object* v___y_1908_; lean_object* v___x_1910_; 
v___x_1888_ = 0;
v___x_1910_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1887_);
if (lean_obj_tag(v___x_1910_) == 0)
{
v___y_1904_ = v___x_1910_;
goto v___jp_1903_;
}
else
{
lean_object* v_val_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; 
v_val_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_val_1911_);
lean_dec_ref_known(v___x_1910_, 1);
v___x_1912_ = lean_unsigned_to_nat(1u);
v___x_1913_ = lean_nat_dec_le(v___x_1912_, v_val_1911_);
if (v___x_1913_ == 0)
{
lean_dec(v_val_1911_);
v___y_1908_ = v___x_1912_;
goto v___jp_1907_;
}
else
{
v___y_1908_ = v_val_1911_;
goto v___jp_1907_;
}
}
v___jp_1889_:
{
uint8_t v___x_1894_; lean_object* v___x_1895_; 
v___x_1894_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1887_);
v___x_1895_ = lean_alloc_ctor(5, 2, 8);
lean_ctor_set(v___x_1895_, 0, v___y_1892_);
lean_ctor_set(v___x_1895_, 1, v_d_1887_);
lean_ctor_set_uint16(v___x_1895_, sizeof(void*)*2, v___x_1888_);
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*2 + 4, v___y_1891_);
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*2 + 5, v___y_1890_);
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*2 + 6, v___y_1893_);
lean_ctor_set_uint16(v___x_1895_, sizeof(void*)*2 + 2, v___x_1888_);
lean_ctor_set_uint8(v___x_1895_, sizeof(void*)*2 + 7, v___x_1894_);
return v___x_1895_;
}
v___jp_1896_:
{
uint8_t v___x_1899_; uint8_t v___x_1900_; 
v___x_1899_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1887_);
v___x_1900_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1887_);
switch(v___x_1900_)
{
case 1:
{
uint8_t v___x_1901_; 
v___x_1901_ = 4;
v___y_1890_ = v___x_1899_;
v___y_1891_ = v___y_1898_;
v___y_1892_ = v___y_1897_;
v___y_1893_ = v___x_1901_;
goto v___jp_1889_;
}
case 3:
{
uint8_t v___x_1902_; 
v___x_1902_ = 4;
v___y_1890_ = v___x_1899_;
v___y_1891_ = v___y_1898_;
v___y_1892_ = v___y_1897_;
v___y_1893_ = v___x_1902_;
goto v___jp_1889_;
}
default: 
{
v___y_1890_ = v___x_1899_;
v___y_1891_ = v___y_1898_;
v___y_1892_ = v___y_1897_;
v___y_1893_ = v___x_1900_;
goto v___jp_1889_;
}
}
}
v___jp_1903_:
{
uint8_t v___x_1905_; 
v___x_1905_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1887_);
if (v___x_1905_ == 1)
{
uint8_t v___x_1906_; 
v___x_1906_ = 2;
v___y_1897_ = v___y_1904_;
v___y_1898_ = v___x_1906_;
goto v___jp_1896_;
}
else
{
v___y_1897_ = v___y_1904_;
v___y_1898_ = v___x_1905_;
goto v___jp_1896_;
}
}
v___jp_1907_:
{
lean_object* v___x_1909_; 
v___x_1909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1909_, 0, v___y_1908_);
v___y_1904_ = v___x_1909_;
goto v___jp_1903_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unflattenable___override(lean_object* v_00_u03c4_1914_, lean_object* v_d_1915_){
_start:
{
lean_object* v___x_1916_; 
v___x_1916_ = l_Lean_Fmt_Doc_unflattenable___override___redArg(v_d_1915_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___redArg(lean_object* v_n_1917_, uint8_t v_isCumulative_1918_, lean_object* v_d_1919_){
_start:
{
uint16_t v___x_1920_; lean_object* v___x_1921_; uint8_t v___x_1922_; uint8_t v___x_1923_; uint8_t v___x_1924_; uint16_t v___x_1925_; uint8_t v___x_1926_; lean_object* v___x_1927_; 
v___x_1920_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1919_);
v___x_1921_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1919_);
v___x_1922_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1919_);
v___x_1923_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1919_);
v___x_1924_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1919_);
v___x_1925_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1919_);
v___x_1926_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1919_);
v___x_1927_ = lean_alloc_ctor(6, 3, 9);
lean_ctor_set(v___x_1927_, 0, v___x_1921_);
lean_ctor_set(v___x_1927_, 1, v_n_1917_);
lean_ctor_set(v___x_1927_, 2, v_d_1919_);
lean_ctor_set_uint16(v___x_1927_, sizeof(void*)*3, v___x_1920_);
lean_ctor_set_uint8(v___x_1927_, sizeof(void*)*3 + 4, v___x_1922_);
lean_ctor_set_uint8(v___x_1927_, sizeof(void*)*3 + 5, v___x_1923_);
lean_ctor_set_uint8(v___x_1927_, sizeof(void*)*3 + 6, v___x_1924_);
lean_ctor_set_uint16(v___x_1927_, sizeof(void*)*3 + 2, v___x_1925_);
lean_ctor_set_uint8(v___x_1927_, sizeof(void*)*3 + 7, v___x_1926_);
lean_ctor_set_uint8(v___x_1927_, sizeof(void*)*3 + 8, v_isCumulative_1918_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___redArg___boxed(lean_object* v_n_1928_, lean_object* v_isCumulative_1929_, lean_object* v_d_1930_){
_start:
{
uint8_t v_isCumulative_boxed_1931_; lean_object* v_res_1932_; 
v_isCumulative_boxed_1931_ = lean_unbox(v_isCumulative_1929_);
v_res_1932_ = l_Lean_Fmt_Doc_indented___override___redArg(v_n_1928_, v_isCumulative_boxed_1931_, v_d_1930_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override(lean_object* v_00_u03c4_1933_, lean_object* v_n_1934_, uint8_t v_isCumulative_1935_, lean_object* v_d_1936_){
_start:
{
lean_object* v___x_1937_; 
v___x_1937_ = l_Lean_Fmt_Doc_indented___override___redArg(v_n_1934_, v_isCumulative_1935_, v_d_1936_);
return v___x_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_indented___override___boxed(lean_object* v_00_u03c4_1938_, lean_object* v_n_1939_, lean_object* v_isCumulative_1940_, lean_object* v_d_1941_){
_start:
{
uint8_t v_isCumulative_boxed_1942_; lean_object* v_res_1943_; 
v_isCumulative_boxed_1942_ = lean_unbox(v_isCumulative_1940_);
v_res_1943_ = l_Lean_Fmt_Doc_indented___override(v_00_u03c4_1938_, v_n_1939_, v_isCumulative_boxed_1942_, v_d_1941_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned___override___redArg(lean_object* v_d_1944_){
_start:
{
uint16_t v___x_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; uint8_t v___x_1948_; uint8_t v___x_1949_; uint16_t v___x_1950_; uint8_t v___x_1951_; lean_object* v___x_1952_; 
v___x_1945_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1944_);
v___x_1946_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1944_);
v___x_1947_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1944_);
v___x_1948_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1944_);
v___x_1949_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1944_);
v___x_1950_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1944_);
v___x_1951_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1944_);
v___x_1952_ = lean_alloc_ctor(7, 2, 8);
lean_ctor_set(v___x_1952_, 0, v___x_1946_);
lean_ctor_set(v___x_1952_, 1, v_d_1944_);
lean_ctor_set_uint16(v___x_1952_, sizeof(void*)*2, v___x_1945_);
lean_ctor_set_uint8(v___x_1952_, sizeof(void*)*2 + 4, v___x_1947_);
lean_ctor_set_uint8(v___x_1952_, sizeof(void*)*2 + 5, v___x_1948_);
lean_ctor_set_uint8(v___x_1952_, sizeof(void*)*2 + 6, v___x_1949_);
lean_ctor_set_uint16(v___x_1952_, sizeof(void*)*2 + 2, v___x_1950_);
lean_ctor_set_uint8(v___x_1952_, sizeof(void*)*2 + 7, v___x_1951_);
return v___x_1952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_aligned___override(lean_object* v_00_u03c4_1953_, lean_object* v_d_1954_){
_start:
{
lean_object* v___x_1955_; 
v___x_1955_ = l_Lean_Fmt_Doc_aligned___override___redArg(v_d_1954_);
return v___x_1955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___redArg(uint8_t v_onlyNonCumulative_1956_, lean_object* v_d_1957_){
_start:
{
uint16_t v___x_1958_; lean_object* v___x_1959_; uint8_t v___x_1960_; uint8_t v___x_1961_; uint8_t v___x_1962_; uint16_t v___x_1963_; uint8_t v___x_1964_; lean_object* v___x_1965_; 
v___x_1958_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1957_);
v___x_1959_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1957_);
v___x_1960_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1957_);
v___x_1961_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1957_);
v___x_1962_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1957_);
v___x_1963_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1957_);
v___x_1964_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1957_);
v___x_1965_ = lean_alloc_ctor(8, 2, 9);
lean_ctor_set(v___x_1965_, 0, v___x_1959_);
lean_ctor_set(v___x_1965_, 1, v_d_1957_);
lean_ctor_set_uint16(v___x_1965_, sizeof(void*)*2, v___x_1958_);
lean_ctor_set_uint8(v___x_1965_, sizeof(void*)*2 + 4, v___x_1960_);
lean_ctor_set_uint8(v___x_1965_, sizeof(void*)*2 + 5, v___x_1961_);
lean_ctor_set_uint8(v___x_1965_, sizeof(void*)*2 + 6, v___x_1962_);
lean_ctor_set_uint16(v___x_1965_, sizeof(void*)*2 + 2, v___x_1963_);
lean_ctor_set_uint8(v___x_1965_, sizeof(void*)*2 + 7, v___x_1964_);
lean_ctor_set_uint8(v___x_1965_, sizeof(void*)*2 + 8, v_onlyNonCumulative_1956_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___redArg___boxed(lean_object* v_onlyNonCumulative_1966_, lean_object* v_d_1967_){
_start:
{
uint8_t v_onlyNonCumulative_boxed_1968_; lean_object* v_res_1969_; 
v_onlyNonCumulative_boxed_1968_ = lean_unbox(v_onlyNonCumulative_1966_);
v_res_1969_ = l_Lean_Fmt_Doc_unindented___override___redArg(v_onlyNonCumulative_boxed_1968_, v_d_1967_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override(lean_object* v_00_u03c4_1970_, uint8_t v_onlyNonCumulative_1971_, lean_object* v_d_1972_){
_start:
{
lean_object* v___x_1973_; 
v___x_1973_ = l_Lean_Fmt_Doc_unindented___override___redArg(v_onlyNonCumulative_1971_, v_d_1972_);
return v___x_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_unindented___override___boxed(lean_object* v_00_u03c4_1974_, lean_object* v_onlyNonCumulative_1975_, lean_object* v_d_1976_){
_start:
{
uint8_t v_onlyNonCumulative_boxed_1977_; lean_object* v_res_1978_; 
v_onlyNonCumulative_boxed_1977_ = lean_unbox(v_onlyNonCumulative_1975_);
v_res_1978_ = l_Lean_Fmt_Doc_unindented___override(v_00_u03c4_1974_, v_onlyNonCumulative_boxed_1977_, v_d_1976_);
return v_res_1978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final___override___redArg(lean_object* v_d_1979_){
_start:
{
uint16_t v___x_1980_; uint16_t v___x_1981_; uint16_t v___x_1982_; uint16_t v___x_1983_; uint16_t v___x_1984_; uint16_t v___x_1985_; uint16_t v___x_1986_; uint16_t v___x_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; uint8_t v___x_1990_; uint8_t v___x_1991_; uint16_t v___x_1992_; uint16_t v___x_1993_; uint16_t v___x_1994_; uint16_t v___x_1995_; uint8_t v___x_1996_; lean_object* v___x_1997_; 
v___x_1980_ = 21845;
v___x_1981_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_1979_);
v___x_1982_ = 1;
v___x_1983_ = lean_uint16_shift_left(v___x_1981_, v___x_1982_);
v___x_1984_ = lean_uint16_land(v___x_1983_, v___x_1981_);
v___x_1985_ = 43690;
v___x_1986_ = lean_uint16_land(v___x_1984_, v___x_1985_);
v___x_1987_ = lean_uint16_lor(v___x_1980_, v___x_1986_);
v___x_1988_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_1979_);
v___x_1989_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_1979_);
v___x_1990_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_1979_);
v___x_1991_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_1979_);
v___x_1992_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_1979_);
v___x_1993_ = lean_uint16_shift_left(v___x_1992_, v___x_1982_);
v___x_1994_ = lean_uint16_lor(v___x_1993_, v___x_1992_);
v___x_1995_ = lean_uint16_land(v___x_1994_, v___x_1985_);
v___x_1996_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_1979_);
v___x_1997_ = lean_alloc_ctor(9, 2, 8);
lean_ctor_set(v___x_1997_, 0, v___x_1988_);
lean_ctor_set(v___x_1997_, 1, v_d_1979_);
lean_ctor_set_uint16(v___x_1997_, sizeof(void*)*2, v___x_1987_);
lean_ctor_set_uint8(v___x_1997_, sizeof(void*)*2 + 4, v___x_1989_);
lean_ctor_set_uint8(v___x_1997_, sizeof(void*)*2 + 5, v___x_1990_);
lean_ctor_set_uint8(v___x_1997_, sizeof(void*)*2 + 6, v___x_1991_);
lean_ctor_set_uint16(v___x_1997_, sizeof(void*)*2 + 2, v___x_1995_);
lean_ctor_set_uint8(v___x_1997_, sizeof(void*)*2 + 7, v___x_1996_);
return v___x_1997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_final___override(lean_object* v_00_u03c4_1998_, lean_object* v_d_1999_){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = l_Lean_Fmt_Doc_final___override___redArg(v_d_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial___override___redArg(lean_object* v_d_2001_){
_start:
{
uint16_t v___x_2002_; uint16_t v___x_2003_; uint16_t v___x_2004_; uint16_t v___x_2005_; uint16_t v___x_2006_; uint16_t v___x_2007_; uint16_t v___x_2008_; uint16_t v___x_2009_; lean_object* v___x_2010_; uint8_t v___x_2011_; uint8_t v___x_2012_; uint8_t v___x_2013_; uint16_t v___x_2014_; uint16_t v___x_2015_; uint16_t v___x_2016_; uint16_t v___x_2017_; uint8_t v___x_2018_; lean_object* v___x_2019_; 
v___x_2002_ = 255;
v___x_2003_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2001_);
v___x_2004_ = 8;
v___x_2005_ = lean_uint16_shift_left(v___x_2003_, v___x_2004_);
v___x_2006_ = lean_uint16_land(v___x_2005_, v___x_2003_);
v___x_2007_ = 65280;
v___x_2008_ = lean_uint16_land(v___x_2006_, v___x_2007_);
v___x_2009_ = lean_uint16_lor(v___x_2002_, v___x_2008_);
v___x_2010_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2001_);
v___x_2011_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2001_);
v___x_2012_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2001_);
v___x_2013_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2001_);
v___x_2014_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2001_);
v___x_2015_ = lean_uint16_shift_left(v___x_2014_, v___x_2004_);
v___x_2016_ = lean_uint16_lor(v___x_2015_, v___x_2014_);
v___x_2017_ = lean_uint16_land(v___x_2016_, v___x_2007_);
v___x_2018_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2001_);
v___x_2019_ = lean_alloc_ctor(10, 2, 8);
lean_ctor_set(v___x_2019_, 0, v___x_2010_);
lean_ctor_set(v___x_2019_, 1, v_d_2001_);
lean_ctor_set_uint16(v___x_2019_, sizeof(void*)*2, v___x_2009_);
lean_ctor_set_uint8(v___x_2019_, sizeof(void*)*2 + 4, v___x_2011_);
lean_ctor_set_uint8(v___x_2019_, sizeof(void*)*2 + 5, v___x_2012_);
lean_ctor_set_uint8(v___x_2019_, sizeof(void*)*2 + 6, v___x_2013_);
lean_ctor_set_uint16(v___x_2019_, sizeof(void*)*2 + 2, v___x_2017_);
lean_ctor_set_uint8(v___x_2019_, sizeof(void*)*2 + 7, v___x_2018_);
return v___x_2019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_initial___override(lean_object* v_00_u03c4_2020_, lean_object* v_d_2021_){
_start:
{
lean_object* v___x_2022_; 
v___x_2022_ = l_Lean_Fmt_Doc_initial___override___redArg(v_d_2021_);
return v___x_2022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free___override___redArg(lean_object* v_d_2023_){
_start:
{
uint16_t v___x_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; uint8_t v___x_2027_; uint8_t v___x_2028_; uint16_t v___x_2029_; uint8_t v___x_2030_; lean_object* v___x_2031_; 
v___x_2024_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2023_);
v___x_2025_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2023_);
v___x_2026_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2023_);
v___x_2027_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2023_);
v___x_2028_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2023_);
v___x_2029_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2023_);
v___x_2030_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2023_);
v___x_2031_ = lean_alloc_ctor(11, 2, 8);
lean_ctor_set(v___x_2031_, 0, v___x_2025_);
lean_ctor_set(v___x_2031_, 1, v_d_2023_);
lean_ctor_set_uint16(v___x_2031_, sizeof(void*)*2, v___x_2024_);
lean_ctor_set_uint8(v___x_2031_, sizeof(void*)*2 + 4, v___x_2026_);
lean_ctor_set_uint8(v___x_2031_, sizeof(void*)*2 + 5, v___x_2027_);
lean_ctor_set_uint8(v___x_2031_, sizeof(void*)*2 + 6, v___x_2028_);
lean_ctor_set_uint16(v___x_2031_, sizeof(void*)*2 + 2, v___x_2029_);
lean_ctor_set_uint8(v___x_2031_, sizeof(void*)*2 + 7, v___x_2030_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_free___override(lean_object* v_00_u03c4_2032_, lean_object* v_d_2033_){
_start:
{
lean_object* v___x_2034_; 
v___x_2034_ = l_Lean_Fmt_Doc_free___override___redArg(v_d_2033_);
return v___x_2034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded___override___redArg(lean_object* v_p_2035_, lean_object* v_d_2036_){
_start:
{
uint16_t v___x_2037_; lean_object* v___x_2038_; uint8_t v___x_2039_; uint8_t v___x_2040_; uint8_t v___x_2041_; uint16_t v___x_2042_; uint8_t v___x_2043_; lean_object* v___x_2044_; 
v___x_2037_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2036_);
v___x_2038_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2036_);
v___x_2039_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2036_);
v___x_2040_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2036_);
v___x_2041_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2036_);
v___x_2042_ = 0;
v___x_2043_ = 1;
v___x_2044_ = lean_alloc_ctor(12, 3, 8);
lean_ctor_set(v___x_2044_, 0, v___x_2038_);
lean_ctor_set(v___x_2044_, 1, v_p_2035_);
lean_ctor_set(v___x_2044_, 2, v_d_2036_);
lean_ctor_set_uint16(v___x_2044_, sizeof(void*)*3, v___x_2037_);
lean_ctor_set_uint8(v___x_2044_, sizeof(void*)*3 + 4, v___x_2039_);
lean_ctor_set_uint8(v___x_2044_, sizeof(void*)*3 + 5, v___x_2040_);
lean_ctor_set_uint8(v___x_2044_, sizeof(void*)*3 + 6, v___x_2041_);
lean_ctor_set_uint16(v___x_2044_, sizeof(void*)*3 + 2, v___x_2042_);
lean_ctor_set_uint8(v___x_2044_, sizeof(void*)*3 + 7, v___x_2043_);
return v___x_2044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_guarded___override(lean_object* v_00_u03c4_2045_, lean_object* v_p_2046_, lean_object* v_d_2047_){
_start:
{
lean_object* v___x_2048_; 
v___x_2048_ = l_Lean_Fmt_Doc_guarded___override___redArg(v_p_2046_, v_d_2047_);
return v___x_2048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing___override___redArg(lean_object* v_cost_2049_, lean_object* v_d_2050_){
_start:
{
uint16_t v___x_2051_; lean_object* v___x_2052_; uint8_t v___x_2053_; uint8_t v___x_2054_; uint8_t v___x_2055_; uint16_t v___x_2056_; uint8_t v___x_2057_; lean_object* v___x_2058_; 
v___x_2051_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2050_);
v___x_2052_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_d_2050_);
v___x_2053_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2050_);
v___x_2054_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_2050_);
v___x_2055_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_2050_);
v___x_2056_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2050_);
v___x_2057_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_d_2050_);
v___x_2058_ = lean_alloc_ctor(13, 3, 8);
lean_ctor_set(v___x_2058_, 0, v___x_2052_);
lean_ctor_set(v___x_2058_, 1, v_cost_2049_);
lean_ctor_set(v___x_2058_, 2, v_d_2050_);
lean_ctor_set_uint16(v___x_2058_, sizeof(void*)*3, v___x_2051_);
lean_ctor_set_uint8(v___x_2058_, sizeof(void*)*3 + 4, v___x_2053_);
lean_ctor_set_uint8(v___x_2058_, sizeof(void*)*3 + 5, v___x_2054_);
lean_ctor_set_uint8(v___x_2058_, sizeof(void*)*3 + 6, v___x_2055_);
lean_ctor_set_uint16(v___x_2058_, sizeof(void*)*3 + 2, v___x_2056_);
lean_ctor_set_uint8(v___x_2058_, sizeof(void*)*3 + 7, v___x_2057_);
return v___x_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_costing___override(lean_object* v_00_u03c4_2059_, lean_object* v_cost_2060_, lean_object* v_d_2061_){
_start:
{
lean_object* v___x_2062_; 
v___x_2062_ = l_Lean_Fmt_Doc_costing___override___redArg(v_cost_2060_, v_d_2061_);
return v___x_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg___lam__0(lean_object* v_x1_2063_, lean_object* v_x2_2064_){
_start:
{
uint8_t v___x_2065_; 
v___x_2065_ = lean_nat_dec_le(v_x1_2063_, v_x2_2064_);
if (v___x_2065_ == 0)
{
lean_inc(v_x1_2063_);
return v_x1_2063_;
}
else
{
lean_inc(v_x2_2064_);
return v_x2_2064_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg___lam__0___boxed(lean_object* v_x1_2066_, lean_object* v_x2_2067_){
_start:
{
lean_object* v_res_2068_; 
v_res_2068_ = l_Lean_Fmt_Doc_either___override___redArg___lam__0(v_x1_2066_, v_x2_2067_);
lean_dec(v_x2_2067_);
lean_dec(v_x1_2066_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override___redArg(lean_object* v_a_2070_, lean_object* v_b_2071_){
_start:
{
lean_object* v___f_2072_; uint16_t v___x_2073_; uint16_t v___x_2074_; uint16_t v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; uint8_t v___x_2079_; uint8_t v___x_2080_; uint8_t v___x_2081_; uint8_t v___x_2082_; uint8_t v___x_2083_; uint8_t v___x_2084_; uint8_t v___x_2085_; uint16_t v___x_2086_; uint16_t v___x_2087_; uint16_t v___x_2088_; uint8_t v___x_2089_; 
v___f_2072_ = ((lean_object*)(l_Lean_Fmt_Doc_either___override___redArg___closed__0));
v___x_2073_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_a_2070_);
v___x_2074_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_2071_);
v___x_2075_ = lean_uint16_land(v___x_2073_, v___x_2074_);
v___x_2076_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_a_2070_);
v___x_2077_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_b_2071_);
v___x_2078_ = l_Option_merge___redArg(v___f_2072_, v___x_2076_, v___x_2077_);
v___x_2079_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_a_2070_);
v___x_2080_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_b_2071_);
v___x_2081_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max(v___x_2079_, v___x_2080_);
v___x_2082_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_a_2070_);
v___x_2083_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_b_2071_);
v___x_2084_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(v___x_2082_, v___x_2083_);
v___x_2085_ = 4;
v___x_2086_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_a_2070_);
v___x_2087_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_2071_);
v___x_2088_ = lean_uint16_lor(v___x_2086_, v___x_2087_);
v___x_2089_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_a_2070_);
if (v___x_2089_ == 0)
{
uint8_t v___x_2090_; lean_object* v___x_2091_; 
v___x_2090_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_b_2071_);
v___x_2091_ = lean_alloc_ctor(14, 3, 8);
lean_ctor_set(v___x_2091_, 0, v___x_2078_);
lean_ctor_set(v___x_2091_, 1, v_a_2070_);
lean_ctor_set(v___x_2091_, 2, v_b_2071_);
lean_ctor_set_uint16(v___x_2091_, sizeof(void*)*3, v___x_2075_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*3 + 4, v___x_2081_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*3 + 5, v___x_2084_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*3 + 6, v___x_2085_);
lean_ctor_set_uint16(v___x_2091_, sizeof(void*)*3 + 2, v___x_2088_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*3 + 7, v___x_2090_);
return v___x_2091_;
}
else
{
lean_object* v___x_2092_; 
v___x_2092_ = lean_alloc_ctor(14, 3, 8);
lean_ctor_set(v___x_2092_, 0, v___x_2078_);
lean_ctor_set(v___x_2092_, 1, v_a_2070_);
lean_ctor_set(v___x_2092_, 2, v_b_2071_);
lean_ctor_set_uint16(v___x_2092_, sizeof(void*)*3, v___x_2075_);
lean_ctor_set_uint8(v___x_2092_, sizeof(void*)*3 + 4, v___x_2081_);
lean_ctor_set_uint8(v___x_2092_, sizeof(void*)*3 + 5, v___x_2084_);
lean_ctor_set_uint8(v___x_2092_, sizeof(void*)*3 + 6, v___x_2085_);
lean_ctor_set_uint16(v___x_2092_, sizeof(void*)*3 + 2, v___x_2088_);
lean_ctor_set_uint8(v___x_2092_, sizeof(void*)*3 + 7, v___x_2089_);
return v___x_2092_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_either___override(lean_object* v_00_u03c4_2093_, lean_object* v_a_2094_, lean_object* v_b_2095_){
_start:
{
lean_object* v___x_2096_; 
v___x_2096_ = l_Lean_Fmt_Doc_either___override___redArg(v_a_2094_, v_b_2095_);
return v___x_2096_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_failureSet___override(lean_object* v_00_u03c4_2097_, lean_object* v_x_2098_){
_start:
{
uint16_t v___x_2099_; 
v___x_2099_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_x_2098_);
return v___x_2099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_failureSet___override___boxed(lean_object* v_00_u03c4_2100_, lean_object* v_x_2101_){
_start:
{
uint16_t v_res_2102_; lean_object* v_r_2103_; 
v_res_2102_ = l_Lean_Fmt_Doc_failureSet___override(v_00_u03c4_2100_, v_x_2101_);
lean_dec(v_x_2101_);
v_r_2103_ = lean_box(v_res_2102_);
return v_r_2103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override(lean_object* v_00_u03c4_2104_, lean_object* v_x_2105_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_x_2105_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___boxed(lean_object* v_00_u03c4_2107_, lean_object* v_x_2108_){
_start:
{
lean_object* v_res_2109_; 
v_res_2109_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override(v_00_u03c4_2107_, v_x_2108_);
lean_dec(v_x_2108_);
return v_res_2109_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysEmptiness___override(lean_object* v_00_u03c4_2110_, lean_object* v_x_2111_){
_start:
{
uint8_t v___x_2112_; 
v___x_2112_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_x_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysEmptiness___override___boxed(lean_object* v_00_u03c4_2113_, lean_object* v_x_2114_){
_start:
{
uint8_t v_res_2115_; lean_object* v_r_2116_; 
v_res_2115_ = l_Lean_Fmt_Doc_alwaysEmptiness___override(v_00_u03c4_2113_, v_x_2114_);
lean_dec(v_x_2114_);
v_r_2116_ = lean_box(v_res_2115_);
return v_r_2116_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_alwaysNonEmptiness___override(lean_object* v_00_u03c4_2117_, lean_object* v_x_2118_){
_start:
{
uint8_t v___x_2119_; 
v___x_2119_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_x_2118_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_alwaysNonEmptiness___override___boxed(lean_object* v_00_u03c4_2120_, lean_object* v_x_2121_){
_start:
{
uint8_t v_res_2122_; lean_object* v_r_2123_; 
v_res_2122_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override(v_00_u03c4_2120_, v_x_2121_);
lean_dec(v_x_2121_);
v_r_2123_ = lean_box(v_res_2122_);
return v_r_2123_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_atomicness___override(lean_object* v_00_u03c4_2124_, lean_object* v_x_2125_){
_start:
{
uint8_t v___x_2126_; 
v___x_2126_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_x_2125_);
return v___x_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_atomicness___override___boxed(lean_object* v_00_u03c4_2127_, lean_object* v_x_2128_){
_start:
{
uint8_t v_res_2129_; lean_object* v_r_2130_; 
v_res_2129_ = l_Lean_Fmt_Doc_atomicness___override(v_00_u03c4_2127_, v_x_2128_);
lean_dec(v_x_2128_);
v_r_2130_ = lean_box(v_res_2129_);
return v_r_2130_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_Doc_neverFailsSet___override(lean_object* v_00_u03c4_2131_, lean_object* v_x_2132_){
_start:
{
uint16_t v___x_2133_; 
v___x_2133_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_x_2132_);
return v___x_2133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFailsSet___override___boxed(lean_object* v_00_u03c4_2134_, lean_object* v_x_2135_){
_start:
{
uint16_t v_res_2136_; lean_object* v_r_2137_; 
v_res_2136_ = l_Lean_Fmt_Doc_neverFailsSet___override(v_00_u03c4_2134_, v_x_2135_);
lean_dec(v_x_2135_);
v_r_2137_ = lean_box(v_res_2136_);
return v_r_2137_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_containsGuarded___override(lean_object* v_00_u03c4_2138_, lean_object* v_x_2139_){
_start:
{
uint8_t v___x_2140_; 
v___x_2140_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_x_2139_);
return v___x_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_containsGuarded___override___boxed(lean_object* v_00_u03c4_2141_, lean_object* v_x_2142_){
_start:
{
uint8_t v_res_2143_; lean_object* v_r_2144_; 
v_res_2143_ = l_Lean_Fmt_Doc_containsGuarded___override(v_00_u03c4_2141_, v_x_2142_);
lean_dec(v_x_2142_);
v_r_2144_ = lean_box(v_res_2143_);
return v_r_2144_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(lean_object* v___x_2145_, lean_object* v_s_2146_, lean_object* v_a_2147_, lean_object* v_b_2148_){
_start:
{
uint8_t v_decide_2149_; 
v_decide_2149_ = lean_nat_dec_eq(v_a_2147_, v___x_2145_);
if (v_decide_2149_ == 0)
{
uint32_t v___x_2150_; lean_object* v___x_2151_; uint32_t v___x_2152_; uint8_t v___x_2153_; 
v___x_2150_ = lean_string_utf8_get_fast(v_s_2146_, v_a_2147_);
v___x_2151_ = lean_string_utf8_next_fast(v_s_2146_, v_a_2147_);
lean_dec(v_a_2147_);
v___x_2152_ = 10;
v___x_2153_ = lean_uint32_dec_eq(v___x_2150_, v___x_2152_);
if (v___x_2153_ == 0)
{
v_a_2147_ = v___x_2151_;
goto _start;
}
else
{
lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2155_ = lean_unsigned_to_nat(1u);
v___x_2156_ = lean_nat_add(v_b_2148_, v___x_2155_);
lean_dec(v_b_2148_);
v_a_2147_ = v___x_2151_;
v_b_2148_ = v___x_2156_;
goto _start;
}
}
else
{
lean_dec(v_a_2147_);
return v_b_2148_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg___boxed(lean_object* v___x_2158_, lean_object* v_s_2159_, lean_object* v_a_2160_, lean_object* v_b_2161_){
_start:
{
lean_object* v_res_2162_; 
v_res_2162_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_2158_, v_s_2159_, v_a_2160_, v_b_2161_);
lean_dec_ref(v_s_2159_);
lean_dec(v___x_2158_);
return v_res_2162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text___override___redArg(lean_object* v_s_2163_){
_start:
{
lean_object* v___x_2164_; lean_object* v___x_2165_; uint8_t v___x_2166_; uint16_t v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; uint8_t v___y_2171_; uint8_t v___y_2172_; uint8_t v___y_2178_; 
v___x_2164_ = lean_string_utf8_byte_size(v_s_2163_);
v___x_2165_ = lean_unsigned_to_nat(0u);
v___x_2166_ = lean_nat_dec_eq(v___x_2164_, v___x_2165_);
v___x_2167_ = l_Lean_Fmt_textFailureSet(v___x_2166_);
v___x_2168_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_2164_, v_s_2163_, v___x_2165_, v___x_2165_);
v___x_2169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2168_);
if (v___x_2166_ == 0)
{
uint8_t v___x_2181_; 
v___x_2181_ = 2;
v___y_2178_ = v___x_2181_;
goto v___jp_2177_;
}
else
{
uint8_t v___x_2182_; 
v___x_2182_ = 0;
v___y_2178_ = v___x_2182_;
goto v___jp_2177_;
}
v___jp_2170_:
{
uint8_t v___x_2173_; uint16_t v___x_2174_; uint8_t v___x_2175_; lean_object* v___x_2176_; 
v___x_2173_ = 0;
v___x_2174_ = lean_uint16_complement(v___x_2167_);
v___x_2175_ = 0;
v___x_2176_ = lean_alloc_ctor(2, 2, 8);
lean_ctor_set(v___x_2176_, 0, v___x_2169_);
lean_ctor_set(v___x_2176_, 1, v_s_2163_);
lean_ctor_set_uint16(v___x_2176_, sizeof(void*)*2, v___x_2167_);
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*2 + 4, v___y_2171_);
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*2 + 5, v___y_2172_);
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*2 + 6, v___x_2173_);
lean_ctor_set_uint16(v___x_2176_, sizeof(void*)*2 + 2, v___x_2174_);
lean_ctor_set_uint8(v___x_2176_, sizeof(void*)*2 + 7, v___x_2175_);
return v___x_2176_;
}
v___jp_2177_:
{
if (v___x_2166_ == 0)
{
uint8_t v___x_2179_; 
v___x_2179_ = 0;
v___y_2171_ = v___y_2178_;
v___y_2172_ = v___x_2179_;
goto v___jp_2170_;
}
else
{
uint8_t v___x_2180_; 
v___x_2180_ = 1;
v___y_2171_ = v___y_2178_;
v___y_2172_ = v___x_2180_;
goto v___jp_2170_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_text___override(lean_object* v_00_u03c4_2183_, lean_object* v_s_2184_){
_start:
{
lean_object* v___x_2185_; 
v___x_2185_ = l_Lean_Fmt_Doc_text___override___redArg(v_s_2184_);
return v___x_2185_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(uint8_t v_s_2186_, uint16_t v___x_2187_, uint8_t v___y_2188_, lean_object* v_b_2189_, uint8_t v_isMidFull_2190_, uint8_t v_isMidInitial_2191_){
_start:
{
uint8_t v___x_2192_; uint8_t v___x_2193_; uint8_t v___x_2194_; uint8_t v___x_2195_; uint8_t v___x_2196_; uint8_t v___x_2197_; uint8_t v___x_2198_; uint8_t v___x_2199_; uint8_t v___x_2200_; uint8_t v___x_2201_; uint16_t v___x_2202_; uint16_t v___x_2203_; uint16_t v___x_2204_; uint16_t v___x_2205_; uint16_t v___x_2206_; uint8_t v___x_2207_; 
v___x_2192_ = 254;
v___x_2193_ = lean_uint8_land(v_s_2186_, v___x_2192_);
v___x_2194_ = lean_bool_to_uint8(v_isMidFull_2190_);
v___x_2195_ = lean_uint8_lor(v___x_2193_, v___x_2194_);
v___x_2196_ = 251;
v___x_2197_ = lean_uint8_land(v___x_2195_, v___x_2196_);
v___x_2198_ = lean_bool_to_uint8(v_isMidInitial_2191_);
v___x_2199_ = 2;
v___x_2200_ = lean_uint8_shift_left(v___x_2198_, v___x_2199_);
v___x_2201_ = lean_uint8_lor(v___x_2197_, v___x_2200_);
v___x_2202_ = lean_uint8_to_uint16(v___x_2201_);
v___x_2203_ = lean_uint16_shift_right(v___x_2187_, v___x_2202_);
v___x_2204_ = 1;
v___x_2205_ = lean_uint16_land(v___x_2203_, v___x_2204_);
v___x_2206_ = 0;
v___x_2207_ = lean_uint16_dec_eq(v___x_2205_, v___x_2206_);
if (v___x_2207_ == 0)
{
return v___y_2188_;
}
else
{
uint8_t v___x_2208_; uint8_t v___x_2209_; uint8_t v___x_2210_; uint8_t v___x_2211_; uint8_t v___x_2212_; uint8_t v___x_2213_; uint8_t v___x_2214_; uint8_t v___x_2215_; uint8_t v___x_2216_; uint8_t v___x_2217_; uint16_t v___x_2218_; uint16_t v___x_2219_; uint16_t v___x_2220_; uint16_t v___x_2221_; uint8_t v___x_2222_; 
v___x_2208_ = 253;
v___x_2209_ = lean_uint8_land(v_s_2186_, v___x_2208_);
v___x_2210_ = 1;
v___x_2211_ = lean_uint8_shift_left(v___x_2194_, v___x_2210_);
v___x_2212_ = lean_uint8_lor(v___x_2209_, v___x_2211_);
v___x_2213_ = 247;
v___x_2214_ = lean_uint8_land(v___x_2212_, v___x_2213_);
v___x_2215_ = 3;
v___x_2216_ = lean_uint8_shift_left(v___x_2198_, v___x_2215_);
v___x_2217_ = lean_uint8_lor(v___x_2214_, v___x_2216_);
v___x_2218_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_2189_);
v___x_2219_ = lean_uint8_to_uint16(v___x_2217_);
v___x_2220_ = lean_uint16_shift_right(v___x_2218_, v___x_2219_);
v___x_2221_ = lean_uint16_land(v___x_2220_, v___x_2204_);
v___x_2222_ = lean_uint16_dec_eq(v___x_2221_, v___x_2206_);
if (v___x_2222_ == 0)
{
return v___y_2188_;
}
else
{
return v___x_2222_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0___boxed(lean_object* v_s_2223_, lean_object* v___x_2224_, lean_object* v___y_2225_, lean_object* v_b_2226_, lean_object* v_isMidFull_2227_, lean_object* v_isMidInitial_2228_){
_start:
{
uint8_t v_s_boxed_2229_; uint16_t v___x_2687__boxed_2230_; uint8_t v___y_2688__boxed_2231_; uint8_t v_isMidFull_boxed_2232_; uint8_t v_isMidInitial_boxed_2233_; uint8_t v_res_2234_; lean_object* v_r_2235_; 
v_s_boxed_2229_ = lean_unbox(v_s_2223_);
v___x_2687__boxed_2230_ = lean_unbox(v___x_2224_);
v___y_2688__boxed_2231_ = lean_unbox(v___y_2225_);
v_isMidFull_boxed_2232_ = lean_unbox(v_isMidFull_2227_);
v_isMidInitial_boxed_2233_ = lean_unbox(v_isMidInitial_2228_);
v_res_2234_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_boxed_2229_, v___x_2687__boxed_2230_, v___y_2688__boxed_2231_, v_b_2226_, v_isMidFull_boxed_2232_, v_isMidInitial_boxed_2233_);
lean_dec(v_b_2226_);
v_r_2235_ = lean_box(v_res_2234_);
return v_r_2235_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(uint16_t v___x_2236_, uint8_t v___y_2237_, lean_object* v_b_2238_, lean_object* v_x_2239_, uint16_t v_x_2240_){
_start:
{
lean_object* v_zero_2241_; uint8_t v_isZero_2242_; 
v_zero_2241_ = lean_unsigned_to_nat(0u);
v_isZero_2242_ = lean_nat_dec_eq(v_x_2239_, v_zero_2241_);
if (v_isZero_2242_ == 1)
{
lean_dec(v_x_2239_);
return v_x_2240_;
}
else
{
lean_object* v_one_2243_; lean_object* v_n_2244_; uint8_t v_s_2251_; uint8_t v___x_2252_; 
v_one_2243_ = lean_unsigned_to_nat(1u);
v_n_2244_ = lean_nat_sub(v_x_2239_, v_one_2243_);
lean_dec(v_x_2239_);
v_s_2251_ = lean_uint8_of_nat(v_n_2244_);
v___x_2252_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_2251_, v___x_2236_, v___y_2237_, v_b_2238_, v_isZero_2242_, v_isZero_2242_);
if (v___x_2252_ == 0)
{
uint8_t v___x_2253_; uint8_t v___x_2254_; 
v___x_2253_ = 1;
v___x_2254_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_2251_, v___x_2236_, v___y_2237_, v_b_2238_, v___x_2252_, v___x_2253_);
if (v___x_2254_ == 0)
{
uint8_t v___x_2255_; 
v___x_2255_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_2251_, v___x_2236_, v___y_2237_, v_b_2238_, v___x_2253_, v___x_2254_);
if (v___x_2255_ == 0)
{
uint8_t v___x_2256_; 
v___x_2256_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___lam__0(v_s_2251_, v___x_2236_, v___y_2237_, v_b_2238_, v___x_2253_, v___x_2253_);
if (v___x_2256_ == 0)
{
v_x_2239_ = v_n_2244_;
goto _start;
}
else
{
goto v___jp_2245_;
}
}
else
{
goto v___jp_2245_;
}
}
else
{
goto v___jp_2245_;
}
}
else
{
goto v___jp_2245_;
}
v___jp_2245_:
{
uint16_t v___x_2246_; uint16_t v___x_2247_; uint16_t v___x_2248_; uint16_t v___x_2249_; 
v___x_2246_ = 1;
v___x_2247_ = lean_uint16_of_nat(v_n_2244_);
v___x_2248_ = lean_uint16_shift_left(v___x_2246_, v___x_2247_);
v___x_2249_ = lean_uint16_lor(v_x_2240_, v___x_2248_);
v_x_2239_ = v_n_2244_;
v_x_2240_ = v___x_2249_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg___boxed(lean_object* v___x_2258_, lean_object* v___y_2259_, lean_object* v_b_2260_, lean_object* v_x_2261_, lean_object* v_x_2262_){
_start:
{
uint16_t v___x_2755__boxed_2263_; uint8_t v___y_2756__boxed_2264_; uint16_t v_x_2758__boxed_2265_; uint16_t v_res_2266_; lean_object* v_r_2267_; 
v___x_2755__boxed_2263_ = lean_unbox(v___x_2258_);
v___y_2756__boxed_2264_ = lean_unbox(v___y_2259_);
v_x_2758__boxed_2265_ = lean_unbox(v_x_2262_);
v_res_2266_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_2755__boxed_2263_, v___y_2756__boxed_2264_, v_b_2260_, v_x_2261_, v_x_2758__boxed_2265_);
lean_dec(v_b_2260_);
v_r_2267_ = lean_box(v_res_2266_);
return v_r_2267_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(uint16_t v___x_2268_, uint8_t v___y_2269_, lean_object* v_b_2270_){
_start:
{
lean_object* v___x_2271_; uint16_t v___x_2272_; uint16_t v___x_2273_; 
v___x_2271_ = lean_unsigned_to_nat(16u);
v___x_2272_ = 0;
v___x_2273_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_2268_, v___y_2269_, v_b_2270_, v___x_2271_, v___x_2272_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg___boxed(lean_object* v___x_2274_, lean_object* v___y_2275_, lean_object* v_b_2276_){
_start:
{
uint16_t v___x_2793__boxed_2277_; uint8_t v___y_2794__boxed_2278_; uint16_t v_res_2279_; lean_object* v_r_2280_; 
v___x_2793__boxed_2277_ = lean_unbox(v___x_2274_);
v___y_2794__boxed_2278_ = lean_unbox(v___y_2275_);
v_res_2279_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_2793__boxed_2277_, v___y_2794__boxed_2278_, v_b_2276_);
lean_dec(v_b_2276_);
v_r_2280_ = lean_box(v_res_2279_);
return v_r_2280_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(uint8_t v_s_2281_, uint16_t v___x_2282_, lean_object* v_b_2283_, uint8_t v___y_2284_, uint8_t v_isMidFull_2285_, uint8_t v_isMidInitial_2286_){
_start:
{
uint8_t v___x_2287_; uint8_t v___x_2288_; uint8_t v___x_2289_; uint8_t v___x_2290_; uint8_t v___x_2291_; uint8_t v___x_2292_; uint8_t v___x_2293_; uint8_t v___x_2294_; uint8_t v___x_2295_; uint8_t v___x_2296_; uint16_t v___x_2297_; uint16_t v___x_2298_; uint16_t v___x_2299_; uint16_t v___x_2300_; uint16_t v___x_2301_; uint8_t v___x_2302_; 
v___x_2287_ = 254;
v___x_2288_ = lean_uint8_land(v_s_2281_, v___x_2287_);
v___x_2289_ = lean_bool_to_uint8(v_isMidFull_2285_);
v___x_2290_ = lean_uint8_lor(v___x_2288_, v___x_2289_);
v___x_2291_ = 251;
v___x_2292_ = lean_uint8_land(v___x_2290_, v___x_2291_);
v___x_2293_ = lean_bool_to_uint8(v_isMidInitial_2286_);
v___x_2294_ = 2;
v___x_2295_ = lean_uint8_shift_left(v___x_2293_, v___x_2294_);
v___x_2296_ = lean_uint8_lor(v___x_2292_, v___x_2295_);
v___x_2297_ = lean_uint8_to_uint16(v___x_2296_);
v___x_2298_ = lean_uint16_shift_right(v___x_2282_, v___x_2297_);
v___x_2299_ = 1;
v___x_2300_ = lean_uint16_land(v___x_2298_, v___x_2299_);
v___x_2301_ = 0;
v___x_2302_ = lean_uint16_dec_eq(v___x_2300_, v___x_2301_);
if (v___x_2302_ == 0)
{
uint8_t v___x_2303_; uint8_t v___x_2304_; uint8_t v___x_2305_; uint8_t v___x_2306_; uint8_t v___x_2307_; uint8_t v___x_2308_; uint8_t v___x_2309_; uint8_t v___x_2310_; uint8_t v___x_2311_; uint8_t v___x_2312_; uint16_t v___x_2313_; uint16_t v___x_2314_; uint16_t v___x_2315_; uint16_t v___x_2316_; uint8_t v___x_2317_; 
v___x_2303_ = 253;
v___x_2304_ = lean_uint8_land(v_s_2281_, v___x_2303_);
v___x_2305_ = 1;
v___x_2306_ = lean_uint8_shift_left(v___x_2289_, v___x_2305_);
v___x_2307_ = lean_uint8_lor(v___x_2304_, v___x_2306_);
v___x_2308_ = 247;
v___x_2309_ = lean_uint8_land(v___x_2307_, v___x_2308_);
v___x_2310_ = 3;
v___x_2311_ = lean_uint8_shift_left(v___x_2293_, v___x_2310_);
v___x_2312_ = lean_uint8_lor(v___x_2309_, v___x_2311_);
v___x_2313_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_2283_);
v___x_2314_ = lean_uint8_to_uint16(v___x_2312_);
v___x_2315_ = lean_uint16_shift_right(v___x_2313_, v___x_2314_);
v___x_2316_ = lean_uint16_land(v___x_2315_, v___x_2299_);
v___x_2317_ = lean_uint16_dec_eq(v___x_2316_, v___x_2301_);
if (v___x_2317_ == 0)
{
uint8_t v___x_2318_; 
v___x_2318_ = 1;
return v___x_2318_;
}
else
{
return v___y_2284_;
}
}
else
{
return v___y_2284_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0___boxed(lean_object* v_s_2319_, lean_object* v___x_2320_, lean_object* v_b_2321_, lean_object* v___y_2322_, lean_object* v_isMidFull_2323_, lean_object* v_isMidInitial_2324_){
_start:
{
uint8_t v_s_boxed_2325_; uint16_t v___x_2805__boxed_2326_; uint8_t v___y_2806__boxed_2327_; uint8_t v_isMidFull_boxed_2328_; uint8_t v_isMidInitial_boxed_2329_; uint8_t v_res_2330_; lean_object* v_r_2331_; 
v_s_boxed_2325_ = lean_unbox(v_s_2319_);
v___x_2805__boxed_2326_ = lean_unbox(v___x_2320_);
v___y_2806__boxed_2327_ = lean_unbox(v___y_2322_);
v_isMidFull_boxed_2328_ = lean_unbox(v_isMidFull_2323_);
v_isMidInitial_boxed_2329_ = lean_unbox(v_isMidInitial_2324_);
v_res_2330_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_boxed_2325_, v___x_2805__boxed_2326_, v_b_2321_, v___y_2806__boxed_2327_, v_isMidFull_boxed_2328_, v_isMidInitial_boxed_2329_);
lean_dec(v_b_2321_);
v_r_2331_ = lean_box(v_res_2330_);
return v_r_2331_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(uint16_t v___x_2332_, lean_object* v_b_2333_, uint8_t v___y_2334_, lean_object* v_x_2335_, uint16_t v_x_2336_){
_start:
{
lean_object* v_zero_2337_; uint8_t v_isZero_2338_; 
v_zero_2337_ = lean_unsigned_to_nat(0u);
v_isZero_2338_ = lean_nat_dec_eq(v_x_2335_, v_zero_2337_);
if (v_isZero_2338_ == 1)
{
lean_dec(v_x_2335_);
return v_x_2336_;
}
else
{
lean_object* v_one_2339_; lean_object* v_n_2340_; uint8_t v_s_2347_; uint8_t v___x_2348_; 
v_one_2339_ = lean_unsigned_to_nat(1u);
v_n_2340_ = lean_nat_sub(v_x_2335_, v_one_2339_);
lean_dec(v_x_2335_);
v_s_2347_ = lean_uint8_of_nat(v_n_2340_);
v___x_2348_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_2347_, v___x_2332_, v_b_2333_, v___y_2334_, v_isZero_2338_, v_isZero_2338_);
if (v___x_2348_ == 0)
{
uint8_t v___x_2349_; uint8_t v___x_2350_; 
v___x_2349_ = 1;
v___x_2350_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_2347_, v___x_2332_, v_b_2333_, v___y_2334_, v___x_2348_, v___x_2349_);
if (v___x_2350_ == 0)
{
uint8_t v___x_2351_; 
v___x_2351_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_2347_, v___x_2332_, v_b_2333_, v___y_2334_, v___x_2349_, v___x_2350_);
if (v___x_2351_ == 0)
{
uint8_t v___x_2352_; 
v___x_2352_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___lam__0(v_s_2347_, v___x_2332_, v_b_2333_, v___y_2334_, v___x_2349_, v___x_2349_);
if (v___x_2352_ == 0)
{
v_x_2335_ = v_n_2340_;
goto _start;
}
else
{
goto v___jp_2341_;
}
}
else
{
goto v___jp_2341_;
}
}
else
{
goto v___jp_2341_;
}
}
else
{
goto v___jp_2341_;
}
v___jp_2341_:
{
uint16_t v___x_2342_; uint16_t v___x_2343_; uint16_t v___x_2344_; uint16_t v___x_2345_; 
v___x_2342_ = 1;
v___x_2343_ = lean_uint16_of_nat(v_n_2340_);
v___x_2344_ = lean_uint16_shift_left(v___x_2342_, v___x_2343_);
v___x_2345_ = lean_uint16_lor(v_x_2336_, v___x_2344_);
v_x_2335_ = v_n_2340_;
v_x_2336_ = v___x_2345_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg___boxed(lean_object* v___x_2354_, lean_object* v_b_2355_, lean_object* v___y_2356_, lean_object* v_x_2357_, lean_object* v_x_2358_){
_start:
{
uint16_t v___x_2875__boxed_2359_; uint8_t v___y_2876__boxed_2360_; uint16_t v_x_2878__boxed_2361_; uint16_t v_res_2362_; lean_object* v_r_2363_; 
v___x_2875__boxed_2359_ = lean_unbox(v___x_2354_);
v___y_2876__boxed_2360_ = lean_unbox(v___y_2356_);
v_x_2878__boxed_2361_ = lean_unbox(v_x_2358_);
v_res_2362_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_2875__boxed_2359_, v_b_2355_, v___y_2876__boxed_2360_, v_x_2357_, v_x_2878__boxed_2361_);
lean_dec(v_b_2355_);
v_r_2363_ = lean_box(v_res_2362_);
return v_r_2363_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(uint16_t v___x_2364_, lean_object* v_b_2365_, uint8_t v___y_2366_){
_start:
{
lean_object* v___x_2367_; uint16_t v___x_2368_; uint16_t v___x_2369_; 
v___x_2367_ = lean_unsigned_to_nat(16u);
v___x_2368_ = 0;
v___x_2369_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_2364_, v_b_2365_, v___y_2366_, v___x_2367_, v___x_2368_);
return v___x_2369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg___boxed(lean_object* v___x_2370_, lean_object* v_b_2371_, lean_object* v___y_2372_){
_start:
{
uint16_t v___x_2913__boxed_2373_; uint8_t v___y_2914__boxed_2374_; uint16_t v_res_2375_; lean_object* v_r_2376_; 
v___x_2913__boxed_2373_ = lean_unbox(v___x_2370_);
v___y_2914__boxed_2374_ = lean_unbox(v___y_2372_);
v_res_2375_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_2913__boxed_2373_, v_b_2371_, v___y_2914__boxed_2374_);
lean_dec(v_b_2371_);
v_r_2376_ = lean_box(v_res_2375_);
return v_r_2376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append___override___redArg(lean_object* v_a_2377_, lean_object* v_b_2378_){
_start:
{
lean_object* v___y_2380_; uint8_t v___y_2381_; uint16_t v___y_2382_; uint8_t v___y_2383_; uint8_t v___y_2384_; uint16_t v___y_2385_; lean_object* v___y_2391_; uint16_t v___y_2392_; uint8_t v___y_2393_; uint8_t v___y_2394_; uint8_t v___y_2395_; lean_object* v___f_2402_; uint16_t v___y_2404_; uint16_t v___x_2421_; uint16_t v___x_2422_; uint8_t v___x_2423_; 
v___f_2402_ = ((lean_object*)(l_Lean_Fmt_instHAddTagIdNat___closed__0));
v___x_2421_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_a_2377_);
v___x_2422_ = 65535;
v___x_2423_ = lean_uint16_dec_eq(v___x_2421_, v___x_2422_);
if (v___x_2423_ == 0)
{
uint16_t v___x_2424_; uint8_t v___x_2425_; 
v___x_2424_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_b_2378_);
v___x_2425_ = lean_uint16_dec_eq(v___x_2424_, v___x_2422_);
if (v___x_2425_ == 0)
{
uint16_t v___x_2426_; uint16_t v___x_2427_; 
v___x_2426_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_2421_, v___x_2425_, v_b_2378_);
v___x_2427_ = lean_uint16_complement(v___x_2426_);
v___y_2404_ = v___x_2427_;
goto v___jp_2403_;
}
else
{
v___y_2404_ = v___x_2422_;
goto v___jp_2403_;
}
}
else
{
v___y_2404_ = v___x_2422_;
goto v___jp_2403_;
}
v___jp_2379_:
{
uint8_t v___x_2386_; 
v___x_2386_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_a_2377_);
if (v___x_2386_ == 0)
{
uint8_t v___x_2387_; lean_object* v___x_2388_; 
v___x_2387_ = l_Lean_Fmt_Doc_containsGuarded___override___redArg(v_b_2378_);
v___x_2388_ = lean_alloc_ctor(15, 3, 8);
lean_ctor_set(v___x_2388_, 0, v___y_2380_);
lean_ctor_set(v___x_2388_, 1, v_a_2377_);
lean_ctor_set(v___x_2388_, 2, v_b_2378_);
lean_ctor_set_uint16(v___x_2388_, sizeof(void*)*3, v___y_2382_);
lean_ctor_set_uint8(v___x_2388_, sizeof(void*)*3 + 4, v___y_2384_);
lean_ctor_set_uint8(v___x_2388_, sizeof(void*)*3 + 5, v___y_2383_);
lean_ctor_set_uint8(v___x_2388_, sizeof(void*)*3 + 6, v___y_2381_);
lean_ctor_set_uint16(v___x_2388_, sizeof(void*)*3 + 2, v___y_2385_);
lean_ctor_set_uint8(v___x_2388_, sizeof(void*)*3 + 7, v___x_2387_);
return v___x_2388_;
}
else
{
lean_object* v___x_2389_; 
v___x_2389_ = lean_alloc_ctor(15, 3, 8);
lean_ctor_set(v___x_2389_, 0, v___y_2380_);
lean_ctor_set(v___x_2389_, 1, v_a_2377_);
lean_ctor_set(v___x_2389_, 2, v_b_2378_);
lean_ctor_set_uint16(v___x_2389_, sizeof(void*)*3, v___y_2382_);
lean_ctor_set_uint8(v___x_2389_, sizeof(void*)*3 + 4, v___y_2384_);
lean_ctor_set_uint8(v___x_2389_, sizeof(void*)*3 + 5, v___y_2383_);
lean_ctor_set_uint8(v___x_2389_, sizeof(void*)*3 + 6, v___y_2381_);
lean_ctor_set_uint16(v___x_2389_, sizeof(void*)*3 + 2, v___y_2385_);
lean_ctor_set_uint8(v___x_2389_, sizeof(void*)*3 + 7, v___x_2386_);
return v___x_2389_;
}
}
v___jp_2390_:
{
uint16_t v___x_2396_; uint16_t v___x_2397_; uint8_t v___x_2398_; 
v___x_2396_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_a_2377_);
v___x_2397_ = 0;
v___x_2398_ = lean_uint16_dec_eq(v___x_2396_, v___x_2397_);
if (v___x_2398_ == 0)
{
uint16_t v___x_2399_; uint8_t v___x_2400_; 
v___x_2399_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_b_2378_);
v___x_2400_ = lean_uint16_dec_eq(v___x_2399_, v___x_2397_);
if (v___x_2400_ == 0)
{
uint16_t v___x_2401_; 
v___x_2401_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_2396_, v_b_2378_, v___x_2400_);
v___y_2380_ = v___y_2391_;
v___y_2381_ = v___y_2395_;
v___y_2382_ = v___y_2392_;
v___y_2383_ = v___y_2393_;
v___y_2384_ = v___y_2394_;
v___y_2385_ = v___x_2401_;
goto v___jp_2379_;
}
else
{
v___y_2380_ = v___y_2391_;
v___y_2381_ = v___y_2395_;
v___y_2382_ = v___y_2392_;
v___y_2383_ = v___y_2393_;
v___y_2384_ = v___y_2394_;
v___y_2385_ = v___x_2397_;
goto v___jp_2379_;
}
}
else
{
v___y_2380_ = v___y_2391_;
v___y_2381_ = v___y_2395_;
v___y_2382_ = v___y_2392_;
v___y_2383_ = v___y_2393_;
v___y_2384_ = v___y_2394_;
v___y_2385_ = v___x_2397_;
goto v___jp_2379_;
}
}
v___jp_2403_:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; uint8_t v___x_2408_; uint8_t v___x_2409_; uint8_t v___x_2410_; uint8_t v___x_2411_; uint8_t v___x_2412_; uint8_t v___x_2413_; 
v___x_2405_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_a_2377_);
v___x_2406_ = l_Lean_Fmt_Doc_maxNewlineCount_x3f___override___redArg(v_b_2378_);
v___x_2407_ = l_Option_merge___redArg(v___f_2402_, v___x_2405_, v___x_2406_);
v___x_2408_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_a_2377_);
v___x_2409_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_b_2378_);
v___x_2410_ = l_Lean_Fmt_Doc_AlwaysEmptiness_max(v___x_2408_, v___x_2409_);
v___x_2411_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_a_2377_);
v___x_2412_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_b_2378_);
v___x_2413_ = l_Lean_Fmt_Doc_AlwaysNonEmptiness_max(v___x_2411_, v___x_2412_);
if (v___x_2408_ == 0)
{
uint8_t v___x_2414_; 
v___x_2414_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_b_2378_);
v___y_2391_ = v___x_2407_;
v___y_2392_ = v___y_2404_;
v___y_2393_ = v___x_2413_;
v___y_2394_ = v___x_2410_;
v___y_2395_ = v___x_2414_;
goto v___jp_2390_;
}
else
{
if (v___x_2409_ == 0)
{
uint8_t v___x_2415_; 
v___x_2415_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_a_2377_);
v___y_2391_ = v___x_2407_;
v___y_2392_ = v___y_2404_;
v___y_2393_ = v___x_2413_;
v___y_2394_ = v___x_2410_;
v___y_2395_ = v___x_2415_;
goto v___jp_2390_;
}
else
{
uint8_t v___x_2416_; uint8_t v___x_2417_; uint8_t v___x_2418_; uint8_t v___x_2419_; uint8_t v___x_2420_; 
v___x_2416_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_a_2377_);
v___x_2417_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_b_2378_);
v___x_2418_ = l_Lean_Fmt_Doc_Atomicness_max(v___x_2416_, v___x_2417_);
v___x_2419_ = 2;
v___x_2420_ = l_Lean_Fmt_Doc_Atomicness_max(v___x_2418_, v___x_2419_);
v___y_2391_ = v___x_2407_;
v___y_2392_ = v___y_2404_;
v___y_2393_ = v___x_2413_;
v___y_2394_ = v___x_2410_;
v___y_2395_ = v___x_2420_;
goto v___jp_2390_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_append___override(lean_object* v_00_u03c4_2428_, lean_object* v_a_2429_, lean_object* v_b_2430_){
_start:
{
lean_object* v___x_2431_; 
v___x_2431_ = l_Lean_Fmt_Doc_append___override___redArg(v_a_2429_, v_b_2430_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2(lean_object* v___x_2432_, lean_object* v___x_2433_, lean_object* v_s_2434_, lean_object* v_inst_2435_, lean_object* v_R_2436_, lean_object* v_a_2437_, lean_object* v_b_2438_, lean_object* v_c_2439_){
_start:
{
lean_object* v___x_2440_; 
v___x_2440_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___redArg(v___x_2433_, v_s_2434_, v_a_2437_, v_b_2438_);
return v___x_2440_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2___boxed(lean_object* v___x_2441_, lean_object* v___x_2442_, lean_object* v_s_2443_, lean_object* v_inst_2444_, lean_object* v_R_2445_, lean_object* v_a_2446_, lean_object* v_b_2447_, lean_object* v_c_2448_){
_start:
{
lean_object* v_res_2449_; 
v_res_2449_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_text___override_spec__2(v___x_2441_, v___x_2442_, v_s_2443_, v_inst_2444_, v_R_2445_, v_a_2446_, v_b_2447_, v_c_2448_);
lean_dec_ref(v_s_2443_);
lean_dec(v___x_2442_);
lean_dec_ref(v___x_2441_);
return v_res_2449_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16(uint16_t v___x_2450_, lean_object* v_00_u03c4_2451_, lean_object* v_b_2452_, uint8_t v___y_2453_){
_start:
{
uint16_t v___x_2454_; 
v___x_2454_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___redArg(v___x_2450_, v_b_2452_, v___y_2453_);
return v___x_2454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16___boxed(lean_object* v___x_2455_, lean_object* v_00_u03c4_2456_, lean_object* v_b_2457_, lean_object* v___y_2458_){
_start:
{
uint16_t v___x_3037__boxed_2459_; uint8_t v___y_3038__boxed_2460_; uint16_t v_res_2461_; lean_object* v_r_2462_; 
v___x_3037__boxed_2459_ = lean_unbox(v___x_2455_);
v___y_3038__boxed_2460_ = lean_unbox(v___y_2458_);
v_res_2461_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16(v___x_3037__boxed_2459_, v_00_u03c4_2456_, v_b_2457_, v___y_3038__boxed_2460_);
lean_dec(v_b_2457_);
v_r_2462_ = lean_box(v_res_2461_);
return v_r_2462_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17(uint16_t v___x_2463_, uint8_t v___y_2464_, lean_object* v_00_u03c4_2465_, lean_object* v_b_2466_){
_start:
{
uint16_t v___x_2467_; 
v___x_2467_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___redArg(v___x_2463_, v___y_2464_, v_b_2466_);
return v___x_2467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17___boxed(lean_object* v___x_2468_, lean_object* v___y_2469_, lean_object* v_00_u03c4_2470_, lean_object* v_b_2471_){
_start:
{
uint16_t v___x_3045__boxed_2472_; uint8_t v___y_3046__boxed_2473_; uint16_t v_res_2474_; lean_object* v_r_2475_; 
v___x_3045__boxed_2472_ = lean_unbox(v___x_2468_);
v___y_3046__boxed_2473_ = lean_unbox(v___y_2469_);
v_res_2474_ = l_Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17(v___x_3045__boxed_2472_, v___y_3046__boxed_2473_, v_00_u03c4_2470_, v_b_2471_);
lean_dec(v_b_2471_);
v_r_2475_ = lean_box(v_res_2474_);
return v_r_2475_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23(uint16_t v___x_2476_, lean_object* v_00_u03c4_2477_, lean_object* v_b_2478_, uint8_t v___y_2479_, lean_object* v_x_2480_, uint16_t v_x_2481_){
_start:
{
uint16_t v___x_2482_; 
v___x_2482_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___redArg(v___x_2476_, v_b_2478_, v___y_2479_, v_x_2480_, v_x_2481_);
return v___x_2482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23___boxed(lean_object* v___x_2483_, lean_object* v_00_u03c4_2484_, lean_object* v_b_2485_, lean_object* v___y_2486_, lean_object* v_x_2487_, lean_object* v_x_2488_){
_start:
{
uint16_t v___x_3053__boxed_2489_; uint8_t v___y_3054__boxed_2490_; uint16_t v_x_3056__boxed_2491_; uint16_t v_res_2492_; lean_object* v_r_2493_; 
v___x_3053__boxed_2489_ = lean_unbox(v___x_2483_);
v___y_3054__boxed_2490_ = lean_unbox(v___y_2486_);
v_x_3056__boxed_2491_ = lean_unbox(v_x_2488_);
v_res_2492_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__16_spec__23(v___x_3053__boxed_2489_, v_00_u03c4_2484_, v_b_2485_, v___y_3054__boxed_2490_, v_x_2487_, v_x_3056__boxed_2491_);
lean_dec(v_b_2485_);
v_r_2493_ = lean_box(v_res_2492_);
return v_r_2493_;
}
}
LEAN_EXPORT uint16_t l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25(uint16_t v___x_2494_, uint8_t v___y_2495_, lean_object* v_00_u03c4_2496_, lean_object* v_b_2497_, lean_object* v_x_2498_, uint16_t v_x_2499_){
_start:
{
uint16_t v___x_2500_; 
v___x_2500_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___redArg(v___x_2494_, v___y_2495_, v_b_2497_, v_x_2498_, v_x_2499_);
return v___x_2500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25___boxed(lean_object* v___x_2501_, lean_object* v___y_2502_, lean_object* v_00_u03c4_2503_, lean_object* v_b_2504_, lean_object* v_x_2505_, lean_object* v_x_2506_){
_start:
{
uint16_t v___x_3067__boxed_2507_; uint8_t v___y_3068__boxed_2508_; uint16_t v_x_3070__boxed_2509_; uint16_t v_res_2510_; lean_object* v_r_2511_; 
v___x_3067__boxed_2507_ = lean_unbox(v___x_2501_);
v___y_3068__boxed_2508_ = lean_unbox(v___y_2502_);
v_x_3070__boxed_2509_ = lean_unbox(v_x_2506_);
v_res_2510_ = l_Lean_Fmt_FullnessStateSet_ofPredBelow___at___00Lean_Fmt_FullnessStateSet_anySplit___at___00Lean_Fmt_Doc_append___override_spec__17_spec__25(v___x_3067__boxed_2507_, v___y_3068__boxed_2508_, v_00_u03c4_2503_, v_b_2504_, v_x_2505_, v_x_3070__boxed_2509_);
lean_dec(v_b_2504_);
v_r_2511_ = lean_box(v_res_2510_);
return v_r_2511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default___redArg(){
_start:
{
lean_object* v___x_2513_; 
v___x_2513_ = lean_box(0);
return v___x_2513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default___redArg___boxed(lean_object* v___dummy_2514_){
_start:
{
lean_object* v_res_2515_; 
v_res_2515_ = l_Lean_Fmt_instInhabitedDoc_default___redArg();
return v_res_2515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc_default(lean_object* v_00_u03c4_2516_){
_start:
{
lean_object* v___x_2517_; 
v___x_2517_ = lean_box(0);
return v___x_2517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc___redArg(){
_start:
{
lean_object* v___x_2519_; 
v___x_2519_ = lean_box(0);
return v___x_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc___redArg___boxed(lean_object* v___dummy_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l_Lean_Fmt_instInhabitedDoc___redArg();
return v_res_2521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedDoc(lean_object* v_a_2522_){
_start:
{
lean_object* v___x_2523_; 
v___x_2523_ = lean_box(0);
return v___x_2523_;
}
}
static lean_object* _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2527_ = lean_unsigned_to_nat(2u);
v___x_2528_ = lean_nat_to_int(v___x_2527_);
return v___x_2528_;
}
}
static lean_object* _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2529_ = lean_unsigned_to_nat(1u);
v___x_2530_ = lean_nat_to_int(v___x_2529_);
return v___x_2530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___redArg(lean_object* v_inst_2627_, lean_object* v_x_2628_, lean_object* v_prec_2629_){
_start:
{
lean_object* v___y_2631_; 
switch(lean_obj_tag(v_x_2628_))
{
case 0:
{
lean_object* v___x_2637_; uint8_t v___x_2638_; 
lean_dec_ref(v_inst_2627_);
v___x_2637_ = lean_unsigned_to_nat(1024u);
v___x_2638_ = lean_nat_dec_le(v___x_2637_, v_prec_2629_);
if (v___x_2638_ == 0)
{
lean_object* v___x_2639_; 
v___x_2639_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2631_ = v___x_2639_;
goto v___jp_2630_;
}
else
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2631_ = v___x_2640_;
goto v___jp_2630_;
}
}
case 1:
{
lean_object* v_f_2641_; lean_object* v___y_2643_; lean_object* v___x_2652_; uint8_t v___x_2653_; 
lean_dec_ref(v_inst_2627_);
v_f_2641_ = lean_ctor_get(v_x_2628_, 1);
lean_inc_ref(v_f_2641_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2652_ = lean_unsigned_to_nat(1024u);
v___x_2653_ = lean_nat_dec_le(v___x_2652_, v_prec_2629_);
if (v___x_2653_ == 0)
{
lean_object* v___x_2654_; 
v___x_2654_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2643_ = v___x_2654_;
goto v___jp_2642_;
}
else
{
lean_object* v___x_2655_; 
v___x_2655_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2643_ = v___x_2655_;
goto v___jp_2642_;
}
v___jp_2642_:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; uint8_t v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
v___x_2644_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__6));
v___x_2645_ = l_String_quote(v_f_2641_);
v___x_2646_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
v___x_2647_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2647_, 0, v___x_2644_);
lean_ctor_set(v___x_2647_, 1, v___x_2646_);
lean_inc(v___y_2643_);
v___x_2648_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2648_, 0, v___y_2643_);
lean_ctor_set(v___x_2648_, 1, v___x_2647_);
v___x_2649_ = 0;
v___x_2650_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2650_, 0, v___x_2648_);
lean_ctor_set_uint8(v___x_2650_, sizeof(void*)*1, v___x_2649_);
v___x_2651_ = l_Repr_addAppParen(v___x_2650_, v_prec_2629_);
return v___x_2651_;
}
}
case 2:
{
lean_object* v_s_2656_; lean_object* v___y_2658_; lean_object* v___x_2667_; uint8_t v___x_2668_; 
lean_dec_ref(v_inst_2627_);
v_s_2656_ = lean_ctor_get(v_x_2628_, 1);
lean_inc_ref(v_s_2656_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2667_ = lean_unsigned_to_nat(1024u);
v___x_2668_ = lean_nat_dec_le(v___x_2667_, v_prec_2629_);
if (v___x_2668_ == 0)
{
lean_object* v___x_2669_; 
v___x_2669_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2658_ = v___x_2669_;
goto v___jp_2657_;
}
else
{
lean_object* v___x_2670_; 
v___x_2670_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2658_ = v___x_2670_;
goto v___jp_2657_;
}
v___jp_2657_:
{
lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; uint8_t v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; 
v___x_2659_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__9));
v___x_2660_ = l_String_quote(v_s_2656_);
v___x_2661_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2661_, 0, v___x_2660_);
v___x_2662_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2659_);
lean_ctor_set(v___x_2662_, 1, v___x_2661_);
lean_inc(v___y_2658_);
v___x_2663_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2663_, 0, v___y_2658_);
lean_ctor_set(v___x_2663_, 1, v___x_2662_);
v___x_2664_ = 0;
v___x_2665_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2665_, 0, v___x_2663_);
lean_ctor_set_uint8(v___x_2665_, sizeof(void*)*1, v___x_2664_);
v___x_2666_ = l_Repr_addAppParen(v___x_2665_, v_prec_2629_);
return v___x_2666_;
}
}
case 3:
{
lean_object* v_id_2671_; lean_object* v_d_2672_; lean_object* v___x_2673_; lean_object* v___y_2675_; uint8_t v___x_2688_; 
v_id_2671_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_id_2671_);
v_d_2672_ = lean_ctor_get(v_x_2628_, 2);
lean_inc(v_d_2672_);
lean_dec_ref_known(v_x_2628_, 3);
v___x_2673_ = lean_unsigned_to_nat(1024u);
v___x_2688_ = lean_nat_dec_le(v___x_2673_, v_prec_2629_);
if (v___x_2688_ == 0)
{
lean_object* v___x_2689_; 
v___x_2689_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2675_ = v___x_2689_;
goto v___jp_2674_;
}
else
{
lean_object* v___x_2690_; 
v___x_2690_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2675_ = v___x_2690_;
goto v___jp_2674_;
}
v___jp_2674_:
{
lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; uint8_t v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; 
v___x_2676_ = lean_box(1);
v___x_2677_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__12));
v___x_2678_ = l_Nat_reprFast(v_id_2671_);
lean_dec(v_id_2671_);
v___x_2679_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2679_, 0, v___x_2678_);
v___x_2680_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2677_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
v___x_2681_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2681_, 0, v___x_2680_);
lean_ctor_set(v___x_2681_, 1, v___x_2676_);
v___x_2682_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2672_, v___x_2673_);
v___x_2683_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2683_, 0, v___x_2681_);
lean_ctor_set(v___x_2683_, 1, v___x_2682_);
lean_inc(v___y_2675_);
v___x_2684_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2684_, 0, v___y_2675_);
lean_ctor_set(v___x_2684_, 1, v___x_2683_);
v___x_2685_ = 0;
v___x_2686_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2686_, 0, v___x_2684_);
lean_ctor_set_uint8(v___x_2686_, sizeof(void*)*1, v___x_2685_);
v___x_2687_ = l_Repr_addAppParen(v___x_2686_, v_prec_2629_);
return v___x_2687_;
}
}
case 4:
{
lean_object* v_d_2691_; lean_object* v___x_2692_; lean_object* v___y_2694_; uint8_t v___x_2702_; 
v_d_2691_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_d_2691_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2692_ = lean_unsigned_to_nat(1024u);
v___x_2702_ = lean_nat_dec_le(v___x_2692_, v_prec_2629_);
if (v___x_2702_ == 0)
{
lean_object* v___x_2703_; 
v___x_2703_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2694_ = v___x_2703_;
goto v___jp_2693_;
}
else
{
lean_object* v___x_2704_; 
v___x_2704_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2694_ = v___x_2704_;
goto v___jp_2693_;
}
v___jp_2693_:
{
lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; uint8_t v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___x_2695_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__15));
v___x_2696_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2691_, v___x_2692_);
v___x_2697_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2697_, 0, v___x_2695_);
lean_ctor_set(v___x_2697_, 1, v___x_2696_);
lean_inc(v___y_2694_);
v___x_2698_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2698_, 0, v___y_2694_);
lean_ctor_set(v___x_2698_, 1, v___x_2697_);
v___x_2699_ = 0;
v___x_2700_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2700_, 0, v___x_2698_);
lean_ctor_set_uint8(v___x_2700_, sizeof(void*)*1, v___x_2699_);
v___x_2701_ = l_Repr_addAppParen(v___x_2700_, v_prec_2629_);
return v___x_2701_;
}
}
case 5:
{
lean_object* v_d_2705_; lean_object* v___x_2706_; lean_object* v___y_2708_; uint8_t v___x_2716_; 
v_d_2705_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_d_2705_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2706_ = lean_unsigned_to_nat(1024u);
v___x_2716_ = lean_nat_dec_le(v___x_2706_, v_prec_2629_);
if (v___x_2716_ == 0)
{
lean_object* v___x_2717_; 
v___x_2717_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2708_ = v___x_2717_;
goto v___jp_2707_;
}
else
{
lean_object* v___x_2718_; 
v___x_2718_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2708_ = v___x_2718_;
goto v___jp_2707_;
}
v___jp_2707_:
{
lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; uint8_t v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; 
v___x_2709_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__18));
v___x_2710_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2705_, v___x_2706_);
v___x_2711_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2709_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
lean_inc(v___y_2708_);
v___x_2712_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2712_, 0, v___y_2708_);
lean_ctor_set(v___x_2712_, 1, v___x_2711_);
v___x_2713_ = 0;
v___x_2714_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2714_, 0, v___x_2712_);
lean_ctor_set_uint8(v___x_2714_, sizeof(void*)*1, v___x_2713_);
v___x_2715_ = l_Repr_addAppParen(v___x_2714_, v_prec_2629_);
return v___x_2715_;
}
}
case 6:
{
lean_object* v_n_2719_; uint8_t v_isCumulative_2720_; lean_object* v_d_2721_; lean_object* v___x_2722_; lean_object* v___y_2724_; uint8_t v___x_2740_; 
v_n_2719_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_n_2719_);
v_isCumulative_2720_ = lean_ctor_get_uint8(v_x_2628_, sizeof(void*)*3 + 8);
v_d_2721_ = lean_ctor_get(v_x_2628_, 2);
lean_inc(v_d_2721_);
lean_dec_ref_known(v_x_2628_, 3);
v___x_2722_ = lean_unsigned_to_nat(1024u);
v___x_2740_ = lean_nat_dec_le(v___x_2722_, v_prec_2629_);
if (v___x_2740_ == 0)
{
lean_object* v___x_2741_; 
v___x_2741_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2724_ = v___x_2741_;
goto v___jp_2723_;
}
else
{
lean_object* v___x_2742_; 
v___x_2742_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2724_ = v___x_2742_;
goto v___jp_2723_;
}
v___jp_2723_:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; uint8_t v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
v___x_2725_ = lean_box(1);
v___x_2726_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__21));
v___x_2727_ = l_Nat_reprFast(v_n_2719_);
lean_dec(v_n_2719_);
v___x_2728_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2728_, 0, v___x_2727_);
v___x_2729_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2729_, 0, v___x_2726_);
lean_ctor_set(v___x_2729_, 1, v___x_2728_);
v___x_2730_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2730_, 0, v___x_2729_);
lean_ctor_set(v___x_2730_, 1, v___x_2725_);
v___x_2731_ = l_Bool_repr___redArg(v_isCumulative_2720_);
v___x_2732_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2732_, 0, v___x_2730_);
lean_ctor_set(v___x_2732_, 1, v___x_2731_);
v___x_2733_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2732_);
lean_ctor_set(v___x_2733_, 1, v___x_2725_);
v___x_2734_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2721_, v___x_2722_);
v___x_2735_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2733_);
lean_ctor_set(v___x_2735_, 1, v___x_2734_);
lean_inc(v___y_2724_);
v___x_2736_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___y_2724_);
lean_ctor_set(v___x_2736_, 1, v___x_2735_);
v___x_2737_ = 0;
v___x_2738_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2738_, 0, v___x_2736_);
lean_ctor_set_uint8(v___x_2738_, sizeof(void*)*1, v___x_2737_);
v___x_2739_ = l_Repr_addAppParen(v___x_2738_, v_prec_2629_);
return v___x_2739_;
}
}
case 7:
{
lean_object* v_d_2743_; lean_object* v___x_2744_; lean_object* v___y_2746_; uint8_t v___x_2754_; 
v_d_2743_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_d_2743_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2744_ = lean_unsigned_to_nat(1024u);
v___x_2754_ = lean_nat_dec_le(v___x_2744_, v_prec_2629_);
if (v___x_2754_ == 0)
{
lean_object* v___x_2755_; 
v___x_2755_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2746_ = v___x_2755_;
goto v___jp_2745_;
}
else
{
lean_object* v___x_2756_; 
v___x_2756_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2746_ = v___x_2756_;
goto v___jp_2745_;
}
v___jp_2745_:
{
lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; uint8_t v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; 
v___x_2747_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__24));
v___x_2748_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2743_, v___x_2744_);
v___x_2749_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2749_, 0, v___x_2747_);
lean_ctor_set(v___x_2749_, 1, v___x_2748_);
lean_inc(v___y_2746_);
v___x_2750_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2750_, 0, v___y_2746_);
lean_ctor_set(v___x_2750_, 1, v___x_2749_);
v___x_2751_ = 0;
v___x_2752_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2752_, 0, v___x_2750_);
lean_ctor_set_uint8(v___x_2752_, sizeof(void*)*1, v___x_2751_);
v___x_2753_ = l_Repr_addAppParen(v___x_2752_, v_prec_2629_);
return v___x_2753_;
}
}
case 8:
{
uint8_t v_onlyNonCumulative_2757_; lean_object* v_d_2758_; lean_object* v___x_2759_; lean_object* v___y_2761_; uint8_t v___x_2773_; 
v_onlyNonCumulative_2757_ = lean_ctor_get_uint8(v_x_2628_, sizeof(void*)*2 + 8);
v_d_2758_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_d_2758_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2759_ = lean_unsigned_to_nat(1024u);
v___x_2773_ = lean_nat_dec_le(v___x_2759_, v_prec_2629_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2774_; 
v___x_2774_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2761_ = v___x_2774_;
goto v___jp_2760_;
}
else
{
lean_object* v___x_2775_; 
v___x_2775_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2761_ = v___x_2775_;
goto v___jp_2760_;
}
v___jp_2760_:
{
lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; uint8_t v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; 
v___x_2762_ = lean_box(1);
v___x_2763_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__27));
v___x_2764_ = l_Bool_repr___redArg(v_onlyNonCumulative_2757_);
v___x_2765_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2765_, 0, v___x_2763_);
lean_ctor_set(v___x_2765_, 1, v___x_2764_);
v___x_2766_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2765_);
lean_ctor_set(v___x_2766_, 1, v___x_2762_);
v___x_2767_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2758_, v___x_2759_);
v___x_2768_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2768_, 0, v___x_2766_);
lean_ctor_set(v___x_2768_, 1, v___x_2767_);
lean_inc(v___y_2761_);
v___x_2769_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2769_, 0, v___y_2761_);
lean_ctor_set(v___x_2769_, 1, v___x_2768_);
v___x_2770_ = 0;
v___x_2771_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2771_, 0, v___x_2769_);
lean_ctor_set_uint8(v___x_2771_, sizeof(void*)*1, v___x_2770_);
v___x_2772_ = l_Repr_addAppParen(v___x_2771_, v_prec_2629_);
return v___x_2772_;
}
}
case 9:
{
lean_object* v_d_2776_; lean_object* v___x_2777_; lean_object* v___y_2779_; uint8_t v___x_2787_; 
v_d_2776_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_d_2776_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2777_ = lean_unsigned_to_nat(1024u);
v___x_2787_ = lean_nat_dec_le(v___x_2777_, v_prec_2629_);
if (v___x_2787_ == 0)
{
lean_object* v___x_2788_; 
v___x_2788_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2779_ = v___x_2788_;
goto v___jp_2778_;
}
else
{
lean_object* v___x_2789_; 
v___x_2789_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2779_ = v___x_2789_;
goto v___jp_2778_;
}
v___jp_2778_:
{
lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; 
v___x_2780_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__30));
v___x_2781_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2776_, v___x_2777_);
v___x_2782_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2782_, 0, v___x_2780_);
lean_ctor_set(v___x_2782_, 1, v___x_2781_);
lean_inc(v___y_2779_);
v___x_2783_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2783_, 0, v___y_2779_);
lean_ctor_set(v___x_2783_, 1, v___x_2782_);
v___x_2784_ = 0;
v___x_2785_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2785_, 0, v___x_2783_);
lean_ctor_set_uint8(v___x_2785_, sizeof(void*)*1, v___x_2784_);
v___x_2786_ = l_Repr_addAppParen(v___x_2785_, v_prec_2629_);
return v___x_2786_;
}
}
case 10:
{
lean_object* v_d_2790_; lean_object* v___x_2791_; lean_object* v___y_2793_; uint8_t v___x_2801_; 
v_d_2790_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_d_2790_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2791_ = lean_unsigned_to_nat(1024u);
v___x_2801_ = lean_nat_dec_le(v___x_2791_, v_prec_2629_);
if (v___x_2801_ == 0)
{
lean_object* v___x_2802_; 
v___x_2802_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2793_ = v___x_2802_;
goto v___jp_2792_;
}
else
{
lean_object* v___x_2803_; 
v___x_2803_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2793_ = v___x_2803_;
goto v___jp_2792_;
}
v___jp_2792_:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; uint8_t v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; 
v___x_2794_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__33));
v___x_2795_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2790_, v___x_2791_);
v___x_2796_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2794_);
lean_ctor_set(v___x_2796_, 1, v___x_2795_);
lean_inc(v___y_2793_);
v___x_2797_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2797_, 0, v___y_2793_);
lean_ctor_set(v___x_2797_, 1, v___x_2796_);
v___x_2798_ = 0;
v___x_2799_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2799_, 0, v___x_2797_);
lean_ctor_set_uint8(v___x_2799_, sizeof(void*)*1, v___x_2798_);
v___x_2800_ = l_Repr_addAppParen(v___x_2799_, v_prec_2629_);
return v___x_2800_;
}
}
case 11:
{
lean_object* v_d_2804_; lean_object* v___x_2805_; lean_object* v___y_2807_; uint8_t v___x_2815_; 
v_d_2804_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_d_2804_);
lean_dec_ref_known(v_x_2628_, 2);
v___x_2805_ = lean_unsigned_to_nat(1024u);
v___x_2815_ = lean_nat_dec_le(v___x_2805_, v_prec_2629_);
if (v___x_2815_ == 0)
{
lean_object* v___x_2816_; 
v___x_2816_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2807_ = v___x_2816_;
goto v___jp_2806_;
}
else
{
lean_object* v___x_2817_; 
v___x_2817_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2807_ = v___x_2817_;
goto v___jp_2806_;
}
v___jp_2806_:
{
lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; uint8_t v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; 
v___x_2808_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__36));
v___x_2809_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2804_, v___x_2805_);
v___x_2810_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2810_, 0, v___x_2808_);
lean_ctor_set(v___x_2810_, 1, v___x_2809_);
lean_inc(v___y_2807_);
v___x_2811_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2811_, 0, v___y_2807_);
lean_ctor_set(v___x_2811_, 1, v___x_2810_);
v___x_2812_ = 0;
v___x_2813_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2813_, 0, v___x_2811_);
lean_ctor_set_uint8(v___x_2813_, sizeof(void*)*1, v___x_2812_);
v___x_2814_ = l_Repr_addAppParen(v___x_2813_, v_prec_2629_);
return v___x_2814_;
}
}
case 12:
{
lean_object* v_d_2818_; lean_object* v___x_2819_; lean_object* v___y_2821_; uint8_t v___x_2829_; 
v_d_2818_ = lean_ctor_get(v_x_2628_, 2);
lean_inc(v_d_2818_);
lean_dec_ref_known(v_x_2628_, 3);
v___x_2819_ = lean_unsigned_to_nat(1024u);
v___x_2829_ = lean_nat_dec_le(v___x_2819_, v_prec_2629_);
if (v___x_2829_ == 0)
{
lean_object* v___x_2830_; 
v___x_2830_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2821_ = v___x_2830_;
goto v___jp_2820_;
}
else
{
lean_object* v___x_2831_; 
v___x_2831_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2821_ = v___x_2831_;
goto v___jp_2820_;
}
v___jp_2820_:
{
lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; uint8_t v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___x_2822_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__41));
v___x_2823_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2818_, v___x_2819_);
v___x_2824_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2824_, 0, v___x_2822_);
lean_ctor_set(v___x_2824_, 1, v___x_2823_);
lean_inc(v___y_2821_);
v___x_2825_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2825_, 0, v___y_2821_);
lean_ctor_set(v___x_2825_, 1, v___x_2824_);
v___x_2826_ = 0;
v___x_2827_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2827_, 0, v___x_2825_);
lean_ctor_set_uint8(v___x_2827_, sizeof(void*)*1, v___x_2826_);
v___x_2828_ = l_Repr_addAppParen(v___x_2827_, v_prec_2629_);
return v___x_2828_;
}
}
case 13:
{
lean_object* v_cost_2832_; lean_object* v_d_2833_; lean_object* v___x_2834_; lean_object* v___y_2836_; uint8_t v___x_2848_; 
v_cost_2832_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_cost_2832_);
v_d_2833_ = lean_ctor_get(v_x_2628_, 2);
lean_inc(v_d_2833_);
lean_dec_ref_known(v_x_2628_, 3);
v___x_2834_ = lean_unsigned_to_nat(1024u);
v___x_2848_ = lean_nat_dec_le(v___x_2834_, v_prec_2629_);
if (v___x_2848_ == 0)
{
lean_object* v___x_2849_; 
v___x_2849_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2836_ = v___x_2849_;
goto v___jp_2835_;
}
else
{
lean_object* v___x_2850_; 
v___x_2850_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2836_ = v___x_2850_;
goto v___jp_2835_;
}
v___jp_2835_:
{
lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; uint8_t v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; 
v___x_2837_ = lean_box(1);
v___x_2838_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__44));
lean_inc_ref(v_inst_2627_);
v___x_2839_ = lean_apply_2(v_inst_2627_, v_cost_2832_, v___x_2834_);
v___x_2840_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2840_, 0, v___x_2838_);
lean_ctor_set(v___x_2840_, 1, v___x_2839_);
v___x_2841_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2841_, 0, v___x_2840_);
lean_ctor_set(v___x_2841_, 1, v___x_2837_);
v___x_2842_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_d_2833_, v___x_2834_);
v___x_2843_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2843_, 0, v___x_2841_);
lean_ctor_set(v___x_2843_, 1, v___x_2842_);
lean_inc(v___y_2836_);
v___x_2844_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2844_, 0, v___y_2836_);
lean_ctor_set(v___x_2844_, 1, v___x_2843_);
v___x_2845_ = 0;
v___x_2846_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2846_, 0, v___x_2844_);
lean_ctor_set_uint8(v___x_2846_, sizeof(void*)*1, v___x_2845_);
v___x_2847_ = l_Repr_addAppParen(v___x_2846_, v_prec_2629_);
return v___x_2847_;
}
}
case 14:
{
lean_object* v_a_2851_; lean_object* v_b_2852_; lean_object* v___x_2853_; lean_object* v___y_2855_; uint8_t v___x_2867_; 
v_a_2851_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_a_2851_);
v_b_2852_ = lean_ctor_get(v_x_2628_, 2);
lean_inc(v_b_2852_);
lean_dec_ref_known(v_x_2628_, 3);
v___x_2853_ = lean_unsigned_to_nat(1024u);
v___x_2867_ = lean_nat_dec_le(v___x_2853_, v_prec_2629_);
if (v___x_2867_ == 0)
{
lean_object* v___x_2868_; 
v___x_2868_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2855_ = v___x_2868_;
goto v___jp_2854_;
}
else
{
lean_object* v___x_2869_; 
v___x_2869_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2855_ = v___x_2869_;
goto v___jp_2854_;
}
v___jp_2854_:
{
lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; uint8_t v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; 
v___x_2856_ = lean_box(1);
v___x_2857_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__47));
lean_inc_ref(v_inst_2627_);
v___x_2858_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_a_2851_, v___x_2853_);
v___x_2859_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2859_, 0, v___x_2857_);
lean_ctor_set(v___x_2859_, 1, v___x_2858_);
v___x_2860_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2860_, 0, v___x_2859_);
lean_ctor_set(v___x_2860_, 1, v___x_2856_);
v___x_2861_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_b_2852_, v___x_2853_);
v___x_2862_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2862_, 0, v___x_2860_);
lean_ctor_set(v___x_2862_, 1, v___x_2861_);
lean_inc(v___y_2855_);
v___x_2863_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2863_, 0, v___y_2855_);
lean_ctor_set(v___x_2863_, 1, v___x_2862_);
v___x_2864_ = 0;
v___x_2865_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2865_, 0, v___x_2863_);
lean_ctor_set_uint8(v___x_2865_, sizeof(void*)*1, v___x_2864_);
v___x_2866_ = l_Repr_addAppParen(v___x_2865_, v_prec_2629_);
return v___x_2866_;
}
}
default: 
{
lean_object* v_a_2870_; lean_object* v_b_2871_; lean_object* v___x_2872_; lean_object* v___y_2874_; uint8_t v___x_2886_; 
v_a_2870_ = lean_ctor_get(v_x_2628_, 1);
lean_inc(v_a_2870_);
v_b_2871_ = lean_ctor_get(v_x_2628_, 2);
lean_inc(v_b_2871_);
lean_dec_ref_known(v_x_2628_, 3);
v___x_2872_ = lean_unsigned_to_nat(1024u);
v___x_2886_ = lean_nat_dec_le(v___x_2872_, v_prec_2629_);
if (v___x_2886_ == 0)
{
lean_object* v___x_2887_; 
v___x_2887_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__2, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__2_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__2);
v___y_2874_ = v___x_2887_;
goto v___jp_2873_;
}
else
{
lean_object* v___x_2888_; 
v___x_2888_ = lean_obj_once(&l_Lean_Fmt_instReprDoc_repr___redArg___closed__3, &l_Lean_Fmt_instReprDoc_repr___redArg___closed__3_once, _init_l_Lean_Fmt_instReprDoc_repr___redArg___closed__3);
v___y_2874_ = v___x_2888_;
goto v___jp_2873_;
}
v___jp_2873_:
{
lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; uint8_t v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; 
v___x_2875_ = lean_box(1);
v___x_2876_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__50));
lean_inc_ref(v_inst_2627_);
v___x_2877_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_a_2870_, v___x_2872_);
v___x_2878_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2876_);
lean_ctor_set(v___x_2878_, 1, v___x_2877_);
v___x_2879_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2879_, 0, v___x_2878_);
lean_ctor_set(v___x_2879_, 1, v___x_2875_);
v___x_2880_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2627_, v_b_2871_, v___x_2872_);
v___x_2881_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2881_, 0, v___x_2879_);
lean_ctor_set(v___x_2881_, 1, v___x_2880_);
lean_inc(v___y_2874_);
v___x_2882_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2882_, 0, v___y_2874_);
lean_ctor_set(v___x_2882_, 1, v___x_2881_);
v___x_2883_ = 0;
v___x_2884_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2884_, 0, v___x_2882_);
lean_ctor_set_uint8(v___x_2884_, sizeof(void*)*1, v___x_2883_);
v___x_2885_ = l_Repr_addAppParen(v___x_2884_, v_prec_2629_);
return v___x_2885_;
}
}
}
v___jp_2630_:
{
lean_object* v___x_2632_; lean_object* v___x_2633_; uint8_t v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; 
v___x_2632_ = ((lean_object*)(l_Lean_Fmt_instReprDoc_repr___redArg___closed__1));
lean_inc(v___y_2631_);
v___x_2633_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2633_, 0, v___y_2631_);
lean_ctor_set(v___x_2633_, 1, v___x_2632_);
v___x_2634_ = 0;
v___x_2635_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2635_, 0, v___x_2633_);
lean_ctor_set_uint8(v___x_2635_, sizeof(void*)*1, v___x_2634_);
v___x_2636_ = l_Repr_addAppParen(v___x_2635_, v_prec_2629_);
return v___x_2636_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___redArg___boxed(lean_object* v_inst_2889_, lean_object* v_x_2890_, lean_object* v_prec_2891_){
_start:
{
lean_object* v_res_2892_; 
v_res_2892_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2889_, v_x_2890_, v_prec_2891_);
lean_dec(v_prec_2891_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr(lean_object* v_00_u03c4_2893_, lean_object* v_inst_2894_, lean_object* v_x_2895_, lean_object* v_prec_2896_){
_start:
{
lean_object* v___x_2897_; 
v___x_2897_ = l_Lean_Fmt_instReprDoc_repr___redArg(v_inst_2894_, v_x_2895_, v_prec_2896_);
return v___x_2897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc_repr___boxed(lean_object* v_00_u03c4_2898_, lean_object* v_inst_2899_, lean_object* v_x_2900_, lean_object* v_prec_2901_){
_start:
{
lean_object* v_res_2902_; 
v_res_2902_ = l_Lean_Fmt_instReprDoc_repr(v_00_u03c4_2898_, v_inst_2899_, v_x_2900_, v_prec_2901_);
lean_dec(v_prec_2901_);
return v_res_2902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc___redArg(lean_object* v_inst_2903_){
_start:
{
lean_object* v___x_2904_; 
v___x_2904_ = lean_alloc_closure((void*)(l_Lean_Fmt_instReprDoc_repr___boxed), 4, 2);
lean_closure_set(v___x_2904_, 0, lean_box(0));
lean_closure_set(v___x_2904_, 1, v_inst_2903_);
return v___x_2904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instReprDoc(lean_object* v_00_u03c4_2905_, lean_object* v_inst_2906_){
_start:
{
lean_object* v___x_2907_; 
v___x_2907_ = lean_alloc_closure((void*)(l_Lean_Fmt_instReprDoc_repr___boxed), 4, 2);
lean_closure_set(v___x_2907_, 0, lean_box(0));
lean_closure_set(v___x_2907_, 1, v_inst_2906_);
return v___x_2907_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isFailure___redArg(lean_object* v_d_2908_, uint8_t v_fullness_2909_){
_start:
{
uint16_t v___x_2910_; uint16_t v___x_2911_; uint16_t v___x_2912_; uint16_t v___x_2913_; uint16_t v___x_2914_; uint16_t v___x_2915_; uint8_t v___x_2916_; 
v___x_2910_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2908_);
v___x_2911_ = lean_uint8_to_uint16(v_fullness_2909_);
v___x_2912_ = lean_uint16_shift_right(v___x_2910_, v___x_2911_);
v___x_2913_ = 1;
v___x_2914_ = lean_uint16_land(v___x_2912_, v___x_2913_);
v___x_2915_ = 0;
v___x_2916_ = lean_uint16_dec_eq(v___x_2914_, v___x_2915_);
if (v___x_2916_ == 0)
{
uint8_t v___x_2917_; 
v___x_2917_ = 1;
return v___x_2917_;
}
else
{
uint8_t v___x_2918_; 
v___x_2918_ = 0;
return v___x_2918_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isFailure___redArg___boxed(lean_object* v_d_2919_, lean_object* v_fullness_2920_){
_start:
{
uint8_t v_fullness_boxed_2921_; uint8_t v_res_2922_; lean_object* v_r_2923_; 
v_fullness_boxed_2921_ = lean_unbox(v_fullness_2920_);
v_res_2922_ = l_Lean_Fmt_Doc_isFailure___redArg(v_d_2919_, v_fullness_boxed_2921_);
lean_dec(v_d_2919_);
v_r_2923_ = lean_box(v_res_2922_);
return v_r_2923_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isFailure(lean_object* v_00_u03c4_2924_, lean_object* v_d_2925_, uint8_t v_fullness_2926_){
_start:
{
uint8_t v___x_2927_; 
v___x_2927_ = l_Lean_Fmt_Doc_isFailure___redArg(v_d_2925_, v_fullness_2926_);
return v___x_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isFailure___boxed(lean_object* v_00_u03c4_2928_, lean_object* v_d_2929_, lean_object* v_fullness_2930_){
_start:
{
uint8_t v_fullness_boxed_2931_; uint8_t v_res_2932_; lean_object* v_r_2933_; 
v_fullness_boxed_2931_ = lean_unbox(v_fullness_2930_);
v_res_2932_ = l_Lean_Fmt_Doc_isFailure(v_00_u03c4_2928_, v_d_2929_, v_fullness_boxed_2931_);
lean_dec(v_d_2929_);
v_r_2933_ = lean_box(v_res_2932_);
return v_r_2933_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_neverFails___redArg(lean_object* v_d_2934_, uint8_t v_fullness_2935_){
_start:
{
uint16_t v___x_2936_; uint16_t v___x_2937_; uint16_t v___x_2938_; uint16_t v___x_2939_; uint16_t v___x_2940_; uint16_t v___x_2941_; uint8_t v___x_2942_; 
v___x_2936_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2934_);
v___x_2937_ = lean_uint8_to_uint16(v_fullness_2935_);
v___x_2938_ = lean_uint16_shift_right(v___x_2936_, v___x_2937_);
v___x_2939_ = 1;
v___x_2940_ = lean_uint16_land(v___x_2938_, v___x_2939_);
v___x_2941_ = 0;
v___x_2942_ = lean_uint16_dec_eq(v___x_2940_, v___x_2941_);
if (v___x_2942_ == 0)
{
uint8_t v___x_2943_; 
v___x_2943_ = 1;
return v___x_2943_;
}
else
{
uint8_t v___x_2944_; 
v___x_2944_ = 0;
return v___x_2944_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFails___redArg___boxed(lean_object* v_d_2945_, lean_object* v_fullness_2946_){
_start:
{
uint8_t v_fullness_boxed_2947_; uint8_t v_res_2948_; lean_object* v_r_2949_; 
v_fullness_boxed_2947_ = lean_unbox(v_fullness_2946_);
v_res_2948_ = l_Lean_Fmt_Doc_neverFails___redArg(v_d_2945_, v_fullness_boxed_2947_);
lean_dec(v_d_2945_);
v_r_2949_ = lean_box(v_res_2948_);
return v_r_2949_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_neverFails(lean_object* v_00_u03c4_2950_, lean_object* v_d_2951_, uint8_t v_fullness_2952_){
_start:
{
uint8_t v___x_2953_; 
v___x_2953_ = l_Lean_Fmt_Doc_neverFails___redArg(v_d_2951_, v_fullness_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_neverFails___boxed(lean_object* v_00_u03c4_2954_, lean_object* v_d_2955_, lean_object* v_fullness_2956_){
_start:
{
uint8_t v_fullness_boxed_2957_; uint8_t v_res_2958_; lean_object* v_r_2959_; 
v_fullness_boxed_2957_ = lean_unbox(v_fullness_2956_);
v_res_2958_ = l_Lean_Fmt_Doc_neverFails(v_00_u03c4_2954_, v_d_2955_, v_fullness_boxed_2957_);
lean_dec(v_d_2955_);
v_r_2959_ = lean_box(v_res_2958_);
return v_r_2959_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(lean_object* v_d_2960_, uint8_t v_fullness_2961_){
_start:
{
uint16_t v___x_2962_; uint16_t v___x_2963_; uint16_t v___x_2964_; uint16_t v___x_2965_; uint16_t v___x_2966_; uint16_t v___x_2967_; uint16_t v___x_2968_; uint16_t v___x_2969_; uint8_t v___x_2970_; 
v___x_2962_ = l_Lean_Fmt_Doc_failureSet___override___redArg(v_d_2960_);
v___x_2963_ = l_Lean_Fmt_Doc_neverFailsSet___override___redArg(v_d_2960_);
v___x_2964_ = lean_uint16_lor(v___x_2962_, v___x_2963_);
v___x_2965_ = lean_uint8_to_uint16(v_fullness_2961_);
v___x_2966_ = lean_uint16_shift_right(v___x_2964_, v___x_2965_);
v___x_2967_ = 1;
v___x_2968_ = lean_uint16_land(v___x_2966_, v___x_2967_);
v___x_2969_ = 0;
v___x_2970_ = lean_uint16_dec_eq(v___x_2968_, v___x_2969_);
return v___x_2970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hasContextDependentFailure___redArg___boxed(lean_object* v_d_2971_, lean_object* v_fullness_2972_){
_start:
{
uint8_t v_fullness_boxed_2973_; uint8_t v_res_2974_; lean_object* v_r_2975_; 
v_fullness_boxed_2973_ = lean_unbox(v_fullness_2972_);
v_res_2974_ = l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(v_d_2971_, v_fullness_boxed_2973_);
lean_dec(v_d_2971_);
v_r_2975_ = lean_box(v_res_2974_);
return v_r_2975_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_hasContextDependentFailure(lean_object* v_00_u03c4_2976_, lean_object* v_d_2977_, uint8_t v_fullness_2978_){
_start:
{
uint8_t v___x_2979_; 
v___x_2979_ = l_Lean_Fmt_Doc_hasContextDependentFailure___redArg(v_d_2977_, v_fullness_2978_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hasContextDependentFailure___boxed(lean_object* v_00_u03c4_2980_, lean_object* v_d_2981_, lean_object* v_fullness_2982_){
_start:
{
uint8_t v_fullness_boxed_2983_; uint8_t v_res_2984_; lean_object* v_r_2985_; 
v_fullness_boxed_2983_ = lean_unbox(v_fullness_2982_);
v_res_2984_ = l_Lean_Fmt_Doc_hasContextDependentFailure(v_00_u03c4_2980_, v_d_2981_, v_fullness_boxed_2983_);
lean_dec(v_d_2981_);
v_r_2985_ = lean_box(v_res_2984_);
return v_r_2985_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(lean_object* v_d_2986_){
_start:
{
uint8_t v___x_2987_; 
v___x_2987_ = l_Lean_Fmt_Doc_alwaysEmptiness___override___redArg(v_d_2986_);
if (v___x_2987_ == 0)
{
uint8_t v___x_2988_; 
v___x_2988_ = 1;
return v___x_2988_;
}
else
{
uint8_t v___x_2989_; 
v___x_2989_ = 0;
return v___x_2989_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysEmpty___redArg___boxed(lean_object* v_d_2990_){
_start:
{
uint8_t v_res_2991_; lean_object* v_r_2992_; 
v_res_2991_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d_2990_);
lean_dec(v_d_2990_);
v_r_2992_ = lean_box(v_res_2991_);
return v_r_2992_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty(lean_object* v_00_u03c4_2993_, lean_object* v_d_2994_){
_start:
{
uint8_t v___x_2995_; 
v___x_2995_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysEmpty___boxed(lean_object* v_00_u03c4_2996_, lean_object* v_d_2997_){
_start:
{
uint8_t v_res_2998_; lean_object* v_r_2999_; 
v_res_2998_ = l_Lean_Fmt_Doc_isAlwaysEmpty(v_00_u03c4_2996_, v_d_2997_);
lean_dec(v_d_2997_);
v_r_2999_ = lean_box(v_res_2998_);
return v_r_2999_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(lean_object* v_d_3000_){
_start:
{
uint8_t v___x_3001_; 
v___x_3001_ = l_Lean_Fmt_Doc_alwaysNonEmptiness___override___redArg(v_d_3000_);
if (v___x_3001_ == 0)
{
uint8_t v___x_3002_; 
v___x_3002_ = 1;
return v___x_3002_;
}
else
{
uint8_t v___x_3003_; 
v___x_3003_ = 0;
return v___x_3003_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg___boxed(lean_object* v_d_3004_){
_start:
{
uint8_t v_res_3005_; lean_object* v_r_3006_; 
v_res_3005_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(v_d_3004_);
lean_dec(v_d_3004_);
v_r_3006_ = lean_box(v_res_3005_);
return v_r_3006_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAlwaysNonEmpty(lean_object* v_00_u03c4_3007_, lean_object* v_d_3008_){
_start:
{
uint8_t v___x_3009_; 
v___x_3009_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty___redArg(v_d_3008_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAlwaysNonEmpty___boxed(lean_object* v_00_u03c4_3010_, lean_object* v_d_3011_){
_start:
{
uint8_t v_res_3012_; lean_object* v_r_3013_; 
v_res_3012_ = l_Lean_Fmt_Doc_isAlwaysNonEmpty(v_00_u03c4_3010_, v_d_3011_);
lean_dec(v_d_3011_);
v_r_3013_ = lean_box(v_res_3012_);
return v_r_3013_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isCompoundAtomic___redArg(lean_object* v_d_3014_){
_start:
{
uint8_t v___x_3015_; 
v___x_3015_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_3014_);
if (v___x_3015_ == 2)
{
uint8_t v___x_3016_; 
v___x_3016_ = 1;
return v___x_3016_;
}
else
{
if (v___x_3015_ == 0)
{
uint8_t v___x_3017_; 
v___x_3017_ = 1;
return v___x_3017_;
}
else
{
uint8_t v___x_3018_; 
v___x_3018_ = 0;
return v___x_3018_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isCompoundAtomic___redArg___boxed(lean_object* v_d_3019_){
_start:
{
uint8_t v_res_3020_; lean_object* v_r_3021_; 
v_res_3020_ = l_Lean_Fmt_Doc_isCompoundAtomic___redArg(v_d_3019_);
lean_dec(v_d_3019_);
v_r_3021_ = lean_box(v_res_3020_);
return v_r_3021_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isCompoundAtomic(lean_object* v_00_u03c4_3022_, lean_object* v_d_3023_){
_start:
{
uint8_t v___x_3024_; 
v___x_3024_ = l_Lean_Fmt_Doc_isCompoundAtomic___redArg(v_d_3023_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isCompoundAtomic___boxed(lean_object* v_00_u03c4_3025_, lean_object* v_d_3026_){
_start:
{
uint8_t v_res_3027_; lean_object* v_r_3028_; 
v_res_3027_ = l_Lean_Fmt_Doc_isCompoundAtomic(v_00_u03c4_3025_, v_d_3026_);
lean_dec(v_d_3026_);
v_r_3028_ = lean_box(v_res_3027_);
return v_r_3028_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAtomic___redArg(lean_object* v_d_3029_){
_start:
{
uint8_t v___x_3030_; 
v___x_3030_ = l_Lean_Fmt_Doc_atomicness___override___redArg(v_d_3029_);
if (v___x_3030_ == 0)
{
uint8_t v___x_3031_; 
v___x_3031_ = 1;
return v___x_3031_;
}
else
{
uint8_t v___x_3032_; 
v___x_3032_ = 0;
return v___x_3032_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAtomic___redArg___boxed(lean_object* v_d_3033_){
_start:
{
uint8_t v_res_3034_; lean_object* v_r_3035_; 
v_res_3034_ = l_Lean_Fmt_Doc_isAtomic___redArg(v_d_3033_);
lean_dec(v_d_3033_);
v_r_3035_ = lean_box(v_res_3034_);
return v_r_3035_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_isAtomic(lean_object* v_00_u03c4_3036_, lean_object* v_d_3037_){
_start:
{
uint8_t v___x_3038_; 
v___x_3038_ = l_Lean_Fmt_Doc_isAtomic___redArg(v_d_3037_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_isAtomic___boxed(lean_object* v_00_u03c4_3039_, lean_object* v_d_3040_){
_start:
{
uint8_t v_res_3041_; lean_object* v_r_3042_; 
v_res_3041_ = l_Lean_Fmt_Doc_isAtomic(v_00_u03c4_3039_, v_d_3040_);
lean_dec(v_d_3040_);
v_r_3042_ = lean_box(v_res_3041_);
return v_r_3042_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_empty___redArg___closed__1(void){
_start:
{
lean_object* v___x_3044_; lean_object* v___x_3045_; 
v___x_3044_ = ((lean_object*)(l_Lean_Fmt_Doc_empty___redArg___closed__0));
v___x_3045_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_3044_);
return v___x_3045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty___redArg(){
_start:
{
lean_object* v___x_3047_; 
v___x_3047_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty___redArg___boxed(lean_object* v___dummy_3048_){
_start:
{
lean_object* v_res_3049_; 
v_res_3049_ = l_Lean_Fmt_Doc_empty___redArg();
return v_res_3049_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_empty___closed__0(void){
_start:
{
lean_object* v___x_3050_; 
v___x_3050_ = l_Lean_Fmt_Doc_empty___redArg();
return v___x_3050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_empty(lean_object* v_00_u03c4_3051_){
_start:
{
lean_object* v___x_3052_; 
v___x_3052_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_3052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maybeFlattened___redArg(lean_object* v_d_3053_){
_start:
{
lean_object* v___x_3054_; lean_object* v___x_3055_; 
lean_inc(v_d_3053_);
v___x_3054_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_d_3053_);
v___x_3055_ = l_Lean_Fmt_Doc_either___override___redArg(v_d_3053_, v___x_3054_);
return v___x_3055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_maybeFlattened(lean_object* v_00_u03c4_3056_, lean_object* v_d_3057_){
_start:
{
lean_object* v___x_3058_; 
v___x_3058_ = l_Lean_Fmt_Doc_maybeFlattened___redArg(v_d_3057_);
return v___x_3058_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_nl___redArg___closed__1(void){
_start:
{
lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3060_ = ((lean_object*)(l_Lean_Fmt_Doc_nl___redArg___closed__0));
v___x_3061_ = l_Lean_Fmt_Doc_newline___override___redArg(v___x_3060_);
return v___x_3061_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl___redArg(){
_start:
{
lean_object* v___x_3063_; 
v___x_3063_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___redArg___closed__1, &l_Lean_Fmt_Doc_nl___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_nl___redArg___closed__1);
return v___x_3063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl___redArg___boxed(lean_object* v___dummy_3064_){
_start:
{
lean_object* v_res_3065_; 
v_res_3065_ = l_Lean_Fmt_Doc_nl___redArg();
return v_res_3065_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_nl___closed__0(void){
_start:
{
lean_object* v___x_3066_; 
v___x_3066_ = l_Lean_Fmt_Doc_nl___redArg();
return v___x_3066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nl(lean_object* v_00_u03c4_3067_){
_start:
{
lean_object* v___x_3068_; 
v___x_3068_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
return v___x_3068_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_break___redArg___closed__0(void){
_start:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; 
v___x_3069_ = ((lean_object*)(l_Lean_Fmt_Doc_empty___redArg___closed__0));
v___x_3070_ = l_Lean_Fmt_Doc_newline___override___redArg(v___x_3069_);
return v___x_3070_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break___redArg(){
_start:
{
lean_object* v___x_3072_; 
v___x_3072_ = lean_obj_once(&l_Lean_Fmt_Doc_break___redArg___closed__0, &l_Lean_Fmt_Doc_break___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_break___redArg___closed__0);
return v___x_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break___redArg___boxed(lean_object* v___dummy_3073_){
_start:
{
lean_object* v_res_3074_; 
v_res_3074_ = l_Lean_Fmt_Doc_break___redArg();
return v_res_3074_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_break___closed__0(void){
_start:
{
lean_object* v___x_3075_; 
v___x_3075_ = l_Lean_Fmt_Doc_break___redArg();
return v___x_3075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_break(lean_object* v_00_u03c4_3076_){
_start:
{
lean_object* v___x_3077_; 
v___x_3077_ = lean_obj_once(&l_Lean_Fmt_Doc_break___closed__0, &l_Lean_Fmt_Doc_break___closed__0_once, _init_l_Lean_Fmt_Doc_break___closed__0);
return v___x_3077_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_hardNl___redArg___closed__0(void){
_start:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; 
v___x_3078_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v___x_3079_ = l_Lean_Fmt_Doc_unflattenable___override___redArg(v___x_3078_);
return v___x_3079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl___redArg(){
_start:
{
lean_object* v___x_3081_; 
v___x_3081_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___redArg___closed__0, &l_Lean_Fmt_Doc_hardNl___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___redArg___closed__0);
return v___x_3081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl___redArg___boxed(lean_object* v___dummy_3082_){
_start:
{
lean_object* v_res_3083_; 
v_res_3083_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v_res_3083_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_hardNl___closed__0(void){
_start:
{
lean_object* v___x_3084_; 
v___x_3084_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_3084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNl(lean_object* v_00_u03c4_3085_){
_start:
{
lean_object* v___x_3086_; 
v___x_3086_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
return v___x_3086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nested___redArg(lean_object* v_d_3087_){
_start:
{
lean_object* v___x_3088_; uint8_t v___x_3089_; lean_object* v___x_3090_; 
v___x_3088_ = lean_unsigned_to_nat(2u);
v___x_3089_ = 0;
v___x_3090_ = l_Lean_Fmt_Doc_indented___override___redArg(v___x_3088_, v___x_3089_, v_d_3087_);
return v___x_3090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_nested(lean_object* v_00_u03c4_3091_, lean_object* v_d_3092_){
_start:
{
lean_object* v___x_3093_; 
v___x_3093_ = l_Lean_Fmt_Doc_nested___redArg(v_d_3092_);
return v___x_3093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNested___redArg(lean_object* v_d_3094_){
_start:
{
lean_object* v___x_3095_; uint8_t v___x_3096_; lean_object* v___x_3097_; 
v___x_3095_ = lean_unsigned_to_nat(2u);
v___x_3096_ = 1;
v___x_3097_ = l_Lean_Fmt_Doc_indented___override___redArg(v___x_3095_, v___x_3096_, v_d_3094_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_hardNested(lean_object* v_00_u03c4_3098_, lean_object* v_d_3099_){
_start:
{
lean_object* v___x_3100_; 
v___x_3100_ = l_Lean_Fmt_Doc_hardNested___redArg(v_d_3099_);
return v___x_3100_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(lean_object* v_a_3101_, lean_object* v_b_3102_){
_start:
{
lean_object* v_array_3103_; lean_object* v_start_3104_; lean_object* v_stop_3105_; lean_object* v___x_3107_; uint8_t v_isShared_3108_; uint8_t v_isSharedCheck_3118_; 
v_array_3103_ = lean_ctor_get(v_a_3101_, 0);
v_start_3104_ = lean_ctor_get(v_a_3101_, 1);
v_stop_3105_ = lean_ctor_get(v_a_3101_, 2);
v_isSharedCheck_3118_ = !lean_is_exclusive(v_a_3101_);
if (v_isSharedCheck_3118_ == 0)
{
v___x_3107_ = v_a_3101_;
v_isShared_3108_ = v_isSharedCheck_3118_;
goto v_resetjp_3106_;
}
else
{
lean_inc(v_stop_3105_);
lean_inc(v_start_3104_);
lean_inc(v_array_3103_);
lean_dec(v_a_3101_);
v___x_3107_ = lean_box(0);
v_isShared_3108_ = v_isSharedCheck_3118_;
goto v_resetjp_3106_;
}
v_resetjp_3106_:
{
uint8_t v___x_3109_; 
v___x_3109_ = lean_nat_dec_lt(v_start_3104_, v_stop_3105_);
if (v___x_3109_ == 0)
{
lean_del_object(v___x_3107_);
lean_dec(v_stop_3105_);
lean_dec(v_start_3104_);
lean_dec_ref(v_array_3103_);
return v_b_3102_;
}
else
{
lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3113_; 
v___x_3110_ = lean_unsigned_to_nat(1u);
v___x_3111_ = lean_nat_add(v_start_3104_, v___x_3110_);
lean_inc_ref(v_array_3103_);
if (v_isShared_3108_ == 0)
{
lean_ctor_set(v___x_3107_, 1, v___x_3111_);
v___x_3113_ = v___x_3107_;
goto v_reusejp_3112_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v_array_3103_);
lean_ctor_set(v_reuseFailAlloc_3117_, 1, v___x_3111_);
lean_ctor_set(v_reuseFailAlloc_3117_, 2, v_stop_3105_);
v___x_3113_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3112_;
}
v_reusejp_3112_:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; 
v___x_3114_ = lean_array_fget(v_array_3103_, v_start_3104_);
lean_dec(v_start_3104_);
lean_dec_ref(v_array_3103_);
v___x_3115_ = l_Lean_Fmt_Doc_either___override___redArg(v_b_3102_, v___x_3114_);
v_a_3101_ = v___x_3113_;
v_b_3102_ = v___x_3115_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_oneOf___redArg(lean_object* v_ds_3119_){
_start:
{
lean_object* v___x_3120_; lean_object* v___x_3121_; uint8_t v___x_3122_; 
v___x_3120_ = lean_unsigned_to_nat(0u);
v___x_3121_ = lean_array_get_size(v_ds_3119_);
v___x_3122_ = lean_nat_dec_lt(v___x_3120_, v___x_3121_);
if (v___x_3122_ == 0)
{
lean_object* v___x_3123_; 
lean_dec_ref(v_ds_3119_);
v___x_3123_ = lean_box(0);
return v___x_3123_;
}
else
{
lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
v___x_3124_ = lean_array_fget(v_ds_3119_, v___x_3120_);
v___x_3125_ = lean_unsigned_to_nat(1u);
v___x_3126_ = l_Array_toSubarray___redArg(v_ds_3119_, v___x_3125_, v___x_3121_);
v___x_3127_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(v___x_3126_, v___x_3124_);
return v___x_3127_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_oneOf(lean_object* v_00_u03c4_3128_, lean_object* v_ds_3129_){
_start:
{
lean_object* v___x_3130_; 
v___x_3130_ = l_Lean_Fmt_Doc_oneOf___redArg(v_ds_3129_);
return v___x_3130_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0(lean_object* v_00_u03c4_3131_, lean_object* v_inst_3132_, lean_object* v_R_3133_, lean_object* v_a_3134_, lean_object* v_b_3135_, lean_object* v_c_3136_){
_start:
{
lean_object* v___x_3137_; 
v___x_3137_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_oneOf_spec__0___redArg(v_a_3134_, v_b_3135_);
return v___x_3137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg___lam__0(lean_object* v_d1_3138_, lean_object* v_d2_3139_){
_start:
{
uint8_t v___x_3140_; 
v___x_3140_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d1_3138_);
if (v___x_3140_ == 0)
{
uint8_t v___x_3141_; 
v___x_3141_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_d2_3139_);
if (v___x_3141_ == 0)
{
lean_object* v___x_3142_; 
v___x_3142_ = l_Lean_Fmt_Doc_append___override___redArg(v_d1_3138_, v_d2_3139_);
return v___x_3142_;
}
else
{
lean_dec(v_d2_3139_);
return v_d1_3138_;
}
}
else
{
lean_dec(v_d1_3138_);
return v_d2_3139_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg(){
_start:
{
lean_object* v___f_3145_; 
v___f_3145_ = ((lean_object*)(l_Lean_Fmt_instAppendDoc___redArg___closed__0));
return v___f_3145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc___redArg___boxed(lean_object* v___dummy_3146_){
_start:
{
lean_object* v_res_3147_; 
v_res_3147_ = l_Lean_Fmt_instAppendDoc___redArg();
return v_res_3147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instAppendDoc(lean_object* v_00_u03c4_3148_){
_start:
{
lean_object* v___f_3149_; 
v___f_3149_ = ((lean_object*)(l_Lean_Fmt_instAppendDoc___redArg___closed__0));
return v___f_3149_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(lean_object* v_a_3150_, lean_object* v_b_3151_){
_start:
{
lean_object* v_array_3152_; lean_object* v_start_3153_; lean_object* v_stop_3154_; lean_object* v___x_3156_; uint8_t v_isShared_3157_; uint8_t v_isSharedCheck_3171_; 
v_array_3152_ = lean_ctor_get(v_a_3150_, 0);
v_start_3153_ = lean_ctor_get(v_a_3150_, 1);
v_stop_3154_ = lean_ctor_get(v_a_3150_, 2);
v_isSharedCheck_3171_ = !lean_is_exclusive(v_a_3150_);
if (v_isSharedCheck_3171_ == 0)
{
v___x_3156_ = v_a_3150_;
v_isShared_3157_ = v_isSharedCheck_3171_;
goto v_resetjp_3155_;
}
else
{
lean_inc(v_stop_3154_);
lean_inc(v_start_3153_);
lean_inc(v_array_3152_);
lean_dec(v_a_3150_);
v___x_3156_ = lean_box(0);
v_isShared_3157_ = v_isSharedCheck_3171_;
goto v_resetjp_3155_;
}
v_resetjp_3155_:
{
uint8_t v___x_3158_; 
v___x_3158_ = lean_nat_dec_lt(v_start_3153_, v_stop_3154_);
if (v___x_3158_ == 0)
{
lean_del_object(v___x_3156_);
lean_dec(v_stop_3154_);
lean_dec(v_start_3153_);
lean_dec_ref(v_array_3152_);
return v_b_3151_;
}
else
{
lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3162_; 
v___x_3159_ = lean_unsigned_to_nat(1u);
v___x_3160_ = lean_nat_add(v_start_3153_, v___x_3159_);
lean_inc_ref(v_array_3152_);
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 1, v___x_3160_);
v___x_3162_ = v___x_3156_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3170_; 
v_reuseFailAlloc_3170_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3170_, 0, v_array_3152_);
lean_ctor_set(v_reuseFailAlloc_3170_, 1, v___x_3160_);
lean_ctor_set(v_reuseFailAlloc_3170_, 2, v_stop_3154_);
v___x_3162_ = v_reuseFailAlloc_3170_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
lean_object* v___x_3163_; uint8_t v___x_3164_; 
v___x_3163_ = lean_array_fget(v_array_3152_, v_start_3153_);
lean_dec(v_start_3153_);
lean_dec_ref(v_array_3152_);
v___x_3164_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_b_3151_);
if (v___x_3164_ == 0)
{
uint8_t v___x_3165_; 
v___x_3165_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___x_3163_);
if (v___x_3165_ == 0)
{
lean_object* v___x_3166_; 
v___x_3166_ = l_Lean_Fmt_Doc_append___override___redArg(v_b_3151_, v___x_3163_);
v_a_3150_ = v___x_3162_;
v_b_3151_ = v___x_3166_;
goto _start;
}
else
{
lean_dec(v___x_3163_);
v_a_3150_ = v___x_3162_;
goto _start;
}
}
else
{
lean_dec(v_b_3151_);
v_a_3150_ = v___x_3162_;
v_b_3151_ = v___x_3163_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_join___redArg(lean_object* v_ds_3172_){
_start:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; uint8_t v___x_3175_; 
v___x_3173_ = lean_unsigned_to_nat(0u);
v___x_3174_ = lean_array_get_size(v_ds_3172_);
v___x_3175_ = lean_nat_dec_lt(v___x_3173_, v___x_3174_);
if (v___x_3175_ == 0)
{
lean_object* v___x_3176_; 
lean_dec_ref(v_ds_3172_);
v___x_3176_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_3176_;
}
else
{
lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; 
v___x_3177_ = lean_array_fget(v_ds_3172_, v___x_3173_);
v___x_3178_ = lean_unsigned_to_nat(1u);
v___x_3179_ = l_Array_toSubarray___redArg(v_ds_3172_, v___x_3178_, v___x_3174_);
v___x_3180_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(v___x_3179_, v___x_3177_);
return v___x_3180_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_join(lean_object* v_00_u03c4_3181_, lean_object* v_ds_3182_){
_start:
{
lean_object* v___x_3183_; 
v___x_3183_ = l_Lean_Fmt_Doc_join___redArg(v_ds_3182_);
return v___x_3183_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0(lean_object* v_00_u03c4_3184_, lean_object* v_inst_3185_, lean_object* v_R_3186_, lean_object* v_a_3187_, lean_object* v_b_3188_, lean_object* v_c_3189_){
_start:
{
lean_object* v___x_3190_; 
v___x_3190_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_join_spec__0___redArg(v_a_3187_, v_b_3188_);
return v___x_3190_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(lean_object* v_sep_3191_, lean_object* v_a_3192_, lean_object* v_b_3193_){
_start:
{
lean_object* v_array_3194_; lean_object* v_start_3195_; lean_object* v_stop_3196_; lean_object* v___x_3198_; uint8_t v_isShared_3199_; uint8_t v_isSharedCheck_3218_; 
v_array_3194_ = lean_ctor_get(v_a_3192_, 0);
v_start_3195_ = lean_ctor_get(v_a_3192_, 1);
v_stop_3196_ = lean_ctor_get(v_a_3192_, 2);
v_isSharedCheck_3218_ = !lean_is_exclusive(v_a_3192_);
if (v_isSharedCheck_3218_ == 0)
{
v___x_3198_ = v_a_3192_;
v_isShared_3199_ = v_isSharedCheck_3218_;
goto v_resetjp_3197_;
}
else
{
lean_inc(v_stop_3196_);
lean_inc(v_start_3195_);
lean_inc(v_array_3194_);
lean_dec(v_a_3192_);
v___x_3198_ = lean_box(0);
v_isShared_3199_ = v_isSharedCheck_3218_;
goto v_resetjp_3197_;
}
v_resetjp_3197_:
{
uint8_t v___x_3200_; 
v___x_3200_ = lean_nat_dec_lt(v_start_3195_, v_stop_3196_);
if (v___x_3200_ == 0)
{
lean_del_object(v___x_3198_);
lean_dec(v_stop_3196_);
lean_dec(v_start_3195_);
lean_dec_ref(v_array_3194_);
lean_dec(v_sep_3191_);
return v_b_3193_;
}
else
{
lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3204_; 
v___x_3201_ = lean_unsigned_to_nat(1u);
v___x_3202_ = lean_nat_add(v_start_3195_, v___x_3201_);
lean_inc_ref(v_array_3194_);
if (v_isShared_3199_ == 0)
{
lean_ctor_set(v___x_3198_, 1, v___x_3202_);
v___x_3204_ = v___x_3198_;
goto v_reusejp_3203_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v_array_3194_);
lean_ctor_set(v_reuseFailAlloc_3217_, 1, v___x_3202_);
lean_ctor_set(v_reuseFailAlloc_3217_, 2, v_stop_3196_);
v___x_3204_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3203_;
}
v_reusejp_3203_:
{
lean_object* v___x_3205_; lean_object* v___y_3207_; uint8_t v___x_3214_; 
v___x_3205_ = lean_array_fget(v_array_3194_, v_start_3195_);
lean_dec(v_start_3195_);
lean_dec_ref(v_array_3194_);
v___x_3214_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_b_3193_);
if (v___x_3214_ == 0)
{
uint8_t v___x_3215_; 
v___x_3215_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_sep_3191_);
if (v___x_3215_ == 0)
{
lean_object* v___x_3216_; 
lean_inc(v_sep_3191_);
v___x_3216_ = l_Lean_Fmt_Doc_append___override___redArg(v_b_3193_, v_sep_3191_);
v___y_3207_ = v___x_3216_;
goto v___jp_3206_;
}
else
{
v___y_3207_ = v_b_3193_;
goto v___jp_3206_;
}
}
else
{
lean_dec(v_b_3193_);
lean_inc(v_sep_3191_);
v___y_3207_ = v_sep_3191_;
goto v___jp_3206_;
}
v___jp_3206_:
{
uint8_t v___x_3208_; 
v___x_3208_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___y_3207_);
if (v___x_3208_ == 0)
{
uint8_t v___x_3209_; 
v___x_3209_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v___x_3205_);
if (v___x_3209_ == 0)
{
lean_object* v___x_3210_; 
v___x_3210_ = l_Lean_Fmt_Doc_append___override___redArg(v___y_3207_, v___x_3205_);
v_a_3192_ = v___x_3204_;
v_b_3193_ = v___x_3210_;
goto _start;
}
else
{
lean_dec(v___x_3205_);
v_a_3192_ = v___x_3204_;
v_b_3193_ = v___y_3207_;
goto _start;
}
}
else
{
lean_dec(v___y_3207_);
v_a_3192_ = v___x_3204_;
v_b_3193_ = v___x_3205_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_joinUsing___redArg(lean_object* v_sep_3219_, lean_object* v_ds_3220_){
_start:
{
lean_object* v___x_3221_; lean_object* v___x_3222_; uint8_t v___x_3223_; 
v___x_3221_ = lean_unsigned_to_nat(0u);
v___x_3222_ = lean_array_get_size(v_ds_3220_);
v___x_3223_ = lean_nat_dec_lt(v___x_3221_, v___x_3222_);
if (v___x_3223_ == 0)
{
lean_object* v___x_3224_; 
lean_dec_ref(v_ds_3220_);
lean_dec(v_sep_3219_);
v___x_3224_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___redArg___closed__1, &l_Lean_Fmt_Doc_empty___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_empty___redArg___closed__1);
return v___x_3224_;
}
else
{
lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; 
v___x_3225_ = lean_array_fget(v_ds_3220_, v___x_3221_);
v___x_3226_ = lean_unsigned_to_nat(1u);
v___x_3227_ = l_Array_toSubarray___redArg(v_ds_3220_, v___x_3226_, v___x_3222_);
v___x_3228_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(v_sep_3219_, v___x_3227_, v___x_3225_);
return v___x_3228_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_joinUsing(lean_object* v_00_u03c4_3229_, lean_object* v_sep_3230_, lean_object* v_ds_3231_){
_start:
{
lean_object* v___x_3232_; 
v___x_3232_ = l_Lean_Fmt_Doc_joinUsing___redArg(v_sep_3230_, v_ds_3231_);
return v___x_3232_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0(lean_object* v_00_u03c4_3233_, lean_object* v_sep_3234_, lean_object* v_inst_3235_, lean_object* v_R_3236_, lean_object* v_a_3237_, lean_object* v_b_3238_, lean_object* v_c_3239_){
_start:
{
lean_object* v___x_3240_; 
v___x_3240_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_joinUsing_spec__0___redArg(v_sep_3234_, v_a_3237_, v_b_3238_);
return v___x_3240_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(lean_object* v_upperBound_3241_, lean_object* v_sep_3242_, lean_object* v_ds_3243_, lean_object* v_a_3244_, lean_object* v_b_3245_){
_start:
{
uint8_t v___x_3246_; 
v___x_3246_ = lean_nat_dec_lt(v_a_3244_, v_upperBound_3241_);
if (v___x_3246_ == 0)
{
lean_dec(v_a_3244_);
lean_dec_ref(v_sep_3242_);
return v_b_3245_;
}
else
{
lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v_flat_3250_; lean_object* v_broken_3251_; lean_object* v_fst_3252_; lean_object* v_snd_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3288_; 
v___x_3247_ = lean_unsigned_to_nat(1u);
v___x_3248_ = lean_nat_sub(v_a_3244_, v___x_3247_);
lean_inc_ref(v_sep_3242_);
v___x_3249_ = lean_apply_1(v_sep_3242_, v___x_3248_);
v_flat_3250_ = lean_ctor_get(v___x_3249_, 0);
lean_inc(v_flat_3250_);
v_broken_3251_ = lean_ctor_get(v___x_3249_, 1);
lean_inc(v_broken_3251_);
lean_dec_ref(v___x_3249_);
v_fst_3252_ = lean_ctor_get(v_b_3245_, 0);
v_snd_3253_ = lean_ctor_get(v_b_3245_, 1);
v_isSharedCheck_3288_ = !lean_is_exclusive(v_b_3245_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3255_ = v_b_3245_;
v_isShared_3256_ = v_isSharedCheck_3288_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_snd_3253_);
lean_inc(v_fst_3252_);
lean_dec(v_b_3245_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3288_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3284_; 
v___x_3257_ = lean_array_fget_borrowed(v_ds_3243_, v_a_3244_);
v___x_3258_ = lean_unsigned_to_nat(2u);
v___x_3259_ = lean_mk_empty_array_with_capacity(v___x_3258_);
lean_inc(v_fst_3252_);
lean_inc_ref(v___x_3259_);
v___x_3260_ = lean_array_push(v___x_3259_, v_fst_3252_);
v___x_3261_ = lean_array_push(v___x_3260_, v_snd_3253_);
v___x_3262_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3261_);
lean_inc_n(v___x_3257_, 2);
v___x_3263_ = l_Lean_Fmt_Doc_flattened___override___redArg(v___x_3257_);
v___x_3264_ = lean_unsigned_to_nat(3u);
v___x_3265_ = lean_mk_empty_array_with_capacity(v___x_3264_);
v___x_3266_ = lean_array_push(v___x_3265_, v_fst_3252_);
v___x_3267_ = lean_array_push(v___x_3266_, v_flat_3250_);
lean_inc(v___x_3263_);
v___x_3268_ = lean_array_push(v___x_3267_, v___x_3263_);
v___x_3269_ = l_Lean_Fmt_Doc_join___redArg(v___x_3268_);
v___x_3270_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
v___x_3271_ = lean_unsigned_to_nat(4u);
v___x_3272_ = lean_mk_empty_array_with_capacity(v___x_3271_);
v___x_3273_ = lean_array_push(v___x_3272_, v___x_3262_);
v___x_3274_ = lean_array_push(v___x_3273_, v_broken_3251_);
v___x_3275_ = lean_array_push(v___x_3274_, v___x_3270_);
lean_inc_ref(v___x_3275_);
v___x_3276_ = lean_array_push(v___x_3275_, v___x_3263_);
v___x_3277_ = l_Lean_Fmt_Doc_join___redArg(v___x_3276_);
v___x_3278_ = lean_array_push(v___x_3259_, v___x_3269_);
v___x_3279_ = lean_array_push(v___x_3278_, v___x_3277_);
v___x_3280_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3279_);
v___x_3281_ = lean_array_push(v___x_3275_, v___x_3257_);
v___x_3282_ = l_Lean_Fmt_Doc_join___redArg(v___x_3281_);
if (v_isShared_3256_ == 0)
{
lean_ctor_set(v___x_3255_, 1, v___x_3282_);
lean_ctor_set(v___x_3255_, 0, v___x_3280_);
v___x_3284_ = v___x_3255_;
goto v_reusejp_3283_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v___x_3280_);
lean_ctor_set(v_reuseFailAlloc_3287_, 1, v___x_3282_);
v___x_3284_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3283_;
}
v_reusejp_3283_:
{
lean_object* v___x_3285_; 
v___x_3285_ = lean_nat_add(v_a_3244_, v___x_3247_);
lean_dec(v_a_3244_);
v_a_3244_ = v___x_3285_;
v_b_3245_ = v___x_3284_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg___boxed(lean_object* v_upperBound_3289_, lean_object* v_sep_3290_, lean_object* v_ds_3291_, lean_object* v_a_3292_, lean_object* v_b_3293_){
_start:
{
lean_object* v_res_3294_; 
v_res_3294_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v_upperBound_3289_, v_sep_3290_, v_ds_3291_, v_a_3292_, v_b_3293_);
lean_dec_ref(v_ds_3291_);
lean_dec(v_upperBound_3289_);
return v_res_3294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___redArg(lean_object* v_ds_3295_, lean_object* v_sep_3296_){
_start:
{
lean_object* v___x_3297_; lean_object* v___x_3298_; uint8_t v___x_3299_; 
v___x_3297_ = lean_array_get_size(v_ds_3295_);
v___x_3298_ = lean_unsigned_to_nat(0u);
v___x_3299_ = lean_nat_dec_eq(v___x_3297_, v___x_3298_);
if (v___x_3299_ == 0)
{
lean_object* v___x_3300_; lean_object* v_lastNotFlattened_3301_; lean_object* v___x_3302_; uint8_t v___x_3303_; 
v___x_3300_ = lean_box(0);
v_lastNotFlattened_3301_ = lean_array_get_borrowed(v___x_3300_, v_ds_3295_, v___x_3298_);
v___x_3302_ = lean_unsigned_to_nat(1u);
v___x_3303_ = lean_nat_dec_eq(v___x_3297_, v___x_3302_);
if (v___x_3303_ == 0)
{
lean_object* v_lastFlattened_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v_fst_3307_; lean_object* v_snd_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; 
lean_inc_n(v_lastNotFlattened_3301_, 2);
v_lastFlattened_3304_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_lastNotFlattened_3301_);
v___x_3305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3305_, 0, v_lastFlattened_3304_);
lean_ctor_set(v___x_3305_, 1, v_lastNotFlattened_3301_);
v___x_3306_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v___x_3297_, v_sep_3296_, v_ds_3295_, v___x_3302_, v___x_3305_);
v_fst_3307_ = lean_ctor_get(v___x_3306_, 0);
lean_inc(v_fst_3307_);
v_snd_3308_ = lean_ctor_get(v___x_3306_, 1);
lean_inc(v_snd_3308_);
lean_dec_ref(v___x_3306_);
v___x_3309_ = lean_unsigned_to_nat(2u);
v___x_3310_ = lean_mk_empty_array_with_capacity(v___x_3309_);
v___x_3311_ = lean_array_push(v___x_3310_, v_fst_3307_);
v___x_3312_ = lean_array_push(v___x_3311_, v_snd_3308_);
v___x_3313_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3312_);
return v___x_3313_;
}
else
{
lean_dec_ref(v_sep_3296_);
lean_inc(v_lastNotFlattened_3301_);
return v_lastNotFlattened_3301_;
}
}
else
{
lean_object* v___x_3314_; 
lean_dec_ref(v_sep_3296_);
v___x_3314_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_3314_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___redArg___boxed(lean_object* v_ds_3315_, lean_object* v_sep_3316_){
_start:
{
lean_object* v_res_3317_; 
v_res_3317_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3315_, v_sep_3316_);
lean_dec_ref(v_ds_3315_);
return v_res_3317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith(lean_object* v_00_u03c4_3318_, lean_object* v_ds_3319_, lean_object* v_sep_3320_){
_start:
{
lean_object* v___x_3321_; 
v___x_3321_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3319_, v_sep_3320_);
return v___x_3321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWith___boxed(lean_object* v_00_u03c4_3322_, lean_object* v_ds_3323_, lean_object* v_sep_3324_){
_start:
{
lean_object* v_res_3325_; 
v_res_3325_ = l_Lean_Fmt_Doc_fillWith(v_00_u03c4_3322_, v_ds_3323_, v_sep_3324_);
lean_dec_ref(v_ds_3323_);
return v_res_3325_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0(lean_object* v_00_u03c4_3326_, lean_object* v_upperBound_3327_, lean_object* v_sep_3328_, lean_object* v_ds_3329_, lean_object* v_inst_3330_, lean_object* v_R_3331_, lean_object* v_a_3332_, lean_object* v_b_3333_, lean_object* v_c_3334_){
_start:
{
lean_object* v___x_3335_; 
v___x_3335_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___redArg(v_upperBound_3327_, v_sep_3328_, v_ds_3329_, v_a_3332_, v_b_3333_);
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0___boxed(lean_object* v_00_u03c4_3336_, lean_object* v_upperBound_3337_, lean_object* v_sep_3338_, lean_object* v_ds_3339_, lean_object* v_inst_3340_, lean_object* v_R_3341_, lean_object* v_a_3342_, lean_object* v_b_3343_, lean_object* v_c_3344_){
_start:
{
lean_object* v_res_3345_; 
v_res_3345_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_Doc_fillWith_spec__0(v_00_u03c4_3336_, v_upperBound_3337_, v_sep_3338_, v_ds_3339_, v_inst_3340_, v_R_3341_, v_a_3342_, v_b_3343_, v_c_3344_);
lean_dec_ref(v_ds_3339_);
lean_dec(v_upperBound_3337_);
return v_res_3345_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3346_; lean_object* v___x_3347_; 
v___x_3346_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3347_, 0, v___x_3346_);
lean_ctor_set(v___x_3347_, 1, v___x_3346_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0(lean_object* v_x_3348_){
_start:
{
lean_object* v___x_3349_; 
v___x_3349_ = lean_obj_once(&l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fill___redArg___lam__0___closed__0);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___lam__0___boxed(lean_object* v_x_3350_){
_start:
{
lean_object* v_res_3351_; 
v_res_3351_ = l_Lean_Fmt_Doc_fill___redArg___lam__0(v_x_3350_);
lean_dec(v_x_3350_);
return v_res_3351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg(lean_object* v_ds_3353_){
_start:
{
lean_object* v___f_3354_; lean_object* v___x_3355_; 
v___f_3354_ = ((lean_object*)(l_Lean_Fmt_Doc_fill___redArg___closed__0));
v___x_3355_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3353_, v___f_3354_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___redArg___boxed(lean_object* v_ds_3356_){
_start:
{
lean_object* v_res_3357_; 
v_res_3357_ = l_Lean_Fmt_Doc_fill___redArg(v_ds_3356_);
lean_dec_ref(v_ds_3356_);
return v_res_3357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill(lean_object* v_00_u03c4_3358_, lean_object* v_ds_3359_){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = l_Lean_Fmt_Doc_fill___redArg(v_ds_3359_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fill___boxed(lean_object* v_00_u03c4_3361_, lean_object* v_ds_3362_){
_start:
{
lean_object* v_res_3363_; 
v_res_3363_ = l_Lean_Fmt_Doc_fill(v_00_u03c4_3361_, v_ds_3362_);
lean_dec_ref(v_ds_3362_);
return v_res_3363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___lam__0(lean_object* v_sep_3364_, lean_object* v_x_3365_){
_start:
{
lean_object* v___x_3366_; 
lean_inc(v_sep_3364_);
v___x_3366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3366_, 0, v_sep_3364_);
lean_ctor_set(v___x_3366_, 1, v_sep_3364_);
return v___x_3366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___lam__0___boxed(lean_object* v_sep_3367_, lean_object* v_x_3368_){
_start:
{
lean_object* v_res_3369_; 
v_res_3369_ = l_Lean_Fmt_Doc_fillUsing___redArg___lam__0(v_sep_3367_, v_x_3368_);
lean_dec(v_x_3368_);
return v_res_3369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg(lean_object* v_sep_3370_, lean_object* v_ds_3371_){
_start:
{
lean_object* v___f_3372_; lean_object* v___x_3373_; 
v___f_3372_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillUsing___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3372_, 0, v_sep_3370_);
v___x_3373_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3371_, v___f_3372_);
return v___x_3373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___redArg___boxed(lean_object* v_sep_3374_, lean_object* v_ds_3375_){
_start:
{
lean_object* v_res_3376_; 
v_res_3376_ = l_Lean_Fmt_Doc_fillUsing___redArg(v_sep_3374_, v_ds_3375_);
lean_dec_ref(v_ds_3375_);
return v_res_3376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing(lean_object* v_00_u03c4_3377_, lean_object* v_sep_3378_, lean_object* v_ds_3379_){
_start:
{
lean_object* v___x_3380_; 
v___x_3380_ = l_Lean_Fmt_Doc_fillUsing___redArg(v_sep_3378_, v_ds_3379_);
return v___x_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsing___boxed(lean_object* v_00_u03c4_3381_, lean_object* v_sep_3382_, lean_object* v_ds_3383_){
_start:
{
lean_object* v_res_3384_; 
v_res_3384_ = l_Lean_Fmt_Doc_fillUsing(v_00_u03c4_3381_, v_sep_3382_, v_ds_3383_);
lean_dec_ref(v_ds_3383_);
return v_res_3384_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3385_; lean_object* v___x_3386_; 
v___x_3385_ = ((lean_object*)(l_Lean_Fmt_Doc_nl___redArg___closed__0));
v___x_3386_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_3385_);
return v___x_3386_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3387_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3388_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v___x_3389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3389_, 0, v___x_3388_);
lean_ctor_set(v___x_3389_, 1, v___x_3387_);
return v___x_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0(lean_object* v_x_3390_){
_start:
{
lean_object* v___x_3391_; 
v___x_3391_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__1);
return v___x_3391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___boxed(lean_object* v_x_3392_){
_start:
{
lean_object* v_res_3393_; 
v_res_3393_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0(v_x_3392_);
lean_dec(v_x_3392_);
return v_res_3393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg(lean_object* v_ds_3395_){
_start:
{
lean_object* v___f_3396_; lean_object* v___x_3397_; 
v___f_3396_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpace___redArg___closed__0));
v___x_3397_ = l_Lean_Fmt_Doc_fillWith___redArg(v_ds_3395_, v___f_3396_);
return v___x_3397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___redArg___boxed(lean_object* v_ds_3398_){
_start:
{
lean_object* v_res_3399_; 
v_res_3399_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_ds_3398_);
lean_dec_ref(v_ds_3398_);
return v_res_3399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace(lean_object* v_00_u03c4_3400_, lean_object* v_ds_3401_){
_start:
{
lean_object* v___x_3402_; 
v___x_3402_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_ds_3401_);
return v___x_3402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpace___boxed(lean_object* v_00_u03c4_3403_, lean_object* v_ds_3404_){
_start:
{
lean_object* v_res_3405_; 
v_res_3405_ = l_Lean_Fmt_Doc_fillUsingSpace(v_00_u03c4_3403_, v_ds_3404_);
lean_dec_ref(v_ds_3404_);
return v_res_3405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0(uint8_t v___x_3406_, lean_object* v___y_3407_, lean_object* v_sep_3408_, lean_object* v_boundarySep_3409_, lean_object* v_i_3410_){
_start:
{
lean_object* v___y_3412_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; uint8_t v___x_3419_; 
v___x_3415_ = lean_unsigned_to_nat(1u);
v___x_3416_ = lean_nat_add(v_i_3410_, v___x_3415_);
v___x_3417_ = lean_box(v___x_3406_);
v___x_3418_ = lean_array_get(v___x_3417_, v___y_3407_, v___x_3416_);
lean_dec(v___x_3416_);
lean_dec(v___x_3417_);
v___x_3419_ = lean_unbox(v___x_3418_);
lean_dec(v___x_3418_);
if (v___x_3419_ == 0)
{
lean_dec(v_boundarySep_3409_);
v___y_3412_ = v_sep_3408_;
goto v___jp_3411_;
}
else
{
lean_dec(v_sep_3408_);
v___y_3412_ = v_boundarySep_3409_;
goto v___jp_3411_;
}
v___jp_3411_:
{
lean_object* v___x_3413_; lean_object* v___x_3414_; 
v___x_3413_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3414_, 0, v___y_3412_);
lean_ctor_set(v___x_3414_, 1, v___x_3413_);
return v___x_3414_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0___boxed(lean_object* v___x_3420_, lean_object* v___y_3421_, lean_object* v_sep_3422_, lean_object* v_boundarySep_3423_, lean_object* v_i_3424_){
_start:
{
uint8_t v___x_550__boxed_3425_; lean_object* v_res_3426_; 
v___x_550__boxed_3425_ = lean_unbox(v___x_3420_);
v_res_3426_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0(v___x_550__boxed_3425_, v___y_3421_, v_sep_3422_, v_boundarySep_3423_, v_i_3424_);
lean_dec(v_i_3424_);
lean_dec_ref(v___y_3421_);
return v_res_3426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(size_t v_sz_3427_, size_t v_i_3428_, lean_object* v_bs_3429_){
_start:
{
uint8_t v___x_3430_; 
v___x_3430_ = lean_usize_dec_lt(v_i_3428_, v_sz_3427_);
if (v___x_3430_ == 0)
{
return v_bs_3429_;
}
else
{
lean_object* v___x_3431_; lean_object* v_bs_x27_3432_; lean_object* v___x_3433_; uint8_t v___x_3434_; size_t v___x_3435_; size_t v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; 
v___x_3431_ = lean_unsigned_to_nat(0u);
v_bs_x27_3432_ = lean_array_uset(v_bs_3429_, v_i_3428_, v___x_3431_);
v___x_3433_ = lean_usize_to_nat(v_i_3428_);
v___x_3434_ = lean_nat_dec_eq(v___x_3433_, v___x_3431_);
lean_dec(v___x_3433_);
v___x_3435_ = ((size_t)1ULL);
v___x_3436_ = lean_usize_add(v_i_3428_, v___x_3435_);
v___x_3437_ = lean_box(v___x_3434_);
v___x_3438_ = lean_array_uset(v_bs_x27_3432_, v_i_3428_, v___x_3437_);
v_i_3428_ = v___x_3436_;
v_bs_3429_ = v___x_3438_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg___boxed(lean_object* v_sz_3440_, lean_object* v_i_3441_, lean_object* v_bs_3442_){
_start:
{
size_t v_sz_boxed_3443_; size_t v_i_boxed_3444_; lean_object* v_res_3445_; 
v_sz_boxed_3443_ = lean_unbox_usize(v_sz_3440_);
lean_dec(v_sz_3440_);
v_i_boxed_3444_ = lean_unbox_usize(v_i_3441_);
lean_dec(v_i_3441_);
v_res_3445_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_boxed_3443_, v_i_boxed_3444_, v_bs_3442_);
return v_res_3445_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(lean_object* v_as_3446_, size_t v_i_3447_, size_t v_stop_3448_, lean_object* v_b_3449_){
_start:
{
uint8_t v___x_3450_; 
v___x_3450_ = lean_usize_dec_eq(v_i_3447_, v_stop_3448_);
if (v___x_3450_ == 0)
{
lean_object* v___x_3451_; size_t v_sz_3452_; size_t v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; size_t v___x_3456_; size_t v___x_3457_; 
v___x_3451_ = lean_array_uget_borrowed(v_as_3446_, v_i_3447_);
v_sz_3452_ = lean_array_size(v___x_3451_);
v___x_3453_ = ((size_t)0ULL);
lean_inc(v___x_3451_);
v___x_3454_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_3452_, v___x_3453_, v___x_3451_);
v___x_3455_ = l_Array_append___redArg(v_b_3449_, v___x_3454_);
lean_dec_ref(v___x_3454_);
v___x_3456_ = ((size_t)1ULL);
v___x_3457_ = lean_usize_add(v_i_3447_, v___x_3456_);
v_i_3447_ = v___x_3457_;
v_b_3449_ = v___x_3455_;
goto _start;
}
else
{
return v_b_3449_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg___boxed(lean_object* v_as_3459_, lean_object* v_i_3460_, lean_object* v_stop_3461_, lean_object* v_b_3462_){
_start:
{
size_t v_i_boxed_3463_; size_t v_stop_boxed_3464_; lean_object* v_res_3465_; 
v_i_boxed_3463_ = lean_unbox_usize(v_i_3460_);
lean_dec(v_i_3460_);
v_stop_boxed_3464_ = lean_unbox_usize(v_stop_3461_);
lean_dec(v_stop_3461_);
v_res_3465_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_as_3459_, v_i_boxed_3463_, v_stop_boxed_3464_, v_b_3462_);
lean_dec_ref(v_as_3459_);
return v_res_3465_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(lean_object* v_as_3466_, size_t v_i_3467_, size_t v_stop_3468_, lean_object* v_b_3469_){
_start:
{
uint8_t v___x_3470_; 
v___x_3470_ = lean_usize_dec_eq(v_i_3467_, v_stop_3468_);
if (v___x_3470_ == 0)
{
lean_object* v___x_3471_; lean_object* v___x_3472_; size_t v___x_3473_; size_t v___x_3474_; 
v___x_3471_ = lean_array_uget_borrowed(v_as_3466_, v_i_3467_);
v___x_3472_ = l_Array_append___redArg(v_b_3469_, v___x_3471_);
v___x_3473_ = ((size_t)1ULL);
v___x_3474_ = lean_usize_add(v_i_3467_, v___x_3473_);
v_i_3467_ = v___x_3474_;
v_b_3469_ = v___x_3472_;
goto _start;
}
else
{
return v_b_3469_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg___boxed(lean_object* v_as_3476_, lean_object* v_i_3477_, lean_object* v_stop_3478_, lean_object* v_b_3479_){
_start:
{
size_t v_i_boxed_3480_; size_t v_stop_boxed_3481_; lean_object* v_res_3482_; 
v_i_boxed_3480_ = lean_unbox_usize(v_i_3477_);
lean_dec(v_i_3477_);
v_stop_boxed_3481_ = lean_unbox_usize(v_stop_3478_);
lean_dec(v_stop_3478_);
v_res_3482_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_as_3476_, v_i_boxed_3480_, v_stop_boxed_3481_, v_b_3479_);
lean_dec_ref(v_as_3476_);
return v_res_3482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(lean_object* v_boundaryPenalty_3487_, lean_object* v_dss_3488_){
_start:
{
uint8_t v___x_3489_; lean_object* v___y_3491_; lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; uint8_t v___x_3508_; 
v___x_3489_ = 0;
v___x_3505_ = lean_unsigned_to_nat(0u);
v___x_3506_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__1));
v___x_3507_ = lean_array_get_size(v_dss_3488_);
v___x_3508_ = lean_nat_dec_lt(v___x_3505_, v___x_3507_);
if (v___x_3508_ == 0)
{
v___y_3491_ = v___x_3506_;
goto v___jp_3490_;
}
else
{
size_t v___x_3509_; size_t v___x_3510_; lean_object* v___x_3511_; 
v___x_3509_ = ((size_t)0ULL);
v___x_3510_ = lean_usize_of_nat(v___x_3507_);
v___x_3511_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_dss_3488_, v___x_3509_, v___x_3510_, v___x_3506_);
v___y_3491_ = v___x_3511_;
goto v___jp_3490_;
}
v___jp_3490_:
{
lean_object* v_sep_3492_; lean_object* v_boundarySep_3493_; lean_object* v___x_3494_; lean_object* v___f_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; uint8_t v___x_3499_; 
v_sep_3492_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v_boundarySep_3493_ = l_Lean_Fmt_Doc_costing___override___redArg(v_boundaryPenalty_3487_, v_sep_3492_);
v___x_3494_ = lean_box(v___x_3489_);
v___f_3495_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3495_, 0, v___x_3494_);
lean_closure_set(v___f_3495_, 1, v___y_3491_);
lean_closure_set(v___f_3495_, 2, v_sep_3492_);
lean_closure_set(v___f_3495_, 3, v_boundarySep_3493_);
v___x_3496_ = lean_unsigned_to_nat(0u);
v___x_3497_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___closed__0));
v___x_3498_ = lean_array_get_size(v_dss_3488_);
v___x_3499_ = lean_nat_dec_lt(v___x_3496_, v___x_3498_);
if (v___x_3499_ == 0)
{
lean_object* v___x_3500_; 
v___x_3500_ = l_Lean_Fmt_Doc_fillWith___redArg(v___x_3497_, v___f_3495_);
return v___x_3500_;
}
else
{
size_t v___x_3501_; size_t v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; 
v___x_3501_ = ((size_t)0ULL);
v___x_3502_ = lean_usize_of_nat(v___x_3498_);
v___x_3503_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_dss_3488_, v___x_3501_, v___x_3502_, v___x_3497_);
v___x_3504_ = l_Lean_Fmt_Doc_fillWith___redArg(v___x_3503_, v___f_3495_);
lean_dec_ref(v___x_3503_);
return v___x_3504_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg___boxed(lean_object* v_boundaryPenalty_3512_, lean_object* v_dss_3513_){
_start:
{
lean_object* v_res_3514_; 
v_res_3514_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(v_boundaryPenalty_3512_, v_dss_3513_);
lean_dec_ref(v_dss_3513_);
return v_res_3514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries(lean_object* v_00_u03c4_3515_, lean_object* v_boundaryPenalty_3516_, lean_object* v_dss_3517_){
_start:
{
lean_object* v___x_3518_; 
v___x_3518_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___redArg(v_boundaryPenalty_3516_, v_dss_3517_);
return v___x_3518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries___boxed(lean_object* v_00_u03c4_3519_, lean_object* v_boundaryPenalty_3520_, lean_object* v_dss_3521_){
_start:
{
lean_object* v_res_3522_; 
v_res_3522_ = l_Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries(v_00_u03c4_3519_, v_boundaryPenalty_3520_, v_dss_3521_);
lean_dec_ref(v_dss_3521_);
return v_res_3522_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0(lean_object* v_00_u03c4_3523_, lean_object* v_as_3524_, size_t v_sz_3525_, size_t v_i_3526_, lean_object* v_bs_3527_){
_start:
{
lean_object* v___x_3528_; 
v___x_3528_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___redArg(v_sz_3525_, v_i_3526_, v_bs_3527_);
return v___x_3528_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0___boxed(lean_object* v_00_u03c4_3529_, lean_object* v_as_3530_, lean_object* v_sz_3531_, lean_object* v_i_3532_, lean_object* v_bs_3533_){
_start:
{
size_t v_sz_boxed_3534_; size_t v_i_boxed_3535_; lean_object* v_res_3536_; 
v_sz_boxed_3534_ = lean_unbox_usize(v_sz_3531_);
lean_dec(v_sz_3531_);
v_i_boxed_3535_ = lean_unbox_usize(v_i_3532_);
lean_dec(v_i_3532_);
v_res_3536_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__0(v_00_u03c4_3529_, v_as_3530_, v_sz_boxed_3534_, v_i_boxed_3535_, v_bs_3533_);
lean_dec_ref(v_as_3530_);
return v_res_3536_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1(lean_object* v_00_u03c4_3537_, lean_object* v_as_3538_, size_t v_i_3539_, size_t v_stop_3540_, lean_object* v_b_3541_){
_start:
{
lean_object* v___x_3542_; 
v___x_3542_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___redArg(v_as_3538_, v_i_3539_, v_stop_3540_, v_b_3541_);
return v___x_3542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1___boxed(lean_object* v_00_u03c4_3543_, lean_object* v_as_3544_, lean_object* v_i_3545_, lean_object* v_stop_3546_, lean_object* v_b_3547_){
_start:
{
size_t v_i_boxed_3548_; size_t v_stop_boxed_3549_; lean_object* v_res_3550_; 
v_i_boxed_3548_ = lean_unbox_usize(v_i_3545_);
lean_dec(v_i_3545_);
v_stop_boxed_3549_ = lean_unbox_usize(v_stop_3546_);
lean_dec(v_stop_3546_);
v_res_3550_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__1(v_00_u03c4_3543_, v_as_3544_, v_i_boxed_3548_, v_stop_boxed_3549_, v_b_3547_);
lean_dec_ref(v_as_3544_);
return v_res_3550_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2(lean_object* v_00_u03c4_3551_, lean_object* v_as_3552_, size_t v_i_3553_, size_t v_stop_3554_, lean_object* v_b_3555_){
_start:
{
lean_object* v___x_3556_; 
v___x_3556_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___redArg(v_as_3552_, v_i_3553_, v_stop_3554_, v_b_3555_);
return v___x_3556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2___boxed(lean_object* v_00_u03c4_3557_, lean_object* v_as_3558_, lean_object* v_i_3559_, lean_object* v_stop_3560_, lean_object* v_b_3561_){
_start:
{
size_t v_i_boxed_3562_; size_t v_stop_boxed_3563_; lean_object* v_res_3564_; 
v_i_boxed_3562_ = lean_unbox_usize(v_i_3559_);
lean_dec(v_i_3559_);
v_stop_boxed_3563_ = lean_unbox_usize(v_stop_3560_);
lean_dec(v_stop_3560_);
v_res_3564_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_Doc_fillUsingSpaceWithSoftBoundaries_spec__2(v_00_u03c4_3557_, v_as_3558_, v_i_boxed_3562_, v_stop_boxed_3563_, v_b_3561_);
lean_dec_ref(v_as_3558_);
return v_res_3564_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
v___x_3565_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v___x_3566_ = lean_unsigned_to_nat(2u);
v___x_3567_ = lean_mk_empty_array_with_capacity(v___x_3566_);
v___x_3568_ = lean_array_push(v___x_3567_, v___x_3565_);
return v___x_3568_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3569_ = lean_obj_once(&l_Lean_Fmt_Doc_hardNl___closed__0, &l_Lean_Fmt_Doc_hardNl___closed__0_once, _init_l_Lean_Fmt_Doc_hardNl___closed__0);
v___x_3570_ = lean_unsigned_to_nat(2u);
v___x_3571_ = lean_mk_empty_array_with_capacity(v___x_3570_);
v___x_3572_ = lean_array_push(v___x_3571_, v___x_3569_);
return v___x_3572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(lean_object* v_sep_3573_, lean_object* v_wrap_3574_, lean_object* v_as_3575_, size_t v_sz_3576_, size_t v_i_3577_, lean_object* v_b_3578_){
_start:
{
lean_object* v_a_3580_; uint8_t v___x_3584_; 
v___x_3584_ = lean_usize_dec_lt(v_i_3577_, v_sz_3576_);
if (v___x_3584_ == 0)
{
lean_dec_ref(v_wrap_3574_);
lean_dec_ref(v_sep_3573_);
return v_b_3578_;
}
else
{
lean_object* v_a_3585_; lean_object* v_fst_3586_; lean_object* v_snd_3587_; lean_object* v_fst_3588_; lean_object* v_snd_3589_; lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3637_; 
v_a_3585_ = lean_array_uget_borrowed(v_as_3575_, v_i_3577_);
v_fst_3586_ = lean_ctor_get(v_a_3585_, 0);
v_snd_3587_ = lean_ctor_get(v_a_3585_, 1);
v_fst_3588_ = lean_ctor_get(v_b_3578_, 0);
v_snd_3589_ = lean_ctor_get(v_b_3578_, 1);
v_isSharedCheck_3637_ = !lean_is_exclusive(v_b_3578_);
if (v_isSharedCheck_3637_ == 0)
{
v___x_3591_ = v_b_3578_;
v_isShared_3592_ = v_isSharedCheck_3637_;
goto v_resetjp_3590_;
}
else
{
lean_inc(v_snd_3589_);
lean_inc(v_fst_3588_);
lean_dec(v_b_3578_);
v___x_3591_ = lean_box(0);
v_isShared_3592_ = v_isSharedCheck_3637_;
goto v_resetjp_3590_;
}
v_resetjp_3590_:
{
lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; 
v___x_3593_ = lean_unsigned_to_nat(2u);
v___x_3594_ = lean_mk_empty_array_with_capacity(v___x_3593_);
lean_inc(v_fst_3588_);
lean_inc_ref(v___x_3594_);
v___x_3595_ = lean_array_push(v___x_3594_, v_fst_3588_);
v___x_3596_ = lean_array_push(v___x_3595_, v_snd_3589_);
v___x_3597_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3596_);
lean_inc_ref(v_sep_3573_);
lean_inc(v_snd_3587_);
v___x_3598_ = lean_apply_1(v_sep_3573_, v_snd_3587_);
if (lean_obj_tag(v___x_3598_) == 0)
{
lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3611_; 
lean_dec(v_fst_3588_);
v___x_3599_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__0);
v___x_3600_ = lean_array_push(v___x_3599_, v___x_3597_);
v___x_3601_ = l_Lean_Fmt_Doc_join___redArg(v___x_3600_);
lean_inc_ref(v_wrap_3574_);
v___x_3602_ = lean_apply_1(v_wrap_3574_, v___x_3601_);
lean_inc_n(v_fst_3586_, 2);
v___x_3603_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_fst_3586_);
lean_inc_ref(v___x_3594_);
v___x_3604_ = lean_array_push(v___x_3594_, v___x_3603_);
lean_inc(v___x_3602_);
v___x_3605_ = lean_array_push(v___x_3604_, v___x_3602_);
v___x_3606_ = l_Lean_Fmt_Doc_join___redArg(v___x_3605_);
v___x_3607_ = lean_array_push(v___x_3594_, v_fst_3586_);
v___x_3608_ = lean_array_push(v___x_3607_, v___x_3602_);
v___x_3609_ = l_Lean_Fmt_Doc_join___redArg(v___x_3608_);
if (v_isShared_3592_ == 0)
{
lean_ctor_set(v___x_3591_, 1, v___x_3609_);
lean_ctor_set(v___x_3591_, 0, v___x_3606_);
v___x_3611_ = v___x_3591_;
goto v_reusejp_3610_;
}
else
{
lean_object* v_reuseFailAlloc_3612_; 
v_reuseFailAlloc_3612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3612_, 0, v___x_3606_);
lean_ctor_set(v_reuseFailAlloc_3612_, 1, v___x_3609_);
v___x_3611_ = v_reuseFailAlloc_3612_;
goto v_reusejp_3610_;
}
v_reusejp_3610_:
{
v_a_3580_ = v___x_3611_;
goto v___jp_3579_;
}
}
else
{
lean_object* v_val_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3635_; 
v_val_3613_ = lean_ctor_get(v___x_3598_, 0);
lean_inc(v_val_3613_);
lean_dec_ref_known(v___x_3598_, 1);
v___x_3614_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___closed__1);
v___x_3615_ = lean_array_push(v___x_3614_, v___x_3597_);
v___x_3616_ = l_Lean_Fmt_Doc_join___redArg(v___x_3615_);
lean_inc_ref_n(v_wrap_3574_, 2);
v___x_3617_ = lean_apply_1(v_wrap_3574_, v___x_3616_);
lean_inc_n(v_fst_3586_, 2);
v___x_3618_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_fst_3586_);
lean_inc_ref_n(v___x_3594_, 3);
v___x_3619_ = lean_array_push(v___x_3594_, v_val_3613_);
v___x_3620_ = lean_array_push(v___x_3619_, v_fst_3588_);
v___x_3621_ = l_Lean_Fmt_Doc_join___redArg(v___x_3620_);
v___x_3622_ = lean_apply_1(v_wrap_3574_, v___x_3621_);
v___x_3623_ = lean_array_push(v___x_3594_, v___x_3618_);
lean_inc_ref(v___x_3623_);
v___x_3624_ = lean_array_push(v___x_3623_, v___x_3622_);
v___x_3625_ = l_Lean_Fmt_Doc_join___redArg(v___x_3624_);
lean_inc(v___x_3617_);
v___x_3626_ = lean_array_push(v___x_3623_, v___x_3617_);
v___x_3627_ = l_Lean_Fmt_Doc_join___redArg(v___x_3626_);
v___x_3628_ = lean_array_push(v___x_3594_, v___x_3625_);
v___x_3629_ = lean_array_push(v___x_3628_, v___x_3627_);
v___x_3630_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3629_);
v___x_3631_ = lean_array_push(v___x_3594_, v_fst_3586_);
v___x_3632_ = lean_array_push(v___x_3631_, v___x_3617_);
v___x_3633_ = l_Lean_Fmt_Doc_join___redArg(v___x_3632_);
if (v_isShared_3592_ == 0)
{
lean_ctor_set(v___x_3591_, 1, v___x_3633_);
lean_ctor_set(v___x_3591_, 0, v___x_3630_);
v___x_3635_ = v___x_3591_;
goto v_reusejp_3634_;
}
else
{
lean_object* v_reuseFailAlloc_3636_; 
v_reuseFailAlloc_3636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3636_, 0, v___x_3630_);
lean_ctor_set(v_reuseFailAlloc_3636_, 1, v___x_3633_);
v___x_3635_ = v_reuseFailAlloc_3636_;
goto v_reusejp_3634_;
}
v_reusejp_3634_:
{
v_a_3580_ = v___x_3635_;
goto v___jp_3579_;
}
}
}
}
v___jp_3579_:
{
size_t v___x_3581_; size_t v___x_3582_; 
v___x_3581_ = ((size_t)1ULL);
v___x_3582_ = lean_usize_add(v_i_3577_, v___x_3581_);
v_i_3577_ = v___x_3582_;
v_b_3578_ = v_a_3580_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg___boxed(lean_object* v_sep_3638_, lean_object* v_wrap_3639_, lean_object* v_as_3640_, lean_object* v_sz_3641_, lean_object* v_i_3642_, lean_object* v_b_3643_){
_start:
{
size_t v_sz_boxed_3644_; size_t v_i_boxed_3645_; lean_object* v_res_3646_; 
v_sz_boxed_3644_ = lean_unbox_usize(v_sz_3641_);
lean_dec(v_sz_3641_);
v_i_boxed_3645_ = lean_unbox_usize(v_i_3642_);
lean_dec(v_i_3642_);
v_res_3646_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3638_, v_wrap_3639_, v_as_3640_, v_sz_boxed_3644_, v_i_boxed_3645_, v_b_3643_);
lean_dec_ref(v_as_3640_);
return v_res_3646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrappingWith___redArg(lean_object* v_ds_3647_, lean_object* v_wrap_3648_, lean_object* v_sep_3649_){
_start:
{
lean_object* v___x_3650_; lean_object* v___x_3651_; uint8_t v___x_3652_; 
v___x_3650_ = lean_array_get_size(v_ds_3647_);
v___x_3651_ = lean_unsigned_to_nat(0u);
v___x_3652_ = lean_nat_dec_eq(v___x_3650_, v___x_3651_);
if (v___x_3652_ == 0)
{
lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v_restNotFlattened_3656_; uint8_t v___x_3657_; 
v___x_3653_ = lean_box(0);
v___x_3654_ = lean_unsigned_to_nat(1u);
v___x_3655_ = lean_nat_sub(v___x_3650_, v___x_3654_);
v_restNotFlattened_3656_ = lean_array_get(v___x_3653_, v_ds_3647_, v___x_3655_);
lean_dec(v___x_3655_);
v___x_3657_ = lean_nat_dec_eq(v___x_3650_, v___x_3654_);
if (v___x_3657_ == 0)
{
lean_object* v_restFlattened_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; size_t v_sz_3663_; size_t v___x_3664_; lean_object* v___x_3665_; lean_object* v_fst_3666_; lean_object* v_snd_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; 
lean_inc(v_restNotFlattened_3656_);
v_restFlattened_3658_ = l_Lean_Fmt_Doc_flattened___override___redArg(v_restNotFlattened_3656_);
v___x_3659_ = lean_array_pop(v_ds_3647_);
v___x_3660_ = l_Array_zipIdx___redArg(v___x_3659_, v___x_3651_);
v___x_3661_ = l_Array_reverse___redArg(v___x_3660_);
v___x_3662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3662_, 0, v_restFlattened_3658_);
lean_ctor_set(v___x_3662_, 1, v_restNotFlattened_3656_);
v_sz_3663_ = lean_array_size(v___x_3661_);
v___x_3664_ = ((size_t)0ULL);
v___x_3665_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3649_, v_wrap_3648_, v___x_3661_, v_sz_3663_, v___x_3664_, v___x_3662_);
lean_dec_ref(v___x_3661_);
v_fst_3666_ = lean_ctor_get(v___x_3665_, 0);
lean_inc(v_fst_3666_);
v_snd_3667_ = lean_ctor_get(v___x_3665_, 1);
lean_inc(v_snd_3667_);
lean_dec_ref(v___x_3665_);
v___x_3668_ = lean_unsigned_to_nat(2u);
v___x_3669_ = lean_mk_empty_array_with_capacity(v___x_3668_);
v___x_3670_ = lean_array_push(v___x_3669_, v_fst_3666_);
v___x_3671_ = lean_array_push(v___x_3670_, v_snd_3667_);
v___x_3672_ = l_Lean_Fmt_Doc_oneOf___redArg(v___x_3671_);
return v___x_3672_;
}
else
{
lean_dec_ref(v_sep_3649_);
lean_dec_ref(v_wrap_3648_);
lean_dec_ref(v_ds_3647_);
return v_restNotFlattened_3656_;
}
}
else
{
lean_object* v___x_3673_; 
lean_dec_ref(v_sep_3649_);
lean_dec_ref(v_wrap_3648_);
lean_dec_ref(v_ds_3647_);
v___x_3673_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
return v___x_3673_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrappingWith(lean_object* v_00_u03c4_3674_, lean_object* v_ds_3675_, lean_object* v_wrap_3676_, lean_object* v_sep_3677_){
_start:
{
lean_object* v___x_3678_; 
v___x_3678_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3675_, v_wrap_3676_, v_sep_3677_);
return v___x_3678_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0(lean_object* v_00_u03c4_3679_, lean_object* v_sep_3680_, lean_object* v_wrap_3681_, lean_object* v_as_3682_, size_t v_sz_3683_, size_t v_i_3684_, lean_object* v_b_3685_){
_start:
{
lean_object* v___x_3686_; 
v___x_3686_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___redArg(v_sep_3680_, v_wrap_3681_, v_as_3682_, v_sz_3683_, v_i_3684_, v_b_3685_);
return v___x_3686_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0___boxed(lean_object* v_00_u03c4_3687_, lean_object* v_sep_3688_, lean_object* v_wrap_3689_, lean_object* v_as_3690_, lean_object* v_sz_3691_, lean_object* v_i_3692_, lean_object* v_b_3693_){
_start:
{
size_t v_sz_boxed_3694_; size_t v_i_boxed_3695_; lean_object* v_res_3696_; 
v_sz_boxed_3694_ = lean_unbox_usize(v_sz_3691_);
lean_dec(v_sz_3691_);
v_i_boxed_3695_ = lean_unbox_usize(v_i_3692_);
lean_dec(v_i_3692_);
v_res_3696_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_Doc_fillWrappingWith_spec__0(v_00_u03c4_3687_, v_sep_3688_, v_wrap_3689_, v_as_3690_, v_sz_boxed_3694_, v_i_boxed_3695_, v_b_3693_);
lean_dec_ref(v_as_3690_);
return v_res_3696_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3697_; lean_object* v___x_3698_; 
v___x_3697_ = lean_obj_once(&l_Lean_Fmt_Doc_empty___closed__0, &l_Lean_Fmt_Doc_empty___closed__0_once, _init_l_Lean_Fmt_Doc_empty___closed__0);
v___x_3698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3698_, 0, v___x_3697_);
return v___x_3698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0(lean_object* v_x_3699_){
_start:
{
lean_object* v___x_3700_; 
v___x_3700_ = lean_obj_once(&l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___closed__0);
return v___x_3700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0___boxed(lean_object* v_x_3701_){
_start:
{
lean_object* v_res_3702_; 
v_res_3702_ = l_Lean_Fmt_Doc_fillWrapping___redArg___lam__0(v_x_3701_);
lean_dec(v_x_3701_);
return v_res_3702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping___redArg(lean_object* v_ds_3704_, lean_object* v_wrap_3705_){
_start:
{
lean_object* v___f_3706_; lean_object* v___x_3707_; 
v___f_3706_ = ((lean_object*)(l_Lean_Fmt_Doc_fillWrapping___redArg___closed__0));
v___x_3707_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3704_, v_wrap_3705_, v___f_3706_);
return v___x_3707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillWrapping(lean_object* v_00_u03c4_3708_, lean_object* v_ds_3709_, lean_object* v_wrap_3710_){
_start:
{
lean_object* v___x_3711_; 
v___x_3711_ = l_Lean_Fmt_Doc_fillWrapping___redArg(v_ds_3709_, v_wrap_3710_);
return v___x_3711_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3712_; lean_object* v___x_3713_; 
v___x_3712_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpace___redArg___lam__0___closed__0);
v___x_3713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3713_, 0, v___x_3712_);
return v___x_3713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0(lean_object* v_x_3714_){
_start:
{
lean_object* v___x_3715_; 
v___x_3715_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0);
return v___x_3715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___boxed(lean_object* v_x_3716_){
_start:
{
lean_object* v_res_3717_; 
v_res_3717_ = l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0(v_x_3716_);
lean_dec(v_x_3716_);
return v_res_3717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(lean_object* v_ds_3719_, lean_object* v_wrap_3720_){
_start:
{
lean_object* v___f_3721_; lean_object* v___x_3722_; 
v___f_3721_ = ((lean_object*)(l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___closed__0));
v___x_3722_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v_ds_3719_, v_wrap_3720_, v___f_3721_);
return v___x_3722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillUsingSpaceWrapping(lean_object* v_00_u03c4_3723_, lean_object* v_ds_3724_, lean_object* v_wrap_3725_){
_start:
{
lean_object* v___x_3726_; 
v___x_3726_ = l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg(v_ds_3724_, v_wrap_3725_);
return v___x_3726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable_default___redArg(lean_object* v_inst_3727_){
_start:
{
uint8_t v___x_3728_; lean_object* v___x_3729_; 
v___x_3728_ = 0;
v___x_3729_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3729_, 0, v_inst_3727_);
lean_ctor_set_uint8(v___x_3729_, sizeof(void*)*1, v___x_3728_);
return v___x_3729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable_default(lean_object* v_00_u03b1_3730_, lean_object* v_inst_3731_){
_start:
{
lean_object* v___x_3732_; 
v___x_3732_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3731_);
return v___x_3732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable___redArg(lean_object* v_inst_3733_){
_start:
{
lean_object* v___x_3734_; 
v___x_3734_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3733_);
return v___x_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedFillable(lean_object* v_a_3735_, lean_object* v_inst_3736_){
_start:
{
lean_object* v___x_3737_; 
v___x_3737_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v_inst_3736_);
return v___x_3737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(size_t v_sz_3738_, size_t v_i_3739_, lean_object* v_bs_3740_){
_start:
{
uint8_t v___x_3741_; 
v___x_3741_ = lean_usize_dec_lt(v_i_3739_, v_sz_3738_);
if (v___x_3741_ == 0)
{
return v_bs_3740_;
}
else
{
lean_object* v_v_3742_; lean_object* v_v_3743_; lean_object* v___x_3744_; lean_object* v_bs_x27_3745_; size_t v___x_3746_; size_t v___x_3747_; lean_object* v___x_3748_; 
v_v_3742_ = lean_array_uget_borrowed(v_bs_3740_, v_i_3739_);
v_v_3743_ = lean_ctor_get(v_v_3742_, 0);
lean_inc(v_v_3743_);
v___x_3744_ = lean_unsigned_to_nat(0u);
v_bs_x27_3745_ = lean_array_uset(v_bs_3740_, v_i_3739_, v___x_3744_);
v___x_3746_ = ((size_t)1ULL);
v___x_3747_ = lean_usize_add(v_i_3739_, v___x_3746_);
v___x_3748_ = lean_array_uset(v_bs_x27_3745_, v_i_3739_, v_v_3743_);
v_i_3739_ = v___x_3747_;
v_bs_3740_ = v___x_3748_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg___boxed(lean_object* v_sz_3750_, lean_object* v_i_3751_, lean_object* v_bs_3752_){
_start:
{
size_t v_sz_boxed_3753_; size_t v_i_boxed_3754_; lean_object* v_res_3755_; 
v_sz_boxed_3753_ = lean_unbox_usize(v_sz_3750_);
lean_dec(v_sz_3750_);
v_i_boxed_3754_ = lean_unbox_usize(v_i_3751_);
lean_dec(v_i_3751_);
v_res_3755_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_boxed_3753_, v_i_boxed_3754_, v_bs_3752_);
return v_res_3755_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(size_t v_sz_3756_, size_t v_i_3757_, lean_object* v_bs_3758_){
_start:
{
uint8_t v___x_3759_; 
v___x_3759_ = lean_usize_dec_lt(v_i_3757_, v_sz_3756_);
if (v___x_3759_ == 0)
{
return v_bs_3758_;
}
else
{
lean_object* v_v_3760_; lean_object* v___x_3761_; lean_object* v_bs_x27_3762_; size_t v_sz_3763_; size_t v___x_3764_; lean_object* v___x_3765_; size_t v___x_3766_; size_t v___x_3767_; lean_object* v___x_3768_; 
v_v_3760_ = lean_array_uget(v_bs_3758_, v_i_3757_);
v___x_3761_ = lean_unsigned_to_nat(0u);
v_bs_x27_3762_ = lean_array_uset(v_bs_3758_, v_i_3757_, v___x_3761_);
v_sz_3763_ = lean_array_size(v_v_3760_);
v___x_3764_ = ((size_t)0ULL);
v___x_3765_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_3763_, v___x_3764_, v_v_3760_);
v___x_3766_ = ((size_t)1ULL);
v___x_3767_ = lean_usize_add(v_i_3757_, v___x_3766_);
v___x_3768_ = lean_array_uset(v_bs_x27_3762_, v_i_3757_, v___x_3765_);
v_i_3757_ = v___x_3767_;
v_bs_3758_ = v___x_3768_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg___boxed(lean_object* v_sz_3770_, lean_object* v_i_3771_, lean_object* v_bs_3772_){
_start:
{
size_t v_sz_boxed_3773_; size_t v_i_boxed_3774_; lean_object* v_res_3775_; 
v_sz_boxed_3773_ = lean_unbox_usize(v_sz_3770_);
lean_dec(v_sz_3770_);
v_i_boxed_3774_ = lean_unbox_usize(v_i_3771_);
lean_dec(v_i_3771_);
v_res_3775_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_boxed_3773_, v_i_boxed_3774_, v_bs_3772_);
return v_res_3775_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(lean_object* v_a_3776_, lean_object* v_a_3777_){
_start:
{
if (lean_obj_tag(v_a_3776_) == 0)
{
lean_object* v___x_3778_; 
v___x_3778_ = l_List_reverse___redArg(v_a_3777_);
return v___x_3778_;
}
else
{
lean_object* v_head_3779_; lean_object* v_tail_3780_; lean_object* v___x_3782_; uint8_t v_isShared_3783_; uint8_t v_isSharedCheck_3789_; 
v_head_3779_ = lean_ctor_get(v_a_3776_, 0);
v_tail_3780_ = lean_ctor_get(v_a_3776_, 1);
v_isSharedCheck_3789_ = !lean_is_exclusive(v_a_3776_);
if (v_isSharedCheck_3789_ == 0)
{
v___x_3782_ = v_a_3776_;
v_isShared_3783_ = v_isSharedCheck_3789_;
goto v_resetjp_3781_;
}
else
{
lean_inc(v_tail_3780_);
lean_inc(v_head_3779_);
lean_dec(v_a_3776_);
v___x_3782_ = lean_box(0);
v_isShared_3783_ = v_isSharedCheck_3789_;
goto v_resetjp_3781_;
}
v_resetjp_3781_:
{
lean_object* v___x_3784_; lean_object* v___x_3786_; 
v___x_3784_ = lean_array_mk(v_head_3779_);
if (v_isShared_3783_ == 0)
{
lean_ctor_set(v___x_3782_, 1, v_a_3777_);
lean_ctor_set(v___x_3782_, 0, v___x_3784_);
v___x_3786_ = v___x_3782_;
goto v_reusejp_3785_;
}
else
{
lean_object* v_reuseFailAlloc_3788_; 
v_reuseFailAlloc_3788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3788_, 0, v___x_3784_);
lean_ctor_set(v_reuseFailAlloc_3788_, 1, v_a_3777_);
v___x_3786_ = v_reuseFailAlloc_3788_;
goto v_reusejp_3785_;
}
v_reusejp_3785_:
{
v_a_3776_ = v_tail_3780_;
v_a_3777_ = v___x_3786_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(lean_object* v_a_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_, lean_object* v_a_3793_){
_start:
{
if (lean_obj_tag(v_a_3790_) == 0)
{
lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; 
v___x_3794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3794_, 0, v_a_3791_);
lean_ctor_set(v___x_3794_, 1, v_a_3792_);
v___x_3795_ = l_List_reverse___redArg(v___x_3794_);
v___x_3796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3796_, 0, v___x_3795_);
lean_ctor_set(v___x_3796_, 1, v_a_3793_);
v___x_3797_ = l_List_reverse___redArg(v___x_3796_);
return v___x_3797_;
}
else
{
lean_object* v_head_3798_; lean_object* v_tail_3799_; lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3815_; 
v_head_3798_ = lean_ctor_get(v_a_3790_, 0);
v_tail_3799_ = lean_ctor_get(v_a_3790_, 1);
v_isSharedCheck_3815_ = !lean_is_exclusive(v_a_3790_);
if (v_isSharedCheck_3815_ == 0)
{
v___x_3801_ = v_a_3790_;
v_isShared_3802_ = v_isSharedCheck_3815_;
goto v_resetjp_3800_;
}
else
{
lean_inc(v_tail_3799_);
lean_inc(v_head_3798_);
lean_dec(v_a_3790_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3815_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
uint8_t v_allowFill_3811_; 
v_allowFill_3811_ = lean_ctor_get_uint8(v_a_3791_, sizeof(void*)*1);
if (v_allowFill_3811_ == 0)
{
goto v___jp_3803_;
}
else
{
uint8_t v_allowFill_3812_; 
v_allowFill_3812_ = lean_ctor_get_uint8(v_head_3798_, sizeof(void*)*1);
if (v_allowFill_3812_ == 0)
{
goto v___jp_3803_;
}
else
{
lean_object* v___x_3813_; 
lean_del_object(v___x_3801_);
v___x_3813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3813_, 0, v_a_3791_);
lean_ctor_set(v___x_3813_, 1, v_a_3792_);
v_a_3790_ = v_tail_3799_;
v_a_3791_ = v_head_3798_;
v_a_3792_ = v___x_3813_;
goto _start;
}
}
v___jp_3803_:
{
lean_object* v___x_3804_; lean_object* v___x_3806_; 
v___x_3804_ = lean_box(0);
if (v_isShared_3802_ == 0)
{
lean_ctor_set(v___x_3801_, 1, v_a_3792_);
lean_ctor_set(v___x_3801_, 0, v_a_3791_);
v___x_3806_ = v___x_3801_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3810_; 
v_reuseFailAlloc_3810_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3810_, 0, v_a_3791_);
lean_ctor_set(v_reuseFailAlloc_3810_, 1, v_a_3792_);
v___x_3806_ = v_reuseFailAlloc_3810_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
lean_object* v___x_3807_; lean_object* v___x_3808_; 
v___x_3807_ = l_List_reverse___redArg(v___x_3806_);
v___x_3808_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3808_, 0, v___x_3807_);
lean_ctor_set(v___x_3808_, 1, v_a_3793_);
v_a_3790_ = v_tail_3799_;
v_a_3791_ = v_head_3798_;
v_a_3792_ = v___x_3804_;
v_a_3793_ = v___x_3808_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(lean_object* v_x_3816_){
_start:
{
if (lean_obj_tag(v_x_3816_) == 0)
{
lean_object* v___x_3817_; 
v___x_3817_ = lean_box(0);
return v___x_3817_;
}
else
{
lean_object* v_head_3818_; lean_object* v_tail_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; 
v_head_3818_ = lean_ctor_get(v_x_3816_, 0);
lean_inc(v_head_3818_);
v_tail_3819_ = lean_ctor_get(v_x_3816_, 1);
lean_inc(v_tail_3819_);
lean_dec_ref_known(v_x_3816_, 2);
v___x_3820_ = lean_box(0);
v___x_3821_ = l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(v_tail_3819_, v_head_3818_, v___x_3820_, v___x_3820_);
return v___x_3821_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_splitFillGroups___redArg(lean_object* v_ds_3822_){
_start:
{
lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; size_t v_sz_3828_; size_t v___x_3829_; lean_object* v___x_3830_; 
v___x_3823_ = lean_array_to_list(v_ds_3822_);
v___x_3824_ = l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(v___x_3823_);
v___x_3825_ = lean_box(0);
v___x_3826_ = l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(v___x_3824_, v___x_3825_);
v___x_3827_ = lean_array_mk(v___x_3826_);
v_sz_3828_ = lean_array_size(v___x_3827_);
v___x_3829_ = ((size_t)0ULL);
v___x_3830_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_3828_, v___x_3829_, v___x_3827_);
return v___x_3830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_splitFillGroups(lean_object* v_00_u03c4_3831_, lean_object* v_ds_3832_){
_start:
{
lean_object* v___x_3833_; 
v___x_3833_ = l_Lean_Fmt_Doc_splitFillGroups___redArg(v_ds_3832_);
return v___x_3833_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0(lean_object* v_00_u03c4_3834_, size_t v_sz_3835_, size_t v_i_3836_, lean_object* v_bs_3837_){
_start:
{
lean_object* v___x_3838_; 
v___x_3838_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_3835_, v_i_3836_, v_bs_3837_);
return v___x_3838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___boxed(lean_object* v_00_u03c4_3839_, lean_object* v_sz_3840_, lean_object* v_i_3841_, lean_object* v_bs_3842_){
_start:
{
size_t v_sz_boxed_3843_; size_t v_i_boxed_3844_; lean_object* v_res_3845_; 
v_sz_boxed_3843_ = lean_unbox_usize(v_sz_3840_);
lean_dec(v_sz_3840_);
v_i_boxed_3844_ = lean_unbox_usize(v_i_3841_);
lean_dec(v_i_3841_);
v_res_3845_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0(v_00_u03c4_3839_, v_sz_boxed_3843_, v_i_boxed_3844_, v_bs_3842_);
return v_res_3845_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1(lean_object* v_00_u03c4_3846_, lean_object* v_x_3847_){
_start:
{
lean_object* v___x_3848_; 
v___x_3848_ = l_List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1___redArg(v_x_3847_);
return v___x_3848_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2(lean_object* v_00_u03c4_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_){
_start:
{
lean_object* v___x_3852_; 
v___x_3852_ = l_List_mapTR_loop___at___00Lean_Fmt_Doc_splitFillGroups_spec__2___redArg(v_a_3850_, v_a_3851_);
return v___x_3852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3(lean_object* v_00_u03c4_3853_, size_t v_sz_3854_, size_t v_i_3855_, lean_object* v_bs_3856_){
_start:
{
lean_object* v___x_3857_; 
v___x_3857_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___redArg(v_sz_3854_, v_i_3855_, v_bs_3856_);
return v___x_3857_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3___boxed(lean_object* v_00_u03c4_3858_, lean_object* v_sz_3859_, lean_object* v_i_3860_, lean_object* v_bs_3861_){
_start:
{
size_t v_sz_boxed_3862_; size_t v_i_boxed_3863_; lean_object* v_res_3864_; 
v_sz_boxed_3862_ = lean_unbox_usize(v_sz_3859_);
lean_dec(v_sz_3859_);
v_i_boxed_3863_ = lean_unbox_usize(v_i_3860_);
lean_dec(v_i_3860_);
v_res_3864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__3(v_00_u03c4_3858_, v_sz_boxed_3862_, v_i_boxed_3863_, v_bs_3861_);
return v_res_3864_;
}
}
LEAN_EXPORT lean_object* l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1(lean_object* v_00_u03c4_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_, lean_object* v_a_3868_, lean_object* v_a_3869_){
_start:
{
lean_object* v___x_3870_; 
v___x_3870_ = l_List_splitBy_loop___at___00List_splitBy___at___00Lean_Fmt_Doc_splitFillGroups_spec__1_spec__1___redArg(v_a_3866_, v_a_3867_, v_a_3868_, v_a_3869_);
return v___x_3870_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(size_t v_sz_3871_, size_t v_i_3872_, lean_object* v_bs_3873_){
_start:
{
uint8_t v___x_3874_; 
v___x_3874_ = lean_usize_dec_lt(v_i_3872_, v_sz_3871_);
if (v___x_3874_ == 0)
{
return v_bs_3873_;
}
else
{
lean_object* v_v_3875_; lean_object* v___x_3876_; lean_object* v_bs_x27_3877_; lean_object* v___x_3878_; size_t v___x_3879_; size_t v___x_3880_; lean_object* v___x_3881_; 
v_v_3875_ = lean_array_uget(v_bs_3873_, v_i_3872_);
v___x_3876_ = lean_unsigned_to_nat(0u);
v_bs_x27_3877_ = lean_array_uset(v_bs_3873_, v_i_3872_, v___x_3876_);
v___x_3878_ = l_Lean_Fmt_Doc_fillUsingSpace___redArg(v_v_3875_);
lean_dec(v_v_3875_);
v___x_3879_ = ((size_t)1ULL);
v___x_3880_ = lean_usize_add(v_i_3872_, v___x_3879_);
v___x_3881_ = lean_array_uset(v_bs_x27_3877_, v_i_3872_, v___x_3878_);
v_i_3872_ = v___x_3880_;
v_bs_3873_ = v___x_3881_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg___boxed(lean_object* v_sz_3883_, lean_object* v_i_3884_, lean_object* v_bs_3885_){
_start:
{
size_t v_sz_boxed_3886_; size_t v_i_boxed_3887_; lean_object* v_res_3888_; 
v_sz_boxed_3886_ = lean_unbox_usize(v_sz_3883_);
lean_dec(v_sz_3883_);
v_i_boxed_3887_ = lean_unbox_usize(v_i_3884_);
lean_dec(v_i_3884_);
v_res_3888_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_boxed_3886_, v_i_boxed_3887_, v_bs_3885_);
return v_res_3888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(lean_object* v_ds_3889_){
_start:
{
lean_object* v_fillGroups_3890_; lean_object* v___x_3891_; size_t v_sz_3892_; size_t v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; 
v_fillGroups_3890_ = l_Lean_Fmt_Doc_splitFillGroups___redArg(v_ds_3889_);
v___x_3891_ = lean_obj_once(&l_Lean_Fmt_Doc_nl___closed__0, &l_Lean_Fmt_Doc_nl___closed__0_once, _init_l_Lean_Fmt_Doc_nl___closed__0);
v_sz_3892_ = lean_array_size(v_fillGroups_3890_);
v___x_3893_ = ((size_t)0ULL);
v___x_3894_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_3892_, v___x_3893_, v_fillGroups_3890_);
v___x_3895_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_3891_, v___x_3894_);
return v___x_3895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpace(lean_object* v_00_u03c4_3896_, lean_object* v_ds_3897_){
_start:
{
lean_object* v___x_3898_; 
v___x_3898_ = l_Lean_Fmt_Doc_fillSomeUsingSpace___redArg(v_ds_3897_);
return v___x_3898_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0(lean_object* v_00_u03c4_3899_, size_t v_sz_3900_, size_t v_i_3901_, lean_object* v_bs_3902_){
_start:
{
lean_object* v___x_3903_; 
v___x_3903_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___redArg(v_sz_3900_, v_i_3901_, v_bs_3902_);
return v___x_3903_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0___boxed(lean_object* v_00_u03c4_3904_, lean_object* v_sz_3905_, lean_object* v_i_3906_, lean_object* v_bs_3907_){
_start:
{
size_t v_sz_boxed_3908_; size_t v_i_boxed_3909_; lean_object* v_res_3910_; 
v_sz_boxed_3908_ = lean_unbox_usize(v_sz_3905_);
lean_dec(v_sz_3905_);
v_i_boxed_3909_ = lean_unbox_usize(v_i_3906_);
lean_dec(v_i_3906_);
v_res_3910_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_fillSomeUsingSpace_spec__0(v_00_u03c4_3904_, v_sz_boxed_3908_, v_i_boxed_3909_, v_bs_3907_);
return v_res_3910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0(lean_object* v___x_3911_, lean_object* v_ds_3912_, lean_object* v_i_3913_){
_start:
{
lean_object* v___x_3914_; uint8_t v_allowFill_3915_; 
v___x_3914_ = lean_array_get_borrowed(v___x_3911_, v_ds_3912_, v_i_3913_);
v_allowFill_3915_ = lean_ctor_get_uint8(v___x_3914_, sizeof(void*)*1);
if (v_allowFill_3915_ == 0)
{
lean_object* v___x_3916_; 
v___x_3916_ = lean_box(0);
return v___x_3916_;
}
else
{
lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; uint8_t v_allowFill_3920_; 
v___x_3917_ = lean_unsigned_to_nat(1u);
v___x_3918_ = lean_nat_add(v_i_3913_, v___x_3917_);
v___x_3919_ = lean_array_get_borrowed(v___x_3911_, v_ds_3912_, v___x_3918_);
lean_dec(v___x_3918_);
v_allowFill_3920_ = lean_ctor_get_uint8(v___x_3919_, sizeof(void*)*1);
if (v_allowFill_3920_ == 0)
{
lean_object* v___x_3921_; 
v___x_3921_ = lean_box(0);
return v___x_3921_;
}
else
{
lean_object* v___x_3922_; 
v___x_3922_ = lean_obj_once(&l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0, &l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0_once, _init_l_Lean_Fmt_Doc_fillUsingSpaceWrapping___redArg___lam__0___closed__0);
return v___x_3922_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0___boxed(lean_object* v___x_3923_, lean_object* v_ds_3924_, lean_object* v_i_3925_){
_start:
{
lean_object* v_res_3926_; 
v_res_3926_ = l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0(v___x_3923_, v_ds_3924_, v_i_3925_);
lean_dec(v_i_3925_);
lean_dec_ref(v_ds_3924_);
lean_dec_ref(v___x_3923_);
return v_res_3926_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0(void){
_start:
{
lean_object* v___x_3927_; lean_object* v___x_3928_; 
v___x_3927_ = lean_box(0);
v___x_3928_ = l_Lean_Fmt_instInhabitedFillable_default___redArg(v___x_3927_);
return v___x_3928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(lean_object* v_ds_3929_, lean_object* v_wrap_3930_){
_start:
{
lean_object* v___x_3931_; lean_object* v___f_3932_; size_t v_sz_3933_; size_t v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; 
v___x_3931_ = lean_obj_once(&l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0, &l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___closed__0);
lean_inc_ref(v_ds_3929_);
v___f_3932_ = lean_alloc_closure((void*)(l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3932_, 0, v___x_3931_);
lean_closure_set(v___f_3932_, 1, v_ds_3929_);
v_sz_3933_ = lean_array_size(v_ds_3929_);
v___x_3934_ = ((size_t)0ULL);
v___x_3935_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_Doc_splitFillGroups_spec__0___redArg(v_sz_3933_, v___x_3934_, v_ds_3929_);
v___x_3936_ = l_Lean_Fmt_Doc_fillWrappingWith___redArg(v___x_3935_, v_wrap_3930_, v___f_3932_);
return v___x_3936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping(lean_object* v_00_u03c4_3937_, lean_object* v_ds_3938_, lean_object* v_wrap_3939_){
_start:
{
lean_object* v___x_3940_; 
v___x_3940_ = l_Lean_Fmt_Doc_fillSomeUsingSpaceWrapping___redArg(v_ds_3938_, v_wrap_3939_);
return v___x_3940_;
}
}
static size_t _init_l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_3941_; size_t v___x_3942_; 
v___x_3941_ = lean_unsigned_to_nat(0u);
v___x_3942_ = lean_usize_of_nat(v___x_3941_);
return v___x_3942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey_default___redArg(lean_object* v_inst_3943_){
_start:
{
size_t v___x_3944_; lean_object* v___x_3945_; 
v___x_3944_ = lean_usize_once(&l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0, &l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0_once, _init_l_Lean_Fmt_instInhabitedPtrKey_default___redArg___closed__0);
v___x_3945_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_3945_, 0, v_inst_3943_);
lean_ctor_set_usize(v___x_3945_, 1, v___x_3944_);
return v___x_3945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey_default(lean_object* v_00_u03b1_3946_, lean_object* v_inst_3947_){
_start:
{
lean_object* v___x_3948_; 
v___x_3948_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_3947_);
return v___x_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey___redArg(lean_object* v_inst_3949_){
_start:
{
lean_object* v___x_3950_; 
v___x_3950_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_3949_);
return v___x_3950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedPtrKey(lean_object* v_a_3951_, lean_object* v_inst_3952_){
_start:
{
lean_object* v___x_3953_; 
v___x_3953_ = l_Lean_Fmt_instInhabitedPtrKey_default___redArg(v_inst_3952_);
return v___x_3953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_PtrKey_ofKey___redArg(lean_object* v_v_3954_){
_start:
{
size_t v___x_3955_; lean_object* v___x_3956_; 
v___x_3955_ = lean_ptr_addr(v_v_3954_);
v___x_3956_ = lean_alloc_ctor(0, 1, sizeof(size_t)*1);
lean_ctor_set(v___x_3956_, 0, v_v_3954_);
lean_ctor_set_usize(v___x_3956_, 1, v___x_3955_);
return v___x_3956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_PtrKey_ofKey(lean_object* v_00_u03b1_3957_, lean_object* v_v_3958_){
_start:
{
lean_object* v___x_3959_; 
v___x_3959_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_v_3958_);
return v___x_3959_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqPtrKey___redArg___lam__0(lean_object* v_v1_3960_, lean_object* v_v2_3961_){
_start:
{
size_t v_ptr_3962_; size_t v_ptr_3963_; uint8_t v___x_3964_; 
v_ptr_3962_ = lean_ctor_get_usize(v_v1_3960_, 1);
v_ptr_3963_ = lean_ctor_get_usize(v_v2_3961_, 1);
v___x_3964_ = lean_usize_dec_eq(v_ptr_3962_, v_ptr_3963_);
return v___x_3964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___lam__0___boxed(lean_object* v_v1_3965_, lean_object* v_v2_3966_){
_start:
{
uint8_t v_res_3967_; lean_object* v_r_3968_; 
v_res_3967_ = l_Lean_Fmt_instBEqPtrKey___redArg___lam__0(v_v1_3965_, v_v2_3966_);
lean_dec_ref(v_v2_3966_);
lean_dec_ref(v_v1_3965_);
v_r_3968_ = lean_box(v_res_3967_);
return v_r_3968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg(){
_start:
{
lean_object* v___f_3971_; 
v___f_3971_ = ((lean_object*)(l_Lean_Fmt_instBEqPtrKey___redArg___closed__0));
return v___f_3971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey___redArg___boxed(lean_object* v___dummy_3972_){
_start:
{
lean_object* v_res_3973_; 
v_res_3973_ = l_Lean_Fmt_instBEqPtrKey___redArg();
return v_res_3973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqPtrKey(lean_object* v_00_u03b1_3974_){
_start:
{
lean_object* v___f_3975_; 
v___f_3975_ = ((lean_object*)(l_Lean_Fmt_instBEqPtrKey___redArg___closed__0));
return v___f_3975_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashablePtrKey___redArg___lam__0(lean_object* v_v_3976_){
_start:
{
size_t v_ptr_3977_; uint64_t v___x_3978_; 
v_ptr_3977_ = lean_ctor_get_usize(v_v_3976_, 1);
v___x_3978_ = lean_usize_to_uint64(v_ptr_3977_);
return v___x_3978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___lam__0___boxed(lean_object* v_v_3979_){
_start:
{
uint64_t v_res_3980_; lean_object* v_r_3981_; 
v_res_3980_ = l_Lean_Fmt_instHashablePtrKey___redArg___lam__0(v_v_3979_);
lean_dec_ref(v_v_3979_);
v_r_3981_ = lean_box_uint64(v_res_3980_);
return v_r_3981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg(){
_start:
{
lean_object* v___f_3984_; 
v___f_3984_ = ((lean_object*)(l_Lean_Fmt_instHashablePtrKey___redArg___closed__0));
return v___f_3984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey___redArg___boxed(lean_object* v___dummy_3985_){
_start:
{
lean_object* v_res_3986_; 
v_res_3986_ = l_Lean_Fmt_instHashablePtrKey___redArg();
return v_res_3986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashablePtrKey(lean_object* v_00_u03b1_3987_){
_start:
{
lean_object* v___f_3988_; 
v___f_3988_ = ((lean_object*)(l_Lean_Fmt_instHashablePtrKey___redArg___closed__0));
return v___f_3988_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(lean_object* v_x_3989_, lean_object* v_x_3990_){
_start:
{
lean_object* v_aPtr_3991_; lean_object* v_aPtr_3992_; lean_object* v_bPtr_3993_; lean_object* v_bPtr_3994_; size_t v_ptr_3995_; size_t v_ptr_3996_; uint8_t v___x_3997_; 
v_aPtr_3991_ = lean_ctor_get(v_x_3989_, 0);
v_aPtr_3992_ = lean_ctor_get(v_x_3990_, 0);
v_bPtr_3993_ = lean_ctor_get(v_x_3989_, 1);
v_bPtr_3994_ = lean_ctor_get(v_x_3990_, 1);
v_ptr_3995_ = lean_ctor_get_usize(v_aPtr_3991_, 1);
v_ptr_3996_ = lean_ctor_get_usize(v_aPtr_3992_, 1);
v___x_3997_ = lean_usize_dec_eq(v_ptr_3995_, v_ptr_3996_);
if (v___x_3997_ == 0)
{
return v___x_3997_;
}
else
{
size_t v_ptr_3998_; size_t v_ptr_3999_; uint8_t v___x_4000_; 
v_ptr_3998_ = lean_ctor_get_usize(v_bPtr_3993_, 1);
v_ptr_3999_ = lean_ctor_get_usize(v_bPtr_3994_, 1);
v___x_4000_ = lean_usize_dec_eq(v_ptr_3998_, v_ptr_3999_);
return v___x_4000_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg___boxed(lean_object* v_x_4001_, lean_object* v_x_4002_){
_start:
{
uint8_t v_res_4003_; lean_object* v_r_4004_; 
v_res_4003_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(v_x_4001_, v_x_4002_);
lean_dec_ref(v_x_4002_);
lean_dec_ref(v_x_4001_);
v_r_4004_ = lean_box(v_res_4003_);
return v_r_4004_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq(lean_object* v_00_u03c4_4005_, lean_object* v_inst_4006_, lean_object* v_x_4007_, lean_object* v_x_4008_){
_start:
{
uint8_t v___x_4009_; 
v___x_4009_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___redArg(v_x_4007_, v_x_4008_);
return v___x_4009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed(lean_object* v_00_u03c4_4010_, lean_object* v_inst_4011_, lean_object* v_x_4012_, lean_object* v_x_4013_){
_start:
{
uint8_t v_res_4014_; lean_object* v_r_4015_; 
v_res_4014_ = l_Lean_Fmt_instBEqBEqCacheKey_beq(v_00_u03c4_4010_, v_inst_4011_, v_x_4012_, v_x_4013_);
lean_dec_ref(v_x_4013_);
lean_dec_ref(v_x_4012_);
lean_dec_ref(v_inst_4011_);
v_r_4015_ = lean_box(v_res_4014_);
return v_r_4015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey___redArg(lean_object* v_inst_4016_){
_start:
{
lean_object* v___x_4017_; 
v___x_4017_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_4017_, 0, lean_box(0));
lean_closure_set(v___x_4017_, 1, v_inst_4016_);
return v___x_4017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey(lean_object* v_00_u03c4_4018_, lean_object* v_inst_4019_){
_start:
{
lean_object* v___x_4020_; 
v___x_4020_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_4020_, 0, lean_box(0));
lean_closure_set(v___x_4020_, 1, v_inst_4019_);
return v___x_4020_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(lean_object* v_t_4021_){
_start:
{
lean_object* v_aPtr_4022_; lean_object* v_bPtr_4023_; size_t v_ptr_4024_; size_t v_ptr_4025_; uint64_t v___x_4026_; uint64_t v___x_4027_; uint64_t v___x_4028_; 
v_aPtr_4022_ = lean_ctor_get(v_t_4021_, 0);
v_bPtr_4023_ = lean_ctor_get(v_t_4021_, 1);
v_ptr_4024_ = lean_ctor_get_usize(v_aPtr_4022_, 1);
v_ptr_4025_ = lean_ctor_get_usize(v_bPtr_4023_, 1);
v___x_4026_ = lean_usize_to_uint64(v_ptr_4024_);
v___x_4027_ = lean_usize_to_uint64(v_ptr_4025_);
v___x_4028_ = lean_uint64_mix_hash(v___x_4026_, v___x_4027_);
return v___x_4028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg___boxed(lean_object* v_t_4029_){
_start:
{
uint64_t v_res_4030_; lean_object* v_r_4031_; 
v_res_4030_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_t_4029_);
lean_dec_ref(v_t_4029_);
v_r_4031_ = lean_box_uint64(v_res_4030_);
return v_r_4031_;
}
}
LEAN_EXPORT uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash(lean_object* v_00_u03c4_4032_, lean_object* v_t_4033_){
_start:
{
uint64_t v___x_4034_; 
v___x_4034_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_t_4033_);
return v___x_4034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey_hash___boxed(lean_object* v_00_u03c4_4035_, lean_object* v_t_4036_){
_start:
{
uint64_t v_res_4037_; lean_object* v_r_4038_; 
v_res_4037_ = l_Lean_Fmt_instHashableBEqCacheKey_hash(v_00_u03c4_4035_, v_t_4036_);
lean_dec_ref(v_t_4036_);
v_r_4038_ = lean_box_uint64(v_res_4037_);
return v_r_4038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg(){
_start:
{
lean_object* v___x_4041_; 
v___x_4041_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
return v___x_4041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey___redArg___boxed(lean_object* v___dummy_4042_){
_start:
{
lean_object* v_res_4043_; 
v_res_4043_ = l_Lean_Fmt_instHashableBEqCacheKey___redArg();
return v_res_4043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instHashableBEqCacheKey(lean_object* v_00_u03c4_4044_){
_start:
{
lean_object* v___x_4045_; 
v___x_4045_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
return v___x_4045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__1___redArg(lean_object* v_a_4046_){
_start:
{
lean_object* v___x_4047_; 
v___x_4047_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_4046_);
return v___x_4047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__1(lean_object* v_00_u03c4_4048_, lean_object* v_a_4049_){
_start:
{
lean_object* v___x_4050_; 
v___x_4050_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_4049_);
return v___x_4050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__4___redArg(lean_object* v_b_4051_){
_start:
{
lean_object* v___x_4052_; 
v___x_4052_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_4051_);
return v___x_4052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized_unsafe__4(lean_object* v_00_u03c4_4053_, lean_object* v_b_4054_){
_start:
{
lean_object* v___x_4055_; 
v___x_4055_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_4054_);
return v___x_4055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(lean_object* v_inst_4056_, lean_object* v_inst_4057_, lean_object* v_a_4058_, lean_object* v_b_4059_, lean_object* v_a_4060_){
_start:
{
lean_object* v___y_4062_; lean_object* v_da1_4067_; lean_object* v_da2_4068_; lean_object* v_db1_4069_; lean_object* v_db2_4070_; lean_object* v___y_4071_; lean_object* v_sa_4078_; lean_object* v_sb_4079_; lean_object* v___y_4080_; 
switch(lean_obj_tag(v_a_4058_))
{
case 0:
{
lean_dec_ref(v_inst_4056_);
if (lean_obj_tag(v_b_4059_) == 0)
{
uint8_t v___x_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; 
v___x_4088_ = 1;
v___x_4089_ = lean_box(v___x_4088_);
v___x_4090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4090_, 0, v___x_4089_);
lean_ctor_set(v___x_4090_, 1, v_a_4060_);
return v___x_4090_;
}
else
{
lean_dec(v_b_4059_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 1:
{
lean_dec_ref(v_inst_4056_);
if (lean_obj_tag(v_b_4059_) == 1)
{
lean_object* v_f_4091_; lean_object* v_f_4092_; 
v_f_4091_ = lean_ctor_get(v_a_4058_, 1);
lean_inc_ref(v_f_4091_);
lean_dec_ref_known(v_a_4058_, 2);
v_f_4092_ = lean_ctor_get(v_b_4059_, 1);
lean_inc_ref(v_f_4092_);
lean_dec_ref_known(v_b_4059_, 2);
v_sa_4078_ = v_f_4091_;
v_sb_4079_ = v_f_4092_;
v___y_4080_ = v_a_4060_;
goto v___jp_4077_;
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 2:
{
lean_dec_ref(v_inst_4056_);
if (lean_obj_tag(v_b_4059_) == 2)
{
lean_object* v_s_4093_; lean_object* v_s_4094_; 
v_s_4093_ = lean_ctor_get(v_a_4058_, 1);
lean_inc_ref(v_s_4093_);
lean_dec_ref_known(v_a_4058_, 2);
v_s_4094_ = lean_ctor_get(v_b_4059_, 1);
lean_inc_ref(v_s_4094_);
lean_dec_ref_known(v_b_4059_, 2);
v_sa_4078_ = v_s_4093_;
v_sb_4079_ = v_s_4094_;
v___y_4080_ = v_a_4060_;
goto v___jp_4077_;
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 3:
{
if (lean_obj_tag(v_b_4059_) == 3)
{
lean_object* v_id_4095_; lean_object* v_d_4096_; lean_object* v_id_4097_; lean_object* v_d_4098_; uint8_t v___x_4099_; 
v_id_4095_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_id_4095_);
v_d_4096_ = lean_ctor_get(v_a_4058_, 2);
lean_inc(v_d_4096_);
lean_dec_ref_known(v_a_4058_, 3);
v_id_4097_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_id_4097_);
v_d_4098_ = lean_ctor_get(v_b_4059_, 2);
lean_inc(v_d_4098_);
lean_dec_ref_known(v_b_4059_, 3);
v___x_4099_ = lean_nat_dec_eq(v_id_4095_, v_id_4097_);
lean_dec(v_id_4097_);
lean_dec(v_id_4095_);
if (v___x_4099_ == 0)
{
lean_object* v___x_4100_; lean_object* v___x_4101_; 
lean_dec(v_d_4098_);
lean_dec(v_d_4096_);
lean_dec_ref(v_inst_4056_);
v___x_4100_ = lean_box(v___x_4099_);
v___x_4101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4101_, 0, v___x_4100_);
lean_ctor_set(v___x_4101_, 1, v_a_4060_);
return v___x_4101_;
}
else
{
lean_object* v___x_4102_; 
v___x_4102_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4096_, v_d_4098_, v_a_4060_);
return v___x_4102_;
}
}
else
{
lean_dec_ref_known(v_a_4058_, 3);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 4:
{
if (lean_obj_tag(v_b_4059_) == 4)
{
lean_object* v_d_4103_; lean_object* v_d_4104_; lean_object* v___x_4105_; 
v_d_4103_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_d_4103_);
lean_dec_ref_known(v_a_4058_, 2);
v_d_4104_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_d_4104_);
lean_dec_ref_known(v_b_4059_, 2);
v___x_4105_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4103_, v_d_4104_, v_a_4060_);
return v___x_4105_;
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 5:
{
if (lean_obj_tag(v_b_4059_) == 5)
{
lean_object* v_d_4106_; lean_object* v_d_4107_; lean_object* v___x_4108_; 
v_d_4106_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_d_4106_);
lean_dec_ref_known(v_a_4058_, 2);
v_d_4107_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_d_4107_);
lean_dec_ref_known(v_b_4059_, 2);
v___x_4108_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4106_, v_d_4107_, v_a_4060_);
return v___x_4108_;
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 6:
{
if (lean_obj_tag(v_b_4059_) == 6)
{
lean_object* v_n_4109_; uint8_t v_isCumulative_4110_; lean_object* v_d_4111_; lean_object* v_n_4112_; uint8_t v_isCumulative_4113_; lean_object* v_d_4114_; uint8_t v___x_4115_; 
v_n_4109_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_n_4109_);
v_isCumulative_4110_ = lean_ctor_get_uint8(v_a_4058_, sizeof(void*)*3 + 8);
v_d_4111_ = lean_ctor_get(v_a_4058_, 2);
lean_inc(v_d_4111_);
lean_dec_ref_known(v_a_4058_, 3);
v_n_4112_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_n_4112_);
v_isCumulative_4113_ = lean_ctor_get_uint8(v_b_4059_, sizeof(void*)*3 + 8);
v_d_4114_ = lean_ctor_get(v_b_4059_, 2);
lean_inc(v_d_4114_);
lean_dec_ref_known(v_b_4059_, 3);
v___x_4115_ = lean_nat_dec_eq(v_n_4109_, v_n_4112_);
lean_dec(v_n_4112_);
lean_dec(v_n_4109_);
if (v___x_4115_ == 0)
{
lean_dec(v_d_4114_);
lean_dec(v_d_4111_);
lean_dec_ref(v_inst_4056_);
goto v___jp_4084_;
}
else
{
if (v_isCumulative_4113_ == 0)
{
if (v_isCumulative_4110_ == 0)
{
lean_object* v___x_4116_; 
v___x_4116_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4111_, v_d_4114_, v_a_4060_);
return v___x_4116_;
}
else
{
lean_dec(v_d_4114_);
lean_dec(v_d_4111_);
lean_dec_ref(v_inst_4056_);
goto v___jp_4084_;
}
}
else
{
if (v_isCumulative_4110_ == 0)
{
lean_dec(v_d_4114_);
lean_dec(v_d_4111_);
lean_dec_ref(v_inst_4056_);
goto v___jp_4084_;
}
else
{
lean_object* v___x_4117_; 
v___x_4117_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4111_, v_d_4114_, v_a_4060_);
return v___x_4117_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_4058_, 3);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 7:
{
if (lean_obj_tag(v_b_4059_) == 7)
{
lean_object* v_d_4118_; lean_object* v_d_4119_; lean_object* v___x_4120_; 
v_d_4118_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_d_4118_);
lean_dec_ref_known(v_a_4058_, 2);
v_d_4119_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_d_4119_);
lean_dec_ref_known(v_b_4059_, 2);
v___x_4120_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4118_, v_d_4119_, v_a_4060_);
return v___x_4120_;
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 8:
{
if (lean_obj_tag(v_b_4059_) == 8)
{
uint8_t v_onlyNonCumulative_4121_; 
v_onlyNonCumulative_4121_ = lean_ctor_get_uint8(v_b_4059_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_4121_ == 0)
{
uint8_t v_onlyNonCumulative_4122_; 
v_onlyNonCumulative_4122_ = lean_ctor_get_uint8(v_a_4058_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_4122_ == 0)
{
lean_object* v_d_4123_; lean_object* v_d_4124_; lean_object* v___x_4125_; 
v_d_4123_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_d_4123_);
lean_dec_ref_known(v_a_4058_, 2);
v_d_4124_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_d_4124_);
lean_dec_ref_known(v_b_4059_, 2);
v___x_4125_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4123_, v_d_4124_, v_a_4060_);
return v___x_4125_;
}
else
{
lean_object* v___x_4126_; lean_object* v___x_4127_; 
lean_dec_ref_known(v_b_4059_, 2);
lean_dec_ref_known(v_a_4058_, 2);
lean_dec_ref(v_inst_4056_);
v___x_4126_ = lean_box(v_onlyNonCumulative_4121_);
v___x_4127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4127_, 0, v___x_4126_);
lean_ctor_set(v___x_4127_, 1, v_a_4060_);
return v___x_4127_;
}
}
else
{
uint8_t v_onlyNonCumulative_4128_; 
v_onlyNonCumulative_4128_ = lean_ctor_get_uint8(v_a_4058_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_4128_ == 0)
{
lean_object* v___x_4129_; lean_object* v___x_4130_; 
lean_dec_ref_known(v_b_4059_, 2);
lean_dec_ref_known(v_a_4058_, 2);
lean_dec_ref(v_inst_4056_);
v___x_4129_ = lean_box(v_onlyNonCumulative_4128_);
v___x_4130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4130_, 0, v___x_4129_);
lean_ctor_set(v___x_4130_, 1, v_a_4060_);
return v___x_4130_;
}
else
{
lean_object* v_d_4131_; lean_object* v_d_4132_; lean_object* v___x_4133_; 
v_d_4131_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_d_4131_);
lean_dec_ref_known(v_a_4058_, 2);
v_d_4132_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_d_4132_);
lean_dec_ref_known(v_b_4059_, 2);
v___x_4133_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4131_, v_d_4132_, v_a_4060_);
return v___x_4133_;
}
}
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 9:
{
if (lean_obj_tag(v_b_4059_) == 9)
{
lean_object* v_d_4134_; lean_object* v_d_4135_; lean_object* v___x_4136_; 
v_d_4134_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_d_4134_);
lean_dec_ref_known(v_a_4058_, 2);
v_d_4135_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_d_4135_);
lean_dec_ref_known(v_b_4059_, 2);
v___x_4136_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4134_, v_d_4135_, v_a_4060_);
return v___x_4136_;
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 10:
{
if (lean_obj_tag(v_b_4059_) == 10)
{
lean_object* v_d_4137_; lean_object* v_d_4138_; lean_object* v___x_4139_; 
v_d_4137_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_d_4137_);
lean_dec_ref_known(v_a_4058_, 2);
v_d_4138_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_d_4138_);
lean_dec_ref_known(v_b_4059_, 2);
v___x_4139_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4137_, v_d_4138_, v_a_4060_);
return v___x_4139_;
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 11:
{
if (lean_obj_tag(v_b_4059_) == 11)
{
lean_object* v_d_4140_; lean_object* v_d_4141_; lean_object* v___x_4142_; 
v_d_4140_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_d_4140_);
lean_dec_ref_known(v_a_4058_, 2);
v_d_4141_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_d_4141_);
lean_dec_ref_known(v_b_4059_, 2);
v___x_4142_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4140_, v_d_4141_, v_a_4060_);
return v___x_4142_;
}
else
{
lean_dec_ref_known(v_a_4058_, 2);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 12:
{
if (lean_obj_tag(v_b_4059_) == 12)
{
lean_object* v_p_4143_; lean_object* v_p_4144_; lean_object* v_d_4145_; lean_object* v_d_4146_; lean_object* v_id_4147_; lean_object* v_id_4148_; lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4158_; 
v_p_4143_ = lean_ctor_get(v_a_4058_, 1);
lean_inc_ref(v_p_4143_);
v_p_4144_ = lean_ctor_get(v_b_4059_, 1);
lean_inc_ref(v_p_4144_);
v_d_4145_ = lean_ctor_get(v_a_4058_, 2);
lean_inc(v_d_4145_);
lean_dec_ref_known(v_a_4058_, 3);
v_d_4146_ = lean_ctor_get(v_b_4059_, 2);
lean_inc(v_d_4146_);
lean_dec_ref_known(v_b_4059_, 3);
v_id_4147_ = lean_ctor_get(v_p_4143_, 1);
lean_inc(v_id_4147_);
lean_dec_ref(v_p_4143_);
v_id_4148_ = lean_ctor_get(v_p_4144_, 1);
v_isSharedCheck_4158_ = !lean_is_exclusive(v_p_4144_);
if (v_isSharedCheck_4158_ == 0)
{
lean_object* v_unused_4159_; 
v_unused_4159_ = lean_ctor_get(v_p_4144_, 0);
lean_dec(v_unused_4159_);
v___x_4150_ = v_p_4144_;
v_isShared_4151_ = v_isSharedCheck_4158_;
goto v_resetjp_4149_;
}
else
{
lean_inc(v_id_4148_);
lean_dec(v_p_4144_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4158_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
uint8_t v___x_4152_; 
v___x_4152_ = lean_name_eq(v_id_4147_, v_id_4148_);
lean_dec(v_id_4148_);
lean_dec(v_id_4147_);
if (v___x_4152_ == 0)
{
lean_object* v___x_4153_; lean_object* v___x_4155_; 
lean_dec(v_d_4146_);
lean_dec(v_d_4145_);
lean_dec_ref(v_inst_4056_);
v___x_4153_ = lean_box(v___x_4152_);
if (v_isShared_4151_ == 0)
{
lean_ctor_set(v___x_4150_, 1, v_a_4060_);
lean_ctor_set(v___x_4150_, 0, v___x_4153_);
v___x_4155_ = v___x_4150_;
goto v_reusejp_4154_;
}
else
{
lean_object* v_reuseFailAlloc_4156_; 
v_reuseFailAlloc_4156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4156_, 0, v___x_4153_);
lean_ctor_set(v_reuseFailAlloc_4156_, 1, v_a_4060_);
v___x_4155_ = v_reuseFailAlloc_4156_;
goto v_reusejp_4154_;
}
v_reusejp_4154_:
{
return v___x_4155_;
}
}
else
{
lean_object* v___x_4157_; 
lean_del_object(v___x_4150_);
v___x_4157_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4145_, v_d_4146_, v_a_4060_);
return v___x_4157_;
}
}
}
else
{
lean_dec_ref_known(v_a_4058_, 3);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 13:
{
if (lean_obj_tag(v_b_4059_) == 13)
{
lean_object* v_cost_4160_; lean_object* v_d_4161_; lean_object* v_cost_4162_; lean_object* v_d_4163_; lean_object* v___x_4164_; uint8_t v___x_4165_; 
v_cost_4160_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_cost_4160_);
v_d_4161_ = lean_ctor_get(v_a_4058_, 2);
lean_inc(v_d_4161_);
lean_dec_ref_known(v_a_4058_, 3);
v_cost_4162_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_cost_4162_);
v_d_4163_ = lean_ctor_get(v_b_4059_, 2);
lean_inc(v_d_4163_);
lean_dec_ref_known(v_b_4059_, 3);
lean_inc_ref(v_inst_4056_);
v___x_4164_ = lean_apply_2(v_inst_4056_, v_cost_4160_, v_cost_4162_);
v___x_4165_ = lean_unbox(v___x_4164_);
if (v___x_4165_ == 0)
{
lean_object* v___x_4166_; 
lean_dec(v_d_4163_);
lean_dec(v_d_4161_);
lean_dec_ref(v_inst_4056_);
v___x_4166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4166_, 0, v___x_4164_);
lean_ctor_set(v___x_4166_, 1, v_a_4060_);
return v___x_4166_;
}
else
{
lean_object* v___x_4167_; 
v___x_4167_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_d_4161_, v_d_4163_, v_a_4060_);
return v___x_4167_;
}
}
else
{
lean_dec_ref_known(v_a_4058_, 3);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
case 14:
{
if (lean_obj_tag(v_b_4059_) == 14)
{
lean_object* v_a_4168_; lean_object* v_b_4169_; lean_object* v_a_4170_; lean_object* v_b_4171_; 
v_a_4168_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_a_4168_);
v_b_4169_ = lean_ctor_get(v_a_4058_, 2);
lean_inc(v_b_4169_);
lean_dec_ref_known(v_a_4058_, 3);
v_a_4170_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_a_4170_);
v_b_4171_ = lean_ctor_get(v_b_4059_, 2);
lean_inc(v_b_4171_);
lean_dec_ref_known(v_b_4059_, 3);
v_da1_4067_ = v_a_4168_;
v_da2_4068_ = v_b_4169_;
v_db1_4069_ = v_a_4170_;
v_db2_4070_ = v_b_4171_;
v___y_4071_ = v_a_4060_;
goto v___jp_4066_;
}
else
{
lean_dec_ref_known(v_a_4058_, 3);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
default: 
{
if (lean_obj_tag(v_b_4059_) == 15)
{
lean_object* v_a_4172_; lean_object* v_b_4173_; lean_object* v_a_4174_; lean_object* v_b_4175_; 
v_a_4172_ = lean_ctor_get(v_a_4058_, 1);
lean_inc(v_a_4172_);
v_b_4173_ = lean_ctor_get(v_a_4058_, 2);
lean_inc(v_b_4173_);
lean_dec_ref_known(v_a_4058_, 3);
v_a_4174_ = lean_ctor_get(v_b_4059_, 1);
lean_inc(v_a_4174_);
v_b_4175_ = lean_ctor_get(v_b_4059_, 2);
lean_inc(v_b_4175_);
lean_dec_ref_known(v_b_4059_, 3);
v_da1_4067_ = v_a_4172_;
v_da2_4068_ = v_b_4173_;
v_db1_4069_ = v_a_4174_;
v_db2_4070_ = v_b_4175_;
v___y_4071_ = v_a_4060_;
goto v___jp_4066_;
}
else
{
lean_dec_ref_known(v_a_4058_, 3);
lean_dec(v_b_4059_);
lean_dec_ref(v_inst_4056_);
v___y_4062_ = v_a_4060_;
goto v___jp_4061_;
}
}
}
v___jp_4061_:
{
uint8_t v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; 
v___x_4063_ = 0;
v___x_4064_ = lean_box(v___x_4063_);
v___x_4065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4065_, 0, v___x_4064_);
lean_ctor_set(v___x_4065_, 1, v___y_4062_);
return v___x_4065_;
}
v___jp_4066_:
{
lean_object* v___x_4072_; lean_object* v_fst_4073_; uint8_t v___x_4074_; 
lean_inc_ref(v_inst_4056_);
v___x_4072_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_da1_4067_, v_db1_4069_, v___y_4071_);
v_fst_4073_ = lean_ctor_get(v___x_4072_, 0);
v___x_4074_ = lean_unbox(v_fst_4073_);
if (v___x_4074_ == 0)
{
lean_dec(v_db2_4070_);
lean_dec(v_da2_4068_);
lean_dec_ref(v_inst_4056_);
return v___x_4072_;
}
else
{
lean_object* v_snd_4075_; lean_object* v___x_4076_; 
v_snd_4075_ = lean_ctor_get(v___x_4072_, 1);
lean_inc(v_snd_4075_);
lean_dec_ref(v___x_4072_);
v___x_4076_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4056_, v_inst_4057_, v_da2_4068_, v_db2_4070_, v_snd_4075_);
return v___x_4076_;
}
}
v___jp_4077_:
{
uint8_t v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; 
v___x_4081_ = lean_string_dec_eq(v_sa_4078_, v_sb_4079_);
lean_dec_ref(v_sb_4079_);
lean_dec_ref(v_sa_4078_);
v___x_4082_ = lean_box(v___x_4081_);
v___x_4083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4083_, 0, v___x_4082_);
lean_ctor_set(v___x_4083_, 1, v___y_4080_);
return v___x_4083_;
}
v___jp_4084_:
{
uint8_t v___x_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; 
v___x_4085_ = 0;
v___x_4086_ = lean_box(v___x_4085_);
v___x_4087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4087_, 0, v___x_4086_);
lean_ctor_set(v___x_4087_, 1, v_a_4060_);
return v___x_4087_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(lean_object* v_inst_4176_, lean_object* v_inst_4177_, lean_object* v_a_4178_, lean_object* v_b_4179_, lean_object* v_a_4180_){
_start:
{
lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v_cacheKey_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; 
lean_inc(v_a_4178_);
v___x_4181_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_4178_);
lean_inc(v_b_4179_);
v___x_4182_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_4179_);
v_cacheKey_4183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cacheKey_4183_, 0, v___x_4181_);
lean_ctor_set(v_cacheKey_4183_, 1, v___x_4182_);
lean_inc_ref(v_inst_4176_);
v___x_4184_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqBEqCacheKey_beq___boxed), 4, 2);
lean_closure_set(v___x_4184_, 0, lean_box(0));
lean_closure_set(v___x_4184_, 1, v_inst_4176_);
v___x_4185_ = ((lean_object*)(l_Lean_Fmt_instHashableBEqCacheKey___redArg___closed__0));
lean_inc_ref(v_cacheKey_4183_);
lean_inc_ref(v___x_4184_);
v___x_4186_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_4184_, v___x_4185_, v_a_4180_, v_cacheKey_4183_);
if (lean_obj_tag(v___x_4186_) == 1)
{
lean_object* v_val_4187_; lean_object* v___x_4188_; 
lean_dec_ref(v___x_4184_);
lean_dec_ref_known(v_cacheKey_4183_, 2);
lean_dec(v_b_4179_);
lean_dec(v_a_4178_);
lean_dec_ref(v_inst_4176_);
v_val_4187_ = lean_ctor_get(v___x_4186_, 0);
lean_inc(v_val_4187_);
lean_dec_ref_known(v___x_4186_, 1);
v___x_4188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4188_, 0, v_val_4187_);
lean_ctor_set(v___x_4188_, 1, v_a_4180_);
return v___x_4188_;
}
else
{
lean_object* v___x_4189_; lean_object* v_fst_4190_; lean_object* v_snd_4191_; lean_object* v___x_4193_; uint8_t v_isShared_4194_; uint8_t v_isSharedCheck_4199_; 
lean_dec(v___x_4186_);
v___x_4189_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_4176_, v_inst_4177_, v_a_4178_, v_b_4179_, v_a_4180_);
v_fst_4190_ = lean_ctor_get(v___x_4189_, 0);
v_snd_4191_ = lean_ctor_get(v___x_4189_, 1);
v_isSharedCheck_4199_ = !lean_is_exclusive(v___x_4189_);
if (v_isSharedCheck_4199_ == 0)
{
v___x_4193_ = v___x_4189_;
v_isShared_4194_ = v_isSharedCheck_4199_;
goto v_resetjp_4192_;
}
else
{
lean_inc(v_snd_4191_);
lean_inc(v_fst_4190_);
lean_dec(v___x_4189_);
v___x_4193_ = lean_box(0);
v_isShared_4194_ = v_isSharedCheck_4199_;
goto v_resetjp_4192_;
}
v_resetjp_4192_:
{
lean_object* v___x_4195_; lean_object* v___x_4197_; 
lean_inc(v_fst_4190_);
v___x_4195_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_4184_, v___x_4185_, v_snd_4191_, v_cacheKey_4183_, v_fst_4190_);
if (v_isShared_4194_ == 0)
{
lean_ctor_set(v___x_4193_, 1, v___x_4195_);
v___x_4197_ = v___x_4193_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4198_; 
v_reuseFailAlloc_4198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4198_, 0, v_fst_4190_);
lean_ctor_set(v_reuseFailAlloc_4198_, 1, v___x_4195_);
v___x_4197_ = v_reuseFailAlloc_4198_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
return v___x_4197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg___boxed(lean_object* v_inst_4200_, lean_object* v_inst_4201_, lean_object* v_a_4202_, lean_object* v_b_4203_, lean_object* v_a_4204_){
_start:
{
lean_object* v_res_4205_; 
v_res_4205_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4200_, v_inst_4201_, v_a_4202_, v_b_4203_, v_a_4204_);
lean_dec_ref(v_inst_4201_);
return v_res_4205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg___boxed(lean_object* v_inst_4206_, lean_object* v_inst_4207_, lean_object* v_a_4208_, lean_object* v_b_4209_, lean_object* v_a_4210_){
_start:
{
lean_object* v_res_4211_; 
v_res_4211_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_4206_, v_inst_4207_, v_a_4208_, v_b_4209_, v_a_4210_);
lean_dec_ref(v_inst_4207_);
return v_res_4211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized(lean_object* v_00_u03c4_4212_, lean_object* v_inst_4213_, lean_object* v_inst_4214_, lean_object* v_a_4215_, lean_object* v_b_4216_, lean_object* v_a_4217_){
_start:
{
lean_object* v___x_4218_; 
v___x_4218_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4213_, v_inst_4214_, v_a_4215_, v_b_4216_, v_a_4217_);
return v___x_4218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___boxed(lean_object* v_00_u03c4_4219_, lean_object* v_inst_4220_, lean_object* v_inst_4221_, lean_object* v_a_4222_, lean_object* v_b_4223_, lean_object* v_a_4224_){
_start:
{
lean_object* v_res_4225_; 
v_res_4225_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized(v_00_u03c4_4219_, v_inst_4220_, v_inst_4221_, v_a_4222_, v_b_4223_, v_a_4224_);
lean_dec_ref(v_inst_4221_);
return v_res_4225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go(lean_object* v_00_u03c4_4226_, lean_object* v_inst_4227_, lean_object* v_inst_4228_, lean_object* v_a_4229_, lean_object* v_b_4230_, lean_object* v_a_4231_){
_start:
{
lean_object* v___x_4232_; 
v___x_4232_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___redArg(v_inst_4227_, v_inst_4228_, v_a_4229_, v_b_4230_, v_a_4231_);
return v___x_4232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___boxed(lean_object* v_00_u03c4_4233_, lean_object* v_inst_4234_, lean_object* v_inst_4235_, lean_object* v_a_4236_, lean_object* v_b_4237_, lean_object* v_a_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go(v_00_u03c4_4233_, v_inst_4234_, v_inst_4235_, v_a_4236_, v_b_4237_, v_a_4238_);
lean_dec_ref(v_inst_4235_);
return v_res_4239_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___redArg___closed__0(void){
_start:
{
lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; 
v___x_4240_ = lean_box(0);
v___x_4241_ = lean_unsigned_to_nat(16u);
v___x_4242_ = lean_mk_array(v___x_4241_, v___x_4240_);
return v___x_4242_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___redArg___closed__1(void){
_start:
{
lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; 
v___x_4243_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___redArg___closed__0, &l_Lean_Fmt_Doc_beq___redArg___closed__0_once, _init_l_Lean_Fmt_Doc_beq___redArg___closed__0);
v___x_4244_ = lean_unsigned_to_nat(0u);
v___x_4245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4245_, 0, v___x_4244_);
lean_ctor_set(v___x_4245_, 1, v___x_4243_);
return v___x_4245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___redArg(lean_object* v_inst_4246_, lean_object* v_inst_4247_, lean_object* v_a_4248_, lean_object* v_b_4249_){
_start:
{
lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v_fst_4252_; 
v___x_4250_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___redArg___closed__1, &l_Lean_Fmt_Doc_beq___redArg___closed__1_once, _init_l_Lean_Fmt_Doc_beq___redArg___closed__1);
v___x_4251_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___redArg(v_inst_4246_, v_inst_4247_, v_a_4248_, v_b_4249_, v___x_4250_);
v_fst_4252_ = lean_ctor_get(v___x_4251_, 0);
lean_inc(v_fst_4252_);
lean_dec_ref(v___x_4251_);
return v_fst_4252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___redArg___boxed(lean_object* v_inst_4253_, lean_object* v_inst_4254_, lean_object* v_a_4255_, lean_object* v_b_4256_){
_start:
{
lean_object* v_res_4257_; 
v_res_4257_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_4253_, v_inst_4254_, v_a_4255_, v_b_4256_);
lean_dec_ref(v_inst_4254_);
return v_res_4257_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq(lean_object* v_00_u03c4_4258_, lean_object* v_inst_4259_, lean_object* v_inst_4260_, lean_object* v_a_4261_, lean_object* v_b_4262_){
_start:
{
lean_object* v___x_4263_; uint8_t v___x_4264_; 
v___x_4263_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_4259_, v_inst_4260_, v_a_4261_, v_b_4262_);
v___x_4264_ = lean_unbox(v___x_4263_);
lean_dec(v___x_4263_);
return v___x_4264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___boxed(lean_object* v_00_u03c4_4265_, lean_object* v_inst_4266_, lean_object* v_inst_4267_, lean_object* v_a_4268_, lean_object* v_b_4269_){
_start:
{
uint8_t v_res_4270_; lean_object* v_r_4271_; 
v_res_4270_ = l_Lean_Fmt_Doc_beq(v_00_u03c4_4265_, v_inst_4266_, v_inst_4267_, v_a_4268_, v_b_4269_);
lean_dec_ref(v_inst_4267_);
v_r_4271_ = lean_box(v_res_4270_);
return v_r_4271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0(lean_object* v_inst_4272_, lean_object* v_inst_4273_, lean_object* v_a_4274_, lean_object* v_b_4275_){
_start:
{
lean_object* v___x_4276_; 
v___x_4276_ = l_Lean_Fmt_Doc_beq___redArg(v_inst_4272_, v_inst_4273_, v_a_4274_, v_b_4275_);
return v___x_4276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed(lean_object* v_inst_4277_, lean_object* v_inst_4278_, lean_object* v_a_4279_, lean_object* v_b_4280_){
_start:
{
lean_object* v_res_4281_; 
v_res_4281_ = l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0(v_inst_4277_, v_inst_4278_, v_a_4279_, v_b_4280_);
lean_dec_ref(v_inst_4278_);
return v_res_4281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable___redArg(lean_object* v_inst_4282_, lean_object* v_inst_4283_){
_start:
{
lean_object* v___f_4284_; 
v___f_4284_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4284_, 0, v_inst_4282_);
lean_closure_set(v___f_4284_, 1, v_inst_4283_);
return v___f_4284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqDocOfHashable(lean_object* v_00_u03c4_4285_, lean_object* v_inst_4286_, lean_object* v_inst_4287_){
_start:
{
lean_object* v___f_4288_; 
v___f_4288_ = lean_alloc_closure((void*)(l_Lean_Fmt_instBEqDocOfHashable___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4288_, 0, v_inst_4286_);
lean_closure_set(v___f_4288_, 1, v_inst_4287_);
return v___f_4288_;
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
