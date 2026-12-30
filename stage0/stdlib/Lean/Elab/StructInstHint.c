// Lean compiler output
// Module: Lean.Elab.StructInstHint
// Imports: public import Lean.Meta.Hint import Init.Data.String.OrderInstances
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_utf8PosToLspPos(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getSepArgs(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_PrettyPrinter_delab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_ppCategory(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_pp_mvars;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_Tactic_TryThis_format_inputWidth;
lean_object* l_Lean_Syntax_ofRange(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_List_replicateTR___redArg(lean_object*, lean_object*);
lean_object* lean_string_mk(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
size_t lean_usize_of_nat(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
static const lean_string_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__0 = (const lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__1 = (const lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__2 = (const lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structInst"};
static const lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__3 = (const lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(50, 43, 73, 62, 118, 124, 31, 28)}};
static const lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4 = (const lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 221, 19, 63, 207, 193, 180, 154)}};
static const lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__5(lean_object*);
static const lean_string_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Add missing fields"};
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__0 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__0_value)}};
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__1 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__1_value;
static const lean_string_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Add missing fields:"};
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__2 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3;
static const lean_string_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__4 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__4_value)}};
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__5 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__5_value;
static const lean_string_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__6 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__6_value;
static const lean_string_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__7 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__7_value;
static const lean_string_object l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__8 = (const lean_object*)&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9;
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed__const__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_StructInst_mkMissingFieldsHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f(lean_object* v_stx_10_){
_start:
{
lean_object* v___y_12_; lean_object* v___y_13_; uint8_t v___y_14_; lean_object* v___y_15_; lean_object* v___y_16_; lean_object* v___y_17_; lean_object* v___y_18_; lean_object* v___y_19_; uint8_t v___y_23_; lean_object* v___y_24_; uint8_t v___y_25_; lean_object* v___y_26_; lean_object* v___y_27_; lean_object* v___y_28_; lean_object* v___y_29_; lean_object* v___y_30_; lean_object* v_fst_39_; uint8_t v_snd_40_; lean_object* v___x_67_; 
v___x_67_ = l_Lean_Syntax_getHeadInfo(v_stx_10_);
if (lean_obj_tag(v___x_67_) == 0)
{
lean_object* v___x_68_; lean_object* v___x_69_; uint8_t v___x_70_; 
lean_dec_ref_known(v___x_67_, 4);
lean_inc(v_stx_10_);
v___x_68_ = l_Lean_Syntax_getKind(v_stx_10_);
v___x_69_ = ((lean_object*)(l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f___closed__4));
v___x_70_ = lean_name_eq(v___x_68_, v___x_69_);
lean_dec(v___x_68_);
if (v___x_70_ == 0)
{
lean_object* v___x_71_; 
lean_dec(v_stx_10_);
v___x_71_ = lean_box(0);
return v___x_71_;
}
else
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_72_ = lean_unsigned_to_nat(1u);
v___x_73_ = l_Lean_Syntax_getArg(v_stx_10_, v___x_72_);
v___x_74_ = l_Lean_Syntax_getArg(v___x_73_, v___x_72_);
lean_dec(v___x_73_);
if (lean_obj_tag(v___x_74_) == 0)
{
lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_75_ = lean_unsigned_to_nat(0u);
v___x_76_ = l_Lean_Syntax_getArg(v_stx_10_, v___x_75_);
v___x_77_ = 0;
v_fst_39_ = v___x_76_;
v_snd_40_ = v___x_77_;
goto v___jp_38_;
}
else
{
v_fst_39_ = v___x_74_;
v_snd_40_ = v___x_70_;
goto v___jp_38_;
}
}
}
else
{
lean_object* v___x_78_; 
lean_dec(v___x_67_);
lean_dec(v_stx_10_);
v___x_78_ = lean_box(0);
return v___x_78_;
}
v___jp_11_:
{
lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_20_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_20_, 0, v___y_17_);
lean_ctor_set(v___x_20_, 1, v___y_19_);
lean_ctor_set(v___x_20_, 2, v___y_16_);
lean_ctor_set(v___x_20_, 3, v___y_15_);
lean_ctor_set(v___x_20_, 4, v___y_18_);
lean_ctor_set(v___x_20_, 5, v___y_13_);
lean_ctor_set(v___x_20_, 6, v___y_12_);
lean_ctor_set_uint8(v___x_20_, sizeof(void*)*7, v___y_14_);
v___x_21_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_21_, 0, v___x_20_);
return v___x_21_;
}
v___jp_22_:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v___x_34_; 
v___x_31_ = lean_array_get_size(v___y_29_);
v___x_32_ = lean_unsigned_to_nat(1u);
v___x_33_ = lean_nat_sub(v___x_31_, v___x_32_);
v___x_34_ = lean_nat_dec_lt(v___x_33_, v___x_31_);
if (v___x_34_ == 0)
{
lean_object* v___x_35_; 
lean_dec(v___x_33_);
lean_dec_ref(v___y_29_);
v___x_35_ = lean_box(0);
v___y_12_ = v___y_24_;
v___y_13_ = v___y_26_;
v___y_14_ = v___y_25_;
v___y_15_ = v___y_27_;
v___y_16_ = v___x_31_;
v___y_17_ = v___y_30_;
v___y_18_ = v___y_28_;
v___y_19_ = v___x_35_;
goto v___jp_11_;
}
else
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = lean_array_fget(v___y_29_, v___x_33_);
lean_dec(v___x_33_);
lean_dec_ref(v___y_29_);
v___x_37_ = l_Lean_Syntax_getTailPos_x3f(v___x_36_, v___y_23_);
lean_dec(v___x_36_);
v___y_12_ = v___y_24_;
v___y_13_ = v___y_26_;
v___y_14_ = v___y_25_;
v___y_15_ = v___y_27_;
v___y_16_ = v___x_31_;
v___y_17_ = v___y_30_;
v___y_18_ = v___y_28_;
v___y_19_ = v___x_37_;
goto v___jp_11_;
}
}
v___jp_38_:
{
uint8_t v___x_41_; lean_object* v___x_42_; 
v___x_41_ = 0;
v___x_42_ = l_Lean_Syntax_getPos_x3f(v_fst_39_, v___x_41_);
if (!lean_is_scalar(v___x_42_))
{
lean_object* v_val_44_; lean_object* v___x_45_; 
v_val_44_ = lean_ctor_get(v___x_42_, 0);
lean_inc(v_val_44_);
lean_dec_ref_known(v___x_42_, 1);
v___x_45_ = l_Lean_Syntax_getTailPos_x3f(v_fst_39_, v___x_41_);
lean_dec(v_fst_39_);
if (!lean_is_scalar(v___x_45_))
{
lean_object* v_val_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v_val_47_ = lean_ctor_get(v___x_45_, 0);
lean_inc(v_val_47_);
lean_dec_ref_known(v___x_45_, 1);
v___x_48_ = lean_unsigned_to_nat(0u);
v___x_49_ = l_Lean_Syntax_getArg(v_stx_10_, v___x_48_);
v___x_50_ = l_Lean_Syntax_getPos_x3f(v___x_49_, v___x_41_);
lean_dec(v___x_49_);
if (!lean_is_scalar(v___x_50_))
{
lean_object* v_val_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v_val_52_ = lean_ctor_get(v___x_50_, 0);
lean_inc(v_val_52_);
lean_dec_ref_known(v___x_50_, 1);
v___x_53_ = lean_unsigned_to_nat(5u);
v___x_54_ = l_Lean_Syntax_getArg(v_stx_10_, v___x_53_);
v___x_55_ = l_Lean_Syntax_getPos_x3f(v___x_54_, v___x_41_);
lean_dec(v___x_54_);
if (!lean_is_scalar(v___x_55_))
{
lean_object* v_val_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; uint8_t v___x_63_; 
v_val_57_ = lean_ctor_get(v___x_55_, 0);
lean_inc(v_val_57_);
lean_dec_ref_known(v___x_55_, 1);
v___x_58_ = lean_unsigned_to_nat(2u);
v___x_59_ = l_Lean_Syntax_getArg(v_stx_10_, v___x_58_);
lean_dec(v_stx_10_);
v___x_60_ = l_Lean_Syntax_getArg(v___x_59_, v___x_48_);
lean_dec(v___x_59_);
v___x_61_ = l_Lean_Syntax_getSepArgs(v___x_60_);
lean_dec(v___x_60_);
v___x_62_ = lean_array_get_size(v___x_61_);
v___x_63_ = lean_nat_dec_lt(v___x_48_, v___x_62_);
if (v___x_63_ == 0)
{
lean_object* v___x_64_; 
v___x_64_ = lean_box(0);
v___y_23_ = v___x_41_;
v___y_24_ = v_val_57_;
v___y_25_ = v_snd_40_;
v___y_26_ = v_val_47_;
v___y_27_ = v_val_52_;
v___y_28_ = v_val_44_;
v___y_29_ = v___x_61_;
v___y_30_ = v___x_64_;
goto v___jp_22_;
}
else
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_array_fget_borrowed(v___x_61_, v___x_48_);
v___x_66_ = l_Lean_Syntax_getPos_x3f(v___x_65_, v___x_41_);
v___y_23_ = v___x_41_;
v___y_24_ = v_val_57_;
v___y_25_ = v_snd_40_;
v___y_26_ = v_val_47_;
v___y_27_ = v_val_52_;
v___y_28_ = v_val_44_;
v___y_29_ = v___x_61_;
v___y_30_ = v___x_66_;
goto v___jp_22_;
}
}
else
{
lean_object* v___x_56_; 
lean_dec(v_val_52_);
lean_dec(v_val_47_);
lean_dec(v_val_44_);
lean_dec(v_stx_10_);
v___x_56_ = lean_box(0);
return v___x_56_;
}
}
else
{
lean_object* v___x_51_; 
lean_dec(v_val_47_);
lean_dec(v_val_44_);
lean_dec(v_stx_10_);
v___x_51_ = lean_box(0);
return v___x_51_;
}
}
else
{
lean_object* v___x_46_; 
lean_dec(v_val_44_);
lean_dec(v_stx_10_);
v___x_46_ = lean_box(0);
return v___x_46_;
}
}
else
{
lean_object* v___x_43_; 
lean_dec(v_fst_39_);
lean_dec(v_stx_10_);
v___x_43_ = lean_box(0);
return v___x_43_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___redArg(lean_object* v___x_79_, lean_object* v___x_80_, lean_object* v_s_81_, lean_object* v_a_82_, lean_object* v_b_83_){
_start:
{
lean_object* v___x_84_; uint8_t v_decide_85_; 
v___x_84_ = lean_nat_sub(v___x_79_, v___x_80_);
v_decide_85_ = lean_nat_dec_eq(v_a_82_, v___x_84_);
lean_dec(v___x_84_);
if (v_decide_85_ == 0)
{
lean_object* v___x_86_; uint32_t v___x_87_; uint32_t v___x_88_; uint8_t v___x_89_; 
v___x_86_ = lean_nat_add(v___x_80_, v_a_82_);
v___x_87_ = lean_string_utf8_get_fast(v_s_81_, v___x_86_);
v___x_88_ = 10;
v___x_89_ = lean_uint32_dec_eq(v___x_87_, v___x_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
lean_dec(v_a_82_);
v___x_90_ = lean_box(0);
v___x_91_ = lean_string_utf8_next_fast(v_s_81_, v___x_86_);
lean_dec(v___x_86_);
v___x_92_ = lean_nat_sub(v___x_91_, v___x_80_);
v_a_82_ = v___x_92_;
v_b_83_ = v___x_90_;
goto _start;
}
else
{
lean_object* v___x_94_; 
lean_dec(v___x_86_);
v___x_94_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_94_, 0, v_a_82_);
return v___x_94_;
}
}
else
{
lean_dec(v_a_82_);
lean_inc(v_b_83_);
return v_b_83_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___redArg___boxed(lean_object* v___x_95_, lean_object* v___x_96_, lean_object* v_s_97_, lean_object* v_a_98_, lean_object* v_b_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___redArg(v___x_95_, v___x_96_, v_s_97_, v_a_98_, v_b_99_);
lean_dec(v_b_99_);
lean_dec_ref(v_s_97_);
lean_dec(v___x_96_);
lean_dec(v___x_95_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd(lean_object* v_s_101_, lean_object* v_p_102_){
_start:
{
lean_object* v_searcher_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v_searcher_103_ = lean_unsigned_to_nat(0u);
v___x_104_ = lean_string_utf8_byte_size(v_s_101_);
lean_inc_ref(v_s_101_);
v___x_105_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_105_, 0, v_s_101_);
lean_ctor_set(v___x_105_, 1, v_searcher_103_);
lean_ctor_set(v___x_105_, 2, v___x_104_);
v___x_106_ = l_String_Slice_pos_x21(v___x_105_, v_p_102_);
lean_dec_ref_known(v___x_105_, 3);
v___x_107_ = lean_box(0);
v___x_108_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___redArg(v___x_104_, v___x_106_, v_s_101_, v_searcher_103_, v___x_107_);
lean_dec_ref(v_s_101_);
if (!lean_is_scalar(v___x_108_))
{
lean_object* v_val_111_; lean_object* v___x_112_; 
v_val_111_ = lean_ctor_get(v___x_108_, 0);
lean_inc(v_val_111_);
lean_dec_ref_known(v___x_108_, 1);
v___x_112_ = lean_nat_add(v___x_106_, v_val_111_);
lean_dec(v_val_111_);
lean_dec(v___x_106_);
return v___x_112_;
}
else
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = lean_nat_sub(v___x_104_, v___x_106_);
v___x_110_ = lean_nat_add(v___x_106_, v___x_109_);
lean_dec(v___x_109_);
lean_dec(v___x_106_);
return v___x_110_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd___boxed(lean_object* v_s_113_, lean_object* v_p_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd(v_s_113_, v_p_114_);
lean_dec(v_p_114_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0(lean_object* v___x_116_, lean_object* v___x_117_, lean_object* v___x_118_, lean_object* v_s_119_, lean_object* v_inst_120_, lean_object* v_R_121_, lean_object* v_a_122_, lean_object* v_b_123_, lean_object* v_c_124_){
_start:
{
lean_object* v___x_125_; 
v___x_125_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___redArg(v___x_116_, v___x_117_, v_s_119_, v_a_122_, v_b_123_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0___boxed(lean_object* v___x_126_, lean_object* v___x_127_, lean_object* v___x_128_, lean_object* v_s_129_, lean_object* v_inst_130_, lean_object* v_R_131_, lean_object* v_a_132_, lean_object* v_b_133_, lean_object* v_c_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd_spec__0(v___x_126_, v___x_127_, v___x_128_, v_s_129_, v_inst_130_, v_R_131_, v_a_132_, v_b_133_, v_c_134_);
lean_dec(v_b_133_);
lean_dec_ref(v_s_129_);
lean_dec_ref(v___x_128_);
lean_dec(v___x_127_);
lean_dec(v___x_126_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(lean_object* v_stx_139_, lean_object* v_view_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_numFields_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v_numFields_143_ = lean_ctor_get(v_view_140_, 2);
v___x_144_ = lean_unsigned_to_nat(2u);
v___x_145_ = lean_nat_dec_le(v___x_144_, v_numFields_143_);
if (v___x_145_ == 0)
{
uint8_t v_tag_146_; lean_object* v___x_147_; 
v_tag_146_ = 0;
v___x_147_ = lean_box(v___x_145_);
struct lean_results_1 _res = {v___x_147_, v_tag_146_};
return _res;
}
else
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v_rawFields_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v_lastInterveningSepIdx_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v___x_148_ = l_Lean_Syntax_getArg(v_stx_139_, v___x_144_);
v___x_149_ = lean_unsigned_to_nat(0u);
v_rawFields_150_ = l_Lean_Syntax_getArg(v___x_148_, v___x_149_);
lean_dec(v___x_148_);
v___x_151_ = l_Lean_Syntax_getNumArgs(v_rawFields_150_);
v___x_152_ = lean_nat_sub(v___x_151_, v___x_144_);
v___x_153_ = lean_unsigned_to_nat(1u);
v___x_154_ = lean_nat_add(v___x_151_, v___x_153_);
lean_dec(v___x_151_);
v___x_155_ = lean_nat_mod(v___x_154_, v___x_144_);
lean_dec(v___x_154_);
v_lastInterveningSepIdx_156_ = lean_nat_sub(v___x_152_, v___x_155_);
lean_dec(v___x_155_);
lean_dec(v___x_152_);
v___x_157_ = l_Lean_Syntax_getArg(v_rawFields_150_, v_lastInterveningSepIdx_156_);
v___x_158_ = l_Lean_Syntax_getKind(v___x_157_);
v___x_159_ = ((lean_object*)(l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___closed__1));
v___x_160_ = lean_name_eq(v___x_158_, v___x_159_);
lean_dec(v___x_158_);
if (v___x_160_ == 0)
{
uint8_t v_tag_161_; lean_object* v___x_162_; 
lean_dec(v_lastInterveningSepIdx_156_);
lean_dec(v_rawFields_150_);
v_tag_161_ = 0;
v___x_162_ = lean_box(v___x_160_);
struct lean_results_1 _res = {v___x_162_, v_tag_161_};
return _res;
}
else
{
lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; lean_object* v___x_166_; 
v___x_163_ = lean_nat_sub(v_lastInterveningSepIdx_156_, v___x_153_);
v___x_164_ = l_Lean_Syntax_getArg(v_rawFields_150_, v___x_163_);
lean_dec(v___x_163_);
v___x_165_ = 0;
v___x_166_ = l_Lean_Syntax_getPos_x3f(v___x_164_, v___x_165_);
lean_dec(v___x_164_);
if (lean_obj_tag(v___x_166_) == 1)
{
lean_object* v_val_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; 
v_val_167_ = lean_ctor_get(v___x_166_, 0);
lean_inc(v_val_167_);
lean_dec_ref_known(v___x_166_, 1);
v___x_168_ = lean_nat_add(v_lastInterveningSepIdx_156_, v___x_153_);
lean_dec(v_lastInterveningSepIdx_156_);
v___x_169_ = l_Lean_Syntax_getArg(v_rawFields_150_, v___x_168_);
lean_dec(v___x_168_);
lean_dec(v_rawFields_150_);
v___x_170_ = l_Lean_Syntax_getPos_x3f(v___x_169_, v___x_165_);
if (lean_obj_tag(v___x_170_) == 1)
{
lean_object* v_val_171_; lean_object* v___x_172_; 
v_val_171_ = lean_ctor_get(v___x_170_, 0);
lean_inc(v_val_171_);
lean_dec_ref_known(v___x_170_, 1);
v___x_172_ = l_Lean_Syntax_getTailPos_x3f(v___x_169_, v___x_165_);
lean_dec(v___x_169_);
if (lean_obj_tag(v___x_172_) == 1)
{
lean_object* v_toCold_173_; lean_object* v_fileMap_174_; lean_object* v___x_175_; lean_object* v_line_176_; lean_object* v_character_177_; lean_object* v___x_178_; lean_object* v_line_179_; lean_object* v_character_180_; uint8_t v___x_181_; 
lean_dec_ref_known(v___x_172_, 1);
v_toCold_173_ = lean_ctor_get(v_a_141_, 0);
v_fileMap_174_ = lean_ctor_get(v_toCold_173_, 1);
lean_inc_ref_n(v_fileMap_174_, 2);
v___x_175_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_174_, v_val_167_);
lean_dec(v_val_167_);
v_line_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_line_176_);
v_character_177_ = lean_ctor_get(v___x_175_, 1);
lean_inc(v_character_177_);
lean_dec_ref(v___x_175_);
v___x_178_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_174_, v_val_171_);
lean_dec(v_val_171_);
v_line_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_line_179_);
v_character_180_ = lean_ctor_get(v___x_178_, 1);
lean_inc(v_character_180_);
lean_dec_ref(v___x_178_);
v___x_181_ = lean_nat_dec_eq(v_line_179_, v_line_176_);
lean_dec(v_line_176_);
lean_dec(v_line_179_);
if (v___x_181_ == 0)
{
uint8_t v___x_182_; uint8_t v_tag_183_; lean_object* v___x_184_; 
v___x_182_ = lean_nat_dec_lt(v_character_180_, v_character_177_);
lean_dec(v_character_177_);
lean_dec(v_character_180_);
v_tag_183_ = 0;
v___x_184_ = lean_box(v___x_182_);
struct lean_results_1 _res = {v___x_184_, v_tag_183_};
return _res;
}
else
{
uint8_t v_tag_185_; lean_object* v___x_186_; 
lean_dec(v_character_180_);
lean_dec(v_character_177_);
v_tag_185_ = 0;
v___x_186_ = lean_box(v___x_145_);
struct lean_results_1 _res = {v___x_186_, v_tag_185_};
return _res;
}
}
else
{
uint8_t v_tag_187_; lean_object* v___x_188_; 
lean_dec(v___x_172_);
lean_dec(v_val_171_);
lean_dec(v_val_167_);
v_tag_187_ = 0;
v___x_188_ = lean_box(v___x_165_);
struct lean_results_1 _res = {v___x_188_, v_tag_187_};
return _res;
}
}
else
{
uint8_t v_tag_189_; lean_object* v___x_190_; 
lean_dec(v___x_170_);
lean_dec(v___x_169_);
lean_dec(v_val_167_);
v_tag_189_ = 0;
v___x_190_ = lean_box(v___x_165_);
struct lean_results_1 _res = {v___x_190_, v_tag_189_};
return _res;
}
}
else
{
uint8_t v_tag_191_; lean_object* v___x_192_; 
lean_dec(v___x_166_);
lean_dec(v_lastInterveningSepIdx_156_);
lean_dec(v_rawFields_150_);
v_tag_191_ = 0;
v___x_192_ = lean_box(v___x_165_);
struct lean_results_1 _res = {v___x_192_, v_tag_191_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___boxed(lean_object* v_stx_193_, lean_object* v_view_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_res_197_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(v_stx_193_, v_view_194_, v_a_195_);
v_res_197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_197_, 0, _res.v0);
}
lean_dec_ref(v_a_195_);
lean_dec_ref(v_view_194_);
lean_dec(v_stx_193_);
return v_res_197_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle(lean_object* v_stx_198_, lean_object* v_view_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
return l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(v_stx_198_, v_view_199_, v_a_202_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___boxed(lean_object* v_stx_207_, lean_object* v_view_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_res_214_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle(v_stx_207_, v_view_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v_a_212_);
lean_dec_ref(v_a_211_);
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec_ref(v_view_208_);
lean_dec(v_stx_207_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(lean_object* v_opts_215_, lean_object* v_opt_216_){
_start:
{
lean_object* v_name_217_; lean_object* v_defValue_218_; lean_object* v_map_219_; lean_object* v___x_220_; 
v_name_217_ = lean_ctor_get(v_opt_216_, 0);
v_defValue_218_ = lean_ctor_get(v_opt_216_, 1);
v_map_219_ = lean_ctor_get(v_opts_215_, 0);
v___x_220_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_219_, v_name_217_);
if (!lean_is_scalar(v___x_220_))
{
lean_object* v_val_221_; 
v_val_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_221_);
lean_dec_ref_known(v___x_220_, 1);
if (lean_obj_tag(v_val_221_) == 3)
{
lean_object* v_v_222_; 
v_v_222_ = lean_ctor_get(v_val_221_, 0);
lean_inc(v_v_222_);
lean_dec_ref_known(v_val_221_, 1);
return v_v_222_;
}
else
{
lean_dec(v_val_221_);
lean_inc(v_defValue_218_);
return v_defValue_218_;
}
}
else
{
lean_inc(v_defValue_218_);
return v_defValue_218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0___boxed(lean_object* v_opts_223_, lean_object* v_opt_224_){
_start:
{
lean_object* v_res_225_; 
v_res_225_ = l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(v_opts_223_, v_opt_224_);
lean_dec_ref(v_opt_224_);
lean_dec_ref(v_opts_223_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__5(lean_object* v_msg_226_){
_start:
{
lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_227_ = l_String_instInhabitedSlice;
v___x_228_ = lean_panic_fn_borrowed(v___x_227_, v_msg_226_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0(lean_object* v_x_230_){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___closed__0));
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___boxed(lean_object* v_x_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0(v_x_232_);
lean_dec_ref(v_x_232_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(lean_object* v_fileMap_234_, lean_object* v_p_235_){
_start:
{
lean_object* v___x_236_; lean_object* v_character_237_; 
v___x_236_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_234_, v_p_235_);
v_character_237_ = lean_ctor_get(v___x_236_, 1);
lean_inc(v_character_237_);
lean_dec_ref(v___x_236_);
return v_character_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1___boxed(lean_object* v_fileMap_238_, lean_object* v_p_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(v_fileMap_238_, v_p_239_);
lean_dec(v_p_239_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(lean_object* v___x_241_, lean_object* v_j_242_, lean_object* v_a_243_){
_start:
{
lean_object* v_zero_244_; uint8_t v_isZero_245_; 
v_zero_244_ = lean_unsigned_to_nat(0u);
v_isZero_245_ = lean_nat_dec_eq(v_j_242_, v_zero_244_);
if (v_isZero_245_ == 1)
{
lean_dec(v_j_242_);
return v_a_243_;
}
else
{
lean_object* v_one_246_; lean_object* v_n_247_; lean_object* v___x_248_; 
v_one_246_ = lean_unsigned_to_nat(1u);
v_n_247_ = lean_nat_sub(v_j_242_, v_one_246_);
lean_dec(v_j_242_);
v___x_248_ = lean_string_utf8_next(v___x_241_, v_a_243_);
lean_dec(v_a_243_);
v_j_242_ = v_n_247_;
v_a_243_ = v___x_248_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg___boxed(lean_object* v___x_250_, lean_object* v_j_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(v___x_250_, v_j_251_, v_a_252_);
lean_dec_ref(v___x_250_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7(lean_object* v_as_256_, size_t v_i_257_, size_t v_stop_258_, lean_object* v_b_259_){
_start:
{
uint8_t v___x_260_; 
v___x_260_ = lean_usize_dec_eq(v_i_257_, v_stop_258_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; size_t v___x_268_; size_t v___x_269_; 
v___x_261_ = lean_array_uget_borrowed(v_as_256_, v_i_257_);
v___x_262_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7___closed__0));
v___x_263_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_263_, 0, v_b_259_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
v___x_264_ = lean_box(1);
v___x_265_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_263_);
lean_ctor_set(v___x_265_, 1, v___x_264_);
lean_inc(v___x_261_);
v___x_266_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_266_, 0, v___x_261_);
v___x_267_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_267_, 0, v___x_265_);
lean_ctor_set(v___x_267_, 1, v___x_266_);
v___x_268_ = ((size_t)1ULL);
v___x_269_ = lean_usize_add(v_i_257_, v___x_268_);
v_i_257_ = v___x_269_;
v_b_259_ = v___x_267_;
goto _start;
}
else
{
return v_b_259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7___boxed(lean_object* v_as_271_, lean_object* v_i_272_, lean_object* v_stop_273_, lean_object* v_b_274_){
_start:
{
size_t v_i_boxed_275_; size_t v_stop_boxed_276_; lean_object* v_res_277_; 
v_i_boxed_275_ = lean_unbox_usize(v_i_272_);
lean_dec(v_i_272_);
v_stop_boxed_276_ = lean_unbox_usize(v_stop_273_);
lean_dec(v_stop_273_);
v_res_277_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7(v_as_271_, v_i_boxed_275_, v_stop_boxed_276_, v_b_274_);
lean_dec_ref(v_as_271_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6_spec__7(lean_object* v_x_278_, lean_object* v_x_279_, lean_object* v_x_280_){
_start:
{
if (!lean_is_scalar(v_x_280_))
{
lean_object* v_head_281_; lean_object* v_tail_282_; lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_292_; 
v_head_281_ = lean_ctor_get(v_x_280_, 0);
v_tail_282_ = lean_ctor_get(v_x_280_, 1);
v_isSharedCheck_292_ = !lean_is_exclusive(v_x_280_);
if (v_isSharedCheck_292_ == 0)
{
v___x_284_ = v_x_280_;
v_isShared_285_ = v_isSharedCheck_292_;
goto v_resetjp_283_;
}
else
{
lean_inc(v_tail_282_);
lean_inc(v_head_281_);
lean_dec(v_x_280_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_292_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v___x_287_; 
lean_inc(v_x_278_);
if (v_isShared_285_ == 0)
{
lean_ctor_set_tag(v___x_284_, 5);
lean_ctor_set(v___x_284_, 1, v_x_278_);
lean_ctor_set(v___x_284_, 0, v_x_279_);
v___x_287_ = v___x_284_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v_x_279_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v_x_278_);
v___x_287_ = v_reuseFailAlloc_291_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_288_, 0, v_head_281_);
v___x_289_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_287_);
lean_ctor_set(v___x_289_, 1, v___x_288_);
v_x_279_ = v___x_289_;
v_x_280_ = v_tail_282_;
goto _start;
}
}
}
else
{
lean_dec(v_x_278_);
return v_x_279_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6(lean_object* v_x_293_, lean_object* v_x_294_){
_start:
{
if (!lean_is_scalar(v_x_293_))
{
lean_object* v_tail_296_; 
v_tail_296_ = lean_ctor_get(v_x_293_, 1);
if (!lean_is_scalar(v_tail_296_))
{
lean_object* v_head_299_; lean_object* v___x_300_; lean_object* v___x_301_; 
lean_inc_ref(v_tail_296_);
v_head_299_ = lean_ctor_get(v_x_293_, 0);
lean_inc(v_head_299_);
lean_dec_ref_known(v_x_293_, 2);
v___x_300_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_300_, 0, v_head_299_);
v___x_301_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6_spec__7(v_x_294_, v___x_300_, v_tail_296_);
return v___x_301_;
}
else
{
lean_object* v_head_297_; lean_object* v___x_298_; 
lean_dec(v_x_294_);
v_head_297_ = lean_ctor_get(v_x_293_, 0);
lean_inc(v_head_297_);
lean_dec_ref_known(v_x_293_, 2);
v___x_298_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_298_, 0, v_head_297_);
return v___x_298_;
}
}
else
{
lean_object* v___x_295_; 
lean_dec(v_x_294_);
v___x_295_ = lean_box(0);
return v___x_295_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1(lean_object* v_o_305_, lean_object* v_k_306_, uint8_t v_v_307_){
_start:
{
lean_object* v_map_308_; uint8_t v_hasTrace_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_323_; 
v_map_308_ = lean_ctor_get(v_o_305_, 0);
v_hasTrace_309_ = lean_ctor_get_uint8(v_o_305_, sizeof(void*)*1);
v_isSharedCheck_323_ = !lean_is_exclusive(v_o_305_);
if (v_isSharedCheck_323_ == 0)
{
v___x_311_ = v_o_305_;
v_isShared_312_ = v_isSharedCheck_323_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_map_308_);
lean_dec(v_o_305_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_323_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_313_, 0, v_v_307_);
lean_inc(v_k_306_);
v___x_314_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_306_, v___x_313_, v_map_308_);
if (v_hasTrace_309_ == 0)
{
lean_object* v___x_315_; uint8_t v___x_316_; lean_object* v___x_318_; 
v___x_315_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__1));
v___x_316_ = l_Lean_Name_isPrefixOf(v___x_315_, v_k_306_);
lean_dec(v_k_306_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_314_);
v___x_318_ = v___x_311_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_314_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_ctor_set_uint8(v___x_318_, sizeof(void*)*1, v___x_316_);
return v___x_318_;
}
}
else
{
lean_object* v___x_321_; 
lean_dec(v_k_306_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_314_);
v___x_321_ = v___x_311_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_314_);
lean_ctor_set_uint8(v_reuseFailAlloc_322_, sizeof(void*)*1, v_hasTrace_309_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___boxed(lean_object* v_o_324_, lean_object* v_k_325_, lean_object* v_v_326_){
_start:
{
uint8_t v_v_boxed_327_; lean_object* v_res_328_; 
v_v_boxed_327_ = lean_unbox(v_v_326_);
v_res_328_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1(v_o_324_, v_k_325_, v_v_boxed_327_);
return v_res_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1(lean_object* v_opts_329_, lean_object* v_opt_330_, uint8_t v_val_331_){
_start:
{
lean_object* v_name_332_; lean_object* v___x_333_; 
v_name_332_ = lean_ctor_get(v_opt_330_, 0);
lean_inc(v_name_332_);
lean_dec_ref(v_opt_330_);
v___x_333_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1(v_opts_329_, v_name_332_, v_val_331_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1___boxed(lean_object* v_opts_334_, lean_object* v_opt_335_, lean_object* v_val_336_){
_start:
{
uint8_t v_val_boxed_337_; lean_object* v_res_338_; 
v_val_boxed_337_ = lean_unbox(v_val_336_);
v_res_338_ = l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1(v_opts_334_, v_opt_335_, v_val_boxed_337_);
return v_res_338_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3(void){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_343_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4(void){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3);
v___x_345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
return v___x_345_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5(void){
_start:
{
lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_346_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4);
v___x_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_347_, 0, v___x_346_);
lean_ctor_set(v___x_347_, 1, v___x_346_);
return v___x_347_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2(size_t v_sz_349_, size_t v_i_350_, lean_object* v_bs_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
uint8_t v___x_357_; 
v___x_357_ = lean_usize_dec_lt(v_i_350_, v_sz_349_);
if (v___x_357_ == 0)
{
uint8_t v_tag_358_; 
v_tag_358_ = 0;
struct lean_results_1 _res = {v_bs_351_, v_tag_358_};
return _res;
}
else
{
lean_object* v_v_359_; lean_object* v_fst_360_; lean_object* v_snd_361_; lean_object* v___x_362_; lean_object* v_bs_x27_363_; lean_object* v_value_365_; 
v_v_359_ = lean_array_uget_borrowed(v_bs_351_, v_i_350_);
v_fst_360_ = lean_ctor_get(v_v_359_, 0);
lean_inc(v_fst_360_);
v_snd_361_ = lean_ctor_get(v_v_359_, 1);
lean_inc(v_snd_361_);
v___x_362_ = lean_unsigned_to_nat(0u);
v_bs_x27_363_ = lean_array_uset(v_bs_351_, v_i_350_, v___x_362_);
if (lean_obj_tag(v_snd_361_) == 1)
{
lean_object* v_toCold_375_; lean_object* v_val_376_; lean_object* v_currRecDepth_377_; lean_object* v_ref_378_; uint8_t v_suppressElabErrors_379_; uint8_t v_checkDeprecated_380_; uint8_t v_isRecordingDeps_381_; lean_object* v_fileName_382_; lean_object* v_fileMap_383_; lean_object* v_options_384_; lean_object* v_currNamespace_385_; lean_object* v_openDecls_386_; lean_object* v_initHeartbeats_387_; lean_object* v_maxHeartbeats_388_; lean_object* v_quotContext_389_; lean_object* v_currMacroScope_390_; lean_object* v_cancelTk_x3f_391_; lean_object* v_inheritedTraceOptions_392_; lean_object* v___x_393_; uint16_t v___y_395_; lean_object* v___y_396_; lean_object* v_fileName_397_; lean_object* v_fileMap_398_; lean_object* v_currNamespace_399_; lean_object* v_openDecls_400_; lean_object* v_initHeartbeats_401_; lean_object* v_maxHeartbeats_402_; lean_object* v_quotContext_403_; lean_object* v_currMacroScope_404_; lean_object* v_cancelTk_x3f_405_; lean_object* v_inheritedTraceOptions_406_; lean_object* v_currRecDepth_407_; lean_object* v_ref_408_; uint8_t v_suppressElabErrors_409_; uint8_t v_checkDeprecated_410_; uint8_t v_isRecordingDeps_411_; lean_object* v___y_412_; uint16_t v___y_427_; lean_object* v___y_428_; uint8_t v___y_429_; lean_object* v___y_452_; 
v_toCold_375_ = lean_ctor_get(v___y_354_, 0);
v_val_376_ = lean_ctor_get(v_snd_361_, 0);
lean_inc(v_val_376_);
lean_dec_ref_known(v_snd_361_, 1);
v_currRecDepth_377_ = lean_ctor_get(v___y_354_, 1);
v_ref_378_ = lean_ctor_get(v___y_354_, 2);
v_suppressElabErrors_379_ = lean_ctor_get_uint8(v___y_354_, sizeof(void*)*3 + 2);
v_checkDeprecated_380_ = lean_ctor_get_uint8(v___y_354_, sizeof(void*)*3 + 3);
v_isRecordingDeps_381_ = lean_ctor_get_uint8(v___y_354_, sizeof(void*)*3 + 4);
v_fileName_382_ = lean_ctor_get(v_toCold_375_, 0);
v_fileMap_383_ = lean_ctor_get(v_toCold_375_, 1);
v_options_384_ = lean_ctor_get(v_toCold_375_, 2);
v_currNamespace_385_ = lean_ctor_get(v_toCold_375_, 4);
v_openDecls_386_ = lean_ctor_get(v_toCold_375_, 5);
v_initHeartbeats_387_ = lean_ctor_get(v_toCold_375_, 6);
v_maxHeartbeats_388_ = lean_ctor_get(v_toCold_375_, 7);
v_quotContext_389_ = lean_ctor_get(v_toCold_375_, 8);
v_currMacroScope_390_ = lean_ctor_get(v_toCold_375_, 9);
v_cancelTk_x3f_391_ = lean_ctor_get(v_toCold_375_, 10);
v_inheritedTraceOptions_392_ = lean_ctor_get(v_toCold_375_, 11);
v___x_393_ = lean_box(1);
if (v_isRecordingDeps_381_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_462_ = l_Lean_pp_mvars;
lean_inc_ref(v_options_384_);
v___x_463_ = l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1(v_options_384_, v___x_462_, v_isRecordingDeps_381_);
v___y_452_ = v___x_463_;
goto v___jp_451_;
}
else
{
lean_object* v___x_464_; 
lean_inc_ref(v_options_384_);
v___x_464_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_384_);
v___y_452_ = v___x_464_;
goto v___jp_451_;
}
v___jp_394_:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___y_417_; uint8_t v___y_418_; 
v___x_413_ = l_Lean_maxRecDepth;
v___x_414_ = l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(v___y_396_, v___x_413_);
v___x_415_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_415_, 0, v_fileName_397_);
lean_ctor_set(v___x_415_, 1, v_fileMap_398_);
lean_ctor_set(v___x_415_, 2, v___y_396_);
lean_ctor_set(v___x_415_, 3, v___x_414_);
lean_ctor_set(v___x_415_, 4, v_currNamespace_399_);
lean_ctor_set(v___x_415_, 5, v_openDecls_400_);
lean_ctor_set(v___x_415_, 6, v_initHeartbeats_401_);
lean_ctor_set(v___x_415_, 7, v_maxHeartbeats_402_);
lean_ctor_set(v___x_415_, 8, v_quotContext_403_);
lean_ctor_set(v___x_415_, 9, v_currMacroScope_404_);
lean_ctor_set(v___x_415_, 10, v_cancelTk_x3f_405_);
lean_ctor_set(v___x_415_, 11, v_inheritedTraceOptions_406_);
lean_inc(v_ref_408_);
lean_inc(v_currRecDepth_407_);
v___x_416_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_416_, 0, v___x_415_);
lean_ctor_set(v___x_416_, 1, v_currRecDepth_407_);
lean_ctor_set(v___x_416_, 2, v_ref_408_);
lean_ctor_set_uint16(v___x_416_, sizeof(void*)*3, v___y_395_);
lean_ctor_set_uint8(v___x_416_, sizeof(void*)*3 + 2, v_suppressElabErrors_409_);
lean_ctor_set_uint8(v___x_416_, sizeof(void*)*3 + 3, v_checkDeprecated_410_);
lean_ctor_set_uint8(v___x_416_, sizeof(void*)*3 + 4, v_isRecordingDeps_411_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delab(v_val_376_, v___x_393_, v___y_352_, v___y_353_, v___x_416_, v___y_412_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
lean_dec_ref_known(v___x_416_, 3);
if (v___y_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___y_420_; uint8_t v___y_421_; 
v___x_419_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__2));
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_ppCategory(v___x_419_, v___y_417_, v___y_354_, v___y_355_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
if (v___y_421_ == 0)
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = l_Std_Format_defWidth;
v___x_423_ = l_Std_Format_pretty(v___y_420_, v___x_422_, v___x_362_, v___x_362_);
v_value_365_ = v___x_423_;
goto v___jp_364_;
}
else
{
uint8_t v_tag_424_; 
lean_dec_ref(v_bs_x27_363_);
lean_dec(v_fst_360_);
v_tag_424_ = 1;
struct lean_results_1 _res = {v___y_420_, v_tag_424_};
return _res;
}
}
else
{
uint8_t v_tag_425_; 
lean_dec_ref(v_bs_x27_363_);
lean_dec(v_fst_360_);
v_tag_425_ = 1;
struct lean_results_1 _res = {v___y_417_, v_tag_425_};
return _res;
}
}
v___jp_426_:
{
lean_object* v___x_430_; lean_object* v_env_431_; lean_object* v_nextMacroScope_432_; lean_object* v_ngen_433_; lean_object* v_auxDeclNGen_434_; lean_object* v_traceState_435_; lean_object* v_recordedDeps_436_; lean_object* v_messages_437_; lean_object* v_infoState_438_; lean_object* v_snapshotTasks_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_449_; 
v___x_430_ = lean_st_ref_take(v___y_355_);
v_env_431_ = lean_ctor_get(v___x_430_, 0);
v_nextMacroScope_432_ = lean_ctor_get(v___x_430_, 1);
v_ngen_433_ = lean_ctor_get(v___x_430_, 2);
v_auxDeclNGen_434_ = lean_ctor_get(v___x_430_, 3);
v_traceState_435_ = lean_ctor_get(v___x_430_, 4);
v_recordedDeps_436_ = lean_ctor_get(v___x_430_, 6);
v_messages_437_ = lean_ctor_get(v___x_430_, 7);
v_infoState_438_ = lean_ctor_get(v___x_430_, 8);
v_snapshotTasks_439_ = lean_ctor_get(v___x_430_, 9);
v_isSharedCheck_449_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_449_ == 0)
{
lean_object* v_unused_450_; 
v_unused_450_ = lean_ctor_get(v___x_430_, 5);
lean_dec(v_unused_450_);
v___x_441_ = v___x_430_;
v_isShared_442_ = v_isSharedCheck_449_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_snapshotTasks_439_);
lean_inc(v_infoState_438_);
lean_inc(v_messages_437_);
lean_inc(v_recordedDeps_436_);
lean_inc(v_traceState_435_);
lean_inc(v_auxDeclNGen_434_);
lean_inc(v_ngen_433_);
lean_inc(v_nextMacroScope_432_);
lean_inc(v_env_431_);
lean_dec(v___x_430_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_449_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_446_; 
v___x_443_ = l_Lean_Kernel_enableDiag(v_env_431_, v___y_429_);
v___x_444_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 5, v___x_444_);
lean_ctor_set(v___x_441_, 0, v___x_443_);
v___x_446_ = v___x_441_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v___x_443_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_nextMacroScope_432_);
lean_ctor_set(v_reuseFailAlloc_448_, 2, v_ngen_433_);
lean_ctor_set(v_reuseFailAlloc_448_, 3, v_auxDeclNGen_434_);
lean_ctor_set(v_reuseFailAlloc_448_, 4, v_traceState_435_);
lean_ctor_set(v_reuseFailAlloc_448_, 5, v___x_444_);
lean_ctor_set(v_reuseFailAlloc_448_, 6, v_recordedDeps_436_);
lean_ctor_set(v_reuseFailAlloc_448_, 7, v_messages_437_);
lean_ctor_set(v_reuseFailAlloc_448_, 8, v_infoState_438_);
lean_ctor_set(v_reuseFailAlloc_448_, 9, v_snapshotTasks_439_);
v___x_446_ = v_reuseFailAlloc_448_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
lean_object* v___x_447_; 
v___x_447_ = lean_st_ref_put(v___y_355_, v___x_446_);
lean_inc_ref(v_inheritedTraceOptions_392_);
lean_inc(v_cancelTk_x3f_391_);
lean_inc(v_currMacroScope_390_);
lean_inc(v_quotContext_389_);
lean_inc(v_maxHeartbeats_388_);
lean_inc(v_initHeartbeats_387_);
lean_inc(v_openDecls_386_);
lean_inc(v_currNamespace_385_);
lean_inc_ref(v_fileMap_383_);
lean_inc_ref(v_fileName_382_);
v___y_395_ = v___y_427_;
v___y_396_ = v___y_428_;
v_fileName_397_ = v_fileName_382_;
v_fileMap_398_ = v_fileMap_383_;
v_currNamespace_399_ = v_currNamespace_385_;
v_openDecls_400_ = v_openDecls_386_;
v_initHeartbeats_401_ = v_initHeartbeats_387_;
v_maxHeartbeats_402_ = v_maxHeartbeats_388_;
v_quotContext_403_ = v_quotContext_389_;
v_currMacroScope_404_ = v_currMacroScope_390_;
v_cancelTk_x3f_405_ = v_cancelTk_x3f_391_;
v_inheritedTraceOptions_406_ = v_inheritedTraceOptions_392_;
v_currRecDepth_407_ = v_currRecDepth_377_;
v_ref_408_ = v_ref_378_;
v_suppressElabErrors_409_ = v_suppressElabErrors_379_;
v_checkDeprecated_410_ = v_checkDeprecated_380_;
v_isRecordingDeps_411_ = v_isRecordingDeps_381_;
v___y_412_ = v___y_355_;
goto v___jp_394_;
}
}
}
v___jp_451_:
{
uint16_t v___x_453_; lean_object* v___x_454_; lean_object* v_env_455_; uint8_t v___x_456_; uint16_t v___x_457_; uint16_t v___x_458_; uint16_t v___x_459_; uint8_t v___x_460_; 
v___x_453_ = l_Lean_OptionFlags_ofOptions(v___y_452_);
v___x_454_ = lean_st_ref_get(v___y_355_);
v_env_455_ = lean_ctor_get(v___x_454_, 0);
lean_inc_ref(v_env_455_);
lean_dec(v___x_454_);
v___x_456_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_455_);
lean_dec_ref(v_env_455_);
v___x_457_ = 512;
v___x_458_ = lean_uint16_land(v___x_453_, v___x_457_);
v___x_459_ = 0;
v___x_460_ = lean_uint16_dec_eq(v___x_458_, v___x_459_);
if (v___x_460_ == 0)
{
if (v___x_456_ == 0)
{
v___y_427_ = v___x_453_;
v___y_428_ = v___y_452_;
v___y_429_ = v___x_357_;
goto v___jp_426_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_392_);
lean_inc(v_cancelTk_x3f_391_);
lean_inc(v_currMacroScope_390_);
lean_inc(v_quotContext_389_);
lean_inc(v_maxHeartbeats_388_);
lean_inc(v_initHeartbeats_387_);
lean_inc(v_openDecls_386_);
lean_inc(v_currNamespace_385_);
lean_inc_ref(v_fileMap_383_);
lean_inc_ref(v_fileName_382_);
v___y_395_ = v___x_453_;
v___y_396_ = v___y_452_;
v_fileName_397_ = v_fileName_382_;
v_fileMap_398_ = v_fileMap_383_;
v_currNamespace_399_ = v_currNamespace_385_;
v_openDecls_400_ = v_openDecls_386_;
v_initHeartbeats_401_ = v_initHeartbeats_387_;
v_maxHeartbeats_402_ = v_maxHeartbeats_388_;
v_quotContext_403_ = v_quotContext_389_;
v_currMacroScope_404_ = v_currMacroScope_390_;
v_cancelTk_x3f_405_ = v_cancelTk_x3f_391_;
v_inheritedTraceOptions_406_ = v_inheritedTraceOptions_392_;
v_currRecDepth_407_ = v_currRecDepth_377_;
v_ref_408_ = v_ref_378_;
v_suppressElabErrors_409_ = v_suppressElabErrors_379_;
v_checkDeprecated_410_ = v_checkDeprecated_380_;
v_isRecordingDeps_411_ = v_isRecordingDeps_381_;
v___y_412_ = v___y_355_;
goto v___jp_394_;
}
}
else
{
if (v___x_456_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_392_);
lean_inc(v_cancelTk_x3f_391_);
lean_inc(v_currMacroScope_390_);
lean_inc(v_quotContext_389_);
lean_inc(v_maxHeartbeats_388_);
lean_inc(v_initHeartbeats_387_);
lean_inc(v_openDecls_386_);
lean_inc(v_currNamespace_385_);
lean_inc_ref(v_fileMap_383_);
lean_inc_ref(v_fileName_382_);
v___y_395_ = v___x_453_;
v___y_396_ = v___y_452_;
v_fileName_397_ = v_fileName_382_;
v_fileMap_398_ = v_fileMap_383_;
v_currNamespace_399_ = v_currNamespace_385_;
v_openDecls_400_ = v_openDecls_386_;
v_initHeartbeats_401_ = v_initHeartbeats_387_;
v_maxHeartbeats_402_ = v_maxHeartbeats_388_;
v_quotContext_403_ = v_quotContext_389_;
v_currMacroScope_404_ = v_currMacroScope_390_;
v_cancelTk_x3f_405_ = v_cancelTk_x3f_391_;
v_inheritedTraceOptions_406_ = v_inheritedTraceOptions_392_;
v_currRecDepth_407_ = v_currRecDepth_377_;
v_ref_408_ = v_ref_378_;
v_suppressElabErrors_409_ = v_suppressElabErrors_379_;
v_checkDeprecated_410_ = v_checkDeprecated_380_;
v_isRecordingDeps_411_ = v_isRecordingDeps_381_;
v___y_412_ = v___y_355_;
goto v___jp_394_;
}
else
{
uint8_t v___x_461_; 
v___x_461_ = 0;
v___y_427_ = v___x_453_;
v___y_428_ = v___y_452_;
v___y_429_ = v___x_461_;
goto v___jp_426_;
}
}
}
}
else
{
lean_object* v___x_465_; 
lean_dec(v_snd_361_);
v___x_465_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6));
v_value_365_ = v___x_465_;
goto v___jp_364_;
}
v___jp_364_:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; size_t v___x_370_; size_t v___x_371_; lean_object* v___x_372_; 
v___x_366_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_360_, v___x_357_);
v___x_367_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__0));
v___x_368_ = lean_string_append(v___x_366_, v___x_367_);
v___x_369_ = lean_string_append(v___x_368_, v_value_365_);
lean_dec_ref(v_value_365_);
v___x_370_ = ((size_t)1ULL);
v___x_371_ = lean_usize_add(v_i_350_, v___x_370_);
v___x_372_ = lean_array_uset(v_bs_x27_363_, v_i_350_, v___x_369_);
v_i_350_ = v___x_371_;
v_bs_351_ = v___x_372_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___boxed(lean_object* v_sz_466_, lean_object* v_i_467_, lean_object* v_bs_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_){
_start:
{
size_t v_sz_boxed_474_; size_t v_i_boxed_475_; lean_object* v_res_476_; 
v_sz_boxed_474_ = lean_unbox_usize(v_sz_466_);
lean_dec(v_sz_466_);
v_i_boxed_475_ = lean_unbox_usize(v_i_467_);
lean_dec(v_i_467_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2(v_sz_boxed_474_, v_i_boxed_475_, v_bs_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v_res_476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_476_, 0, _res.v0);
}
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4(lean_object* v_s_477_, lean_object* v_pos_478_){
_start:
{
lean_object* v_str_479_; lean_object* v_startInclusive_480_; lean_object* v_endExclusive_481_; lean_object* v___x_482_; lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v_decide_491_; 
v_str_479_ = lean_ctor_get(v_s_477_, 0);
v_startInclusive_480_ = lean_ctor_get(v_s_477_, 1);
v_endExclusive_481_ = lean_ctor_get(v_s_477_, 2);
v___x_482_ = lean_nat_add(v_startInclusive_480_, v_pos_478_);
v___x_489_ = lean_unsigned_to_nat(0u);
v___x_490_ = lean_nat_sub(v_endExclusive_481_, v___x_482_);
v_decide_491_ = lean_nat_dec_eq(v___x_489_, v___x_490_);
lean_dec(v___x_490_);
if (v_decide_491_ == 0)
{
uint32_t v___x_492_; uint32_t v___x_493_; uint8_t v___x_494_; 
v___x_492_ = lean_string_utf8_get_fast(v_str_479_, v___x_482_);
v___x_493_ = 32;
v___x_494_ = lean_uint32_dec_eq(v___x_492_, v___x_493_);
if (v___x_494_ == 0)
{
uint32_t v___x_495_; uint8_t v___x_496_; 
v___x_495_ = 9;
v___x_496_ = lean_uint32_dec_eq(v___x_492_, v___x_495_);
if (v___x_496_ == 0)
{
uint32_t v___x_497_; uint8_t v___x_498_; 
v___x_497_ = 13;
v___x_498_ = lean_uint32_dec_eq(v___x_492_, v___x_497_);
if (v___x_498_ == 0)
{
uint32_t v___x_499_; uint8_t v___x_500_; 
v___x_499_ = 10;
v___x_500_ = lean_uint32_dec_eq(v___x_492_, v___x_499_);
if (v___x_500_ == 0)
{
lean_dec(v___x_482_);
return v_pos_478_;
}
else
{
goto v___jp_483_;
}
}
else
{
goto v___jp_483_;
}
}
else
{
goto v___jp_483_;
}
}
else
{
goto v___jp_483_;
}
}
else
{
lean_dec(v___x_482_);
return v_pos_478_;
}
v___jp_483_:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; uint8_t v___x_487_; 
v___x_484_ = lean_string_utf8_next_fast(v_str_479_, v___x_482_);
v___x_485_ = lean_nat_sub(v___x_484_, v___x_482_);
lean_dec(v___x_482_);
v___x_486_ = lean_nat_add(v_pos_478_, v___x_485_);
lean_dec(v___x_485_);
v___x_487_ = lean_nat_dec_lt(v_pos_478_, v___x_486_);
if (v___x_487_ == 0)
{
lean_dec(v___x_486_);
return v_pos_478_;
}
else
{
lean_dec(v_pos_478_);
v_pos_478_ = v___x_486_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4___boxed(lean_object* v_s_501_, lean_object* v_pos_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4(v_s_501_, v_pos_502_);
lean_dec_ref(v_s_501_);
return v_res_503_;
}
}
static lean_object* _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3(void){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_508_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__2));
v___x_509_ = l_Lean_stringToMessageData(v___x_508_);
return v___x_509_;
}
}
static lean_object* _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9(void){
_start:
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_516_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__8));
v___x_517_ = lean_unsigned_to_nat(14u);
v___x_518_ = lean_unsigned_to_nat(22u);
v___x_519_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__7));
v___x_520_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__6));
v___x_521_ = l_mkPanicMessageWithDecl(v___x_520_, v___x_519_, v___x_518_, v___x_517_, v___x_516_);
return v___x_521_;
}
}
static lean_object* _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed__const__1(void){
_start:
{
uint32_t v___x_522_; lean_object* v___x_523_; 
v___x_522_ = 32;
v___x_523_ = lean_box_uint32(v___x_522_);
return v___x_523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_StructInst_mkMissingFieldsHint(lean_object* v_fields_524_, lean_object* v_stx_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_){
_start:
{
lean_object* v___x_531_; 
lean_inc(v_stx_525_);
v___x_531_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f(v_stx_525_);
if (lean_obj_tag(v___x_531_) == 1)
{
lean_object* v_val_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_736_; 
v_val_532_ = lean_ctor_get(v___x_531_, 0);
v_isSharedCheck_736_ = !lean_is_exclusive(v___x_531_);
if (v_isSharedCheck_736_ == 0)
{
v___x_534_ = v___x_531_;
v_isShared_535_ = v_isSharedCheck_736_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_val_532_);
lean_dec(v___x_531_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_736_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
size_t v_sz_536_; size_t v___x_537_; lean_object* v___y_538_; uint8_t v___y_539_; 
v_sz_536_ = lean_array_size(v_fields_524_);
v___x_537_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2(v_sz_536_, v___x_537_, v_fields_524_, v_a_526_, v_a_527_, v_a_528_, v_a_529_);
v___y_538_ = _res.v0;
v___y_539_ = _res.v1;
}
if (v___y_539_ == 0)
{
lean_object* v___y_540_; uint8_t v___y_541_; uint8_t v___x_542_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_577_; lean_object* v_fst_578_; lean_object* v_snd_579_; lean_object* v___y_585_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_588_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; uint8_t v___y_614_; uint8_t v___y_615_; lean_object* v___y_616_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; uint8_t v___y_629_; uint8_t v___y_630_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v___y_633_; lean_object* v___y_634_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; uint8_t v___y_641_; lean_object* v___y_642_; uint8_t v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___y_647_; lean_object* v_startInclusive_648_; lean_object* v_endExclusive_649_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; uint8_t v___y_661_; uint8_t v___y_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_704_; lean_object* v___y_705_; lean_object* v___y_709_; lean_object* v___y_722_; uint8_t v___x_725_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(v_stx_525_, v_val_532_, v_a_528_);
v___y_540_ = _res.v0;
v___y_541_ = _res.v1;
}
lean_dec(v_stx_525_);
v___x_542_ = 1;
v___x_725_ = lean_unbox(v___y_540_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_726_ = lean_array_to_list(v___y_538_);
v___x_727_ = lean_box(1);
v___x_728_ = l_Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6(v___x_726_, v___x_727_);
v___y_709_ = v___x_728_;
goto v___jp_708_;
}
else
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_729_ = lean_box(0);
v___x_730_ = lean_unsigned_to_nat(0u);
v___x_731_ = lean_array_get_size(v___y_538_);
v___x_732_ = lean_nat_dec_lt(v___x_730_, v___x_731_);
if (v___x_732_ == 0)
{
lean_dec(v___y_538_);
v___y_722_ = v___x_729_;
goto v___jp_721_;
}
else
{
size_t v___x_733_; lean_object* v___x_734_; 
v___x_733_ = lean_usize_of_nat(v___x_731_);
v___x_734_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7(v___y_538_, v___x_537_, v___x_733_, v___x_729_);
lean_dec(v___y_538_);
v___y_722_ = v___x_734_;
goto v___jp_721_;
}
}
v___jp_543_:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_560_; 
v___x_548_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_528_);
v___x_549_ = l_Lean_Meta_Tactic_TryThis_format_inputWidth;
v___x_550_ = l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(v___x_548_, v___x_549_);
lean_dec_ref(v___x_548_);
lean_inc_n(v___y_547_, 2);
v___x_551_ = lean_apply_1(v___y_546_, v___y_547_);
v___x_552_ = l_Std_Format_pretty(v___y_545_, v___x_550_, v___y_544_, v___x_551_);
lean_dec(v___x_550_);
v___x_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_553_, 0, v___x_552_);
v___x_554_ = lean_box(0);
v___x_555_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__1));
v___x_556_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_556_, 0, v___x_553_);
lean_ctor_set(v___x_556_, 1, v___x_554_);
lean_ctor_set(v___x_556_, 2, v___x_554_);
lean_ctor_set(v___x_556_, 3, v___x_554_);
lean_ctor_set(v___x_556_, 4, v___x_554_);
lean_ctor_set(v___x_556_, 5, v___x_555_);
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___y_547_);
lean_ctor_set(v___x_557_, 1, v___y_547_);
v___x_558_ = l_Lean_Syntax_ofRange(v___x_557_, v___x_542_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 0, v___x_558_);
v___x_560_ = v___x_534_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_558_);
v___x_560_ = v_reuseFailAlloc_570_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
uint8_t v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; uint8_t v___x_567_; lean_object* v___y_568_; uint8_t v___y_569_; 
v___x_561_ = 0;
v___x_562_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_562_, 0, v___x_556_);
lean_ctor_set(v___x_562_, 1, v___x_560_);
lean_ctor_set(v___x_562_, 2, v___x_554_);
lean_ctor_set_uint8(v___x_562_, sizeof(void*)*3, v___x_561_);
v___x_563_ = lean_obj_once(&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3, &l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3_once, _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3);
v___x_564_ = lean_unsigned_to_nat(1u);
v___x_565_ = lean_mk_empty_array_with_capacity(v___x_564_);
v___x_566_ = lean_array_push(v___x_565_, v___x_562_);
v___x_567_ = 0;
{
struct lean_results_1 _res = l_Lean_MessageData_hint(v___x_563_, v___x_566_, v___x_554_, v___x_554_, v___x_567_, v_a_528_, v_a_529_);
v___y_568_ = _res.v0;
v___y_569_ = _res.v1;
}
lean_dec_ref(v___x_566_);
struct lean_results_1 _res = {v___y_568_, v___y_569_};
return _res;
}
}
v___jp_571_:
{
lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_580_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_580_, 0, v_fst_578_);
lean_ctor_set(v___x_580_, 1, v___y_573_);
v___x_581_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_581_, 0, v___x_580_);
lean_ctor_set(v___x_581_, 1, v_snd_579_);
if (!lean_is_scalar(v___y_577_))
{
lean_object* v_val_583_; 
lean_dec(v___y_576_);
lean_dec(v___y_574_);
v_val_583_ = lean_ctor_get(v___y_577_, 0);
lean_inc(v_val_583_);
lean_dec_ref_known(v___y_577_, 1);
v___y_544_ = v___y_572_;
v___y_545_ = v___x_581_;
v___y_546_ = v___y_575_;
v___y_547_ = v_val_583_;
goto v___jp_543_;
}
else
{
if (!lean_is_scalar(v___y_574_))
{
lean_object* v_val_582_; 
lean_dec(v___y_576_);
v_val_582_ = lean_ctor_get(v___y_574_, 0);
lean_inc(v_val_582_);
lean_dec_ref_known(v___y_574_, 1);
v___y_544_ = v___y_572_;
v___y_545_ = v___x_581_;
v___y_546_ = v___y_575_;
v___y_547_ = v_val_582_;
goto v___jp_543_;
}
else
{
v___y_544_ = v___y_572_;
v___y_545_ = v___x_581_;
v___y_546_ = v___y_575_;
v___y_547_ = v___y_576_;
goto v___jp_543_;
}
}
}
v___jp_584_:
{
lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_591_ = lean_box(1);
v___x_592_ = lean_box(0);
v___y_572_ = v___y_586_;
v___y_573_ = v___y_585_;
v___y_574_ = v___y_587_;
v___y_575_ = v___y_588_;
v___y_576_ = v___y_590_;
v___y_577_ = v___y_589_;
v_fst_578_ = v___x_591_;
v_snd_579_ = v___x_592_;
goto v___jp_571_;
}
v___jp_593_:
{
if (!lean_is_scalar(v___y_596_))
{
lean_object* v_val_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v_val_602_ = lean_ctor_get(v___y_596_, 0);
lean_inc_ref(v___y_597_);
lean_inc(v_val_602_);
v___x_603_ = lean_apply_1(v___y_597_, v_val_602_);
v___x_604_ = lean_nat_sub(v___y_595_, v___x_603_);
lean_dec(v___x_603_);
v___x_605_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed__const__1;
v___x_606_ = l_List_replicateTR___redArg(v___x_604_, v___x_605_);
v___x_607_ = lean_string_mk(v___x_606_);
v___x_608_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_608_, 0, v___x_607_);
v___x_609_ = lean_box(0);
v___y_572_ = v___y_595_;
v___y_573_ = v___y_594_;
v___y_574_ = v___y_596_;
v___y_575_ = v___y_597_;
v___y_576_ = v___y_599_;
v___y_577_ = v___y_598_;
v_fst_578_ = v___x_608_;
v_snd_579_ = v___x_609_;
goto v___jp_571_;
}
else
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = lean_box(1);
v___x_601_ = lean_box(0);
v___y_572_ = v___y_595_;
v___y_573_ = v___y_594_;
v___y_574_ = v___y_596_;
v___y_575_ = v___y_597_;
v___y_576_ = v___y_599_;
v___y_577_ = v___y_598_;
v_fst_578_ = v___x_600_;
v_snd_579_ = v___x_601_;
goto v___jp_571_;
}
}
v___jp_610_:
{
uint8_t v___x_620_; 
v___x_620_ = lean_unbox(v___y_540_);
lean_dec(v___y_540_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; uint8_t v___x_622_; 
v___x_621_ = lean_unsigned_to_nat(0u);
v___x_622_ = lean_nat_dec_lt(v___x_621_, v___y_613_);
lean_dec(v___y_613_);
if (v___x_622_ == 0)
{
if (v___y_614_ == 0)
{
if (v___y_615_ == 0)
{
lean_object* v___x_623_; 
v___x_623_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__5));
v___y_572_ = v___y_612_;
v___y_573_ = v___y_611_;
v___y_574_ = v___y_619_;
v___y_575_ = v___y_616_;
v___y_576_ = v___y_618_;
v___y_577_ = v___y_617_;
v_fst_578_ = v___x_623_;
v_snd_579_ = v___x_623_;
goto v___jp_571_;
}
else
{
v___y_594_ = v___y_611_;
v___y_595_ = v___y_612_;
v___y_596_ = v___y_619_;
v___y_597_ = v___y_616_;
v___y_598_ = v___y_617_;
v___y_599_ = v___y_618_;
goto v___jp_593_;
}
}
else
{
if (v___y_615_ == 0)
{
v___y_585_ = v___y_611_;
v___y_586_ = v___y_612_;
v___y_587_ = v___y_619_;
v___y_588_ = v___y_616_;
v___y_589_ = v___y_617_;
v___y_590_ = v___y_618_;
goto v___jp_584_;
}
else
{
v___y_594_ = v___y_611_;
v___y_595_ = v___y_612_;
v___y_596_ = v___y_619_;
v___y_597_ = v___y_616_;
v___y_598_ = v___y_617_;
v___y_599_ = v___y_618_;
goto v___jp_593_;
}
}
}
else
{
v___y_585_ = v___y_611_;
v___y_586_ = v___y_612_;
v___y_587_ = v___y_619_;
v___y_588_ = v___y_616_;
v___y_589_ = v___y_617_;
v___y_590_ = v___y_618_;
goto v___jp_584_;
}
}
else
{
lean_object* v___x_624_; 
lean_dec(v___y_613_);
v___x_624_ = lean_box(0);
v___y_572_ = v___y_612_;
v___y_573_ = v___y_611_;
v___y_574_ = v___y_619_;
v___y_575_ = v___y_616_;
v___y_576_ = v___y_618_;
v___y_577_ = v___y_617_;
v_fst_578_ = v___x_624_;
v_snd_579_ = v___x_624_;
goto v___jp_571_;
}
}
v___jp_625_:
{
lean_object* v___x_635_; 
v___x_635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_635_, 0, v___y_634_);
v___y_611_ = v___y_627_;
v___y_612_ = v___y_626_;
v___y_613_ = v___y_628_;
v___y_614_ = v___y_629_;
v___y_615_ = v___y_630_;
v___y_616_ = v___y_631_;
v___y_617_ = v___y_633_;
v___y_618_ = v___y_632_;
v___y_619_ = v___x_635_;
goto v___jp_610_;
}
v___jp_636_:
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; uint8_t v_decide_653_; 
v___x_650_ = lean_unsigned_to_nat(0u);
v___x_651_ = l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4(v___y_647_, v___x_650_);
lean_dec_ref(v___y_647_);
v___x_652_ = lean_nat_sub(v_endExclusive_649_, v_startInclusive_648_);
lean_dec(v_startInclusive_648_);
lean_dec(v_endExclusive_649_);
v_decide_653_ = lean_nat_dec_eq(v___x_651_, v___x_652_);
lean_dec(v___x_652_);
lean_dec(v___x_651_);
if (v_decide_653_ == 0)
{
lean_object* v___x_654_; 
lean_dec(v___y_642_);
lean_dec(v___y_637_);
v___x_654_ = lean_box(0);
v___y_611_ = v___y_639_;
v___y_612_ = v___y_638_;
v___y_613_ = v___y_640_;
v___y_614_ = v___y_641_;
v___y_615_ = v___y_643_;
v___y_616_ = v___y_644_;
v___y_617_ = v___y_646_;
v___y_618_ = v___y_645_;
v___y_619_ = v___x_654_;
goto v___jp_610_;
}
else
{
uint8_t v___x_655_; 
v___x_655_ = lean_nat_dec_le(v___y_637_, v___y_642_);
if (v___x_655_ == 0)
{
lean_dec(v___y_637_);
v___y_626_ = v___y_638_;
v___y_627_ = v___y_639_;
v___y_628_ = v___y_640_;
v___y_629_ = v___y_641_;
v___y_630_ = v___y_643_;
v___y_631_ = v___y_644_;
v___y_632_ = v___y_645_;
v___y_633_ = v___y_646_;
v___y_634_ = v___y_642_;
goto v___jp_625_;
}
else
{
lean_dec(v___y_642_);
v___y_626_ = v___y_638_;
v___y_627_ = v___y_639_;
v___y_628_ = v___y_640_;
v___y_629_ = v___y_641_;
v___y_630_ = v___y_643_;
v___y_631_ = v___y_644_;
v___y_632_ = v___y_645_;
v___y_633_ = v___y_646_;
v___y_634_ = v___y_637_;
goto v___jp_625_;
}
}
}
v___jp_656_:
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v_startInclusive_669_; lean_object* v_endExclusive_670_; 
v___x_667_ = lean_obj_once(&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9, &l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9_once, _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9);
v___x_668_ = l_panic___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__5(v___x_667_);
v_startInclusive_669_ = lean_ctor_get(v___x_668_, 1);
lean_inc(v_startInclusive_669_);
v_endExclusive_670_ = lean_ctor_get(v___x_668_, 2);
lean_inc(v_endExclusive_670_);
v___y_637_ = v___y_657_;
v___y_638_ = v___y_659_;
v___y_639_ = v___y_658_;
v___y_640_ = v___y_660_;
v___y_641_ = v___y_661_;
v___y_642_ = v___y_663_;
v___y_643_ = v___y_662_;
v___y_644_ = v___y_664_;
v___y_645_ = v___y_666_;
v___y_646_ = v___y_665_;
v___y_647_ = v___x_668_;
v_startInclusive_648_ = v_startInclusive_669_;
v_endExclusive_649_ = v_endExclusive_670_;
goto v___jp_636_;
}
v___jp_671_:
{
lean_object* v_lastFieldTailPos_x3f_676_; uint8_t v_hasWith_677_; lean_object* v_numFields_678_; lean_object* v_leaderPos_679_; lean_object* v_leaderTailPos_680_; lean_object* v_closingPos_681_; lean_object* v___x_682_; lean_object* v_line_683_; lean_object* v___x_684_; lean_object* v_line_685_; uint8_t v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v_lastFieldTailPos_x3f_676_ = lean_ctor_get(v_val_532_, 1);
lean_inc(v_lastFieldTailPos_x3f_676_);
v_hasWith_677_ = lean_ctor_get_uint8(v_val_532_, sizeof(void*)*7);
v_numFields_678_ = lean_ctor_get(v_val_532_, 2);
lean_inc(v_numFields_678_);
v_leaderPos_679_ = lean_ctor_get(v_val_532_, 4);
lean_inc(v_leaderPos_679_);
v_leaderTailPos_680_ = lean_ctor_get(v_val_532_, 5);
lean_inc(v_leaderTailPos_680_);
v_closingPos_681_ = lean_ctor_get(v_val_532_, 6);
lean_inc(v_closingPos_681_);
lean_dec(v_val_532_);
lean_inc_ref_n(v___y_673_, 2);
v___x_682_ = l_Lean_FileMap_utf8PosToLspPos(v___y_673_, v_leaderPos_679_);
lean_dec(v_leaderPos_679_);
v_line_683_ = lean_ctor_get(v___x_682_, 0);
lean_inc(v_line_683_);
lean_dec_ref(v___x_682_);
v___x_684_ = l_Lean_FileMap_utf8PosToLspPos(v___y_673_, v_closingPos_681_);
lean_dec(v_closingPos_681_);
v_line_685_ = lean_ctor_get(v___x_684_, 0);
lean_inc(v_line_685_);
lean_dec_ref(v___x_684_);
v___x_686_ = lean_nat_dec_lt(v_line_683_, v_line_685_);
v___x_687_ = lean_unsigned_to_nat(1u);
v___x_688_ = lean_nat_add(v_line_683_, v___x_687_);
lean_dec(v_line_683_);
v___x_689_ = lean_nat_dec_le(v_line_685_, v___x_688_);
lean_dec(v___x_688_);
lean_dec(v_line_685_);
if (v___x_689_ == 0)
{
lean_object* v_source_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v_source_690_ = lean_ctor_get(v___y_673_, 0);
lean_inc_ref_n(v_source_690_, 3);
lean_dec_ref(v___y_673_);
v___x_691_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd(v_source_690_, v_leaderTailPos_680_);
v___x_692_ = lean_nat_add(v___y_675_, v___x_687_);
lean_inc(v___x_691_);
v___x_693_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(v_source_690_, v___x_692_, v___x_691_);
v___x_694_ = lean_string_utf8_next(v_source_690_, v___x_691_);
lean_dec(v___x_691_);
v___x_695_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd(v_source_690_, v___x_694_);
lean_dec(v___x_694_);
v___x_696_ = lean_string_is_valid_pos(v_source_690_, v_leaderTailPos_680_);
if (v___x_696_ == 0)
{
lean_dec_ref(v_source_690_);
v___y_657_ = v___x_693_;
v___y_658_ = v___y_672_;
v___y_659_ = v___y_675_;
v___y_660_ = v_numFields_678_;
v___y_661_ = v_hasWith_677_;
v___y_662_ = v___x_686_;
v___y_663_ = v___x_695_;
v___y_664_ = v___y_674_;
v___y_665_ = v_lastFieldTailPos_x3f_676_;
v___y_666_ = v_leaderTailPos_680_;
goto v___jp_656_;
}
else
{
uint8_t v___x_697_; 
v___x_697_ = lean_string_is_valid_pos(v_source_690_, v___x_695_);
if (v___x_697_ == 0)
{
lean_dec_ref(v_source_690_);
v___y_657_ = v___x_693_;
v___y_658_ = v___y_672_;
v___y_659_ = v___y_675_;
v___y_660_ = v_numFields_678_;
v___y_661_ = v_hasWith_677_;
v___y_662_ = v___x_686_;
v___y_663_ = v___x_695_;
v___y_664_ = v___y_674_;
v___y_665_ = v_lastFieldTailPos_x3f_676_;
v___y_666_ = v_leaderTailPos_680_;
goto v___jp_656_;
}
else
{
uint8_t v___x_698_; 
v___x_698_ = lean_nat_dec_le(v_leaderTailPos_680_, v___x_695_);
if (v___x_698_ == 0)
{
lean_dec_ref(v_source_690_);
v___y_657_ = v___x_693_;
v___y_658_ = v___y_672_;
v___y_659_ = v___y_675_;
v___y_660_ = v_numFields_678_;
v___y_661_ = v_hasWith_677_;
v___y_662_ = v___x_686_;
v___y_663_ = v___x_695_;
v___y_664_ = v___y_674_;
v___y_665_ = v_lastFieldTailPos_x3f_676_;
v___y_666_ = v_leaderTailPos_680_;
goto v___jp_656_;
}
else
{
lean_object* v___x_699_; 
lean_inc_n(v___x_695_, 2);
lean_inc_n(v_leaderTailPos_680_, 2);
v___x_699_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_699_, 0, v_source_690_);
lean_ctor_set(v___x_699_, 1, v_leaderTailPos_680_);
lean_ctor_set(v___x_699_, 2, v___x_695_);
v___y_637_ = v___x_693_;
v___y_638_ = v___y_675_;
v___y_639_ = v___y_672_;
v___y_640_ = v_numFields_678_;
v___y_641_ = v_hasWith_677_;
v___y_642_ = v___x_695_;
v___y_643_ = v___x_686_;
v___y_644_ = v___y_674_;
v___y_645_ = v_leaderTailPos_680_;
v___y_646_ = v_lastFieldTailPos_x3f_676_;
v___y_647_ = v___x_699_;
v_startInclusive_648_ = v_leaderTailPos_680_;
v_endExclusive_649_ = v___x_695_;
goto v___jp_636_;
}
}
}
}
else
{
lean_object* v___x_700_; 
lean_dec_ref(v___y_673_);
v___x_700_ = lean_box(0);
v___y_611_ = v___y_672_;
v___y_612_ = v___y_675_;
v___y_613_ = v_numFields_678_;
v___y_614_ = v_hasWith_677_;
v___y_615_ = v___x_686_;
v___y_616_ = v___y_674_;
v___y_617_ = v_lastFieldTailPos_x3f_676_;
v___y_618_ = v_leaderTailPos_680_;
v___y_619_ = v___x_700_;
goto v___jp_610_;
}
}
v___jp_701_:
{
lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_706_ = lean_unsigned_to_nat(2u);
v___x_707_ = lean_nat_add(v___y_705_, v___x_706_);
lean_dec(v___y_705_);
v___y_672_ = v___y_702_;
v___y_673_ = v___y_703_;
v___y_674_ = v___y_704_;
v___y_675_ = v___x_707_;
goto v___jp_671_;
}
v___jp_708_:
{
lean_object* v_toCold_710_; lean_object* v_fileMap_711_; lean_object* v_initFieldPos_x3f_712_; lean_object* v_openingPos_713_; lean_object* v_closingPos_714_; lean_object* v___f_715_; 
v_toCold_710_ = lean_ctor_get(v_a_528_, 0);
v_fileMap_711_ = lean_ctor_get(v_toCold_710_, 1);
v_initFieldPos_x3f_712_ = lean_ctor_get(v_val_532_, 0);
v_openingPos_713_ = lean_ctor_get(v_val_532_, 3);
v_closingPos_714_ = lean_ctor_get(v_val_532_, 6);
lean_inc_ref(v_fileMap_711_);
v___f_715_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1___boxed), 2, 1);
lean_closure_set(v___f_715_, 0, v_fileMap_711_);
if (lean_obj_tag(v_initFieldPos_x3f_712_) == 1)
{
lean_object* v_val_716_; lean_object* v___x_717_; 
v_val_716_ = lean_ctor_get(v_initFieldPos_x3f_712_, 0);
lean_inc_ref_n(v_fileMap_711_, 2);
v___x_717_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(v_fileMap_711_, v_val_716_);
v___y_672_ = v___y_709_;
v___y_673_ = v_fileMap_711_;
v___y_674_ = v___f_715_;
v___y_675_ = v___x_717_;
goto v___jp_671_;
}
else
{
lean_object* v___x_718_; lean_object* v___x_719_; uint8_t v___x_720_; 
lean_inc_ref_n(v_fileMap_711_, 2);
v___x_718_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(v_fileMap_711_, v_openingPos_713_);
v___x_719_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(v_fileMap_711_, v_closingPos_714_);
v___x_720_ = lean_nat_dec_le(v___x_718_, v___x_719_);
if (v___x_720_ == 0)
{
lean_dec(v___x_718_);
lean_inc_ref(v_fileMap_711_);
v___y_702_ = v___y_709_;
v___y_703_ = v_fileMap_711_;
v___y_704_ = v___f_715_;
v___y_705_ = v___x_719_;
goto v___jp_701_;
}
else
{
lean_dec(v___x_719_);
lean_inc_ref(v_fileMap_711_);
v___y_702_ = v___y_709_;
v___y_703_ = v_fileMap_711_;
v___y_704_ = v___f_715_;
v___y_705_ = v___x_718_;
goto v___jp_701_;
}
}
}
v___jp_721_:
{
uint8_t v___x_723_; lean_object* v___x_724_; 
v___x_723_ = 1;
v___x_724_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_724_, 0, v___y_722_);
lean_ctor_set_uint8(v___x_724_, sizeof(void*)*1, v___x_723_);
v___y_709_ = v___x_724_;
goto v___jp_708_;
}
}
else
{
uint8_t v_tag_735_; 
lean_del_object(v___x_534_);
lean_dec(v_val_532_);
lean_dec(v_stx_525_);
v_tag_735_ = 1;
struct lean_results_1 _res = {v___y_538_, v_tag_735_};
return _res;
}
}
}
else
{
lean_object* v___x_737_; uint8_t v_tag_738_; 
lean_dec(v___x_531_);
lean_dec(v_stx_525_);
lean_dec_ref(v_fields_524_);
v___x_737_ = l_Lean_MessageData_nil;
v_tag_738_ = 0;
struct lean_results_1 _res = {v___x_737_, v_tag_738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed(lean_object* v_fields_739_, lean_object* v_stx_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_){
_start:
{
lean_object* v_res_746_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint(v_fields_739_, v_stx_740_, v_a_741_, v_a_742_, v_a_743_, v_a_744_);
v_res_746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_746_, 0, _res.v0);
}
lean_dec(v_a_744_);
lean_dec_ref(v_a_743_);
lean_dec(v_a_742_);
lean_dec_ref(v_a_741_);
return v_res_746_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3(lean_object* v___x_747_, lean_object* v_n_748_, lean_object* v_j_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(v___x_747_, v_j_749_, v_a_751_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___boxed(lean_object* v___x_753_, lean_object* v_n_754_, lean_object* v_j_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v_res_758_; 
v_res_758_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3(v___x_753_, v_n_754_, v_j_755_, v_a_756_, v_a_757_);
lean_dec(v_n_754_);
lean_dec_ref(v___x_753_);
return v_res_758_;
}
}
lean_object* runtime_initialize_Lean_Meta_Hint(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_StructInstHint(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Hint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed__const__1 = _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed__const__1();
lean_mark_persistent(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_StructInstHint(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Hint(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_StructInstHint(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Hint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_StructInstHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_StructInstHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_StructInstHint(builtin);
}
#ifdef __cplusplus
}
#endif
