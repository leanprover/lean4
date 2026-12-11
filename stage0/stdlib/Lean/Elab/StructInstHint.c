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
extern lean_object* l_Lean_MessageData_nil;
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_delab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PrettyPrinter_ppCategory(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_hint(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f(lean_object* v_stx_10_){
_start:
{
lean_object* v___y_12_; lean_object* v___y_13_; lean_object* v___y_14_; lean_object* v___y_15_; uint8_t v___y_16_; lean_object* v___y_17_; lean_object* v___y_18_; lean_object* v___y_19_; uint8_t v___y_23_; lean_object* v___y_24_; lean_object* v___y_25_; lean_object* v___y_26_; uint8_t v___y_27_; lean_object* v___y_28_; lean_object* v___y_29_; lean_object* v___y_30_; lean_object* v_fst_39_; uint8_t v_snd_40_; lean_object* v___x_67_; 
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
lean_ctor_set(v___x_20_, 0, v___y_18_);
lean_ctor_set(v___x_20_, 1, v___y_19_);
lean_ctor_set(v___x_20_, 2, v___y_14_);
lean_ctor_set(v___x_20_, 3, v___y_17_);
lean_ctor_set(v___x_20_, 4, v___y_13_);
lean_ctor_set(v___x_20_, 5, v___y_15_);
lean_ctor_set(v___x_20_, 6, v___y_12_);
lean_ctor_set_uint8(v___x_20_, sizeof(void*)*7, v___y_16_);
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
v___y_12_ = v___y_25_;
v___y_13_ = v___y_24_;
v___y_14_ = v___x_31_;
v___y_15_ = v___y_26_;
v___y_16_ = v___y_27_;
v___y_17_ = v___y_28_;
v___y_18_ = v___y_30_;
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
v___y_12_ = v___y_25_;
v___y_13_ = v___y_24_;
v___y_14_ = v___x_31_;
v___y_15_ = v___y_26_;
v___y_16_ = v___y_27_;
v___y_17_ = v___y_28_;
v___y_18_ = v___y_30_;
v___y_19_ = v___x_37_;
goto v___jp_11_;
}
}
v___jp_38_:
{
uint8_t v___x_41_; lean_object* v___x_42_; 
v___x_41_ = 0;
v___x_42_ = l_Lean_Syntax_getPos_x3f(v_fst_39_, v___x_41_);
if (lean_obj_tag(v___x_42_) == 0)
{
lean_object* v___x_43_; 
lean_dec(v_fst_39_);
lean_dec(v_stx_10_);
v___x_43_ = lean_box(0);
return v___x_43_;
}
else
{
lean_object* v_val_44_; lean_object* v___x_45_; 
v_val_44_ = lean_ctor_get(v___x_42_, 0);
lean_inc(v_val_44_);
lean_dec_ref_known(v___x_42_, 1);
v___x_45_ = l_Lean_Syntax_getTailPos_x3f(v_fst_39_, v___x_41_);
lean_dec(v_fst_39_);
if (lean_obj_tag(v___x_45_) == 0)
{
lean_object* v___x_46_; 
lean_dec(v_val_44_);
lean_dec(v_stx_10_);
v___x_46_ = lean_box(0);
return v___x_46_;
}
else
{
lean_object* v_val_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v_val_47_ = lean_ctor_get(v___x_45_, 0);
lean_inc(v_val_47_);
lean_dec_ref_known(v___x_45_, 1);
v___x_48_ = lean_unsigned_to_nat(0u);
v___x_49_ = l_Lean_Syntax_getArg(v_stx_10_, v___x_48_);
v___x_50_ = l_Lean_Syntax_getPos_x3f(v___x_49_, v___x_41_);
lean_dec(v___x_49_);
if (lean_obj_tag(v___x_50_) == 0)
{
lean_object* v___x_51_; 
lean_dec(v_val_47_);
lean_dec(v_val_44_);
lean_dec(v_stx_10_);
v___x_51_ = lean_box(0);
return v___x_51_;
}
else
{
lean_object* v_val_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v_val_52_ = lean_ctor_get(v___x_50_, 0);
lean_inc(v_val_52_);
lean_dec_ref_known(v___x_50_, 1);
v___x_53_ = lean_unsigned_to_nat(5u);
v___x_54_ = l_Lean_Syntax_getArg(v_stx_10_, v___x_53_);
v___x_55_ = l_Lean_Syntax_getPos_x3f(v___x_54_, v___x_41_);
lean_dec(v___x_54_);
if (lean_obj_tag(v___x_55_) == 0)
{
lean_object* v___x_56_; 
lean_dec(v_val_52_);
lean_dec(v_val_47_);
lean_dec(v_val_44_);
lean_dec(v_stx_10_);
v___x_56_ = lean_box(0);
return v___x_56_;
}
else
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
v___y_24_ = v_val_44_;
v___y_25_ = v_val_57_;
v___y_26_ = v_val_47_;
v___y_27_ = v_snd_40_;
v___y_28_ = v_val_52_;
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
v___y_24_ = v_val_44_;
v___y_25_ = v_val_57_;
v___y_26_ = v_val_47_;
v___y_27_ = v_snd_40_;
v___y_28_ = v_val_52_;
v___y_29_ = v___x_61_;
v___y_30_ = v___x_66_;
goto v___jp_22_;
}
}
}
}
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
if (lean_obj_tag(v___x_108_) == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = lean_nat_sub(v___x_104_, v___x_106_);
v___x_110_ = lean_nat_add(v___x_106_, v___x_109_);
lean_dec(v___x_109_);
lean_dec(v___x_106_);
return v___x_110_;
}
else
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(lean_object* v_stx_139_, lean_object* v_view_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_numFields_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v_numFields_143_ = lean_ctor_get(v_view_140_, 2);
v___x_144_ = lean_unsigned_to_nat(2u);
v___x_145_ = lean_nat_dec_le(v___x_144_, v_numFields_143_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = lean_box(v___x_145_);
v___x_147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
return v___x_147_;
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
lean_object* v___x_161_; lean_object* v___x_162_; 
lean_dec(v_lastInterveningSepIdx_156_);
lean_dec(v_rawFields_150_);
v___x_161_ = lean_box(v___x_160_);
v___x_162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_162_, 0, v___x_161_);
return v___x_162_;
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
if (lean_obj_tag(v___x_166_) == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; 
lean_dec(v_lastInterveningSepIdx_156_);
lean_dec(v_rawFields_150_);
v___x_167_ = lean_box(v___x_165_);
v___x_168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
return v___x_168_;
}
else
{
lean_object* v_val_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_213_; 
v_val_169_ = lean_ctor_get(v___x_166_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v___x_166_);
if (v_isSharedCheck_213_ == 0)
{
v___x_171_ = v___x_166_;
v_isShared_172_ = v_isSharedCheck_213_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_val_169_);
lean_dec(v___x_166_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_213_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_173_ = lean_nat_add(v_lastInterveningSepIdx_156_, v___x_153_);
lean_dec(v_lastInterveningSepIdx_156_);
v___x_174_ = l_Lean_Syntax_getArg(v_rawFields_150_, v___x_173_);
lean_dec(v___x_173_);
lean_dec(v_rawFields_150_);
v___x_175_ = l_Lean_Syntax_getPos_x3f(v___x_174_, v___x_165_);
if (lean_obj_tag(v___x_175_) == 0)
{
lean_object* v___x_176_; lean_object* v___x_178_; 
lean_dec(v___x_174_);
lean_dec(v_val_169_);
v___x_176_ = lean_box(v___x_165_);
if (v_isShared_172_ == 0)
{
lean_ctor_set_tag(v___x_171_, 0);
lean_ctor_set(v___x_171_, 0, v___x_176_);
v___x_178_ = v___x_171_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v___x_176_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
else
{
lean_object* v_val_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_212_; 
lean_del_object(v___x_171_);
v_val_180_ = lean_ctor_get(v___x_175_, 0);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_175_);
if (v_isSharedCheck_212_ == 0)
{
v___x_182_ = v___x_175_;
v_isShared_183_ = v_isSharedCheck_212_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_val_180_);
lean_dec(v___x_175_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_212_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_184_; 
v___x_184_ = l_Lean_Syntax_getTailPos_x3f(v___x_174_, v___x_165_);
lean_dec(v___x_174_);
if (lean_obj_tag(v___x_184_) == 0)
{
lean_object* v___x_185_; lean_object* v___x_187_; 
lean_dec(v_val_180_);
lean_dec(v_val_169_);
v___x_185_ = lean_box(v___x_165_);
if (v_isShared_183_ == 0)
{
lean_ctor_set_tag(v___x_182_, 0);
lean_ctor_set(v___x_182_, 0, v___x_185_);
v___x_187_ = v___x_182_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_185_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
return v___x_187_;
}
}
else
{
lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_210_; 
lean_del_object(v___x_182_);
v_isSharedCheck_210_ = !lean_is_exclusive(v___x_184_);
if (v_isSharedCheck_210_ == 0)
{
lean_object* v_unused_211_; 
v_unused_211_ = lean_ctor_get(v___x_184_, 0);
lean_dec(v_unused_211_);
v___x_190_ = v___x_184_;
v_isShared_191_ = v_isSharedCheck_210_;
goto v_resetjp_189_;
}
else
{
lean_dec(v___x_184_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_210_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v_toCold_192_; lean_object* v_fileMap_193_; lean_object* v___x_194_; lean_object* v_line_195_; lean_object* v_character_196_; lean_object* v___x_197_; lean_object* v_line_198_; lean_object* v_character_199_; uint8_t v___x_200_; 
v_toCold_192_ = lean_ctor_get(v_a_141_, 0);
v_fileMap_193_ = lean_ctor_get(v_toCold_192_, 1);
lean_inc_ref_n(v_fileMap_193_, 2);
v___x_194_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_193_, v_val_169_);
lean_dec(v_val_169_);
v_line_195_ = lean_ctor_get(v___x_194_, 0);
lean_inc(v_line_195_);
v_character_196_ = lean_ctor_get(v___x_194_, 1);
lean_inc(v_character_196_);
lean_dec_ref(v___x_194_);
v___x_197_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_193_, v_val_180_);
lean_dec(v_val_180_);
v_line_198_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_line_198_);
v_character_199_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_character_199_);
lean_dec_ref(v___x_197_);
v___x_200_ = lean_nat_dec_eq(v_line_198_, v_line_195_);
lean_dec(v_line_195_);
lean_dec(v_line_198_);
if (v___x_200_ == 0)
{
uint8_t v___x_201_; lean_object* v___x_202_; lean_object* v___x_204_; 
v___x_201_ = lean_nat_dec_lt(v_character_199_, v_character_196_);
lean_dec(v_character_196_);
lean_dec(v_character_199_);
v___x_202_ = lean_box(v___x_201_);
if (v_isShared_191_ == 0)
{
lean_ctor_set_tag(v___x_190_, 0);
lean_ctor_set(v___x_190_, 0, v___x_202_);
v___x_204_ = v___x_190_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_202_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
else
{
lean_object* v___x_206_; lean_object* v___x_208_; 
lean_dec(v_character_199_);
lean_dec(v_character_196_);
v___x_206_ = lean_box(v___x_145_);
if (v_isShared_191_ == 0)
{
lean_ctor_set_tag(v___x_190_, 0);
lean_ctor_set(v___x_190_, 0, v___x_206_);
v___x_208_ = v___x_190_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_206_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg___boxed(lean_object* v_stx_214_, lean_object* v_view_215_, lean_object* v_a_216_, lean_object* v_a_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(v_stx_214_, v_view_215_, v_a_216_);
lean_dec_ref(v_a_216_);
lean_dec_ref(v_view_215_);
lean_dec(v_stx_214_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle(lean_object* v_stx_219_, lean_object* v_view_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(v_stx_219_, v_view_220_, v_a_223_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___boxed(lean_object* v_stx_227_, lean_object* v_view_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle(v_stx_227_, v_view_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
lean_dec(v_a_230_);
lean_dec_ref(v_a_229_);
lean_dec_ref(v_view_228_);
lean_dec(v_stx_227_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(lean_object* v_opts_235_, lean_object* v_opt_236_){
_start:
{
lean_object* v_name_237_; lean_object* v_defValue_238_; lean_object* v_map_239_; lean_object* v___x_240_; 
v_name_237_ = lean_ctor_get(v_opt_236_, 0);
v_defValue_238_ = lean_ctor_get(v_opt_236_, 1);
v_map_239_ = lean_ctor_get(v_opts_235_, 0);
v___x_240_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_239_, v_name_237_);
if (lean_obj_tag(v___x_240_) == 0)
{
lean_inc(v_defValue_238_);
return v_defValue_238_;
}
else
{
lean_object* v_val_241_; 
v_val_241_ = lean_ctor_get(v___x_240_, 0);
lean_inc(v_val_241_);
lean_dec_ref_known(v___x_240_, 1);
if (lean_obj_tag(v_val_241_) == 3)
{
lean_object* v_v_242_; 
v_v_242_ = lean_ctor_get(v_val_241_, 0);
lean_inc(v_v_242_);
lean_dec_ref_known(v_val_241_, 1);
return v_v_242_;
}
else
{
lean_dec(v_val_241_);
lean_inc(v_defValue_238_);
return v_defValue_238_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0___boxed(lean_object* v_opts_243_, lean_object* v_opt_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(v_opts_243_, v_opt_244_);
lean_dec_ref(v_opt_244_);
lean_dec_ref(v_opts_243_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__5(lean_object* v_msg_246_){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = l_String_instInhabitedSlice;
v___x_248_ = lean_panic_fn_borrowed(v___x_247_, v_msg_246_);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0(lean_object* v_x_250_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___closed__0));
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0___boxed(lean_object* v_x_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__0(v_x_252_);
lean_dec_ref(v_x_252_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(lean_object* v_fileMap_254_, lean_object* v_p_255_){
_start:
{
lean_object* v___x_256_; lean_object* v_character_257_; 
v___x_256_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_254_, v_p_255_);
v_character_257_ = lean_ctor_get(v___x_256_, 1);
lean_inc(v_character_257_);
lean_dec_ref(v___x_256_);
return v_character_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1___boxed(lean_object* v_fileMap_258_, lean_object* v_p_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(v_fileMap_258_, v_p_259_);
lean_dec(v_p_259_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(lean_object* v___x_261_, lean_object* v_j_262_, lean_object* v_a_263_){
_start:
{
lean_object* v_zero_264_; uint8_t v_isZero_265_; 
v_zero_264_ = lean_unsigned_to_nat(0u);
v_isZero_265_ = lean_nat_dec_eq(v_j_262_, v_zero_264_);
if (v_isZero_265_ == 1)
{
lean_dec(v_j_262_);
return v_a_263_;
}
else
{
lean_object* v_one_266_; lean_object* v_n_267_; lean_object* v___x_268_; 
v_one_266_ = lean_unsigned_to_nat(1u);
v_n_267_ = lean_nat_sub(v_j_262_, v_one_266_);
lean_dec(v_j_262_);
v___x_268_ = lean_string_utf8_next(v___x_261_, v_a_263_);
lean_dec(v_a_263_);
v_j_262_ = v_n_267_;
v_a_263_ = v___x_268_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg___boxed(lean_object* v___x_270_, lean_object* v_j_271_, lean_object* v_a_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(v___x_270_, v_j_271_, v_a_272_);
lean_dec_ref(v___x_270_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7(lean_object* v_as_276_, size_t v_i_277_, size_t v_stop_278_, lean_object* v_b_279_){
_start:
{
uint8_t v___x_280_; 
v___x_280_ = lean_usize_dec_eq(v_i_277_, v_stop_278_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; size_t v___x_288_; size_t v___x_289_; 
v___x_281_ = lean_array_uget_borrowed(v_as_276_, v_i_277_);
v___x_282_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7___closed__0));
v___x_283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_283_, 0, v_b_279_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
v___x_284_ = lean_box(1);
v___x_285_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_283_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
lean_inc(v___x_281_);
v___x_286_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_286_, 0, v___x_281_);
v___x_287_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_287_, 0, v___x_285_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
v___x_288_ = ((size_t)1ULL);
v___x_289_ = lean_usize_add(v_i_277_, v___x_288_);
v_i_277_ = v___x_289_;
v_b_279_ = v___x_287_;
goto _start;
}
else
{
return v_b_279_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7___boxed(lean_object* v_as_291_, lean_object* v_i_292_, lean_object* v_stop_293_, lean_object* v_b_294_){
_start:
{
size_t v_i_boxed_295_; size_t v_stop_boxed_296_; lean_object* v_res_297_; 
v_i_boxed_295_ = lean_unbox_usize(v_i_292_);
lean_dec(v_i_292_);
v_stop_boxed_296_ = lean_unbox_usize(v_stop_293_);
lean_dec(v_stop_293_);
v_res_297_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7(v_as_291_, v_i_boxed_295_, v_stop_boxed_296_, v_b_294_);
lean_dec_ref(v_as_291_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6_spec__7(lean_object* v_x_298_, lean_object* v_x_299_, lean_object* v_x_300_){
_start:
{
if (lean_obj_tag(v_x_300_) == 0)
{
lean_dec(v_x_298_);
return v_x_299_;
}
else
{
lean_object* v_head_301_; lean_object* v_tail_302_; lean_object* v___x_304_; uint8_t v_isShared_305_; uint8_t v_isSharedCheck_312_; 
v_head_301_ = lean_ctor_get(v_x_300_, 0);
v_tail_302_ = lean_ctor_get(v_x_300_, 1);
v_isSharedCheck_312_ = !lean_is_exclusive(v_x_300_);
if (v_isSharedCheck_312_ == 0)
{
v___x_304_ = v_x_300_;
v_isShared_305_ = v_isSharedCheck_312_;
goto v_resetjp_303_;
}
else
{
lean_inc(v_tail_302_);
lean_inc(v_head_301_);
lean_dec(v_x_300_);
v___x_304_ = lean_box(0);
v_isShared_305_ = v_isSharedCheck_312_;
goto v_resetjp_303_;
}
v_resetjp_303_:
{
lean_object* v___x_307_; 
lean_inc(v_x_298_);
if (v_isShared_305_ == 0)
{
lean_ctor_set_tag(v___x_304_, 5);
lean_ctor_set(v___x_304_, 1, v_x_298_);
lean_ctor_set(v___x_304_, 0, v_x_299_);
v___x_307_ = v___x_304_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v_x_299_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v_x_298_);
v___x_307_ = v_reuseFailAlloc_311_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_308_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_308_, 0, v_head_301_);
v___x_309_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_307_);
lean_ctor_set(v___x_309_, 1, v___x_308_);
v_x_299_ = v___x_309_;
v_x_300_ = v_tail_302_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6(lean_object* v_x_313_, lean_object* v_x_314_){
_start:
{
if (lean_obj_tag(v_x_313_) == 0)
{
lean_object* v___x_315_; 
lean_dec(v_x_314_);
v___x_315_ = lean_box(0);
return v___x_315_;
}
else
{
lean_object* v_tail_316_; 
v_tail_316_ = lean_ctor_get(v_x_313_, 1);
if (lean_obj_tag(v_tail_316_) == 0)
{
lean_object* v_head_317_; lean_object* v___x_318_; 
lean_dec(v_x_314_);
v_head_317_ = lean_ctor_get(v_x_313_, 0);
lean_inc(v_head_317_);
lean_dec_ref_known(v_x_313_, 2);
v___x_318_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_318_, 0, v_head_317_);
return v___x_318_;
}
else
{
lean_object* v_head_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
lean_inc_ref(v_tail_316_);
v_head_319_ = lean_ctor_get(v_x_313_, 0);
lean_inc(v_head_319_);
lean_dec_ref_known(v_x_313_, 2);
v___x_320_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_320_, 0, v_head_319_);
v___x_321_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6_spec__7(v_x_314_, v___x_320_, v_tail_316_);
return v___x_321_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1(lean_object* v_o_325_, lean_object* v_k_326_, uint8_t v_v_327_){
_start:
{
lean_object* v_map_328_; uint8_t v_hasTrace_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_343_; 
v_map_328_ = lean_ctor_get(v_o_325_, 0);
v_hasTrace_329_ = lean_ctor_get_uint8(v_o_325_, sizeof(void*)*1);
v_isSharedCheck_343_ = !lean_is_exclusive(v_o_325_);
if (v_isSharedCheck_343_ == 0)
{
v___x_331_ = v_o_325_;
v_isShared_332_ = v_isSharedCheck_343_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_map_328_);
lean_dec(v_o_325_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_343_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_333_, 0, v_v_327_);
lean_inc(v_k_326_);
v___x_334_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_326_, v___x_333_, v_map_328_);
if (v_hasTrace_329_ == 0)
{
lean_object* v___x_335_; uint8_t v___x_336_; lean_object* v___x_338_; 
v___x_335_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___closed__1));
v___x_336_ = l_Lean_Name_isPrefixOf(v___x_335_, v_k_326_);
lean_dec(v_k_326_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 0, v___x_334_);
v___x_338_ = v___x_331_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_334_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_ctor_set_uint8(v___x_338_, sizeof(void*)*1, v___x_336_);
return v___x_338_;
}
}
else
{
lean_object* v___x_341_; 
lean_dec(v_k_326_);
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 0, v___x_334_);
v___x_341_ = v___x_331_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_334_);
lean_ctor_set_uint8(v_reuseFailAlloc_342_, sizeof(void*)*1, v_hasTrace_329_);
v___x_341_ = v_reuseFailAlloc_342_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
return v___x_341_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1___boxed(lean_object* v_o_344_, lean_object* v_k_345_, lean_object* v_v_346_){
_start:
{
uint8_t v_v_boxed_347_; lean_object* v_res_348_; 
v_v_boxed_347_ = lean_unbox(v_v_346_);
v_res_348_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1(v_o_344_, v_k_345_, v_v_boxed_347_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1(lean_object* v_opts_349_, lean_object* v_opt_350_, uint8_t v_val_351_){
_start:
{
lean_object* v_name_352_; lean_object* v___x_353_; 
v_name_352_ = lean_ctor_get(v_opt_350_, 0);
lean_inc(v_name_352_);
lean_dec_ref(v_opt_350_);
v___x_353_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1_spec__1(v_opts_349_, v_name_352_, v_val_351_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1___boxed(lean_object* v_opts_354_, lean_object* v_opt_355_, lean_object* v_val_356_){
_start:
{
uint8_t v_val_boxed_357_; lean_object* v_res_358_; 
v_val_boxed_357_ = lean_unbox(v_val_356_);
v_res_358_ = l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1(v_opts_354_, v_opt_355_, v_val_boxed_357_);
return v_res_358_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4(void){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_364_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5(void){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_365_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__4);
v___x_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_366_, 0, v___x_365_);
return v___x_366_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6(void){
_start:
{
lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_367_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__5);
v___x_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
lean_ctor_set(v___x_368_, 1, v___x_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2(size_t v_sz_369_, size_t v_i_370_, lean_object* v_bs_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
uint8_t v___x_377_; 
v___x_377_ = lean_usize_dec_lt(v_i_370_, v_sz_369_);
if (v___x_377_ == 0)
{
lean_object* v___x_378_; 
v___x_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_378_, 0, v_bs_371_);
return v___x_378_;
}
else
{
lean_object* v_v_379_; lean_object* v_fst_380_; lean_object* v_snd_381_; lean_object* v___x_382_; lean_object* v_bs_x27_383_; lean_object* v_value_385_; 
v_v_379_ = lean_array_uget_borrowed(v_bs_371_, v_i_370_);
v_fst_380_ = lean_ctor_get(v_v_379_, 0);
lean_inc(v_fst_380_);
v_snd_381_ = lean_ctor_get(v_v_379_, 1);
lean_inc(v_snd_381_);
v___x_382_ = lean_unsigned_to_nat(0u);
v_bs_x27_383_ = lean_array_uset(v_bs_371_, v_i_370_, v___x_382_);
if (lean_obj_tag(v_snd_381_) == 0)
{
lean_object* v___x_394_; 
v___x_394_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__1));
v_value_385_ = v___x_394_;
goto v___jp_384_;
}
else
{
lean_object* v_toCold_395_; lean_object* v_val_396_; lean_object* v_currRecDepth_397_; lean_object* v_ref_398_; uint8_t v_suppressElabErrors_399_; uint8_t v_checkDeprecated_400_; uint8_t v_isRecordingDeps_401_; lean_object* v_fileName_402_; lean_object* v_fileMap_403_; lean_object* v_options_404_; lean_object* v_currNamespace_405_; lean_object* v_openDecls_406_; lean_object* v_initHeartbeats_407_; lean_object* v_maxHeartbeats_408_; lean_object* v_quotContext_409_; lean_object* v_currMacroScope_410_; lean_object* v_cancelTk_x3f_411_; lean_object* v_inheritedTraceOptions_412_; lean_object* v___x_413_; uint16_t v___y_415_; lean_object* v___y_416_; lean_object* v_fileName_417_; lean_object* v_fileMap_418_; lean_object* v_currNamespace_419_; lean_object* v_openDecls_420_; lean_object* v_initHeartbeats_421_; lean_object* v_maxHeartbeats_422_; lean_object* v_quotContext_423_; lean_object* v_currMacroScope_424_; lean_object* v_cancelTk_x3f_425_; lean_object* v_inheritedTraceOptions_426_; lean_object* v_currRecDepth_427_; lean_object* v_ref_428_; uint8_t v_suppressElabErrors_429_; uint8_t v_checkDeprecated_430_; uint8_t v_isRecordingDeps_431_; lean_object* v___y_432_; uint16_t v___y_461_; uint8_t v___y_462_; lean_object* v___y_463_; lean_object* v___y_486_; 
v_toCold_395_ = lean_ctor_get(v___y_374_, 0);
v_val_396_ = lean_ctor_get(v_snd_381_, 0);
lean_inc(v_val_396_);
lean_dec_ref_known(v_snd_381_, 1);
v_currRecDepth_397_ = lean_ctor_get(v___y_374_, 1);
v_ref_398_ = lean_ctor_get(v___y_374_, 2);
v_suppressElabErrors_399_ = lean_ctor_get_uint8(v___y_374_, sizeof(void*)*3 + 2);
v_checkDeprecated_400_ = lean_ctor_get_uint8(v___y_374_, sizeof(void*)*3 + 3);
v_isRecordingDeps_401_ = lean_ctor_get_uint8(v___y_374_, sizeof(void*)*3 + 4);
v_fileName_402_ = lean_ctor_get(v_toCold_395_, 0);
v_fileMap_403_ = lean_ctor_get(v_toCold_395_, 1);
v_options_404_ = lean_ctor_get(v_toCold_395_, 2);
v_currNamespace_405_ = lean_ctor_get(v_toCold_395_, 4);
v_openDecls_406_ = lean_ctor_get(v_toCold_395_, 5);
v_initHeartbeats_407_ = lean_ctor_get(v_toCold_395_, 6);
v_maxHeartbeats_408_ = lean_ctor_get(v_toCold_395_, 7);
v_quotContext_409_ = lean_ctor_get(v_toCold_395_, 8);
v_currMacroScope_410_ = lean_ctor_get(v_toCold_395_, 9);
v_cancelTk_x3f_411_ = lean_ctor_get(v_toCold_395_, 10);
v_inheritedTraceOptions_412_ = lean_ctor_get(v_toCold_395_, 11);
v___x_413_ = lean_box(1);
if (v_isRecordingDeps_401_ == 0)
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = l_Lean_pp_mvars;
lean_inc_ref(v_options_404_);
v___x_497_ = l_Lean_Option_set___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__1(v_options_404_, v___x_496_, v_isRecordingDeps_401_);
v___y_486_ = v___x_497_;
goto v___jp_485_;
}
else
{
lean_object* v___x_498_; 
lean_inc_ref(v_options_404_);
v___x_498_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_404_);
v___y_486_ = v___x_498_;
goto v___jp_485_;
}
v___jp_414_:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_433_ = l_Lean_maxRecDepth;
v___x_434_ = l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(v___y_416_, v___x_433_);
v___x_435_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_435_, 0, v_fileName_417_);
lean_ctor_set(v___x_435_, 1, v_fileMap_418_);
lean_ctor_set(v___x_435_, 2, v___y_416_);
lean_ctor_set(v___x_435_, 3, v___x_434_);
lean_ctor_set(v___x_435_, 4, v_currNamespace_419_);
lean_ctor_set(v___x_435_, 5, v_openDecls_420_);
lean_ctor_set(v___x_435_, 6, v_initHeartbeats_421_);
lean_ctor_set(v___x_435_, 7, v_maxHeartbeats_422_);
lean_ctor_set(v___x_435_, 8, v_quotContext_423_);
lean_ctor_set(v___x_435_, 9, v_currMacroScope_424_);
lean_ctor_set(v___x_435_, 10, v_cancelTk_x3f_425_);
lean_ctor_set(v___x_435_, 11, v_inheritedTraceOptions_426_);
lean_inc(v_ref_428_);
lean_inc(v_currRecDepth_427_);
v___x_436_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v_currRecDepth_427_);
lean_ctor_set(v___x_436_, 2, v_ref_428_);
lean_ctor_set_uint16(v___x_436_, sizeof(void*)*3, v___y_415_);
lean_ctor_set_uint8(v___x_436_, sizeof(void*)*3 + 2, v_suppressElabErrors_429_);
lean_ctor_set_uint8(v___x_436_, sizeof(void*)*3 + 3, v_checkDeprecated_430_);
lean_ctor_set_uint8(v___x_436_, sizeof(void*)*3 + 4, v_isRecordingDeps_431_);
v___x_437_ = l_Lean_PrettyPrinter_delab(v_val_396_, v___x_413_, v___y_372_, v___y_373_, v___x_436_, v___y_432_);
lean_dec_ref_known(v___x_436_, 3);
if (lean_obj_tag(v___x_437_) == 0)
{
lean_object* v_a_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v_a_438_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_a_438_);
lean_dec_ref_known(v___x_437_, 1);
v___x_439_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__3));
v___x_440_ = l_Lean_PrettyPrinter_ppCategory(v___x_439_, v_a_438_, v___y_374_, v___y_375_);
if (lean_obj_tag(v___x_440_) == 0)
{
lean_object* v_a_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v_a_441_ = lean_ctor_get(v___x_440_, 0);
lean_inc(v_a_441_);
lean_dec_ref_known(v___x_440_, 1);
v___x_442_ = l_Std_Format_defWidth;
v___x_443_ = l_Std_Format_pretty(v_a_441_, v___x_442_, v___x_382_, v___x_382_);
v_value_385_ = v___x_443_;
goto v___jp_384_;
}
else
{
lean_object* v_a_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_451_; 
lean_dec_ref(v_bs_x27_383_);
lean_dec(v_fst_380_);
v_a_444_ = lean_ctor_get(v___x_440_, 0);
v_isSharedCheck_451_ = !lean_is_exclusive(v___x_440_);
if (v_isSharedCheck_451_ == 0)
{
v___x_446_ = v___x_440_;
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_a_444_);
lean_dec(v___x_440_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_451_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_449_; 
if (v_isShared_447_ == 0)
{
v___x_449_ = v___x_446_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v_a_444_);
v___x_449_ = v_reuseFailAlloc_450_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
return v___x_449_;
}
}
}
}
else
{
lean_object* v_a_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_459_; 
lean_dec_ref(v_bs_x27_383_);
lean_dec(v_fst_380_);
v_a_452_ = lean_ctor_get(v___x_437_, 0);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_437_);
if (v_isSharedCheck_459_ == 0)
{
v___x_454_ = v___x_437_;
v_isShared_455_ = v_isSharedCheck_459_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_a_452_);
lean_dec(v___x_437_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_459_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_457_; 
if (v_isShared_455_ == 0)
{
v___x_457_ = v___x_454_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_a_452_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
}
v___jp_460_:
{
lean_object* v___x_464_; lean_object* v_env_465_; lean_object* v_nextMacroScope_466_; lean_object* v_ngen_467_; lean_object* v_auxDeclNGen_468_; lean_object* v_traceState_469_; lean_object* v_recordedDeps_470_; lean_object* v_messages_471_; lean_object* v_infoState_472_; lean_object* v_snapshotTasks_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_483_; 
v___x_464_ = lean_st_ref_take(v___y_375_);
v_env_465_ = lean_ctor_get(v___x_464_, 0);
v_nextMacroScope_466_ = lean_ctor_get(v___x_464_, 1);
v_ngen_467_ = lean_ctor_get(v___x_464_, 2);
v_auxDeclNGen_468_ = lean_ctor_get(v___x_464_, 3);
v_traceState_469_ = lean_ctor_get(v___x_464_, 4);
v_recordedDeps_470_ = lean_ctor_get(v___x_464_, 6);
v_messages_471_ = lean_ctor_get(v___x_464_, 7);
v_infoState_472_ = lean_ctor_get(v___x_464_, 8);
v_snapshotTasks_473_ = lean_ctor_get(v___x_464_, 9);
v_isSharedCheck_483_ = !lean_is_exclusive(v___x_464_);
if (v_isSharedCheck_483_ == 0)
{
lean_object* v_unused_484_; 
v_unused_484_ = lean_ctor_get(v___x_464_, 5);
lean_dec(v_unused_484_);
v___x_475_ = v___x_464_;
v_isShared_476_ = v_isSharedCheck_483_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_snapshotTasks_473_);
lean_inc(v_infoState_472_);
lean_inc(v_messages_471_);
lean_inc(v_recordedDeps_470_);
lean_inc(v_traceState_469_);
lean_inc(v_auxDeclNGen_468_);
lean_inc(v_ngen_467_);
lean_inc(v_nextMacroScope_466_);
lean_inc(v_env_465_);
lean_dec(v___x_464_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_483_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_480_; 
v___x_477_ = l_Lean_Kernel_enableDiag(v_env_465_, v___y_462_);
v___x_478_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__6);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 5, v___x_478_);
lean_ctor_set(v___x_475_, 0, v___x_477_);
v___x_480_ = v___x_475_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v___x_477_);
lean_ctor_set(v_reuseFailAlloc_482_, 1, v_nextMacroScope_466_);
lean_ctor_set(v_reuseFailAlloc_482_, 2, v_ngen_467_);
lean_ctor_set(v_reuseFailAlloc_482_, 3, v_auxDeclNGen_468_);
lean_ctor_set(v_reuseFailAlloc_482_, 4, v_traceState_469_);
lean_ctor_set(v_reuseFailAlloc_482_, 5, v___x_478_);
lean_ctor_set(v_reuseFailAlloc_482_, 6, v_recordedDeps_470_);
lean_ctor_set(v_reuseFailAlloc_482_, 7, v_messages_471_);
lean_ctor_set(v_reuseFailAlloc_482_, 8, v_infoState_472_);
lean_ctor_set(v_reuseFailAlloc_482_, 9, v_snapshotTasks_473_);
v___x_480_ = v_reuseFailAlloc_482_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
lean_object* v___x_481_; 
v___x_481_ = lean_st_ref_put(v___y_375_, v___x_480_);
lean_inc_ref(v_inheritedTraceOptions_412_);
lean_inc(v_cancelTk_x3f_411_);
lean_inc(v_currMacroScope_410_);
lean_inc(v_quotContext_409_);
lean_inc(v_maxHeartbeats_408_);
lean_inc(v_initHeartbeats_407_);
lean_inc(v_openDecls_406_);
lean_inc(v_currNamespace_405_);
lean_inc_ref(v_fileMap_403_);
lean_inc_ref(v_fileName_402_);
v___y_415_ = v___y_461_;
v___y_416_ = v___y_463_;
v_fileName_417_ = v_fileName_402_;
v_fileMap_418_ = v_fileMap_403_;
v_currNamespace_419_ = v_currNamespace_405_;
v_openDecls_420_ = v_openDecls_406_;
v_initHeartbeats_421_ = v_initHeartbeats_407_;
v_maxHeartbeats_422_ = v_maxHeartbeats_408_;
v_quotContext_423_ = v_quotContext_409_;
v_currMacroScope_424_ = v_currMacroScope_410_;
v_cancelTk_x3f_425_ = v_cancelTk_x3f_411_;
v_inheritedTraceOptions_426_ = v_inheritedTraceOptions_412_;
v_currRecDepth_427_ = v_currRecDepth_397_;
v_ref_428_ = v_ref_398_;
v_suppressElabErrors_429_ = v_suppressElabErrors_399_;
v_checkDeprecated_430_ = v_checkDeprecated_400_;
v_isRecordingDeps_431_ = v_isRecordingDeps_401_;
v___y_432_ = v___y_375_;
goto v___jp_414_;
}
}
}
v___jp_485_:
{
uint16_t v___x_487_; lean_object* v___x_488_; lean_object* v_env_489_; uint8_t v___x_490_; uint16_t v___x_491_; uint16_t v___x_492_; uint16_t v___x_493_; uint8_t v___x_494_; 
v___x_487_ = l_Lean_OptionFlags_ofOptions(v___y_486_);
v___x_488_ = lean_st_ref_get(v___y_375_);
v_env_489_ = lean_ctor_get(v___x_488_, 0);
lean_inc_ref(v_env_489_);
lean_dec(v___x_488_);
v___x_490_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_489_);
lean_dec_ref(v_env_489_);
v___x_491_ = 512;
v___x_492_ = lean_uint16_land(v___x_487_, v___x_491_);
v___x_493_ = 0;
v___x_494_ = lean_uint16_dec_eq(v___x_492_, v___x_493_);
if (v___x_494_ == 0)
{
if (v___x_490_ == 0)
{
v___y_461_ = v___x_487_;
v___y_462_ = v___x_377_;
v___y_463_ = v___y_486_;
goto v___jp_460_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_412_);
lean_inc(v_cancelTk_x3f_411_);
lean_inc(v_currMacroScope_410_);
lean_inc(v_quotContext_409_);
lean_inc(v_maxHeartbeats_408_);
lean_inc(v_initHeartbeats_407_);
lean_inc(v_openDecls_406_);
lean_inc(v_currNamespace_405_);
lean_inc_ref(v_fileMap_403_);
lean_inc_ref(v_fileName_402_);
v___y_415_ = v___x_487_;
v___y_416_ = v___y_486_;
v_fileName_417_ = v_fileName_402_;
v_fileMap_418_ = v_fileMap_403_;
v_currNamespace_419_ = v_currNamespace_405_;
v_openDecls_420_ = v_openDecls_406_;
v_initHeartbeats_421_ = v_initHeartbeats_407_;
v_maxHeartbeats_422_ = v_maxHeartbeats_408_;
v_quotContext_423_ = v_quotContext_409_;
v_currMacroScope_424_ = v_currMacroScope_410_;
v_cancelTk_x3f_425_ = v_cancelTk_x3f_411_;
v_inheritedTraceOptions_426_ = v_inheritedTraceOptions_412_;
v_currRecDepth_427_ = v_currRecDepth_397_;
v_ref_428_ = v_ref_398_;
v_suppressElabErrors_429_ = v_suppressElabErrors_399_;
v_checkDeprecated_430_ = v_checkDeprecated_400_;
v_isRecordingDeps_431_ = v_isRecordingDeps_401_;
v___y_432_ = v___y_375_;
goto v___jp_414_;
}
}
else
{
if (v___x_490_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_412_);
lean_inc(v_cancelTk_x3f_411_);
lean_inc(v_currMacroScope_410_);
lean_inc(v_quotContext_409_);
lean_inc(v_maxHeartbeats_408_);
lean_inc(v_initHeartbeats_407_);
lean_inc(v_openDecls_406_);
lean_inc(v_currNamespace_405_);
lean_inc_ref(v_fileMap_403_);
lean_inc_ref(v_fileName_402_);
v___y_415_ = v___x_487_;
v___y_416_ = v___y_486_;
v_fileName_417_ = v_fileName_402_;
v_fileMap_418_ = v_fileMap_403_;
v_currNamespace_419_ = v_currNamespace_405_;
v_openDecls_420_ = v_openDecls_406_;
v_initHeartbeats_421_ = v_initHeartbeats_407_;
v_maxHeartbeats_422_ = v_maxHeartbeats_408_;
v_quotContext_423_ = v_quotContext_409_;
v_currMacroScope_424_ = v_currMacroScope_410_;
v_cancelTk_x3f_425_ = v_cancelTk_x3f_411_;
v_inheritedTraceOptions_426_ = v_inheritedTraceOptions_412_;
v_currRecDepth_427_ = v_currRecDepth_397_;
v_ref_428_ = v_ref_398_;
v_suppressElabErrors_429_ = v_suppressElabErrors_399_;
v_checkDeprecated_430_ = v_checkDeprecated_400_;
v_isRecordingDeps_431_ = v_isRecordingDeps_401_;
v___y_432_ = v___y_375_;
goto v___jp_414_;
}
else
{
uint8_t v___x_495_; 
v___x_495_ = 0;
v___y_461_ = v___x_487_;
v___y_462_ = v___x_495_;
v___y_463_ = v___y_486_;
goto v___jp_460_;
}
}
}
}
v___jp_384_:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; size_t v___x_390_; size_t v___x_391_; lean_object* v___x_392_; 
v___x_386_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fst_380_, v___x_377_);
v___x_387_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___closed__0));
v___x_388_ = lean_string_append(v___x_386_, v___x_387_);
v___x_389_ = lean_string_append(v___x_388_, v_value_385_);
lean_dec_ref(v_value_385_);
v___x_390_ = ((size_t)1ULL);
v___x_391_ = lean_usize_add(v_i_370_, v___x_390_);
v___x_392_ = lean_array_uset(v_bs_x27_383_, v_i_370_, v___x_389_);
v_i_370_ = v___x_391_;
v_bs_371_ = v___x_392_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2___boxed(lean_object* v_sz_499_, lean_object* v_i_500_, lean_object* v_bs_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_){
_start:
{
size_t v_sz_boxed_507_; size_t v_i_boxed_508_; lean_object* v_res_509_; 
v_sz_boxed_507_ = lean_unbox_usize(v_sz_499_);
lean_dec(v_sz_499_);
v_i_boxed_508_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
v_res_509_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2(v_sz_boxed_507_, v_i_boxed_508_, v_bs_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_);
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
lean_dec(v___y_503_);
lean_dec_ref(v___y_502_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4(lean_object* v_s_510_, lean_object* v_pos_511_){
_start:
{
lean_object* v_str_512_; lean_object* v_startInclusive_513_; lean_object* v_endExclusive_514_; lean_object* v___x_515_; lean_object* v___x_524_; lean_object* v___x_525_; uint8_t v_decide_526_; 
v_str_512_ = lean_ctor_get(v_s_510_, 0);
v_startInclusive_513_ = lean_ctor_get(v_s_510_, 1);
v_endExclusive_514_ = lean_ctor_get(v_s_510_, 2);
v___x_515_ = lean_nat_add(v_startInclusive_513_, v_pos_511_);
v___x_524_ = lean_unsigned_to_nat(0u);
v___x_525_ = lean_nat_sub(v_endExclusive_514_, v___x_515_);
v_decide_526_ = lean_nat_dec_eq(v___x_524_, v___x_525_);
lean_dec(v___x_525_);
if (v_decide_526_ == 0)
{
uint32_t v___x_527_; uint32_t v___x_528_; uint8_t v___x_529_; 
v___x_527_ = lean_string_utf8_get_fast(v_str_512_, v___x_515_);
v___x_528_ = 32;
v___x_529_ = lean_uint32_dec_eq(v___x_527_, v___x_528_);
if (v___x_529_ == 0)
{
uint32_t v___x_530_; uint8_t v___x_531_; 
v___x_530_ = 9;
v___x_531_ = lean_uint32_dec_eq(v___x_527_, v___x_530_);
if (v___x_531_ == 0)
{
uint32_t v___x_532_; uint8_t v___x_533_; 
v___x_532_ = 13;
v___x_533_ = lean_uint32_dec_eq(v___x_527_, v___x_532_);
if (v___x_533_ == 0)
{
uint32_t v___x_534_; uint8_t v___x_535_; 
v___x_534_ = 10;
v___x_535_ = lean_uint32_dec_eq(v___x_527_, v___x_534_);
if (v___x_535_ == 0)
{
lean_dec(v___x_515_);
return v_pos_511_;
}
else
{
goto v___jp_516_;
}
}
else
{
goto v___jp_516_;
}
}
else
{
goto v___jp_516_;
}
}
else
{
goto v___jp_516_;
}
}
else
{
lean_dec(v___x_515_);
return v_pos_511_;
}
v___jp_516_:
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_517_ = lean_string_utf8_next_fast(v_str_512_, v___x_515_);
v___x_518_ = lean_nat_sub(v___x_517_, v___x_515_);
lean_dec(v___x_515_);
v___x_519_ = lean_nat_add(v_pos_511_, v___x_518_);
lean_dec(v___x_518_);
v___x_520_ = lean_unsigned_to_nat(1u);
v___x_521_ = lean_nat_add(v_pos_511_, v___x_520_);
v___x_522_ = lean_nat_dec_le(v___x_521_, v___x_519_);
lean_dec(v___x_521_);
if (v___x_522_ == 0)
{
lean_dec(v___x_519_);
return v_pos_511_;
}
else
{
lean_dec(v_pos_511_);
v_pos_511_ = v___x_519_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4___boxed(lean_object* v_s_536_, lean_object* v_pos_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4(v_s_536_, v_pos_537_);
lean_dec_ref(v_s_536_);
return v_res_538_;
}
}
static lean_object* _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3(void){
_start:
{
lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_543_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__2));
v___x_544_ = l_Lean_stringToMessageData(v___x_543_);
return v___x_544_;
}
}
static lean_object* _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9(void){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_551_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__8));
v___x_552_ = lean_unsigned_to_nat(14u);
v___x_553_ = lean_unsigned_to_nat(22u);
v___x_554_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__7));
v___x_555_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__6));
v___x_556_ = l_mkPanicMessageWithDecl(v___x_555_, v___x_554_, v___x_553_, v___x_552_, v___x_551_);
return v___x_556_;
}
}
static lean_object* _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed__const__1(void){
_start:
{
uint32_t v___x_557_; lean_object* v___x_558_; 
v___x_557_ = 32;
v___x_558_ = lean_box_uint32(v___x_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint(lean_object* v_fields_559_, lean_object* v_stx_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_){
_start:
{
lean_object* v___x_566_; 
lean_inc(v_stx_560_);
v___x_566_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_mkFieldsHintView_x3f(v_stx_560_);
if (lean_obj_tag(v___x_566_) == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; 
lean_dec(v_stx_560_);
lean_dec_ref(v_fields_559_);
v___x_567_ = l_Lean_MessageData_nil;
v___x_568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
return v___x_568_;
}
else
{
lean_object* v_val_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_785_; 
v_val_569_ = lean_ctor_get(v___x_566_, 0);
v_isSharedCheck_785_ = !lean_is_exclusive(v___x_566_);
if (v_isSharedCheck_785_ == 0)
{
v___x_571_ = v___x_566_;
v_isShared_572_ = v_isSharedCheck_785_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_val_569_);
lean_dec(v___x_566_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_785_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
size_t v_sz_573_; size_t v___x_574_; lean_object* v___x_575_; 
v_sz_573_ = lean_array_size(v_fields_559_);
v___x_574_ = ((size_t)0ULL);
v___x_575_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__2(v_sz_573_, v___x_574_, v_fields_559_, v_a_561_, v_a_562_, v_a_563_, v_a_564_);
if (lean_obj_tag(v___x_575_) == 0)
{
lean_object* v_a_576_; lean_object* v___x_577_; lean_object* v_a_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_776_; 
v_a_576_ = lean_ctor_get(v___x_575_, 0);
lean_inc(v_a_576_);
lean_dec_ref_known(v___x_575_, 1);
v___x_577_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_isSingleLineStyle___redArg(v_stx_560_, v_val_569_, v_a_563_);
lean_dec(v_stx_560_);
v_a_578_ = lean_ctor_get(v___x_577_, 0);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_577_);
if (v_isSharedCheck_776_ == 0)
{
v___x_580_ = v___x_577_;
v_isShared_581_ = v_isSharedCheck_776_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_a_578_);
lean_dec(v___x_577_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_776_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
uint8_t v___x_582_; lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v___y_616_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v_fst_619_; lean_object* v_snd_620_; lean_object* v___y_626_; lean_object* v___y_627_; lean_object* v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_652_; lean_object* v___y_653_; lean_object* v___y_654_; lean_object* v___y_655_; uint8_t v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; uint8_t v___y_659_; lean_object* v___y_660_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; uint8_t v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; uint8_t v___y_674_; lean_object* v___y_675_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; uint8_t v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_685_; uint8_t v___y_686_; lean_object* v___y_687_; lean_object* v___y_688_; lean_object* v_startInclusive_689_; lean_object* v_endExclusive_690_; lean_object* v___y_698_; lean_object* v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; uint8_t v___y_702_; lean_object* v___y_703_; lean_object* v___y_704_; lean_object* v___y_705_; uint8_t v___y_706_; lean_object* v___y_707_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___y_743_; lean_object* v___y_744_; lean_object* v___y_745_; lean_object* v___y_746_; lean_object* v___y_750_; lean_object* v___y_763_; uint8_t v___x_766_; 
v___x_582_ = 1;
v___x_766_ = lean_unbox(v_a_578_);
if (v___x_766_ == 0)
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; 
v___x_767_ = lean_array_to_list(v_a_576_);
v___x_768_ = lean_box(1);
v___x_769_ = l_Std_Format_joinSep___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__6(v___x_767_, v___x_768_);
v___y_750_ = v___x_769_;
goto v___jp_749_;
}
else
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_770_ = lean_box(0);
v___x_771_ = lean_unsigned_to_nat(0u);
v___x_772_ = lean_array_get_size(v_a_576_);
v___x_773_ = lean_nat_dec_lt(v___x_771_, v___x_772_);
if (v___x_773_ == 0)
{
lean_dec(v_a_576_);
v___y_763_ = v___x_770_;
goto v___jp_762_;
}
else
{
size_t v___x_774_; lean_object* v___x_775_; 
v___x_774_ = lean_usize_of_nat(v___x_772_);
v___x_775_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__7(v_a_576_, v___x_574_, v___x_774_, v___x_770_);
lean_dec(v_a_576_);
v___y_763_ = v___x_775_;
goto v___jp_762_;
}
}
v___jp_583_:
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_588_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_563_);
v___x_589_ = l_Lean_Meta_Tactic_TryThis_format_inputWidth;
v___x_590_ = l_Lean_Option_get___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__0(v___x_588_, v___x_589_);
lean_dec_ref(v___x_588_);
lean_inc(v___y_587_);
v___x_591_ = lean_apply_1(v___y_586_, v___y_587_);
v___x_592_ = l_Std_Format_pretty(v___y_584_, v___x_590_, v___y_585_, v___x_591_);
lean_dec(v___x_590_);
if (v_isShared_581_ == 0)
{
lean_ctor_set_tag(v___x_580_, 1);
lean_ctor_set(v___x_580_, 0, v___x_592_);
v___x_594_ = v___x_580_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_592_);
v___x_594_ = v_reuseFailAlloc_611_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_601_; 
v___x_595_ = lean_box(0);
v___x_596_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__1));
v___x_597_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_597_, 0, v___x_594_);
lean_ctor_set(v___x_597_, 1, v___x_595_);
lean_ctor_set(v___x_597_, 2, v___x_595_);
lean_ctor_set(v___x_597_, 3, v___x_595_);
lean_ctor_set(v___x_597_, 4, v___x_595_);
lean_ctor_set(v___x_597_, 5, v___x_596_);
lean_inc(v___y_587_);
v___x_598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_598_, 0, v___y_587_);
lean_ctor_set(v___x_598_, 1, v___y_587_);
v___x_599_ = l_Lean_Syntax_ofRange(v___x_598_, v___x_582_);
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 0, v___x_599_);
v___x_601_ = v___x_571_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_599_);
v___x_601_ = v_reuseFailAlloc_610_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
uint8_t v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; uint8_t v___x_608_; lean_object* v___x_609_; 
v___x_602_ = 0;
v___x_603_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_603_, 0, v___x_597_);
lean_ctor_set(v___x_603_, 1, v___x_601_);
lean_ctor_set(v___x_603_, 2, v___x_595_);
lean_ctor_set_uint8(v___x_603_, sizeof(void*)*3, v___x_602_);
v___x_604_ = lean_obj_once(&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3, &l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3_once, _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__3);
v___x_605_ = lean_unsigned_to_nat(1u);
v___x_606_ = lean_mk_empty_array_with_capacity(v___x_605_);
v___x_607_ = lean_array_push(v___x_606_, v___x_603_);
v___x_608_ = 0;
v___x_609_ = l_Lean_MessageData_hint(v___x_604_, v___x_607_, v___x_595_, v___x_595_, v___x_608_, v_a_563_, v_a_564_);
lean_dec_ref(v___x_607_);
return v___x_609_;
}
}
}
v___jp_612_:
{
lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_621_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_621_, 0, v_fst_619_);
lean_ctor_set(v___x_621_, 1, v___y_617_);
v___x_622_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
lean_ctor_set(v___x_622_, 1, v_snd_620_);
if (lean_obj_tag(v___y_616_) == 0)
{
if (lean_obj_tag(v___y_615_) == 0)
{
v___y_584_ = v___x_622_;
v___y_585_ = v___y_614_;
v___y_586_ = v___y_613_;
v___y_587_ = v___y_618_;
goto v___jp_583_;
}
else
{
lean_object* v_val_623_; 
lean_dec(v___y_618_);
v_val_623_ = lean_ctor_get(v___y_615_, 0);
lean_inc(v_val_623_);
lean_dec_ref_known(v___y_615_, 1);
v___y_584_ = v___x_622_;
v___y_585_ = v___y_614_;
v___y_586_ = v___y_613_;
v___y_587_ = v_val_623_;
goto v___jp_583_;
}
}
else
{
lean_object* v_val_624_; 
lean_dec(v___y_618_);
lean_dec(v___y_615_);
v_val_624_ = lean_ctor_get(v___y_616_, 0);
lean_inc(v_val_624_);
lean_dec_ref_known(v___y_616_, 1);
v___y_584_ = v___x_622_;
v___y_585_ = v___y_614_;
v___y_586_ = v___y_613_;
v___y_587_ = v_val_624_;
goto v___jp_583_;
}
}
v___jp_625_:
{
lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_632_ = lean_box(1);
v___x_633_ = lean_box(0);
v___y_613_ = v___y_627_;
v___y_614_ = v___y_626_;
v___y_615_ = v___y_628_;
v___y_616_ = v___y_630_;
v___y_617_ = v___y_629_;
v___y_618_ = v___y_631_;
v_fst_619_ = v___x_632_;
v_snd_620_ = v___x_633_;
goto v___jp_612_;
}
v___jp_634_:
{
if (lean_obj_tag(v___y_637_) == 0)
{
lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_641_ = lean_box(1);
v___x_642_ = lean_box(0);
v___y_613_ = v___y_636_;
v___y_614_ = v___y_635_;
v___y_615_ = v___y_637_;
v___y_616_ = v___y_639_;
v___y_617_ = v___y_638_;
v___y_618_ = v___y_640_;
v_fst_619_ = v___x_641_;
v_snd_620_ = v___x_642_;
goto v___jp_612_;
}
else
{
lean_object* v_val_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v_val_643_ = lean_ctor_get(v___y_637_, 0);
lean_inc_ref(v___y_636_);
lean_inc(v_val_643_);
v___x_644_ = lean_apply_1(v___y_636_, v_val_643_);
v___x_645_ = lean_nat_sub(v___y_635_, v___x_644_);
lean_dec(v___x_644_);
v___x_646_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed__const__1;
v___x_647_ = l_List_replicateTR___redArg(v___x_645_, v___x_646_);
v___x_648_ = lean_string_mk(v___x_647_);
v___x_649_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_649_, 0, v___x_648_);
v___x_650_ = lean_box(0);
v___y_613_ = v___y_636_;
v___y_614_ = v___y_635_;
v___y_615_ = v___y_637_;
v___y_616_ = v___y_639_;
v___y_617_ = v___y_638_;
v___y_618_ = v___y_640_;
v_fst_619_ = v___x_649_;
v_snd_620_ = v___x_650_;
goto v___jp_612_;
}
}
v___jp_651_:
{
uint8_t v___x_661_; 
v___x_661_ = lean_unbox(v_a_578_);
lean_dec(v_a_578_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_662_ = lean_unsigned_to_nat(0u);
v___x_663_ = lean_nat_dec_lt(v___x_662_, v___y_657_);
lean_dec(v___y_657_);
if (v___x_663_ == 0)
{
if (v___y_659_ == 0)
{
if (v___y_656_ == 0)
{
lean_object* v___x_664_; 
v___x_664_ = ((lean_object*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__5));
v___y_613_ = v___y_653_;
v___y_614_ = v___y_652_;
v___y_615_ = v___y_660_;
v___y_616_ = v___y_655_;
v___y_617_ = v___y_654_;
v___y_618_ = v___y_658_;
v_fst_619_ = v___x_664_;
v_snd_620_ = v___x_664_;
goto v___jp_612_;
}
else
{
v___y_635_ = v___y_652_;
v___y_636_ = v___y_653_;
v___y_637_ = v___y_660_;
v___y_638_ = v___y_654_;
v___y_639_ = v___y_655_;
v___y_640_ = v___y_658_;
goto v___jp_634_;
}
}
else
{
if (v___y_656_ == 0)
{
v___y_626_ = v___y_652_;
v___y_627_ = v___y_653_;
v___y_628_ = v___y_660_;
v___y_629_ = v___y_654_;
v___y_630_ = v___y_655_;
v___y_631_ = v___y_658_;
goto v___jp_625_;
}
else
{
v___y_635_ = v___y_652_;
v___y_636_ = v___y_653_;
v___y_637_ = v___y_660_;
v___y_638_ = v___y_654_;
v___y_639_ = v___y_655_;
v___y_640_ = v___y_658_;
goto v___jp_634_;
}
}
}
else
{
v___y_626_ = v___y_652_;
v___y_627_ = v___y_653_;
v___y_628_ = v___y_660_;
v___y_629_ = v___y_654_;
v___y_630_ = v___y_655_;
v___y_631_ = v___y_658_;
goto v___jp_625_;
}
}
else
{
lean_object* v___x_665_; 
lean_dec(v___y_657_);
v___x_665_ = lean_box(0);
v___y_613_ = v___y_653_;
v___y_614_ = v___y_652_;
v___y_615_ = v___y_660_;
v___y_616_ = v___y_655_;
v___y_617_ = v___y_654_;
v___y_618_ = v___y_658_;
v_fst_619_ = v___x_665_;
v_snd_620_ = v___x_665_;
goto v___jp_612_;
}
}
v___jp_666_:
{
lean_object* v___x_676_; 
v___x_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_676_, 0, v___y_675_);
v___y_652_ = v___y_668_;
v___y_653_ = v___y_667_;
v___y_654_ = v___y_670_;
v___y_655_ = v___y_669_;
v___y_656_ = v___y_671_;
v___y_657_ = v___y_673_;
v___y_658_ = v___y_672_;
v___y_659_ = v___y_674_;
v___y_660_ = v___x_676_;
goto v___jp_651_;
}
v___jp_677_:
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v_decide_694_; 
v___x_691_ = lean_unsigned_to_nat(0u);
v___x_692_ = l_String_Slice_Pos_skipWhile___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__4(v___y_688_, v___x_691_);
lean_dec_ref(v___y_688_);
v___x_693_ = lean_nat_sub(v_endExclusive_690_, v_startInclusive_689_);
lean_dec(v_startInclusive_689_);
lean_dec(v_endExclusive_690_);
v_decide_694_ = lean_nat_dec_eq(v___x_692_, v___x_693_);
lean_dec(v___x_693_);
lean_dec(v___x_692_);
if (v_decide_694_ == 0)
{
lean_object* v___x_695_; 
lean_dec(v___y_687_);
lean_dec(v___y_683_);
v___x_695_ = lean_box(0);
v___y_652_ = v___y_679_;
v___y_653_ = v___y_678_;
v___y_654_ = v___y_681_;
v___y_655_ = v___y_680_;
v___y_656_ = v___y_682_;
v___y_657_ = v___y_685_;
v___y_658_ = v___y_684_;
v___y_659_ = v___y_686_;
v___y_660_ = v___x_695_;
goto v___jp_651_;
}
else
{
uint8_t v___x_696_; 
v___x_696_ = lean_nat_dec_le(v___y_687_, v___y_683_);
if (v___x_696_ == 0)
{
lean_dec(v___y_687_);
v___y_667_ = v___y_678_;
v___y_668_ = v___y_679_;
v___y_669_ = v___y_680_;
v___y_670_ = v___y_681_;
v___y_671_ = v___y_682_;
v___y_672_ = v___y_684_;
v___y_673_ = v___y_685_;
v___y_674_ = v___y_686_;
v___y_675_ = v___y_683_;
goto v___jp_666_;
}
else
{
lean_dec(v___y_683_);
v___y_667_ = v___y_678_;
v___y_668_ = v___y_679_;
v___y_669_ = v___y_680_;
v___y_670_ = v___y_681_;
v___y_671_ = v___y_682_;
v___y_672_ = v___y_684_;
v___y_673_ = v___y_685_;
v___y_674_ = v___y_686_;
v___y_675_ = v___y_687_;
goto v___jp_666_;
}
}
}
v___jp_697_:
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v_startInclusive_710_; lean_object* v_endExclusive_711_; 
v___x_708_ = lean_obj_once(&l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9, &l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9_once, _init_l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___closed__9);
v___x_709_ = l_panic___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__5(v___x_708_);
v_startInclusive_710_ = lean_ctor_get(v___x_709_, 1);
lean_inc(v_startInclusive_710_);
v_endExclusive_711_ = lean_ctor_get(v___x_709_, 2);
lean_inc(v_endExclusive_711_);
v___y_678_ = v___y_699_;
v___y_679_ = v___y_698_;
v___y_680_ = v___y_701_;
v___y_681_ = v___y_700_;
v___y_682_ = v___y_702_;
v___y_683_ = v___y_705_;
v___y_684_ = v___y_704_;
v___y_685_ = v___y_703_;
v___y_686_ = v___y_706_;
v___y_687_ = v___y_707_;
v___y_688_ = v___x_709_;
v_startInclusive_689_ = v_startInclusive_710_;
v_endExclusive_690_ = v_endExclusive_711_;
goto v___jp_677_;
}
v___jp_712_:
{
lean_object* v_lastFieldTailPos_x3f_717_; uint8_t v_hasWith_718_; lean_object* v_numFields_719_; lean_object* v_leaderPos_720_; lean_object* v_leaderTailPos_721_; lean_object* v_closingPos_722_; lean_object* v___x_723_; lean_object* v_line_724_; lean_object* v___x_725_; lean_object* v_line_726_; uint8_t v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; uint8_t v___x_730_; 
v_lastFieldTailPos_x3f_717_ = lean_ctor_get(v_val_569_, 1);
lean_inc(v_lastFieldTailPos_x3f_717_);
v_hasWith_718_ = lean_ctor_get_uint8(v_val_569_, sizeof(void*)*7);
v_numFields_719_ = lean_ctor_get(v_val_569_, 2);
lean_inc(v_numFields_719_);
v_leaderPos_720_ = lean_ctor_get(v_val_569_, 4);
lean_inc(v_leaderPos_720_);
v_leaderTailPos_721_ = lean_ctor_get(v_val_569_, 5);
lean_inc(v_leaderTailPos_721_);
v_closingPos_722_ = lean_ctor_get(v_val_569_, 6);
lean_inc(v_closingPos_722_);
lean_dec(v_val_569_);
lean_inc_ref_n(v___y_715_, 2);
v___x_723_ = l_Lean_FileMap_utf8PosToLspPos(v___y_715_, v_leaderPos_720_);
lean_dec(v_leaderPos_720_);
v_line_724_ = lean_ctor_get(v___x_723_, 0);
lean_inc(v_line_724_);
lean_dec_ref(v___x_723_);
v___x_725_ = l_Lean_FileMap_utf8PosToLspPos(v___y_715_, v_closingPos_722_);
lean_dec(v_closingPos_722_);
v_line_726_ = lean_ctor_get(v___x_725_, 0);
lean_inc(v_line_726_);
lean_dec_ref(v___x_725_);
v___x_727_ = lean_nat_dec_lt(v_line_724_, v_line_726_);
v___x_728_ = lean_unsigned_to_nat(1u);
v___x_729_ = lean_nat_add(v_line_724_, v___x_728_);
lean_dec(v_line_724_);
v___x_730_ = lean_nat_dec_le(v_line_726_, v___x_729_);
lean_dec(v___x_729_);
lean_dec(v_line_726_);
if (v___x_730_ == 0)
{
lean_object* v_source_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; uint8_t v___x_737_; 
v_source_731_ = lean_ctor_get(v___y_715_, 0);
lean_inc_ref_n(v_source_731_, 3);
lean_dec_ref(v___y_715_);
v___x_732_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd(v_source_731_, v_leaderTailPos_721_);
v___x_733_ = lean_nat_add(v___y_716_, v___x_728_);
lean_inc(v___x_732_);
v___x_734_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(v_source_731_, v___x_733_, v___x_732_);
v___x_735_ = lean_string_utf8_next(v_source_731_, v___x_732_);
lean_dec(v___x_732_);
v___x_736_ = l___private_Lean_Elab_StructInstHint_0__Lean_Elab_Term_StructInst_mkMissingFieldsHint_findLineEnd(v_source_731_, v___x_735_);
lean_dec(v___x_735_);
v___x_737_ = lean_string_is_valid_pos(v_source_731_, v_leaderTailPos_721_);
if (v___x_737_ == 0)
{
lean_dec_ref(v_source_731_);
v___y_698_ = v___y_716_;
v___y_699_ = v___y_713_;
v___y_700_ = v___y_714_;
v___y_701_ = v_lastFieldTailPos_x3f_717_;
v___y_702_ = v___x_727_;
v___y_703_ = v_numFields_719_;
v___y_704_ = v_leaderTailPos_721_;
v___y_705_ = v___x_736_;
v___y_706_ = v_hasWith_718_;
v___y_707_ = v___x_734_;
goto v___jp_697_;
}
else
{
uint8_t v___x_738_; 
v___x_738_ = lean_string_is_valid_pos(v_source_731_, v___x_736_);
if (v___x_738_ == 0)
{
lean_dec_ref(v_source_731_);
v___y_698_ = v___y_716_;
v___y_699_ = v___y_713_;
v___y_700_ = v___y_714_;
v___y_701_ = v_lastFieldTailPos_x3f_717_;
v___y_702_ = v___x_727_;
v___y_703_ = v_numFields_719_;
v___y_704_ = v_leaderTailPos_721_;
v___y_705_ = v___x_736_;
v___y_706_ = v_hasWith_718_;
v___y_707_ = v___x_734_;
goto v___jp_697_;
}
else
{
uint8_t v___x_739_; 
v___x_739_ = lean_nat_dec_le(v_leaderTailPos_721_, v___x_736_);
if (v___x_739_ == 0)
{
lean_dec_ref(v_source_731_);
v___y_698_ = v___y_716_;
v___y_699_ = v___y_713_;
v___y_700_ = v___y_714_;
v___y_701_ = v_lastFieldTailPos_x3f_717_;
v___y_702_ = v___x_727_;
v___y_703_ = v_numFields_719_;
v___y_704_ = v_leaderTailPos_721_;
v___y_705_ = v___x_736_;
v___y_706_ = v_hasWith_718_;
v___y_707_ = v___x_734_;
goto v___jp_697_;
}
else
{
lean_object* v___x_740_; 
lean_inc_n(v___x_736_, 2);
lean_inc_n(v_leaderTailPos_721_, 2);
v___x_740_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_740_, 0, v_source_731_);
lean_ctor_set(v___x_740_, 1, v_leaderTailPos_721_);
lean_ctor_set(v___x_740_, 2, v___x_736_);
v___y_678_ = v___y_713_;
v___y_679_ = v___y_716_;
v___y_680_ = v_lastFieldTailPos_x3f_717_;
v___y_681_ = v___y_714_;
v___y_682_ = v___x_727_;
v___y_683_ = v___x_736_;
v___y_684_ = v_leaderTailPos_721_;
v___y_685_ = v_numFields_719_;
v___y_686_ = v_hasWith_718_;
v___y_687_ = v___x_734_;
v___y_688_ = v___x_740_;
v_startInclusive_689_ = v_leaderTailPos_721_;
v_endExclusive_690_ = v___x_736_;
goto v___jp_677_;
}
}
}
}
else
{
lean_object* v___x_741_; 
lean_dec_ref(v___y_715_);
v___x_741_ = lean_box(0);
v___y_652_ = v___y_716_;
v___y_653_ = v___y_713_;
v___y_654_ = v___y_714_;
v___y_655_ = v_lastFieldTailPos_x3f_717_;
v___y_656_ = v___x_727_;
v___y_657_ = v_numFields_719_;
v___y_658_ = v_leaderTailPos_721_;
v___y_659_ = v_hasWith_718_;
v___y_660_ = v___x_741_;
goto v___jp_651_;
}
}
v___jp_742_:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_unsigned_to_nat(2u);
v___x_748_ = lean_nat_add(v___y_746_, v___x_747_);
lean_dec(v___y_746_);
v___y_713_ = v___y_743_;
v___y_714_ = v___y_745_;
v___y_715_ = v___y_744_;
v___y_716_ = v___x_748_;
goto v___jp_712_;
}
v___jp_749_:
{
lean_object* v_toCold_751_; lean_object* v_fileMap_752_; lean_object* v_initFieldPos_x3f_753_; lean_object* v_openingPos_754_; lean_object* v_closingPos_755_; lean_object* v___f_756_; 
v_toCold_751_ = lean_ctor_get(v_a_563_, 0);
v_fileMap_752_ = lean_ctor_get(v_toCold_751_, 1);
v_initFieldPos_x3f_753_ = lean_ctor_get(v_val_569_, 0);
v_openingPos_754_ = lean_ctor_get(v_val_569_, 3);
v_closingPos_755_ = lean_ctor_get(v_val_569_, 6);
lean_inc_ref(v_fileMap_752_);
v___f_756_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1___boxed), 2, 1);
lean_closure_set(v___f_756_, 0, v_fileMap_752_);
if (lean_obj_tag(v_initFieldPos_x3f_753_) == 0)
{
lean_object* v___x_757_; lean_object* v___x_758_; uint8_t v___x_759_; 
lean_inc_ref_n(v_fileMap_752_, 2);
v___x_757_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(v_fileMap_752_, v_openingPos_754_);
v___x_758_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(v_fileMap_752_, v_closingPos_755_);
v___x_759_ = lean_nat_dec_le(v___x_757_, v___x_758_);
if (v___x_759_ == 0)
{
lean_dec(v___x_757_);
lean_inc_ref(v_fileMap_752_);
v___y_743_ = v___f_756_;
v___y_744_ = v_fileMap_752_;
v___y_745_ = v___y_750_;
v___y_746_ = v___x_758_;
goto v___jp_742_;
}
else
{
lean_dec(v___x_758_);
lean_inc_ref(v_fileMap_752_);
v___y_743_ = v___f_756_;
v___y_744_ = v_fileMap_752_;
v___y_745_ = v___y_750_;
v___y_746_ = v___x_757_;
goto v___jp_742_;
}
}
else
{
lean_object* v_val_760_; lean_object* v___x_761_; 
v_val_760_ = lean_ctor_get(v_initFieldPos_x3f_753_, 0);
lean_inc_ref_n(v_fileMap_752_, 2);
v___x_761_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___lam__1(v_fileMap_752_, v_val_760_);
v___y_713_ = v___f_756_;
v___y_714_ = v___y_750_;
v___y_715_ = v_fileMap_752_;
v___y_716_ = v___x_761_;
goto v___jp_712_;
}
}
v___jp_762_:
{
uint8_t v___x_764_; lean_object* v___x_765_; 
v___x_764_ = 1;
v___x_765_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_765_, 0, v___y_763_);
lean_ctor_set_uint8(v___x_765_, sizeof(void*)*1, v___x_764_);
v___y_750_ = v___x_765_;
goto v___jp_749_;
}
}
}
else
{
lean_object* v_a_777_; lean_object* v___x_779_; uint8_t v_isShared_780_; uint8_t v_isSharedCheck_784_; 
lean_del_object(v___x_571_);
lean_dec(v_val_569_);
lean_dec(v_stx_560_);
v_a_777_ = lean_ctor_get(v___x_575_, 0);
v_isSharedCheck_784_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_784_ == 0)
{
v___x_779_ = v___x_575_;
v_isShared_780_ = v_isSharedCheck_784_;
goto v_resetjp_778_;
}
else
{
lean_inc(v_a_777_);
lean_dec(v___x_575_);
v___x_779_ = lean_box(0);
v_isShared_780_ = v_isSharedCheck_784_;
goto v_resetjp_778_;
}
v_resetjp_778_:
{
lean_object* v___x_782_; 
if (v_isShared_780_ == 0)
{
v___x_782_ = v___x_779_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_a_777_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_StructInst_mkMissingFieldsHint___boxed(lean_object* v_fields_786_, lean_object* v_stx_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_){
_start:
{
lean_object* v_res_793_; 
v_res_793_ = l_Lean_Elab_Term_StructInst_mkMissingFieldsHint(v_fields_786_, v_stx_787_, v_a_788_, v_a_789_, v_a_790_, v_a_791_);
lean_dec(v_a_791_);
lean_dec_ref(v_a_790_);
lean_dec(v_a_789_);
lean_dec_ref(v_a_788_);
return v_res_793_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3(lean_object* v___x_794_, lean_object* v_n_795_, lean_object* v_j_796_, lean_object* v_a_797_, lean_object* v_a_798_){
_start:
{
lean_object* v___x_799_; 
v___x_799_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___redArg(v___x_794_, v_j_796_, v_a_798_);
return v___x_799_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3___boxed(lean_object* v___x_800_, lean_object* v_n_801_, lean_object* v_j_802_, lean_object* v_a_803_, lean_object* v_a_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Elab_Term_StructInst_mkMissingFieldsHint_spec__3(v___x_800_, v_n_801_, v_j_802_, v_a_803_, v_a_804_);
lean_dec(v_n_801_);
lean_dec_ref(v___x_800_);
return v_res_805_;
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
