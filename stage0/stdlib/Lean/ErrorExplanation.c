// Lean compiler output
// Module: Lean.ErrorExplanation
// Imports: public import Lean.Message public import Lean.EnvExtension public import Lean.DocString.Links meta import Lean.Message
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
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
struct lean_results_1 l_Lean_instFromJsonMessageSeverity_fromJson(lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_MessageSeverity_toString(uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instToJsonMessageSeverity_toJson(uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "summary"};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__0 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__0_value;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__1 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__1_value;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ErrorExplanation"};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__2 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__2_value;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Metadata"};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__3 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__3_value;
static const lean_ctor_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__4_value_aux_0),((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__2_value),LEAN_SCALAR_PTR_LITERAL(228, 124, 72, 60, 38, 86, 32, 253)}};
static const lean_ctor_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__4_value_aux_1),((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__3_value),LEAN_SCALAR_PTR_LITERAL(228, 194, 107, 149, 38, 116, 86, 230)}};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__4 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__5;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__6 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__6_value;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7;
static const lean_ctor_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 113, 57, 223, 239, 104, 46, 80)}};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__8 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__9;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__10;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__11 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__11_value;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__12;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "sinceVersion"};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__13 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__13_value;
static const lean_ctor_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__13_value),LEAN_SCALAR_PTR_LITERAL(22, 91, 83, 204, 74, 158, 30, 114)}};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__14 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__14_value;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__15;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__16;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__17;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "severity"};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__18 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__18_value;
static const lean_ctor_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__18_value),LEAN_SCALAR_PTR_LITERAL(220, 87, 21, 107, 78, 188, 130, 35)}};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__19 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__19_value;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__20;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__21;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__22;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "removedVersion"};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__23 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__23_value;
static const lean_string_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "removedVersion\?"};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__24 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__24_value;
static const lean_ctor_object l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__24_value),LEAN_SCALAR_PTR_LITERAL(189, 225, 119, 213, 100, 129, 15, 193)}};
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__25 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__25_value;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__26;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__27;
static lean_once_cell_t l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__28;
LEAN_EXPORT struct lean_results_1 l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_ErrorExplanation_instFromJsonMetadata___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata___closed__0 = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata = (const lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_ErrorExplanation_instToJsonMetadata_toJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_ErrorExplanation_instToJsonMetadata_toJson_spec__1(lean_object*, lean_object*);
static const lean_array_object l_Lean_ErrorExplanation_instToJsonMetadata_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ErrorExplanation_instToJsonMetadata_toJson___closed__0 = (const lean_object*)&l_Lean_ErrorExplanation_instToJsonMetadata_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ErrorExplanation_instToJsonMetadata_toJson(lean_object*);
static const lean_closure_object l_Lean_ErrorExplanation_instToJsonMetadata___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ErrorExplanation_instToJsonMetadata_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ErrorExplanation_instToJsonMetadata___closed__0 = (const lean_object*)&l_Lean_ErrorExplanation_instToJsonMetadata___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ErrorExplanation_instToJsonMetadata = (const lean_object*)&l_Lean_ErrorExplanation_instToJsonMetadata___closed__0_value;
static const lean_string_object l_Lean_ErrorExplanation_summaryWithSeverity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_ErrorExplanation_summaryWithSeverity___closed__0 = (const lean_object*)&l_Lean_ErrorExplanation_summaryWithSeverity___closed__0_value;
static const lean_string_object l_Lean_ErrorExplanation_summaryWithSeverity___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ") "};
static const lean_object* l_Lean_ErrorExplanation_summaryWithSeverity___closed__1 = (const lean_object*)&l_Lean_ErrorExplanation_summaryWithSeverity___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ErrorExplanation_summaryWithSeverity(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ErrorExplanation_summaryWithSeverity___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__0_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__2_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_(lean_object*);
static const lean_closure_object l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__0_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__0_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__0_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__0_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__2_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__2_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__2_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__2_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__3_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "errorExplanationExt"};
static const lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__3_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__3_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__4_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__4_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__4_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__3_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(132, 33, 219, 37, 109, 235, 253, 255)}};
static const lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__4_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__4_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__5_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__4_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__0_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__2_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__5_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__5_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_errorExplanationExt;
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_getErrorExplanationRaw_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanationRaw_x3f___closed__0;
static lean_once_cell_t l_Lean_getErrorExplanationRaw_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanationRaw_x3f___closed__1;
static lean_once_cell_t l_Lean_getErrorExplanationRaw_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanationRaw_x3f___closed__2;
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationRaw_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationRaw_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasErrorExplanation___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasErrorExplanation___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasErrorExplanation___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasErrorExplanation(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_getErrorExplanations___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_getErrorExplanations___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_getErrorExplanations___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_getErrorExplanations___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_getErrorExplanations___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_getErrorExplanations___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_getErrorExplanations___redArg___closed__0 = (const lean_object*)&l_Lean_getErrorExplanations___redArg___closed__0_value;
static const lean_closure_object l_Lean_getErrorExplanations___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_getErrorExplanations___redArg___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_getErrorExplanations___redArg___closed__1 = (const lean_object*)&l_Lean_getErrorExplanations___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationsRaw(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationsRaw___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationsSorted___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationsSorted(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__0(lean_object* v_j_1_, lean_object* v_k_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___y_4_; uint8_t v___y_5_; 
v___x_3_ = l_Lean_Json_getObjValD(v_j_1_, v_k_2_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_3_);
v___y_4_ = _res.v0;
v___y_5_ = _res.v1;
}
lean_dec(v___x_3_);
struct lean_results_1 _res = {v___y_4_, v___y_5_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__0___boxed(lean_object* v_j_6_, lean_object* v_k_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__0(v_j_6_, v_k_7_);
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
lean_dec_ref(v_k_7_);
lean_dec(v_j_6_);
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__1(lean_object* v_j_9_, lean_object* v_k_10_){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = l_Lean_Json_getObjValD(v_j_9_, v_k_10_);
return l_Lean_instFromJsonMessageSeverity_fromJson(v___x_11_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__1___boxed(lean_object* v_j_14_, lean_object* v_k_15_){
_start:
{
lean_object* v_res_16_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__1(v_j_14_, v_k_15_);
v_res_16_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_16_, 0, _res.v0);
}
lean_dec_ref(v_k_15_);
lean_dec(v_j_14_);
return v_res_16_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2(lean_object* v_x_19_){
_start:
{
if (lean_obj_tag(v_x_19_) == 0)
{
lean_object* v___x_20_; 
v___x_20_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_20_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_20_);
lean_dec_ref(v___x_20_);
return _res;
}
else
{
lean_object* v___y_21_; uint8_t v___y_22_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_x_19_);
v___y_21_ = _res.v0;
v___y_22_ = _res.v1;
}
if (v___y_22_ == 0)
{
uint8_t v_tag_23_; 
v_tag_23_ = 0;
struct lean_results_1 _res = {v___y_21_, v_tag_23_};
return _res;
}
else
{
lean_object* v___x_24_; uint8_t v_tag_25_; 
v___x_24_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_24_, 0, v___y_21_);
v_tag_25_ = 1;
struct lean_results_1 _res = {v___x_24_, v_tag_25_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2___boxed(lean_object* v_x_26_){
_start:
{
lean_object* v_res_27_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2(v_x_26_);
v_res_27_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_27_, 0, _res.v0);
}
lean_dec(v_x_26_);
return v_res_27_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2(lean_object* v_j_28_, lean_object* v_k_29_){
_start:
{
lean_object* v___x_30_; lean_object* v___y_31_; uint8_t v___y_32_; 
v___x_30_ = l_Lean_Json_getObjValD(v_j_28_, v_k_29_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2_spec__2(v___x_30_);
v___y_31_ = _res.v0;
v___y_32_ = _res.v1;
}
lean_dec(v___x_30_);
struct lean_results_1 _res = {v___y_31_, v___y_32_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2___boxed(lean_object* v_j_33_, lean_object* v_k_34_){
_start:
{
lean_object* v_res_35_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2(v_j_33_, v_k_34_);
v_res_35_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_35_, 0, _res.v0);
}
lean_dec_ref(v_k_34_);
lean_dec(v_j_33_);
return v_res_35_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__5(void){
_start:
{
uint8_t v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_44_ = 1;
v___x_45_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__4));
v___x_46_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_45_, v___x_44_);
return v___x_46_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__6));
v___x_49_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__5, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__5_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__5);
v___x_50_ = lean_string_append(v___x_49_, v___x_48_);
return v___x_50_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__9(void){
_start:
{
uint8_t v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_53_ = 1;
v___x_54_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__8));
v___x_55_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_54_, v___x_53_);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__10(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__9, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__9_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__9);
v___x_57_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7);
v___x_58_ = lean_string_append(v___x_57_, v___x_56_);
return v___x_58_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__12(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__11));
v___x_61_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__10, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__10_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__10);
v___x_62_ = lean_string_append(v___x_61_, v___x_60_);
return v___x_62_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__15(void){
_start:
{
uint8_t v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_66_ = 1;
v___x_67_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__14));
v___x_68_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_67_, v___x_66_);
return v___x_68_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__16(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_69_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__15, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__15_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__15);
v___x_70_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7);
v___x_71_ = lean_string_append(v___x_70_, v___x_69_);
return v___x_71_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__17(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_72_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__11));
v___x_73_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__16, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__16_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__16);
v___x_74_ = lean_string_append(v___x_73_, v___x_72_);
return v___x_74_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__20(void){
_start:
{
uint8_t v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_78_ = 1;
v___x_79_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__19));
v___x_80_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_79_, v___x_78_);
return v___x_80_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__21(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_81_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__20, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__20_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__20);
v___x_82_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7);
v___x_83_ = lean_string_append(v___x_82_, v___x_81_);
return v___x_83_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__22(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_84_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__11));
v___x_85_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__21, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__21_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__21);
v___x_86_ = lean_string_append(v___x_85_, v___x_84_);
return v___x_86_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__26(void){
_start:
{
uint8_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_91_ = 1;
v___x_92_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__25));
v___x_93_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_92_, v___x_91_);
return v___x_93_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__27(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__26, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__26_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__26);
v___x_95_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__7);
v___x_96_ = lean_string_append(v___x_95_, v___x_94_);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__28(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__11));
v___x_98_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__27, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__27_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__27);
v___x_99_ = lean_string_append(v___x_98_, v___x_97_);
return v___x_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson(lean_object* v_json_100_){
_start:
{
lean_object* v___x_101_; lean_object* v___y_102_; uint8_t v___y_103_; 
v___x_101_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__0(v_json_100_, v___x_101_);
v___y_102_ = _res.v0;
v___y_103_ = _res.v1;
}
if (v___y_103_ == 0)
{
lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v_tag_106_; 
v___x_104_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__12, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__12_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__12);
v___x_105_ = lean_string_append(v___x_104_, v___y_102_);
lean_dec(v___y_102_);
v_tag_106_ = 0;
struct lean_results_1 _res = {v___x_105_, v_tag_106_};
return _res;
}
else
{
lean_object* v___x_107_; lean_object* v___y_108_; uint8_t v___y_109_; 
v___x_107_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__13));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__0(v_json_100_, v___x_107_);
v___y_108_ = _res.v0;
v___y_109_ = _res.v1;
}
if (v___y_109_ == 0)
{
lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v_tag_112_; 
lean_dec(v___y_102_);
v___x_110_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__17, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__17_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__17);
v___x_111_ = lean_string_append(v___x_110_, v___y_108_);
lean_dec(v___y_108_);
v_tag_112_ = 0;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
else
{
lean_object* v___x_113_; lean_object* v___y_114_; uint8_t v___y_115_; 
v___x_113_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__18));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__1(v_json_100_, v___x_113_);
v___y_114_ = _res.v0;
v___y_115_ = _res.v1;
}
if (v___y_115_ == 0)
{
lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v_tag_118_; 
lean_dec(v___y_108_);
lean_dec(v___y_102_);
v___x_116_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__22, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__22_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__22);
v___x_117_ = lean_string_append(v___x_116_, v___y_114_);
lean_dec(v___y_114_);
v_tag_118_ = 0;
struct lean_results_1 _res = {v___x_117_, v_tag_118_};
return _res;
}
else
{
lean_object* v___x_119_; lean_object* v___y_120_; uint8_t v___y_121_; 
v___x_119_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__23));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_ErrorExplanation_instFromJsonMetadata_fromJson_spec__2(v_json_100_, v___x_119_);
v___y_120_ = _res.v0;
v___y_121_ = _res.v1;
}
if (v___y_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v_tag_124_; 
lean_dec(v___y_114_);
lean_dec(v___y_108_);
lean_dec(v___y_102_);
v___x_122_ = lean_obj_once(&l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__28, &l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__28_once, _init_l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__28);
v___x_123_ = lean_string_append(v___x_122_, v___y_120_);
lean_dec(v___y_120_);
v_tag_124_ = 0;
struct lean_results_1 _res = {v___x_123_, v_tag_124_};
return _res;
}
else
{
lean_object* v___x_125_; uint8_t v___x_126_; uint8_t v_tag_127_; 
v___x_125_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_125_, 0, v___y_102_);
lean_ctor_set(v___x_125_, 1, v___y_108_);
lean_ctor_set(v___x_125_, 2, v___y_120_);
v___x_126_ = lean_unbox(v___y_114_);
lean_dec(v___y_114_);
lean_ctor_set_uint8(v___x_125_, sizeof(void*)*3, v___x_126_);
v_tag_127_ = 1;
struct lean_results_1 _res = {v___x_125_, v_tag_127_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___boxed(lean_object* v_json_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson(v_json_128_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec(v_json_128_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_ErrorExplanation_instToJsonMetadata_toJson_spec__0(lean_object* v_k_132_, lean_object* v_x_133_){
_start:
{
if (!lean_is_scalar(v_x_133_))
{
lean_object* v_val_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_145_; 
v_val_135_ = lean_ctor_get(v_x_133_, 0);
v_isSharedCheck_145_ = !lean_is_exclusive(v_x_133_);
if (v_isSharedCheck_145_ == 0)
{
v___x_137_ = v_x_133_;
v_isShared_138_ = v_isSharedCheck_145_;
goto v_resetjp_136_;
}
else
{
lean_inc(v_val_135_);
lean_dec(v_x_133_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_145_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v___x_140_; 
if (v_isShared_138_ == 0)
{
lean_ctor_set_tag(v___x_137_, 3);
v___x_140_ = v___x_137_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v_val_135_);
v___x_140_ = v_reuseFailAlloc_144_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v___x_141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_141_, 0, v_k_132_);
lean_ctor_set(v___x_141_, 1, v___x_140_);
v___x_142_ = lean_box(0);
v___x_143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_143_, 0, v___x_141_);
lean_ctor_set(v___x_143_, 1, v___x_142_);
return v___x_143_;
}
}
}
else
{
lean_object* v___x_134_; 
lean_dec_ref(v_k_132_);
v___x_134_ = lean_box(0);
return v___x_134_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_ErrorExplanation_instToJsonMetadata_toJson_spec__1(lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
if (!lean_is_scalar(v_a_146_))
{
lean_object* v_head_149_; lean_object* v_tail_150_; lean_object* v___x_151_; 
v_head_149_ = lean_ctor_get(v_a_146_, 0);
lean_inc(v_head_149_);
v_tail_150_ = lean_ctor_get(v_a_146_, 1);
lean_inc(v_tail_150_);
lean_dec_ref_known(v_a_146_, 2);
v___x_151_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_147_, v_head_149_);
v_a_146_ = v_tail_150_;
v_a_147_ = v___x_151_;
goto _start;
}
else
{
lean_object* v___x_148_; 
v___x_148_ = lean_array_to_list(v_a_147_);
return v___x_148_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ErrorExplanation_instToJsonMetadata_toJson(lean_object* v_x_155_){
_start:
{
lean_object* v_summary_156_; lean_object* v_sinceVersion_157_; uint8_t v_severity_158_; lean_object* v_removedVersion_x3f_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v_summary_156_ = lean_ctor_get(v_x_155_, 0);
lean_inc_ref(v_summary_156_);
v_sinceVersion_157_ = lean_ctor_get(v_x_155_, 1);
lean_inc_ref(v_sinceVersion_157_);
v_severity_158_ = lean_ctor_get_uint8(v_x_155_, sizeof(void*)*3);
v_removedVersion_x3f_159_ = lean_ctor_get(v_x_155_, 2);
lean_inc(v_removedVersion_x3f_159_);
lean_dec_ref(v_x_155_);
v___x_160_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__0));
v___x_161_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_161_, 0, v_summary_156_);
v___x_162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_160_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
v___x_163_ = lean_box(0);
v___x_164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_162_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
v___x_165_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__13));
v___x_166_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_166_, 0, v_sinceVersion_157_);
v___x_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_165_);
lean_ctor_set(v___x_167_, 1, v___x_166_);
v___x_168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
lean_ctor_set(v___x_168_, 1, v___x_163_);
v___x_169_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__18));
v___x_170_ = l_Lean_instToJsonMessageSeverity_toJson(v_severity_158_);
v___x_171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_171_, 0, v___x_169_);
lean_ctor_set(v___x_171_, 1, v___x_170_);
v___x_172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_172_, 0, v___x_171_);
lean_ctor_set(v___x_172_, 1, v___x_163_);
v___x_173_ = ((lean_object*)(l_Lean_ErrorExplanation_instFromJsonMetadata_fromJson___closed__23));
v___x_174_ = l_Lean_Json_opt___at___00Lean_ErrorExplanation_instToJsonMetadata_toJson_spec__0(v___x_173_, v_removedVersion_x3f_159_);
v___x_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
lean_ctor_set(v___x_175_, 1, v___x_163_);
v___x_176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_176_, 0, v___x_172_);
lean_ctor_set(v___x_176_, 1, v___x_175_);
v___x_177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_177_, 0, v___x_168_);
lean_ctor_set(v___x_177_, 1, v___x_176_);
v___x_178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_164_);
lean_ctor_set(v___x_178_, 1, v___x_177_);
v___x_179_ = ((lean_object*)(l_Lean_ErrorExplanation_instToJsonMetadata_toJson___closed__0));
v___x_180_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_ErrorExplanation_instToJsonMetadata_toJson_spec__1(v___x_178_, v___x_179_);
v___x_181_ = l_Lean_Json_mkObj(v___x_180_);
lean_dec(v___x_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_ErrorExplanation_summaryWithSeverity(lean_object* v_explan_186_){
_start:
{
lean_object* v_metadata_187_; lean_object* v_summary_188_; uint8_t v_severity_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v_metadata_187_ = lean_ctor_get(v_explan_186_, 1);
v_summary_188_ = lean_ctor_get(v_metadata_187_, 0);
v_severity_189_ = lean_ctor_get_uint8(v_metadata_187_, sizeof(void*)*3);
v___x_190_ = ((lean_object*)(l_Lean_ErrorExplanation_summaryWithSeverity___closed__0));
v___x_191_ = l_Lean_MessageSeverity_toString(v_severity_189_);
v___x_192_ = lean_string_append(v___x_190_, v___x_191_);
lean_dec_ref(v___x_191_);
v___x_193_ = ((lean_object*)(l_Lean_ErrorExplanation_summaryWithSeverity___closed__1));
v___x_194_ = lean_string_append(v___x_192_, v___x_193_);
v___x_195_ = lean_string_append(v___x_194_, v_summary_188_);
return v___x_195_;
}
}
LEAN_EXPORT lean_object* l_Lean_ErrorExplanation_summaryWithSeverity___boxed(lean_object* v_explan_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_ErrorExplanation_summaryWithSeverity(v_explan_196_);
lean_dec_ref(v_explan_196_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__0_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_(lean_object* v_s_198_, lean_object* v_x_199_){
_start:
{
lean_object* v_fst_200_; lean_object* v_snd_201_; lean_object* v___x_202_; 
v_fst_200_ = lean_ctor_get(v_x_199_, 0);
lean_inc(v_fst_200_);
v_snd_201_ = lean_ctor_get(v_x_199_, 1);
lean_inc(v_snd_201_);
lean_dec_ref(v_x_199_);
v___x_202_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_200_, v_snd_201_, v_s_198_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_203_, size_t v_i_204_, size_t v_stop_205_, lean_object* v_b_206_){
_start:
{
uint8_t v___x_207_; 
v___x_207_ = lean_usize_dec_eq(v_i_204_, v_stop_205_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; lean_object* v_fst_209_; lean_object* v_snd_210_; lean_object* v___x_211_; size_t v___x_212_; size_t v___x_213_; 
v___x_208_ = lean_array_uget_borrowed(v_as_203_, v_i_204_);
v_fst_209_ = lean_ctor_get(v___x_208_, 0);
v_snd_210_ = lean_ctor_get(v___x_208_, 1);
lean_inc(v_snd_210_);
lean_inc(v_fst_209_);
v___x_211_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_209_, v_snd_210_, v_b_206_);
v___x_212_ = ((size_t)1ULL);
v___x_213_ = lean_usize_add(v_i_204_, v___x_212_);
v_i_204_ = v___x_213_;
v_b_206_ = v___x_211_;
goto _start;
}
else
{
return v_b_206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_215_, lean_object* v_i_216_, lean_object* v_stop_217_, lean_object* v_b_218_){
_start:
{
size_t v_i_boxed_219_; size_t v_stop_boxed_220_; lean_object* v_res_221_; 
v_i_boxed_219_ = lean_unbox_usize(v_i_216_);
lean_dec(v_i_216_);
v_stop_boxed_220_ = lean_unbox_usize(v_stop_217_);
lean_dec(v_stop_217_);
v_res_221_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0_spec__0(v_as_215_, v_i_boxed_219_, v_stop_boxed_220_, v_b_218_);
lean_dec_ref(v_as_215_);
return v_res_221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0(lean_object* v_as_222_, size_t v_i_223_, size_t v_stop_224_, lean_object* v_b_225_){
_start:
{
uint8_t v___x_226_; 
v___x_226_ = lean_usize_dec_eq(v_i_223_, v_stop_224_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; lean_object* v_fst_228_; lean_object* v_snd_229_; lean_object* v___x_230_; size_t v___x_231_; size_t v___x_232_; lean_object* v___x_233_; 
v___x_227_ = lean_array_uget_borrowed(v_as_222_, v_i_223_);
v_fst_228_ = lean_ctor_get(v___x_227_, 0);
v_snd_229_ = lean_ctor_get(v___x_227_, 1);
lean_inc(v_snd_229_);
lean_inc(v_fst_228_);
v___x_230_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_228_, v_snd_229_, v_b_225_);
v___x_231_ = ((size_t)1ULL);
v___x_232_ = lean_usize_add(v_i_223_, v___x_231_);
v___x_233_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0_spec__0(v_as_222_, v___x_232_, v_stop_224_, v___x_230_);
return v___x_233_;
}
else
{
return v_b_225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0___boxed(lean_object* v_as_234_, lean_object* v_i_235_, lean_object* v_stop_236_, lean_object* v_b_237_){
_start:
{
size_t v_i_boxed_238_; size_t v_stop_boxed_239_; lean_object* v_res_240_; 
v_i_boxed_238_ = lean_unbox_usize(v_i_235_);
lean_dec(v_i_235_);
v_stop_boxed_239_ = lean_unbox_usize(v_stop_236_);
lean_dec(v_stop_236_);
v_res_240_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0(v_as_234_, v_i_boxed_238_, v_stop_boxed_239_, v_b_237_);
lean_dec_ref(v_as_234_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__1(lean_object* v_as_241_, size_t v_i_242_, size_t v_stop_243_, lean_object* v_b_244_){
_start:
{
lean_object* v___y_246_; uint8_t v___x_250_; 
v___x_250_ = lean_usize_dec_eq(v_i_242_, v_stop_243_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v___x_251_ = lean_array_uget_borrowed(v_as_241_, v_i_242_);
v___x_252_ = lean_unsigned_to_nat(0u);
v___x_253_ = lean_array_get_size(v___x_251_);
v___x_254_ = lean_nat_dec_lt(v___x_252_, v___x_253_);
if (v___x_254_ == 0)
{
v___y_246_ = v_b_244_;
goto v___jp_245_;
}
else
{
size_t v___x_255_; size_t v___x_256_; lean_object* v___x_257_; 
v___x_255_ = ((size_t)0ULL);
v___x_256_ = lean_usize_of_nat(v___x_253_);
v___x_257_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__0(v___x_251_, v___x_255_, v___x_256_, v_b_244_);
v___y_246_ = v___x_257_;
goto v___jp_245_;
}
}
else
{
return v_b_244_;
}
v___jp_245_:
{
size_t v___x_247_; size_t v___x_248_; 
v___x_247_ = ((size_t)1ULL);
v___x_248_ = lean_usize_add(v_i_242_, v___x_247_);
v_i_242_ = v___x_248_;
v_b_244_ = v___y_246_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__1___boxed(lean_object* v_as_258_, lean_object* v_i_259_, lean_object* v_stop_260_, lean_object* v_b_261_){
_start:
{
size_t v_i_boxed_262_; size_t v_stop_boxed_263_; lean_object* v_res_264_; 
v_i_boxed_262_ = lean_unbox_usize(v_i_259_);
lean_dec(v_i_259_);
v_stop_boxed_263_ = lean_unbox_usize(v_stop_260_);
lean_dec(v_stop_260_);
v_res_264_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__1(v_as_258_, v_i_boxed_262_, v_stop_boxed_263_, v_b_261_);
lean_dec_ref(v_as_258_);
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_(lean_object* v_ess_265_){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_266_ = lean_box(1);
v___x_267_ = lean_unsigned_to_nat(0u);
v___x_268_ = lean_array_get_size(v_ess_265_);
v___x_269_ = lean_nat_dec_lt(v___x_267_, v___x_268_);
if (v___x_269_ == 0)
{
return v___x_266_;
}
else
{
size_t v___x_270_; size_t v___x_271_; lean_object* v___x_272_; 
v___x_270_ = ((size_t)0ULL);
v___x_271_ = lean_usize_of_nat(v___x_268_);
v___x_272_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2__spec__1(v_ess_265_, v___x_270_, v___x_271_, v___x_266_);
return v___x_272_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2____boxed(lean_object* v_ess_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__1_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_(v_ess_273_);
lean_dec_ref(v_ess_273_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn___lam__2_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_(lean_object* v_es_275_){
_start:
{
lean_object* v___x_276_; 
v___x_276_ = lean_array_mk(v_es_275_);
return v___x_276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = ((lean_object*)(l___private_Lean_ErrorExplanation_0__Lean_initFn___closed__5_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_293_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2____boxed(lean_object* v_a_296_){
_start:
{
lean_object* v_res_297_; 
{
struct lean_results_1 _res = l___private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2_();
v_res_297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_297_, 0, _res.v0);
}
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___redArg___lam__0(lean_object* v___x_298_, lean_object* v_name_299_, lean_object* v_toPure_300_, lean_object* v_____do__lift_301_){
_start:
{
lean_object* v___x_302_; lean_object* v_toEnvExtension_303_; lean_object* v_asyncMode_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v_state_312_; lean_object* v_snd_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_302_ = l_Lean_errorExplanationExt;
v_toEnvExtension_303_ = lean_ctor_get(v___x_302_, 0);
v_asyncMode_304_ = lean_ctor_get(v_toEnvExtension_303_, 2);
v___x_305_ = lean_box(0);
v___x_306_ = lean_box(0);
v___x_307_ = lean_thunk_pure(v___x_298_);
v___x_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_308_, 0, v___x_306_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
v___x_309_ = 0;
v___x_310_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_308_);
v___x_311_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_310_, v_toEnvExtension_303_, v_____do__lift_301_, v_asyncMode_304_, v___x_305_, v___x_309_);
lean_dec_ref(v___x_310_);
v_state_312_ = lean_ctor_get(v___x_311_, 1);
lean_inc(v_state_312_);
lean_dec(v___x_311_);
v_snd_313_ = lean_ctor_get(v_state_312_, 1);
lean_inc(v_snd_313_);
lean_dec(v_state_312_);
v___x_314_ = lean_thunk_get_own(v_snd_313_);
lean_dec(v_snd_313_);
v___x_315_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_314_, v_name_299_);
lean_dec(v___x_314_);
v___x_316_ = lean_apply_2(v_toPure_300_, lean_box(0), v___x_315_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___redArg___lam__0___boxed(lean_object* v___x_317_, lean_object* v_name_318_, lean_object* v_toPure_319_, lean_object* v_____do__lift_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Lean_getErrorExplanation_x3f___redArg___lam__0(v___x_317_, v_name_318_, v_toPure_319_, v_____do__lift_320_);
lean_dec_ref(v_____do__lift_320_);
lean_dec(v_name_318_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___redArg(lean_object* v_inst_322_, lean_object* v_inst_323_, lean_object* v_name_324_){
_start:
{
lean_object* v_toApplicative_325_; lean_object* v_toBind_326_; lean_object* v_getEnv_327_; lean_object* v_toPure_328_; lean_object* v___x_329_; lean_object* v___f_330_; lean_object* v___x_331_; 
v_toApplicative_325_ = lean_ctor_get(v_inst_322_, 0);
lean_inc_ref(v_toApplicative_325_);
v_toBind_326_ = lean_ctor_get(v_inst_322_, 1);
lean_inc(v_toBind_326_);
lean_dec_ref(v_inst_322_);
v_getEnv_327_ = lean_ctor_get(v_inst_323_, 0);
lean_inc(v_getEnv_327_);
lean_dec_ref(v_inst_323_);
v_toPure_328_ = lean_ctor_get(v_toApplicative_325_, 1);
lean_inc(v_toPure_328_);
lean_dec_ref(v_toApplicative_325_);
v___x_329_ = lean_box(1);
v___f_330_ = lean_alloc_closure((void*)(l_Lean_getErrorExplanation_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_330_, 0, v___x_329_);
lean_closure_set(v___f_330_, 1, v_name_324_);
lean_closure_set(v___f_330_, 2, v_toPure_328_);
v___x_331_ = lean_apply_4(v_toBind_326_, lean_box(0), lean_box(0), v_getEnv_327_, v___f_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f(lean_object* v_m_332_, lean_object* v_inst_333_, lean_object* v_inst_334_, lean_object* v_name_335_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = l_Lean_getErrorExplanation_x3f___redArg(v_inst_333_, v_inst_334_, v_name_335_);
return v___x_336_;
}
}
static lean_object* _init_l_Lean_getErrorExplanationRaw_x3f___closed__0(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = lean_box(1);
v___x_338_ = lean_thunk_pure(v___x_337_);
return v___x_338_;
}
}
static lean_object* _init_l_Lean_getErrorExplanationRaw_x3f___closed__1(void){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_339_ = lean_obj_once(&l_Lean_getErrorExplanationRaw_x3f___closed__0, &l_Lean_getErrorExplanationRaw_x3f___closed__0_once, _init_l_Lean_getErrorExplanationRaw_x3f___closed__0);
v___x_340_ = lean_box(0);
v___x_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v___x_339_);
return v___x_341_;
}
}
static lean_object* _init_l_Lean_getErrorExplanationRaw_x3f___closed__2(void){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = lean_obj_once(&l_Lean_getErrorExplanationRaw_x3f___closed__1, &l_Lean_getErrorExplanationRaw_x3f___closed__1_once, _init_l_Lean_getErrorExplanationRaw_x3f___closed__1);
v___x_343_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationRaw_x3f(lean_object* v_env_344_, lean_object* v_name_345_){
_start:
{
lean_object* v___x_346_; lean_object* v_toEnvExtension_347_; lean_object* v_asyncMode_348_; lean_object* v___x_349_; uint8_t v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v_state_353_; lean_object* v_snd_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_346_ = l_Lean_errorExplanationExt;
v_toEnvExtension_347_ = lean_ctor_get(v___x_346_, 0);
v_asyncMode_348_ = lean_ctor_get(v_toEnvExtension_347_, 2);
v___x_349_ = lean_box(0);
v___x_350_ = 0;
v___x_351_ = lean_obj_once(&l_Lean_getErrorExplanationRaw_x3f___closed__2, &l_Lean_getErrorExplanationRaw_x3f___closed__2_once, _init_l_Lean_getErrorExplanationRaw_x3f___closed__2);
v___x_352_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_351_, v_toEnvExtension_347_, v_env_344_, v_asyncMode_348_, v___x_349_, v___x_350_);
v_state_353_ = lean_ctor_get(v___x_352_, 1);
lean_inc(v_state_353_);
lean_dec(v___x_352_);
v_snd_354_ = lean_ctor_get(v_state_353_, 1);
lean_inc(v_snd_354_);
lean_dec(v_state_353_);
v___x_355_ = lean_thunk_get_own(v_snd_354_);
lean_dec(v_snd_354_);
v___x_356_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_355_, v_name_345_);
lean_dec(v___x_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationRaw_x3f___boxed(lean_object* v_env_357_, lean_object* v_name_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l_Lean_getErrorExplanationRaw_x3f(v_env_357_, v_name_358_);
lean_dec(v_name_358_);
lean_dec_ref(v_env_357_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasErrorExplanation___redArg___lam__0(lean_object* v___x_360_, lean_object* v_name_361_, lean_object* v_toPure_362_, lean_object* v_____do__lift_363_){
_start:
{
lean_object* v___x_364_; lean_object* v_toEnvExtension_365_; lean_object* v_asyncMode_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v_state_374_; lean_object* v_snd_375_; lean_object* v___x_376_; uint8_t v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_364_ = l_Lean_errorExplanationExt;
v_toEnvExtension_365_ = lean_ctor_get(v___x_364_, 0);
v_asyncMode_366_ = lean_ctor_get(v_toEnvExtension_365_, 2);
v___x_367_ = lean_box(0);
v___x_368_ = lean_box(0);
v___x_369_ = lean_thunk_pure(v___x_360_);
v___x_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_368_);
lean_ctor_set(v___x_370_, 1, v___x_369_);
v___x_371_ = 0;
v___x_372_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_370_);
v___x_373_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_372_, v_toEnvExtension_365_, v_____do__lift_363_, v_asyncMode_366_, v___x_367_, v___x_371_);
lean_dec_ref(v___x_372_);
v_state_374_ = lean_ctor_get(v___x_373_, 1);
lean_inc(v_state_374_);
lean_dec(v___x_373_);
v_snd_375_ = lean_ctor_get(v_state_374_, 1);
lean_inc(v_snd_375_);
lean_dec(v_state_374_);
v___x_376_ = lean_thunk_get_own(v_snd_375_);
lean_dec(v_snd_375_);
v___x_377_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_name_361_, v___x_376_);
lean_dec(v___x_376_);
v___x_378_ = lean_box(v___x_377_);
v___x_379_ = lean_apply_2(v_toPure_362_, lean_box(0), v___x_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasErrorExplanation___redArg___lam__0___boxed(lean_object* v___x_380_, lean_object* v_name_381_, lean_object* v_toPure_382_, lean_object* v_____do__lift_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l_Lean_hasErrorExplanation___redArg___lam__0(v___x_380_, v_name_381_, v_toPure_382_, v_____do__lift_383_);
lean_dec_ref(v_____do__lift_383_);
lean_dec(v_name_381_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasErrorExplanation___redArg(lean_object* v_inst_385_, lean_object* v_inst_386_, lean_object* v_name_387_){
_start:
{
lean_object* v_toApplicative_388_; lean_object* v_toBind_389_; lean_object* v_getEnv_390_; lean_object* v_toPure_391_; lean_object* v___x_392_; lean_object* v___f_393_; lean_object* v___x_394_; 
v_toApplicative_388_ = lean_ctor_get(v_inst_385_, 0);
lean_inc_ref(v_toApplicative_388_);
v_toBind_389_ = lean_ctor_get(v_inst_385_, 1);
lean_inc(v_toBind_389_);
lean_dec_ref(v_inst_385_);
v_getEnv_390_ = lean_ctor_get(v_inst_386_, 0);
lean_inc(v_getEnv_390_);
lean_dec_ref(v_inst_386_);
v_toPure_391_ = lean_ctor_get(v_toApplicative_388_, 1);
lean_inc(v_toPure_391_);
lean_dec_ref(v_toApplicative_388_);
v___x_392_ = lean_box(1);
v___f_393_ = lean_alloc_closure((void*)(l_Lean_hasErrorExplanation___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_393_, 0, v___x_392_);
lean_closure_set(v___f_393_, 1, v_name_387_);
lean_closure_set(v___f_393_, 2, v_toPure_391_);
v___x_394_ = lean_apply_4(v_toBind_389_, lean_box(0), lean_box(0), v_getEnv_390_, v___f_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasErrorExplanation(lean_object* v_m_395_, lean_object* v_inst_396_, lean_object* v_inst_397_, lean_object* v_name_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l_Lean_hasErrorExplanation___redArg(v_inst_396_, v_inst_397_, v_name_398_);
return v___x_399_;
}
}
LEAN_EXPORT uint8_t l_Lean_getErrorExplanations___redArg___lam__0(lean_object* v_e_400_, lean_object* v_e_x27_401_){
_start:
{
lean_object* v_fst_402_; lean_object* v_fst_403_; uint8_t v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; 
v_fst_402_ = lean_ctor_get(v_e_400_, 0);
lean_inc(v_fst_402_);
lean_dec_ref(v_e_400_);
v_fst_403_ = lean_ctor_get(v_e_x27_401_, 0);
lean_inc(v_fst_403_);
lean_dec_ref(v_e_x27_401_);
v___x_404_ = 1;
v___x_405_ = l_Lean_Name_toString(v_fst_402_, v___x_404_);
v___x_406_ = l_Lean_Name_toString(v_fst_403_, v___x_404_);
v___x_407_ = lean_string_dec_lt(v___x_405_, v___x_406_);
lean_dec_ref(v___x_406_);
lean_dec_ref(v___x_405_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg___lam__0___boxed(lean_object* v_e_408_, lean_object* v_e_x27_409_){
_start:
{
uint8_t v_res_410_; lean_object* v_r_411_; 
v_res_410_ = l_Lean_getErrorExplanations___redArg___lam__0(v_e_408_, v_e_x27_409_);
v_r_411_ = lean_box(v_res_410_);
return v_r_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg___lam__1(lean_object* v_acc_412_, lean_object* v_k_413_, lean_object* v_v_414_){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v_k_413_);
lean_ctor_set(v___x_415_, 1, v_v_414_);
v___x_416_ = lean_array_push(v_acc_412_, v___x_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg___lam__2(lean_object* v___x_419_, lean_object* v___f_420_, lean_object* v___f_421_, lean_object* v_toPure_422_, lean_object* v_____do__lift_423_){
_start:
{
lean_object* v___x_424_; lean_object* v_toEnvExtension_425_; lean_object* v_asyncMode_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v_state_434_; lean_object* v_snd_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___y_442_; lean_object* v___y_443_; uint8_t v___x_453_; 
v___x_424_ = l_Lean_errorExplanationExt;
v_toEnvExtension_425_ = lean_ctor_get(v___x_424_, 0);
v_asyncMode_426_ = lean_ctor_get(v_toEnvExtension_425_, 2);
v___x_427_ = lean_box(0);
v___x_428_ = lean_box(0);
v___x_429_ = lean_thunk_pure(v___x_419_);
v___x_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_428_);
lean_ctor_set(v___x_430_, 1, v___x_429_);
v___x_431_ = 0;
v___x_432_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_430_);
v___x_433_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_432_, v_toEnvExtension_425_, v_____do__lift_423_, v_asyncMode_426_, v___x_427_, v___x_431_);
lean_dec_ref(v___x_432_);
v_state_434_ = lean_ctor_get(v___x_433_, 1);
lean_inc(v_state_434_);
lean_dec(v___x_433_);
v_snd_435_ = lean_ctor_get(v_state_434_, 1);
lean_inc(v_snd_435_);
lean_dec(v_state_434_);
v___x_436_ = lean_thunk_get_own(v_snd_435_);
lean_dec(v_snd_435_);
v___x_437_ = lean_unsigned_to_nat(0u);
v___x_438_ = ((lean_object*)(l_Lean_getErrorExplanations___redArg___lam__2___closed__0));
v___x_439_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_420_, v___x_438_, v___x_436_);
v___x_440_ = lean_array_get_size(v___x_439_);
v___x_453_ = lean_nat_dec_eq(v___x_440_, v___x_437_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___y_457_; uint8_t v___x_459_; 
v___x_454_ = lean_unsigned_to_nat(1u);
v___x_455_ = lean_nat_sub(v___x_440_, v___x_454_);
v___x_459_ = lean_nat_dec_le(v___x_437_, v___x_455_);
if (v___x_459_ == 0)
{
lean_inc(v___x_455_);
v___y_457_ = v___x_455_;
goto v___jp_456_;
}
else
{
v___y_457_ = v___x_437_;
goto v___jp_456_;
}
v___jp_456_:
{
uint8_t v___x_458_; 
v___x_458_ = lean_nat_dec_le(v___y_457_, v___x_455_);
if (v___x_458_ == 0)
{
lean_dec(v___x_455_);
lean_inc(v___y_457_);
v___y_442_ = v___y_457_;
v___y_443_ = v___y_457_;
goto v___jp_441_;
}
else
{
v___y_442_ = v___y_457_;
v___y_443_ = v___x_455_;
goto v___jp_441_;
}
}
}
else
{
lean_object* v___x_460_; 
lean_dec_ref(v___f_421_);
v___x_460_ = lean_apply_2(v_toPure_422_, lean_box(0), v___x_439_);
return v___x_460_;
}
v___jp_441_:
{
size_t v___x_444_; lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_444_ = lean_usize_of_nat(v___x_440_);
v___x_445_ = lean_usize_to_nat(v___x_444_);
v___x_446_ = lean_nat_dec_eq(v___x_445_, v___x_440_);
lean_dec(v___x_445_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_447_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_421_, v___x_440_, v___x_439_, v___y_442_, v___y_443_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_443_);
v___x_448_ = lean_apply_2(v_toPure_422_, lean_box(0), v___x_447_);
return v___x_448_;
}
else
{
size_t v_lo_449_; size_t v_hi_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v_lo_449_ = lean_usize_of_nat(v___y_442_);
lean_dec(v___y_442_);
v_hi_450_ = lean_usize_of_nat(v___y_443_);
lean_dec(v___y_443_);
v___x_451_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_421_, v___x_440_, v___x_439_, v_lo_449_, v_hi_450_, v_lo_449_, v_lo_449_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v___x_452_ = lean_apply_2(v_toPure_422_, lean_box(0), v___x_451_);
return v___x_452_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg___lam__2___boxed(lean_object* v___x_461_, lean_object* v___f_462_, lean_object* v___f_463_, lean_object* v_toPure_464_, lean_object* v_____do__lift_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Lean_getErrorExplanations___redArg___lam__2(v___x_461_, v___f_462_, v___f_463_, v_toPure_464_, v_____do__lift_465_);
lean_dec_ref(v_____do__lift_465_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations___redArg(lean_object* v_inst_469_, lean_object* v_inst_470_){
_start:
{
lean_object* v_toApplicative_471_; lean_object* v_toBind_472_; lean_object* v_getEnv_473_; lean_object* v_toPure_474_; lean_object* v___f_475_; lean_object* v___f_476_; lean_object* v___x_477_; lean_object* v___f_478_; lean_object* v___x_479_; 
v_toApplicative_471_ = lean_ctor_get(v_inst_469_, 0);
lean_inc_ref(v_toApplicative_471_);
v_toBind_472_ = lean_ctor_get(v_inst_469_, 1);
lean_inc(v_toBind_472_);
lean_dec_ref(v_inst_469_);
v_getEnv_473_ = lean_ctor_get(v_inst_470_, 0);
lean_inc(v_getEnv_473_);
lean_dec_ref(v_inst_470_);
v_toPure_474_ = lean_ctor_get(v_toApplicative_471_, 1);
lean_inc(v_toPure_474_);
lean_dec_ref(v_toApplicative_471_);
v___f_475_ = ((lean_object*)(l_Lean_getErrorExplanations___redArg___closed__0));
v___f_476_ = ((lean_object*)(l_Lean_getErrorExplanations___redArg___closed__1));
v___x_477_ = lean_box(1);
v___f_478_ = lean_alloc_closure((void*)(l_Lean_getErrorExplanations___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_478_, 0, v___x_477_);
lean_closure_set(v___f_478_, 1, v___f_476_);
lean_closure_set(v___f_478_, 2, v___f_475_);
lean_closure_set(v___f_478_, 3, v_toPure_474_);
v___x_479_ = lean_apply_4(v_toBind_472_, lean_box(0), lean_box(0), v_getEnv_473_, v___f_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanations(lean_object* v_m_480_, lean_object* v_inst_481_, lean_object* v_inst_482_){
_start:
{
lean_object* v___x_483_; 
v___x_483_ = l_Lean_getErrorExplanations___redArg(v_inst_481_, v_inst_482_);
return v___x_483_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0(uint8_t v___x_484_, lean_object* v_e_485_, lean_object* v_e_x27_486_){
_start:
{
lean_object* v_fst_487_; lean_object* v_fst_488_; lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v_fst_487_ = lean_ctor_get(v_e_485_, 0);
lean_inc(v_fst_487_);
lean_dec_ref(v_e_485_);
v_fst_488_ = lean_ctor_get(v_e_x27_486_, 0);
lean_inc(v_fst_488_);
lean_dec_ref(v_e_x27_486_);
v___x_489_ = l_Lean_Name_toString(v_fst_487_, v___x_484_);
v___x_490_ = l_Lean_Name_toString(v_fst_488_, v___x_484_);
v___x_491_ = lean_string_dec_lt(v___x_489_, v___x_490_);
lean_dec_ref(v___x_490_);
lean_dec_ref(v___x_489_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0___boxed(lean_object* v___x_492_, lean_object* v_e_493_, lean_object* v_e_x27_494_){
_start:
{
uint8_t v___x_330__boxed_495_; uint8_t v_res_496_; lean_object* v_r_497_; 
v___x_330__boxed_495_ = lean_unbox(v___x_492_);
v_res_496_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0(v___x_330__boxed_495_, v_e_493_, v_e_x27_494_);
v_r_497_ = lean_box(v_res_496_);
return v_r_497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg(lean_object* v_as_498_, size_t v_lo_499_, size_t v_hi_500_, size_t v_i_501_, size_t v_k_502_){
_start:
{
uint8_t v___x_503_; 
v___x_503_ = lean_usize_dec_lt(v_k_502_, v_hi_500_);
if (v___x_503_ == 0)
{
uint8_t v___x_504_; 
v___x_504_ = lean_usize_dec_eq(v_lo_499_, v_hi_500_);
if (v___x_504_ == 0)
{
lean_object* v_as_505_; uint8_t v___x_506_; 
v_as_505_ = lean_array_uswap(v_as_498_, v_i_501_, v_hi_500_);
v___x_506_ = lean_usize_dec_le(v_hi_500_, v_i_501_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; size_t v___x_508_; size_t v___x_509_; 
v___x_507_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg(v_as_505_, v_lo_499_, v_i_501_, v_lo_499_, v_lo_499_);
v___x_508_ = ((size_t)1ULL);
v___x_509_ = lean_usize_add(v_i_501_, v___x_508_);
v_as_498_ = v___x_507_;
v_lo_499_ = v___x_509_;
v_i_501_ = v___x_509_;
v_k_502_ = v___x_509_;
goto _start;
}
else
{
return v_as_505_;
}
}
else
{
return v_as_498_;
}
}
else
{
lean_object* v___y_512_; uint8_t v___x_524_; 
v___x_524_ = lean_usize_dec_eq(v_k_502_, v_lo_499_);
if (v___x_524_ == 0)
{
v___y_512_ = v_as_498_;
goto v___jp_511_;
}
else
{
size_t v___x_525_; size_t v___x_526_; size_t v___x_527_; size_t v_mid_528_; lean_object* v___y_530_; lean_object* v___y_536_; lean_object* v___x_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_525_ = lean_usize_sub(v_hi_500_, v_lo_499_);
v___x_526_ = ((size_t)1ULL);
v___x_527_ = lean_usize_shift_right(v___x_525_, v___x_526_);
v_mid_528_ = lean_usize_add(v_lo_499_, v___x_527_);
v___x_541_ = lean_array_uget_borrowed(v_as_498_, v_mid_528_);
v___x_542_ = lean_array_uget_borrowed(v_as_498_, v_lo_499_);
lean_inc(v___x_542_);
lean_inc(v___x_541_);
v___x_543_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0(v___x_503_, v___x_541_, v___x_542_);
if (v___x_543_ == 0)
{
v___y_536_ = v_as_498_;
goto v___jp_535_;
}
else
{
lean_object* v___x_544_; 
v___x_544_ = lean_array_uswap(v_as_498_, v_lo_499_, v_mid_528_);
v___y_536_ = v___x_544_;
goto v___jp_535_;
}
v___jp_529_:
{
lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_531_ = lean_array_uget_borrowed(v___y_530_, v_mid_528_);
v___x_532_ = lean_array_uget_borrowed(v___y_530_, v_hi_500_);
lean_inc(v___x_532_);
lean_inc(v___x_531_);
v___x_533_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0(v___x_503_, v___x_531_, v___x_532_);
if (v___x_533_ == 0)
{
v___y_512_ = v___y_530_;
goto v___jp_511_;
}
else
{
lean_object* v___x_534_; 
v___x_534_ = lean_array_uswap(v___y_530_, v_mid_528_, v_hi_500_);
v___y_512_ = v___x_534_;
goto v___jp_511_;
}
}
v___jp_535_:
{
lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_537_ = lean_array_uget_borrowed(v___y_536_, v_hi_500_);
v___x_538_ = lean_array_uget_borrowed(v___y_536_, v_lo_499_);
lean_inc(v___x_538_);
lean_inc(v___x_537_);
v___x_539_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0(v___x_503_, v___x_537_, v___x_538_);
if (v___x_539_ == 0)
{
v___y_530_ = v___y_536_;
goto v___jp_529_;
}
else
{
lean_object* v___x_540_; 
v___x_540_ = lean_array_uswap(v___y_536_, v_lo_499_, v_hi_500_);
v___y_530_ = v___x_540_;
goto v___jp_529_;
}
}
}
v___jp_511_:
{
lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_513_ = lean_array_uget_borrowed(v___y_512_, v_k_502_);
v___x_514_ = lean_array_uget_borrowed(v___y_512_, v_hi_500_);
lean_inc(v___x_514_);
lean_inc(v___x_513_);
v___x_515_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___lam__0(v___x_503_, v___x_513_, v___x_514_);
if (v___x_515_ == 0)
{
size_t v___x_516_; size_t v___x_517_; 
v___x_516_ = ((size_t)1ULL);
v___x_517_ = lean_usize_add(v_k_502_, v___x_516_);
v_as_498_ = v___y_512_;
v_k_502_ = v___x_517_;
goto _start;
}
else
{
lean_object* v___x_519_; size_t v___x_520_; size_t v___x_521_; size_t v___x_522_; 
v___x_519_ = lean_array_uswap(v___y_512_, v_i_501_, v_k_502_);
v___x_520_ = ((size_t)1ULL);
v___x_521_ = lean_usize_add(v_i_501_, v___x_520_);
v___x_522_ = lean_usize_add(v_k_502_, v___x_520_);
v_as_498_ = v___x_519_;
v_i_501_ = v___x_521_;
v_k_502_ = v___x_522_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg___boxed(lean_object* v_as_545_, lean_object* v_lo_546_, lean_object* v_hi_547_, lean_object* v_i_548_, lean_object* v_k_549_){
_start:
{
size_t v_lo_boxed_550_; size_t v_hi_boxed_551_; size_t v_i_boxed_552_; size_t v_k_boxed_553_; lean_object* v_res_554_; 
v_lo_boxed_550_ = lean_unbox_usize(v_lo_546_);
lean_dec(v_lo_546_);
v_hi_boxed_551_ = lean_unbox_usize(v_hi_547_);
lean_dec(v_hi_547_);
v_i_boxed_552_ = lean_unbox_usize(v_i_548_);
lean_dec(v_i_548_);
v_k_boxed_553_ = lean_unbox_usize(v_k_549_);
lean_dec(v_k_549_);
v_res_554_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg(v_as_545_, v_lo_boxed_550_, v_hi_boxed_551_, v_i_boxed_552_, v_k_boxed_553_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0_spec__0(lean_object* v_init_555_, lean_object* v_x_556_){
_start:
{
if (!lean_is_scalar(v_x_556_))
{
lean_object* v_k_557_; lean_object* v_v_558_; lean_object* v_l_559_; lean_object* v_r_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v_k_557_ = lean_ctor_get(v_x_556_, 1);
v_v_558_ = lean_ctor_get(v_x_556_, 2);
v_l_559_ = lean_ctor_get(v_x_556_, 3);
v_r_560_ = lean_ctor_get(v_x_556_, 4);
v___x_561_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0_spec__0(v_init_555_, v_l_559_);
lean_inc(v_v_558_);
lean_inc(v_k_557_);
v___x_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_562_, 0, v_k_557_);
lean_ctor_set(v___x_562_, 1, v_v_558_);
v___x_563_ = lean_array_push(v___x_561_, v___x_562_);
v_init_555_ = v___x_563_;
v_x_556_ = v_r_560_;
goto _start;
}
else
{
return v_init_555_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0_spec__0___boxed(lean_object* v_init_565_, lean_object* v_x_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0_spec__0(v_init_565_, v_x_566_);
lean_dec(v_x_566_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationsRaw(lean_object* v_env_568_){
_start:
{
lean_object* v___x_569_; lean_object* v_toEnvExtension_570_; lean_object* v_asyncMode_571_; lean_object* v___x_572_; uint8_t v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v_state_576_; lean_object* v_snd_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_569_ = l_Lean_errorExplanationExt;
v_toEnvExtension_570_ = lean_ctor_get(v___x_569_, 0);
v_asyncMode_571_ = lean_ctor_get(v_toEnvExtension_570_, 2);
v___x_572_ = lean_box(0);
v___x_573_ = 0;
v___x_574_ = lean_obj_once(&l_Lean_getErrorExplanationRaw_x3f___closed__2, &l_Lean_getErrorExplanationRaw_x3f___closed__2_once, _init_l_Lean_getErrorExplanationRaw_x3f___closed__2);
v___x_575_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_574_, v_toEnvExtension_570_, v_env_568_, v_asyncMode_571_, v___x_572_, v___x_573_);
v_state_576_ = lean_ctor_get(v___x_575_, 1);
lean_inc(v_state_576_);
lean_dec(v___x_575_);
v_snd_577_ = lean_ctor_get(v_state_576_, 1);
lean_inc(v_snd_577_);
lean_dec(v_state_576_);
v___x_578_ = lean_thunk_get_own(v_snd_577_);
lean_dec(v_snd_577_);
v___x_579_ = lean_unsigned_to_nat(0u);
v___x_580_ = ((lean_object*)(l_Lean_getErrorExplanations___redArg___lam__2___closed__0));
v___x_581_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0_spec__0(v___x_580_, v___x_578_);
lean_dec(v___x_578_);
v___x_582_ = lean_array_get_size(v___x_581_);
v___x_583_ = lean_nat_dec_eq(v___x_582_, v___x_579_);
if (v___x_583_ == 0)
{
lean_object* v___f_584_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___y_598_; uint8_t v___x_600_; 
v___f_584_ = ((lean_object*)(l_Lean_getErrorExplanations___redArg___closed__0));
v___x_595_ = lean_unsigned_to_nat(1u);
v___x_596_ = lean_nat_sub(v___x_582_, v___x_595_);
v___x_600_ = lean_nat_dec_le(v___x_579_, v___x_596_);
if (v___x_600_ == 0)
{
lean_inc(v___x_596_);
v___y_598_ = v___x_596_;
goto v___jp_597_;
}
else
{
v___y_598_ = v___x_579_;
goto v___jp_597_;
}
v___jp_585_:
{
size_t v___x_588_; lean_object* v___x_589_; uint8_t v___x_590_; 
v___x_588_ = lean_usize_of_nat(v___x_582_);
v___x_589_ = lean_usize_to_nat(v___x_588_);
v___x_590_ = lean_nat_dec_eq(v___x_589_, v___x_582_);
lean_dec(v___x_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; 
v___x_591_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_584_, v___x_582_, v___x_581_, v___y_586_, v___y_587_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_587_);
return v___x_591_;
}
else
{
size_t v_lo_592_; size_t v_hi_593_; lean_object* v___x_594_; 
v_lo_592_ = lean_usize_of_nat(v___y_586_);
lean_dec(v___y_586_);
v_hi_593_ = lean_usize_of_nat(v___y_587_);
lean_dec(v___y_587_);
v___x_594_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg(v___x_581_, v_lo_592_, v_hi_593_, v_lo_592_, v_lo_592_);
return v___x_594_;
}
}
v___jp_597_:
{
uint8_t v___x_599_; 
v___x_599_ = lean_nat_dec_le(v___y_598_, v___x_596_);
if (v___x_599_ == 0)
{
lean_dec(v___x_596_);
lean_inc(v___y_598_);
v___y_586_ = v___y_598_;
v___y_587_ = v___y_598_;
goto v___jp_585_;
}
else
{
v___y_586_ = v___y_598_;
v___y_587_ = v___x_596_;
goto v___jp_585_;
}
}
}
else
{
return v___x_581_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationsRaw___boxed(lean_object* v_env_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Lean_getErrorExplanationsRaw(v_env_601_);
lean_dec_ref(v_env_601_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0(lean_object* v_init_603_, lean_object* v_t_604_){
_start:
{
lean_object* v___x_605_; 
v___x_605_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0_spec__0(v_init_603_, v_t_604_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0___boxed(lean_object* v_init_606_, lean_object* v_t_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_getErrorExplanationsRaw_spec__0(v_init_606_, v_t_607_);
lean_dec(v_t_607_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1(lean_object* v_n_609_, lean_object* v_as_610_, size_t v_lo_611_, size_t v_hi_612_, size_t v_i_613_, size_t v_k_614_, lean_object* v_hli_615_, lean_object* v_hik_616_, lean_object* v_hkh_617_, lean_object* v_hhn_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___redArg(v_as_610_, v_lo_611_, v_hi_612_, v_i_613_, v_k_614_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1___boxed(lean_object* v_n_620_, lean_object* v_as_621_, lean_object* v_lo_622_, lean_object* v_hi_623_, lean_object* v_i_624_, lean_object* v_k_625_, lean_object* v_hli_626_, lean_object* v_hik_627_, lean_object* v_hkh_628_, lean_object* v_hhn_629_){
_start:
{
size_t v_lo_boxed_630_; size_t v_hi_boxed_631_; size_t v_i_boxed_632_; size_t v_k_boxed_633_; lean_object* v_res_634_; 
v_lo_boxed_630_ = lean_unbox_usize(v_lo_622_);
lean_dec(v_lo_622_);
v_hi_boxed_631_ = lean_unbox_usize(v_hi_623_);
lean_dec(v_hi_623_);
v_i_boxed_632_ = lean_unbox_usize(v_i_624_);
lean_dec(v_i_624_);
v_k_boxed_633_ = lean_unbox_usize(v_k_625_);
lean_dec(v_k_625_);
v_res_634_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_getErrorExplanationsRaw_spec__1(v_n_620_, v_as_621_, v_lo_boxed_630_, v_hi_boxed_631_, v_i_boxed_632_, v_k_boxed_633_, v_hli_626_, v_hik_627_, v_hkh_628_, v_hhn_629_);
lean_dec(v_n_620_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationsSorted___redArg(lean_object* v_inst_635_, lean_object* v_inst_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = l_Lean_getErrorExplanations___redArg(v_inst_635_, v_inst_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanationsSorted(lean_object* v_m_638_, lean_object* v_inst_639_, lean_object* v_inst_640_){
_start:
{
lean_object* v___x_641_; 
v___x_641_ = l_Lean_getErrorExplanations___redArg(v_inst_639_, v_inst_640_);
return v___x_641_;
}
}
lean_object* runtime_initialize_Lean_Message(uint8_t builtin);
lean_object* runtime_initialize_Lean_EnvExtension(uint8_t builtin);
lean_object* runtime_initialize_Lean_DocString_Links(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_ErrorExplanation(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_EnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DocString_Links(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_ErrorExplanation_0__Lean_initFn_00___x40_Lean_ErrorExplanation_3643637962____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_errorExplanationExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_errorExplanationExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Message(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_ErrorExplanation(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Message(uint8_t builtin);
lean_object* initialize_Lean_EnvExtension(uint8_t builtin);
lean_object* initialize_Lean_DocString_Links(uint8_t builtin);
lean_object* initialize_Lean_Message(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_ErrorExplanation(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_EnvExtension(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_DocString_Links(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ErrorExplanation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_ErrorExplanation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_ErrorExplanation(builtin);
}
#ifdef __cplusplus
}
#endif
