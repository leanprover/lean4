// Lean compiler output
// Module: Lean.PostprocessTraces.Postprocessors
// Imports: public import Lean.PostprocessTraces.Basic import Lean.CoreM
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
lean_object* l_Lean_PostprocessTraces_TraceTree_cls_x3f(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PostprocessTraces_TraceTree_children(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_PostprocessTraces_TraceTree_withChildren(lean_object*, lean_object*);
lean_object* l_Lean_PostprocessTraces_TraceTree_modifyData(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_PostprocessTraces_TraceTree_filterSubtrees(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_PostprocessTraces_TraceTree_result_x3f(lean_object*);
uint8_t l_Lean_instBEqTraceResult_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_PostprocessTraces_TraceTree_collectSubtrees(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_float_beq(double, double);
double l_Lean_PostprocessTraces_TraceTree_selfElapsed(lean_object*);
double lean_float_mul(double, double);
double round(double);
uint64_t lean_float_to_uint64(double);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_PostprocessTraces_TraceTree_headText(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t lean_float_decLe(double, double);
double l_Lean_PostprocessTraces_TraceTree_elapsed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr___closed__0 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_PostprocessTraces_ofClass_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_PostprocessTraces_ofClass_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_ofClass___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_ofClass___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_ofClass(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_ofClass___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_containsString___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_containsString___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_containsString(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_containsString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_PostprocessTraces_succeeded___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_PostprocessTraces_succeeded___redArg___closed__0 = (const lean_object*)&l_Lean_PostprocessTraces_succeeded___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_succeeded___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_succeeded___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_succeeded(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_succeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_PostprocessTraces_failed___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_PostprocessTraces_failed___redArg___closed__0 = (const lean_object*)&l_Lean_PostprocessTraces_failed___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_failed___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_failed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_failed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_failed___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_PostprocessTraces_errored___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_PostprocessTraces_errored___redArg___closed__0 = (const lean_object*)&l_Lean_PostprocessTraces_errored___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_errored___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_errored___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_errored(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_errored___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_unsuccessful___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_unsuccessful___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_unsuccessful(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_unsuccessful___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_minTimeMs___redArg(double, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_minTimeMs___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_minTimeMs(double, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_minTimeMs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_minSelfTimeMs___redArg(double, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_minSelfTimeMs___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_minSelfTimeMs(double, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_minSelfTimeMs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_filterSubtrees(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_filterSubtrees___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PostprocessTraces_hoist_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PostprocessTraces_hoist_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_hoist(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_hoist___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_exposeSubtrees_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_exposeSubtrees_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_exposeSubtrees(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_exposeSubtrees___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ("};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__0 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__0_value;
static lean_once_cell_t l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__1;
static const lean_string_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " node"};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__2 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__2_value;
static lean_once_cell_t l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__3;
static const lean_string_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__4 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__4_value;
static lean_once_cell_t l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5;
static const lean_string_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "s"};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__6 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__6_value;
static const lean_string_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__7 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_countNodes_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_countNodes_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_countNodes___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_countNodes___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_countNodes(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_countNodes___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___closed__0 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___closed__0_value;
static const lean_string_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ms"};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___closed__1 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs(double);
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___boxed(lean_object*);
static const lean_string_object l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " (self: "};
static const lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__0 = (const lean_object*)&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__0_value;
static lean_once_cell_t l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_selfTime___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_selfTime___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_selfTime(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_selfTime___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___redArg(lean_object* v_s_1_, lean_object* v___x_2_, lean_object* v___x_3_, lean_object* v_a_4_, lean_object* v_b_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_box(0);
switch(lean_obj_tag(v_a_4_))
{
case 0:
{
lean_object* v_pos_7_; lean_object* v___x_8_; 
v_pos_7_ = lean_ctor_get(v_a_4_, 0);
lean_inc(v_pos_7_);
lean_dec_ref_known(v_a_4_, 1);
v___x_8_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_8_, 0, v_pos_7_);
return v___x_8_;
}
case 1:
{
lean_object* v_pos_9_; lean_object* v___x_11_; uint8_t v_isShared_12_; uint8_t v_isSharedCheck_18_; 
v_pos_9_ = lean_ctor_get(v_a_4_, 0);
v_isSharedCheck_18_ = !lean_is_exclusive(v_a_4_);
if (v_isSharedCheck_18_ == 0)
{
v___x_11_ = v_a_4_;
v_isShared_12_ = v_isSharedCheck_18_;
goto v_resetjp_10_;
}
else
{
lean_inc(v_pos_9_);
lean_dec(v_a_4_);
v___x_11_ = lean_box(0);
v_isShared_12_ = v_isSharedCheck_18_;
goto v_resetjp_10_;
}
v_resetjp_10_:
{
lean_object* v___x_13_; lean_object* v___x_15_; 
v___x_13_ = lean_string_utf8_next_fast(v_s_1_, v_pos_9_);
lean_dec(v_pos_9_);
if (v_isShared_12_ == 0)
{
lean_ctor_set_tag(v___x_11_, 0);
lean_ctor_set(v___x_11_, 0, v___x_13_);
v___x_15_ = v___x_11_;
goto v_reusejp_14_;
}
else
{
lean_object* v_reuseFailAlloc_17_; 
v_reuseFailAlloc_17_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_17_, 0, v___x_13_);
v___x_15_ = v_reuseFailAlloc_17_;
goto v_reusejp_14_;
}
v_reusejp_14_:
{
v_a_4_ = v___x_15_;
v_b_5_ = v___x_6_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_19_; lean_object* v_table_20_; lean_object* v_stackPos_21_; lean_object* v_needlePos_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_73_; 
v_needle_19_ = lean_ctor_get(v_a_4_, 0);
v_table_20_ = lean_ctor_get(v_a_4_, 1);
v_stackPos_21_ = lean_ctor_get(v_a_4_, 2);
v_needlePos_22_ = lean_ctor_get(v_a_4_, 3);
v_isSharedCheck_73_ = !lean_is_exclusive(v_a_4_);
if (v_isSharedCheck_73_ == 0)
{
v___x_24_ = v_a_4_;
v_isShared_25_ = v_isSharedCheck_73_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_needlePos_22_);
lean_inc(v_stackPos_21_);
lean_inc(v_table_20_);
lean_inc(v_needle_19_);
lean_dec(v_a_4_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_73_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v_str_26_; lean_object* v_startInclusive_27_; lean_object* v_endExclusive_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; uint8_t v___x_32_; 
v_str_26_ = lean_ctor_get(v_needle_19_, 0);
v_startInclusive_27_ = lean_ctor_get(v_needle_19_, 1);
v_endExclusive_28_ = lean_ctor_get(v_needle_19_, 2);
v___x_29_ = lean_nat_sub(v_stackPos_21_, v_needlePos_22_);
v___x_30_ = lean_nat_sub(v_endExclusive_28_, v_startInclusive_27_);
v___x_31_ = lean_nat_add(v___x_29_, v___x_30_);
v___x_32_ = lean_nat_dec_le(v___x_31_, v___x_3_);
lean_dec(v___x_31_);
if (v___x_32_ == 0)
{
uint8_t v___x_33_; 
lean_dec(v___x_30_);
lean_del_object(v___x_24_);
lean_dec(v_needlePos_22_);
lean_dec(v_stackPos_21_);
lean_dec_ref(v_table_20_);
lean_dec_ref(v_needle_19_);
v___x_33_ = lean_nat_dec_lt(v___x_29_, v___x_3_);
lean_dec(v___x_29_);
if (v___x_33_ == 0)
{
lean_inc(v_b_5_);
return v_b_5_;
}
else
{
lean_object* v___x_34_; 
v___x_34_ = lean_box(3);
v_a_4_ = v___x_34_;
v_b_5_ = v___x_6_;
goto _start;
}
}
else
{
uint8_t v_stackByte_36_; lean_object* v___x_37_; uint8_t v_patByte_38_; uint8_t v___x_39_; 
lean_dec(v___x_29_);
lean_inc(v_stackPos_21_);
v_stackByte_36_ = lean_string_get_byte_fast(v_s_1_, v_stackPos_21_);
v___x_37_ = lean_nat_add(v_startInclusive_27_, v_needlePos_22_);
v_patByte_38_ = lean_string_get_byte_fast(v_str_26_, v___x_37_);
v___x_39_ = lean_uint8_dec_eq(v_stackByte_36_, v_patByte_38_);
if (v___x_39_ == 0)
{
lean_object* v___x_40_; uint8_t v_decide_41_; 
lean_dec(v___x_30_);
v___x_40_ = lean_unsigned_to_nat(0u);
v_decide_41_ = lean_nat_dec_eq(v_needlePos_22_, v___x_40_);
if (v_decide_41_ == 0)
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v_newNeedlePos_44_; uint8_t v___x_45_; 
v___x_42_ = lean_unsigned_to_nat(1u);
v___x_43_ = lean_nat_sub(v_needlePos_22_, v___x_42_);
lean_dec(v_needlePos_22_);
v_newNeedlePos_44_ = lean_array_fget_borrowed(v_table_20_, v___x_43_);
lean_dec(v___x_43_);
v___x_45_ = lean_nat_dec_eq(v_newNeedlePos_44_, v___x_40_);
if (v___x_45_ == 0)
{
lean_object* v___x_47_; 
lean_inc(v_newNeedlePos_44_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 3, v_newNeedlePos_44_);
v___x_47_ = v___x_24_;
goto v_reusejp_46_;
}
else
{
lean_object* v_reuseFailAlloc_49_; 
v_reuseFailAlloc_49_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_49_, 0, v_needle_19_);
lean_ctor_set(v_reuseFailAlloc_49_, 1, v_table_20_);
lean_ctor_set(v_reuseFailAlloc_49_, 2, v_stackPos_21_);
lean_ctor_set(v_reuseFailAlloc_49_, 3, v_newNeedlePos_44_);
v___x_47_ = v_reuseFailAlloc_49_;
goto v_reusejp_46_;
}
v_reusejp_46_:
{
v_a_4_ = v___x_47_;
v_b_5_ = v___x_6_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_50_; lean_object* v___x_52_; 
v_nextStackPos_50_ = l_String_Slice_posGE___redArg(v___x_2_, v_stackPos_21_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 3, v___x_40_);
lean_ctor_set(v___x_24_, 2, v_nextStackPos_50_);
v___x_52_ = v___x_24_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v_needle_19_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v_table_20_);
lean_ctor_set(v_reuseFailAlloc_54_, 2, v_nextStackPos_50_);
lean_ctor_set(v_reuseFailAlloc_54_, 3, v___x_40_);
v___x_52_ = v_reuseFailAlloc_54_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
v_a_4_ = v___x_52_;
v_b_5_ = v___x_6_;
goto _start;
}
}
}
else
{
lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v_nextStackPos_57_; lean_object* v___x_59_; 
lean_dec(v_needlePos_22_);
v___x_55_ = lean_unsigned_to_nat(1u);
v___x_56_ = lean_nat_add(v_stackPos_21_, v___x_55_);
lean_dec(v_stackPos_21_);
v_nextStackPos_57_ = l_String_Slice_posGE___redArg(v___x_2_, v___x_56_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 3, v___x_40_);
lean_ctor_set(v___x_24_, 2, v_nextStackPos_57_);
v___x_59_ = v___x_24_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_needle_19_);
lean_ctor_set(v_reuseFailAlloc_61_, 1, v_table_20_);
lean_ctor_set(v_reuseFailAlloc_61_, 2, v_nextStackPos_57_);
lean_ctor_set(v_reuseFailAlloc_61_, 3, v___x_40_);
v___x_59_ = v_reuseFailAlloc_61_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
v_a_4_ = v___x_59_;
v_b_5_ = v___x_6_;
goto _start;
}
}
}
else
{
lean_object* v___x_62_; lean_object* v_nextStackPos_63_; lean_object* v_nextNeedlePos_64_; uint8_t v_decide_65_; 
v___x_62_ = lean_unsigned_to_nat(1u);
v_nextStackPos_63_ = lean_nat_add(v_stackPos_21_, v___x_62_);
lean_dec(v_stackPos_21_);
v_nextNeedlePos_64_ = lean_nat_add(v_needlePos_22_, v___x_62_);
lean_dec(v_needlePos_22_);
v_decide_65_ = lean_nat_dec_eq(v_nextNeedlePos_64_, v___x_30_);
lean_dec(v___x_30_);
if (v_decide_65_ == 0)
{
lean_object* v___x_67_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 3, v_nextNeedlePos_64_);
lean_ctor_set(v___x_24_, 2, v_nextStackPos_63_);
v___x_67_ = v___x_24_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v_needle_19_);
lean_ctor_set(v_reuseFailAlloc_69_, 1, v_table_20_);
lean_ctor_set(v_reuseFailAlloc_69_, 2, v_nextStackPos_63_);
lean_ctor_set(v_reuseFailAlloc_69_, 3, v_nextNeedlePos_64_);
v___x_67_ = v_reuseFailAlloc_69_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
v_a_4_ = v___x_67_;
goto _start;
}
}
else
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
lean_del_object(v___x_24_);
lean_dec_ref(v_table_20_);
lean_dec_ref(v_needle_19_);
v___x_70_ = lean_nat_sub(v_nextStackPos_63_, v_nextNeedlePos_64_);
lean_dec(v_nextNeedlePos_64_);
lean_dec(v_nextStackPos_63_);
v___x_71_ = l_String_Slice_pos_x21(v___x_2_, v___x_70_);
lean_dec(v___x_70_);
v___x_72_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_72_, 0, v___x_71_);
return v___x_72_;
}
}
}
}
}
case 3:
{
lean_inc(v_b_5_);
return v_b_5_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___redArg___boxed(lean_object* v_s_74_, lean_object* v___x_75_, lean_object* v___x_76_, lean_object* v_a_77_, lean_object* v_b_78_){
_start:
{
lean_object* v_res_79_; 
v_res_79_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___redArg(v_s_74_, v___x_75_, v___x_76_, v_a_77_, v_b_78_);
lean_dec(v_b_78_);
lean_dec(v___x_76_);
lean_dec_ref(v___x_75_);
lean_dec_ref(v_s_74_);
return v_res_79_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr(lean_object* v_s_82_, lean_object* v_pat_83_){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___y_88_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_84_ = lean_unsigned_to_nat(0u);
v___x_85_ = lean_string_utf8_byte_size(v_s_82_);
lean_inc_ref(v_s_82_);
v___x_86_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_86_, 0, v_s_82_);
lean_ctor_set(v___x_86_, 1, v___x_84_);
lean_ctor_set(v___x_86_, 2, v___x_85_);
v___x_93_ = lean_string_utf8_byte_size(v_pat_83_);
v___x_94_ = lean_nat_dec_eq(v___x_93_, v___x_84_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_95_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_95_, 0, v_pat_83_);
lean_ctor_set(v___x_95_, 1, v___x_84_);
lean_ctor_set(v___x_95_, 2, v___x_93_);
v___x_96_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_95_);
v___x_97_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_97_, 0, v___x_95_);
lean_ctor_set(v___x_97_, 1, v___x_96_);
lean_ctor_set(v___x_97_, 2, v___x_84_);
lean_ctor_set(v___x_97_, 3, v___x_84_);
v___y_88_ = v___x_97_;
goto v___jp_87_;
}
else
{
lean_object* v___x_98_; 
lean_dec_ref(v_pat_83_);
v___x_98_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr___closed__0));
v___y_88_ = v___x_98_;
goto v___jp_87_;
}
v___jp_87_:
{
lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_89_ = lean_box(0);
v___x_90_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___redArg(v_s_82_, v___x_86_, v___x_85_, v___y_88_, v___x_89_);
lean_dec_ref_known(v___x_86_, 3);
lean_dec_ref(v_s_82_);
if (!lean_is_scalar(v___x_90_))
{
uint8_t v___x_92_; 
lean_dec_ref_known(v___x_90_, 1);
v___x_92_ = 1;
return v___x_92_;
}
else
{
uint8_t v___x_91_; 
v___x_91_ = 0;
return v___x_91_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr___boxed(lean_object* v_s_99_, lean_object* v_pat_100_){
_start:
{
uint8_t v_res_101_; lean_object* v_r_102_; 
v_res_101_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr(v_s_99_, v_pat_100_);
v_r_102_ = lean_box(v_res_101_);
return v_r_102_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0(lean_object* v_s_103_, lean_object* v___x_104_, lean_object* v___x_105_, lean_object* v_inst_106_, lean_object* v_R_107_, lean_object* v_a_108_, lean_object* v_b_109_, lean_object* v_c_110_){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___redArg(v_s_103_, v___x_104_, v___x_105_, v_a_108_, v_b_109_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0___boxed(lean_object* v_s_112_, lean_object* v___x_113_, lean_object* v___x_114_, lean_object* v_inst_115_, lean_object* v_R_116_, lean_object* v_a_117_, lean_object* v_b_118_, lean_object* v_c_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr_spec__0(v_s_112_, v___x_113_, v___x_114_, v_inst_115_, v_R_116_, v_a_117_, v_b_118_, v_c_119_);
lean_dec(v_b_118_);
lean_dec(v___x_114_);
lean_dec_ref(v___x_113_);
lean_dec_ref(v_s_112_);
return v_res_120_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_PostprocessTraces_ofClass_spec__0(lean_object* v_x_121_, lean_object* v_x_122_){
_start:
{
if (!lean_is_scalar(v_x_121_))
{
if (!lean_is_scalar(v_x_122_))
{
lean_object* v_val_126_; lean_object* v_val_127_; uint8_t v___x_128_; 
v_val_126_ = lean_ctor_get(v_x_121_, 0);
v_val_127_ = lean_ctor_get(v_x_122_, 0);
v___x_128_ = lean_name_eq(v_val_126_, v_val_127_);
return v___x_128_;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = 0;
return v___x_125_;
}
}
else
{
if (!lean_is_scalar(v_x_122_))
{
uint8_t v___x_124_; 
v___x_124_ = 0;
return v___x_124_;
}
else
{
uint8_t v___x_123_; 
v___x_123_ = 1;
return v___x_123_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_PostprocessTraces_ofClass_spec__0___boxed(lean_object* v_x_129_, lean_object* v_x_130_){
_start:
{
uint8_t v_res_131_; lean_object* v_r_132_; 
v_res_131_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_ofClass_spec__0(v_x_129_, v_x_130_);
lean_dec(v_x_130_);
lean_dec(v_x_129_);
v_r_132_ = lean_box(v_res_131_);
return v_r_132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_ofClass___redArg(lean_object* v_cls_133_, lean_object* v_t_134_){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; uint8_t v_tag_139_; lean_object* v___x_140_; 
v___x_136_ = l_Lean_PostprocessTraces_TraceTree_cls_x3f(v_t_134_);
v___x_137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_137_, 0, v_cls_133_);
v___x_138_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_ofClass_spec__0(v___x_136_, v___x_137_);
lean_dec_ref_known(v___x_137_, 1);
lean_dec(v___x_136_);
v_tag_139_ = 0;
v___x_140_ = lean_box(v___x_138_);
struct lean_results_1 _res = {v___x_140_, v_tag_139_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_ofClass___redArg___boxed(lean_object* v_cls_141_, lean_object* v_t_142_, lean_object* v_a_143_){
_start:
{
lean_object* v_res_144_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_ofClass___redArg(v_cls_141_, v_t_142_);
v_res_144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_144_, 0, _res.v0);
}
lean_dec_ref(v_t_142_);
return v_res_144_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_ofClass(lean_object* v_cls_145_, lean_object* v_t_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
return l_Lean_PostprocessTraces_ofClass___redArg(v_cls_145_, v_t_146_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_ofClass___boxed(lean_object* v_cls_152_, lean_object* v_t_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_ofClass(v_cls_152_, v_t_153_, v_a_154_, v_a_155_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v_a_155_);
lean_dec_ref(v_a_154_);
lean_dec_ref(v_t_153_);
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_containsString___redArg(lean_object* v_pat_158_, lean_object* v_t_159_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = l_Lean_PostprocessTraces_TraceTree_cls_x3f(v_t_159_);
if (!lean_is_scalar(v___x_166_))
{
lean_object* v_val_167_; uint8_t v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v_val_167_ = lean_ctor_get(v___x_166_, 0);
lean_inc(v_val_167_);
lean_dec_ref_known(v___x_166_, 1);
v___x_168_ = 1;
v___x_169_ = l_Lean_Name_toString(v_val_167_, v___x_168_);
lean_inc_ref(v_pat_158_);
v___x_170_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr(v___x_169_, v_pat_158_);
if (v___x_170_ == 0)
{
goto v___jp_161_;
}
else
{
uint8_t v_tag_171_; lean_object* v___x_172_; 
lean_dec_ref(v_t_159_);
lean_dec_ref(v_pat_158_);
v_tag_171_ = 0;
v___x_172_ = lean_box(v___x_170_);
struct lean_results_1 _res = {v___x_172_, v_tag_171_};
return _res;
}
}
else
{
goto v___jp_161_;
}
v___jp_161_:
{
lean_object* v___x_162_; uint8_t v___x_163_; uint8_t v_tag_164_; lean_object* v___x_165_; 
v___x_162_ = l_Lean_PostprocessTraces_TraceTree_headText(v_t_159_);
v___x_163_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_containsSubstr(v___x_162_, v_pat_158_);
v_tag_164_ = 0;
v___x_165_ = lean_box(v___x_163_);
struct lean_results_1 _res = {v___x_165_, v_tag_164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_containsString___redArg___boxed(lean_object* v_pat_173_, lean_object* v_t_174_, lean_object* v_a_175_){
_start:
{
lean_object* v_res_176_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_containsString___redArg(v_pat_173_, v_t_174_);
v_res_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_176_, 0, _res.v0);
}
return v_res_176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_containsString(lean_object* v_pat_177_, lean_object* v_t_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
return l_Lean_PostprocessTraces_containsString___redArg(v_pat_177_, v_t_178_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_containsString___boxed(lean_object* v_pat_184_, lean_object* v_t_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_containsString(v_pat_184_, v_t_185_, v_a_186_, v_a_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
return v_res_189_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0(lean_object* v_x_190_, lean_object* v_x_191_){
_start:
{
if (!lean_is_scalar(v_x_190_))
{
if (!lean_is_scalar(v_x_191_))
{
lean_object* v_val_195_; lean_object* v_val_196_; uint8_t v___x_197_; uint8_t v___x_198_; uint8_t v___x_199_; 
v_val_195_ = lean_ctor_get(v_x_190_, 0);
v_val_196_ = lean_ctor_get(v_x_191_, 0);
v___x_197_ = lean_unbox(v_val_195_);
v___x_198_ = lean_unbox(v_val_196_);
v___x_199_ = l_Lean_instBEqTraceResult_beq(v___x_197_, v___x_198_);
return v___x_199_;
}
else
{
uint8_t v___x_194_; 
v___x_194_ = 0;
return v___x_194_;
}
}
else
{
if (!lean_is_scalar(v_x_191_))
{
uint8_t v___x_193_; 
v___x_193_ = 0;
return v___x_193_;
}
else
{
uint8_t v___x_192_; 
v___x_192_ = 1;
return v___x_192_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0___boxed(lean_object* v_x_200_, lean_object* v_x_201_){
_start:
{
uint8_t v_res_202_; lean_object* v_r_203_; 
v_res_202_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0(v_x_200_, v_x_201_);
lean_dec(v_x_201_);
lean_dec(v_x_200_);
v_r_203_ = lean_box(v_res_202_);
return v_r_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_succeeded___redArg(lean_object* v_t_207_){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; uint8_t v___x_211_; uint8_t v_tag_212_; lean_object* v___x_213_; 
v___x_209_ = l_Lean_PostprocessTraces_TraceTree_result_x3f(v_t_207_);
v___x_210_ = ((lean_object*)(l_Lean_PostprocessTraces_succeeded___redArg___closed__0));
v___x_211_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0(v___x_209_, v___x_210_);
lean_dec(v___x_209_);
v_tag_212_ = 0;
v___x_213_ = lean_box(v___x_211_);
struct lean_results_1 _res = {v___x_213_, v_tag_212_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_succeeded___redArg___boxed(lean_object* v_t_214_, lean_object* v_a_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_succeeded___redArg(v_t_214_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec_ref(v_t_214_);
return v_res_216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_succeeded(lean_object* v_t_217_, lean_object* v_a_218_, lean_object* v_a_219_){
_start:
{
return l_Lean_PostprocessTraces_succeeded___redArg(v_t_217_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_succeeded___boxed(lean_object* v_t_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_succeeded(v_t_223_, v_a_224_, v_a_225_);
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
lean_dec(v_a_225_);
lean_dec_ref(v_a_224_);
lean_dec_ref(v_t_223_);
return v_res_227_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_failed___redArg(lean_object* v_t_231_){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; uint8_t v_tag_236_; lean_object* v___x_237_; 
v___x_233_ = l_Lean_PostprocessTraces_TraceTree_result_x3f(v_t_231_);
v___x_234_ = ((lean_object*)(l_Lean_PostprocessTraces_failed___redArg___closed__0));
v___x_235_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0(v___x_233_, v___x_234_);
lean_dec(v___x_233_);
v_tag_236_ = 0;
v___x_237_ = lean_box(v___x_235_);
struct lean_results_1 _res = {v___x_237_, v_tag_236_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_failed___redArg___boxed(lean_object* v_t_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_failed___redArg(v_t_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec_ref(v_t_238_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_failed(lean_object* v_t_241_, lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
return l_Lean_PostprocessTraces_failed___redArg(v_t_241_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_failed___boxed(lean_object* v_t_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
lean_object* v_res_251_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_failed(v_t_247_, v_a_248_, v_a_249_);
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
lean_dec(v_a_249_);
lean_dec_ref(v_a_248_);
lean_dec_ref(v_t_247_);
return v_res_251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_errored___redArg(lean_object* v_t_255_){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; uint8_t v_tag_260_; lean_object* v___x_261_; 
v___x_257_ = l_Lean_PostprocessTraces_TraceTree_result_x3f(v_t_255_);
v___x_258_ = ((lean_object*)(l_Lean_PostprocessTraces_errored___redArg___closed__0));
v___x_259_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0(v___x_257_, v___x_258_);
lean_dec(v___x_257_);
v_tag_260_ = 0;
v___x_261_ = lean_box(v___x_259_);
struct lean_results_1 _res = {v___x_261_, v_tag_260_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_errored___redArg___boxed(lean_object* v_t_262_, lean_object* v_a_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_errored___redArg(v_t_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec_ref(v_t_262_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_errored(lean_object* v_t_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
return l_Lean_PostprocessTraces_errored___redArg(v_t_265_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_errored___boxed(lean_object* v_t_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_errored(v_t_271_, v_a_272_, v_a_273_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
lean_dec_ref(v_t_271_);
return v_res_275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_unsuccessful___redArg(lean_object* v_t_276_){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_278_ = l_Lean_PostprocessTraces_TraceTree_result_x3f(v_t_276_);
v___x_279_ = ((lean_object*)(l_Lean_PostprocessTraces_failed___redArg___closed__0));
v___x_280_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0(v___x_278_, v___x_279_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; uint8_t v___x_282_; uint8_t v_tag_283_; lean_object* v___x_284_; 
v___x_281_ = ((lean_object*)(l_Lean_PostprocessTraces_errored___redArg___closed__0));
v___x_282_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_succeeded_spec__0(v___x_278_, v___x_281_);
lean_dec(v___x_278_);
v_tag_283_ = 0;
v___x_284_ = lean_box(v___x_282_);
struct lean_results_1 _res = {v___x_284_, v_tag_283_};
return _res;
}
else
{
uint8_t v_tag_285_; lean_object* v___x_286_; 
lean_dec(v___x_278_);
v_tag_285_ = 0;
v___x_286_ = lean_box(v___x_280_);
struct lean_results_1 _res = {v___x_286_, v_tag_285_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_unsuccessful___redArg___boxed(lean_object* v_t_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_unsuccessful___redArg(v_t_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec_ref(v_t_287_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_unsuccessful(lean_object* v_t_290_, lean_object* v_a_291_, lean_object* v_a_292_){
_start:
{
return l_Lean_PostprocessTraces_unsuccessful___redArg(v_t_290_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_unsuccessful___boxed(lean_object* v_t_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
lean_object* v_res_300_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_unsuccessful(v_t_296_, v_a_297_, v_a_298_);
v_res_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_300_, 0, _res.v0);
}
lean_dec(v_a_298_);
lean_dec_ref(v_a_297_);
lean_dec_ref(v_t_296_);
return v_res_300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_minTimeMs___redArg(double v_ms_301_, lean_object* v_t_302_){
_start:
{
double v___x_304_; double v___x_305_; double v___x_306_; uint8_t v___x_307_; uint8_t v_tag_308_; lean_object* v___x_309_; 
v___x_304_ = l_Lean_PostprocessTraces_TraceTree_elapsed(v_t_302_);
v___x_305_ = lean_float_of_bits(4652007308841189376ULL);
v___x_306_ = lean_float_mul(v___x_304_, v___x_305_);
v___x_307_ = lean_float_decLe(v_ms_301_, v___x_306_);
v_tag_308_ = 0;
v___x_309_ = lean_box(v___x_307_);
struct lean_results_1 _res = {v___x_309_, v_tag_308_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_minTimeMs___redArg___boxed(lean_object* v_ms_310_, lean_object* v_t_311_, lean_object* v_a_312_){
_start:
{
double v_ms_boxed_313_; lean_object* v_res_314_; 
v_ms_boxed_313_ = lean_unbox_float(v_ms_310_);
lean_dec_ref(v_ms_310_);
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_minTimeMs___redArg(v_ms_boxed_313_, v_t_311_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec_ref(v_t_311_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_minTimeMs(double v_ms_315_, lean_object* v_t_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
return l_Lean_PostprocessTraces_minTimeMs___redArg(v_ms_315_, v_t_316_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_minTimeMs___boxed(lean_object* v_ms_322_, lean_object* v_t_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_){
_start:
{
double v_ms_boxed_327_; lean_object* v_res_328_; 
v_ms_boxed_327_ = lean_unbox_float(v_ms_322_);
lean_dec_ref(v_ms_322_);
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_minTimeMs(v_ms_boxed_327_, v_t_323_, v_a_324_, v_a_325_);
v_res_328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_328_, 0, _res.v0);
}
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec_ref(v_t_323_);
return v_res_328_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_minSelfTimeMs___redArg(double v_ms_329_, lean_object* v_t_330_){
_start:
{
double v___x_332_; double v___x_333_; double v___x_334_; uint8_t v___x_335_; uint8_t v_tag_336_; lean_object* v___x_337_; 
v___x_332_ = l_Lean_PostprocessTraces_TraceTree_selfElapsed(v_t_330_);
v___x_333_ = lean_float_of_bits(4652007308841189376ULL);
v___x_334_ = lean_float_mul(v___x_332_, v___x_333_);
v___x_335_ = lean_float_decLe(v_ms_329_, v___x_334_);
v_tag_336_ = 0;
v___x_337_ = lean_box(v___x_335_);
struct lean_results_1 _res = {v___x_337_, v_tag_336_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_minSelfTimeMs___redArg___boxed(lean_object* v_ms_338_, lean_object* v_t_339_, lean_object* v_a_340_){
_start:
{
double v_ms_boxed_341_; lean_object* v_res_342_; 
v_ms_boxed_341_ = lean_unbox_float(v_ms_338_);
lean_dec_ref(v_ms_338_);
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_minSelfTimeMs___redArg(v_ms_boxed_341_, v_t_339_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec_ref(v_t_339_);
return v_res_342_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_minSelfTimeMs(double v_ms_343_, lean_object* v_t_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
return l_Lean_PostprocessTraces_minSelfTimeMs___redArg(v_ms_343_, v_t_344_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_minSelfTimeMs___boxed(lean_object* v_ms_350_, lean_object* v_t_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_){
_start:
{
double v_ms_boxed_355_; lean_object* v_res_356_; 
v_ms_boxed_355_ = lean_unbox_float(v_ms_350_);
lean_dec_ref(v_ms_350_);
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_minSelfTimeMs(v_ms_boxed_355_, v_t_351_, v_a_352_, v_a_353_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec(v_a_353_);
lean_dec_ref(v_a_352_);
lean_dec_ref(v_t_351_);
return v_res_356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0_spec__0(lean_object* v_p_357_, lean_object* v_as_358_, size_t v_i_359_, size_t v_stop_360_, lean_object* v_b_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v_a_366_; uint8_t v___x_371_; 
v___x_371_ = lean_usize_dec_eq(v_i_359_, v_stop_360_);
if (v___x_371_ == 0)
{
lean_object* v___x_372_; lean_object* v___y_373_; uint8_t v___y_374_; 
v___x_372_ = lean_array_uget_borrowed(v_as_358_, v_i_359_);
lean_inc(v___x_372_);
lean_inc_ref(v_p_357_);
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_TraceTree_filterSubtrees(v_p_357_, v___x_372_, v___y_362_, v___y_363_);
v___y_373_ = _res.v0;
v___y_374_ = _res.v1;
}
if (v___y_374_ == 0)
{
if (!lean_is_scalar(v___y_373_))
{
lean_object* v_val_375_; lean_object* v___x_376_; 
v_val_375_ = lean_ctor_get(v___y_373_, 0);
lean_inc(v_val_375_);
lean_dec_ref_known(v___y_373_, 1);
v___x_376_ = lean_array_push(v_b_361_, v_val_375_);
v_a_366_ = v___x_376_;
goto v___jp_365_;
}
else
{
v_a_366_ = v_b_361_;
goto v___jp_365_;
}
}
else
{
uint8_t v_tag_377_; 
lean_dec_ref(v_b_361_);
lean_dec_ref(v_p_357_);
v_tag_377_ = 1;
struct lean_results_1 _res = {v___y_373_, v_tag_377_};
return _res;
}
}
else
{
uint8_t v_tag_378_; 
lean_dec_ref(v_p_357_);
v_tag_378_ = 0;
struct lean_results_1 _res = {v_b_361_, v_tag_378_};
return _res;
}
v___jp_365_:
{
size_t v___x_367_; size_t v___x_368_; 
v___x_367_ = ((size_t)1ULL);
v___x_368_ = lean_usize_add(v_i_359_, v___x_367_);
v_i_359_ = v___x_368_;
v_b_361_ = v_a_366_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0_spec__0___boxed(lean_object* v_p_379_, lean_object* v_as_380_, lean_object* v_i_381_, lean_object* v_stop_382_, lean_object* v_b_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
size_t v_i_boxed_387_; size_t v_stop_boxed_388_; lean_object* v_res_389_; 
v_i_boxed_387_ = lean_unbox_usize(v_i_381_);
lean_dec(v_i_381_);
v_stop_boxed_388_ = lean_unbox_usize(v_stop_382_);
lean_dec(v_stop_382_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0_spec__0(v_p_379_, v_as_380_, v_i_boxed_387_, v_stop_boxed_388_, v_b_383_, v___y_384_, v___y_385_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec_ref(v_as_380_);
return v_res_389_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0(lean_object* v_p_392_, lean_object* v_as_393_, lean_object* v_start_394_, lean_object* v_stop_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
lean_object* v___x_399_; uint8_t v___x_400_; 
v___x_399_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0___closed__0));
v___x_400_ = lean_nat_dec_lt(v_start_394_, v_stop_395_);
if (v___x_400_ == 0)
{
uint8_t v_tag_401_; 
lean_dec_ref(v_p_392_);
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_399_, v_tag_401_};
return _res;
}
else
{
lean_object* v___x_402_; uint8_t v___x_403_; 
v___x_402_ = lean_array_get_size(v_as_393_);
v___x_403_ = lean_nat_dec_le(v_stop_395_, v___x_402_);
if (v___x_403_ == 0)
{
uint8_t v___x_404_; 
v___x_404_ = lean_nat_dec_lt(v_start_394_, v___x_402_);
if (v___x_404_ == 0)
{
uint8_t v_tag_405_; 
lean_dec_ref(v_p_392_);
v_tag_405_ = 0;
struct lean_results_1 _res = {v___x_399_, v_tag_405_};
return _res;
}
else
{
size_t v___x_406_; size_t v___x_407_; 
v___x_406_ = lean_usize_of_nat(v_start_394_);
v___x_407_ = lean_usize_of_nat(v___x_402_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0_spec__0(v_p_392_, v_as_393_, v___x_406_, v___x_407_, v___x_399_, v___y_396_, v___y_397_);
}
}
else
{
size_t v___x_410_; size_t v___x_411_; 
v___x_410_ = lean_usize_of_nat(v_start_394_);
v___x_411_ = lean_usize_of_nat(v_stop_395_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0_spec__0(v_p_392_, v_as_393_, v___x_410_, v___x_411_, v___x_399_, v___y_396_, v___y_397_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0___boxed(lean_object* v_p_414_, lean_object* v_as_415_, lean_object* v_start_416_, lean_object* v_stop_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_){
_start:
{
lean_object* v_res_421_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0(v_p_414_, v_as_415_, v_start_416_, v_stop_417_, v___y_418_, v___y_419_);
v_res_421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_421_, 0, _res.v0);
}
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v_stop_417_);
lean_dec(v_start_416_);
lean_dec_ref(v_as_415_);
return v_res_421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_filterSubtrees(lean_object* v_p_422_, lean_object* v_roots_423_, lean_object* v_a_424_, lean_object* v_a_425_){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_unsigned_to_nat(0u);
v___x_428_ = lean_array_get_size(v_roots_423_);
return l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0(v_p_422_, v_roots_423_, v___x_427_, v___x_428_, v_a_424_, v_a_425_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_filterSubtrees___boxed(lean_object* v_p_431_, lean_object* v_roots_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_filterSubtrees(v_p_431_, v_roots_432_, v_a_433_, v_a_434_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
lean_dec_ref(v_roots_432_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PostprocessTraces_hoist_spec__0(lean_object* v_p_437_, lean_object* v_as_438_, size_t v_i_439_, size_t v_stop_440_, lean_object* v_b_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
uint8_t v___x_445_; 
v___x_445_ = lean_usize_dec_eq(v_i_439_, v_stop_440_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___y_447_; uint8_t v___y_448_; 
v___x_446_ = lean_array_uget_borrowed(v_as_438_, v_i_439_);
lean_inc(v___x_446_);
lean_inc_ref(v_p_437_);
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_TraceTree_collectSubtrees(v_p_437_, v___x_446_, v_b_441_, v___y_442_, v___y_443_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
if (v___y_448_ == 0)
{
size_t v___x_449_; size_t v___x_450_; 
v___x_449_ = ((size_t)1ULL);
v___x_450_ = lean_usize_add(v_i_439_, v___x_449_);
v_i_439_ = v___x_450_;
v_b_441_ = v___y_447_;
goto _start;
}
else
{
lean_dec_ref(v_p_437_);
struct lean_results_1 _res = {v___y_447_, v___y_448_};
return _res;
}
}
else
{
uint8_t v_tag_453_; 
lean_dec_ref(v_p_437_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v_b_441_, v_tag_453_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PostprocessTraces_hoist_spec__0___boxed(lean_object* v_p_454_, lean_object* v_as_455_, lean_object* v_i_456_, lean_object* v_stop_457_, lean_object* v_b_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_){
_start:
{
size_t v_i_boxed_462_; size_t v_stop_boxed_463_; lean_object* v_res_464_; 
v_i_boxed_462_ = lean_unbox_usize(v_i_456_);
lean_dec(v_i_456_);
v_stop_boxed_463_ = lean_unbox_usize(v_stop_457_);
lean_dec(v_stop_457_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PostprocessTraces_hoist_spec__0(v_p_454_, v_as_455_, v_i_boxed_462_, v_stop_boxed_463_, v_b_458_, v___y_459_, v___y_460_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
lean_dec(v___y_460_);
lean_dec_ref(v___y_459_);
lean_dec_ref(v_as_455_);
return v_res_464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_hoist(lean_object* v_p_465_, lean_object* v_roots_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_470_ = lean_unsigned_to_nat(0u);
v___x_471_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_PostprocessTraces_filterSubtrees_spec__0___closed__0));
v___x_472_ = lean_array_get_size(v_roots_466_);
v___x_473_ = lean_nat_dec_lt(v___x_470_, v___x_472_);
if (v___x_473_ == 0)
{
uint8_t v_tag_474_; 
lean_dec_ref(v_p_465_);
v_tag_474_ = 0;
struct lean_results_1 _res = {v___x_471_, v_tag_474_};
return _res;
}
else
{
size_t v___x_475_; size_t v___x_476_; 
v___x_475_ = ((size_t)0ULL);
v___x_476_ = lean_usize_of_nat(v___x_472_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PostprocessTraces_hoist_spec__0(v_p_465_, v_roots_466_, v___x_475_, v___x_476_, v___x_471_, v_a_467_, v_a_468_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_hoist___boxed(lean_object* v_p_479_, lean_object* v_roots_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_){
_start:
{
lean_object* v_res_484_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_hoist(v_p_479_, v_roots_480_, v_a_481_, v_a_482_);
v_res_484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_484_, 0, _res.v0);
}
lean_dec(v_a_482_);
lean_dec_ref(v_a_481_);
lean_dec_ref(v_roots_480_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go___lam__0(uint8_t v_a_485_, lean_object* v_x_486_){
_start:
{
lean_object* v_cls_487_; lean_object* v_result_x3f_488_; double v_startTime_489_; double v_stopTime_490_; lean_object* v_tag_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_498_; 
v_cls_487_ = lean_ctor_get(v_x_486_, 0);
v_result_x3f_488_ = lean_ctor_get(v_x_486_, 1);
v_startTime_489_ = lean_ctor_get_float(v_x_486_, sizeof(void*)*3);
v_stopTime_490_ = lean_ctor_get_float(v_x_486_, sizeof(void*)*3 + 8);
v_tag_491_ = lean_ctor_get(v_x_486_, 2);
v_isSharedCheck_498_ = !lean_is_exclusive(v_x_486_);
if (v_isSharedCheck_498_ == 0)
{
v___x_493_ = v_x_486_;
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_tag_491_);
lean_inc(v_result_x3f_488_);
lean_inc(v_cls_487_);
lean_dec(v_x_486_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_496_; 
if (v_isShared_494_ == 0)
{
v___x_496_ = v___x_493_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_cls_487_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_result_x3f_488_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_tag_491_);
lean_ctor_set_float(v_reuseFailAlloc_497_, sizeof(void*)*3, v_startTime_489_);
lean_ctor_set_float(v_reuseFailAlloc_497_, sizeof(void*)*3 + 8, v_stopTime_490_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
lean_ctor_set_uint8(v___x_496_, sizeof(void*)*3 + 16, v_a_485_);
return v___x_496_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go___lam__0___boxed(lean_object* v_a_499_, lean_object* v_x_500_){
_start:
{
uint8_t v_a_572__boxed_501_; lean_object* v_res_502_; 
v_a_572__boxed_501_ = lean_unbox(v_a_499_);
v_res_502_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go___lam__0(v_a_572__boxed_501_, v_x_500_);
return v_res_502_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__2(lean_object* v_as_503_, size_t v_i_504_, size_t v_stop_505_){
_start:
{
uint8_t v___x_506_; 
v___x_506_ = lean_usize_dec_eq(v_i_504_, v_stop_505_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; lean_object* v_snd_508_; uint8_t v___x_509_; 
v___x_507_ = lean_array_uget_borrowed(v_as_503_, v_i_504_);
v_snd_508_ = lean_ctor_get(v___x_507_, 1);
v___x_509_ = lean_unbox(v_snd_508_);
if (v___x_509_ == 0)
{
size_t v___x_510_; size_t v___x_511_; 
v___x_510_ = ((size_t)1ULL);
v___x_511_ = lean_usize_add(v_i_504_, v___x_510_);
v_i_504_ = v___x_511_;
goto _start;
}
else
{
uint8_t v___x_513_; 
v___x_513_ = 1;
return v___x_513_;
}
}
else
{
uint8_t v___x_514_; 
v___x_514_ = 0;
return v___x_514_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__2___boxed(lean_object* v_as_515_, lean_object* v_i_516_, lean_object* v_stop_517_){
_start:
{
size_t v_i_boxed_518_; size_t v_stop_boxed_519_; uint8_t v_res_520_; lean_object* v_r_521_; 
v_i_boxed_518_ = lean_unbox_usize(v_i_516_);
lean_dec(v_i_516_);
v_stop_boxed_519_ = lean_unbox_usize(v_stop_517_);
lean_dec(v_stop_517_);
v_res_520_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__2(v_as_515_, v_i_boxed_518_, v_stop_boxed_519_);
lean_dec_ref(v_as_515_);
v_r_521_ = lean_box(v_res_520_);
return v_r_521_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__1(size_t v_sz_522_, size_t v_i_523_, lean_object* v_bs_524_){
_start:
{
uint8_t v___x_525_; 
v___x_525_ = lean_usize_dec_lt(v_i_523_, v_sz_522_);
if (v___x_525_ == 0)
{
return v_bs_524_;
}
else
{
lean_object* v_v_526_; lean_object* v_fst_527_; lean_object* v___x_528_; lean_object* v_bs_x27_529_; size_t v___x_530_; size_t v___x_531_; lean_object* v___x_532_; 
v_v_526_ = lean_array_uget_borrowed(v_bs_524_, v_i_523_);
v_fst_527_ = lean_ctor_get(v_v_526_, 0);
lean_inc(v_fst_527_);
v___x_528_ = lean_unsigned_to_nat(0u);
v_bs_x27_529_ = lean_array_uset(v_bs_524_, v_i_523_, v___x_528_);
v___x_530_ = ((size_t)1ULL);
v___x_531_ = lean_usize_add(v_i_523_, v___x_530_);
v___x_532_ = lean_array_uset(v_bs_x27_529_, v_i_523_, v_fst_527_);
v_i_523_ = v___x_531_;
v_bs_524_ = v___x_532_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__1___boxed(lean_object* v_sz_534_, lean_object* v_i_535_, lean_object* v_bs_536_){
_start:
{
size_t v_sz_boxed_537_; size_t v_i_boxed_538_; lean_object* v_res_539_; 
v_sz_boxed_537_ = lean_unbox_usize(v_sz_534_);
lean_dec(v_sz_534_);
v_i_boxed_538_ = lean_unbox_usize(v_i_535_);
lean_dec(v_i_535_);
v_res_539_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__1(v_sz_boxed_537_, v_i_boxed_538_, v_bs_536_);
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go(lean_object* v_p_540_, lean_object* v_t_541_, lean_object* v_a_542_, lean_object* v_a_543_){
_start:
{
lean_object* v___x_545_; 
lean_inc_ref(v_p_540_);
lean_inc(v_a_543_);
lean_inc_ref(v_a_542_);
lean_inc_ref(v_t_541_);
v___x_545_ = lean_apply_4(v_p_540_, v_t_541_, v_a_542_, v_a_543_, lean_box(0));
if (lean_ptr_tag(v___x_545_) == 0)
{
lean_object* v_a_546_; uint8_t v___x_547_; 
v_a_546_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_a_546_);
lean_dec_ref_known(v___x_545_, 1);
v___x_547_ = lean_unbox(v_a_546_);
if (v___x_547_ == 0)
{
lean_object* v___f_548_; lean_object* v___x_549_; size_t v_sz_550_; size_t v___x_551_; lean_object* v___y_552_; uint8_t v___y_553_; 
v___f_548_ = lean_alloc_closure((void*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go___lam__0___boxed), 2, 1);
lean_closure_set(v___f_548_, 0, v_a_546_);
v___x_549_ = l_Lean_PostprocessTraces_TraceTree_children(v_t_541_);
v_sz_550_ = lean_array_size(v___x_549_);
v___x_551_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__0(v_p_540_, v_sz_550_, v___x_551_, v___x_549_, v_a_542_, v_a_543_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
uint8_t v___y_555_; lean_object* v___y_556_; uint8_t v___y_561_; lean_object* v___x_566_; lean_object* v___x_567_; uint8_t v___x_568_; 
v___x_566_ = lean_unsigned_to_nat(0u);
v___x_567_ = lean_array_get_size(v___y_552_);
v___x_568_ = lean_nat_dec_lt(v___x_566_, v___x_567_);
if (v___x_568_ == 0)
{
v___y_561_ = v___x_568_;
goto v___jp_560_;
}
else
{
if (v___x_568_ == 0)
{
v___y_561_ = v___x_568_;
goto v___jp_560_;
}
else
{
size_t v___x_569_; uint8_t v___x_570_; 
v___x_569_ = lean_usize_of_nat(v___x_567_);
v___x_570_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__2(v___y_552_, v___x_551_, v___x_569_);
v___y_561_ = v___x_570_;
goto v___jp_560_;
}
}
v___jp_554_:
{
lean_object* v___x_557_; lean_object* v___x_558_; uint8_t v_tag_559_; 
v___x_557_ = lean_box(v___y_555_);
v___x_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_558_, 0, v___y_556_);
lean_ctor_set(v___x_558_, 1, v___x_557_);
v_tag_559_ = 0;
struct lean_results_1 _res = {v___x_558_, v_tag_559_};
return _res;
}
v___jp_560_:
{
size_t v_sz_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
v_sz_562_ = lean_array_size(v___y_552_);
v___x_563_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__1(v_sz_562_, v___x_551_, v___y_552_);
v___x_564_ = l_Lean_PostprocessTraces_TraceTree_withChildren(v_t_541_, v___x_563_);
if (v___y_561_ == 0)
{
lean_dec_ref(v___f_548_);
v___y_555_ = v___y_561_;
v___y_556_ = v___x_564_;
goto v___jp_554_;
}
else
{
lean_object* v___x_565_; 
v___x_565_ = l_Lean_PostprocessTraces_TraceTree_modifyData(v___x_564_, v___f_548_);
v___y_555_ = v___y_561_;
v___y_556_ = v___x_565_;
goto v___jp_554_;
}
}
}
else
{
uint8_t v_tag_571_; 
lean_dec_ref(v___f_548_);
lean_dec_ref(v_t_541_);
v_tag_571_ = 1;
struct lean_results_1 _res = {v___y_552_, v_tag_571_};
return _res;
}
}
else
{
lean_object* v___x_572_; uint8_t v_tag_573_; 
lean_dec_ref(v_p_540_);
v___x_572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_572_, 0, v_t_541_);
lean_ctor_set(v___x_572_, 1, v_a_546_);
v_tag_573_ = 0;
struct lean_results_1 _res = {v___x_572_, v_tag_573_};
return _res;
}
}
else
{
lean_object* v_a_574_; uint8_t v_tag_575_; 
lean_dec_ref(v_t_541_);
lean_dec_ref(v_p_540_);
v_a_574_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_a_574_);
lean_dec_ref_known(v___x_545_, 1);
v_tag_575_ = 1;
struct lean_results_1 _res = {v_a_574_, v_tag_575_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__0(lean_object* v_p_576_, size_t v_sz_577_, size_t v_i_578_, lean_object* v_bs_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
uint8_t v___x_583_; 
v___x_583_ = lean_usize_dec_lt(v_i_578_, v_sz_577_);
if (v___x_583_ == 0)
{
uint8_t v_tag_584_; 
lean_dec_ref(v_p_576_);
v_tag_584_ = 0;
struct lean_results_1 _res = {v_bs_579_, v_tag_584_};
return _res;
}
else
{
lean_object* v_v_585_; lean_object* v___x_586_; lean_object* v_bs_x27_587_; lean_object* v___y_588_; uint8_t v___y_589_; 
v_v_585_ = lean_array_uget(v_bs_579_, v_i_578_);
v___x_586_ = lean_unsigned_to_nat(0u);
v_bs_x27_587_ = lean_array_uset(v_bs_579_, v_i_578_, v___x_586_);
lean_inc_ref(v_p_576_);
{
struct lean_results_1 _res = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go(v_p_576_, v_v_585_, v___y_580_, v___y_581_);
v___y_588_ = _res.v0;
v___y_589_ = _res.v1;
}
if (v___y_589_ == 0)
{
size_t v___x_590_; size_t v___x_591_; lean_object* v___x_592_; 
v___x_590_ = ((size_t)1ULL);
v___x_591_ = lean_usize_add(v_i_578_, v___x_590_);
v___x_592_ = lean_array_uset(v_bs_x27_587_, v_i_578_, v___y_588_);
v_i_578_ = v___x_591_;
v_bs_579_ = v___x_592_;
goto _start;
}
else
{
uint8_t v_tag_595_; 
lean_dec_ref(v_bs_x27_587_);
lean_dec_ref(v_p_576_);
v_tag_595_ = 1;
struct lean_results_1 _res = {v___y_588_, v_tag_595_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__0___boxed(lean_object* v_p_596_, lean_object* v_sz_597_, lean_object* v_i_598_, lean_object* v_bs_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
size_t v_sz_boxed_603_; size_t v_i_boxed_604_; lean_object* v_res_605_; 
v_sz_boxed_603_ = lean_unbox_usize(v_sz_597_);
lean_dec(v_sz_597_);
v_i_boxed_604_ = lean_unbox_usize(v_i_598_);
lean_dec(v_i_598_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go_spec__0(v_p_596_, v_sz_boxed_603_, v_i_boxed_604_, v_bs_599_, v___y_600_, v___y_601_);
v_res_605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_605_, 0, _res.v0);
}
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go___boxed(lean_object* v_p_606_, lean_object* v_t_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_){
_start:
{
lean_object* v_res_611_; 
{
struct lean_results_1 _res = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go(v_p_606_, v_t_607_, v_a_608_, v_a_609_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
lean_dec(v_a_609_);
lean_dec_ref(v_a_608_);
return v_res_611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_exposeSubtrees_spec__0(lean_object* v_p_612_, size_t v_sz_613_, size_t v_i_614_, lean_object* v_bs_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
uint8_t v___x_619_; 
v___x_619_ = lean_usize_dec_lt(v_i_614_, v_sz_613_);
if (v___x_619_ == 0)
{
uint8_t v_tag_620_; 
lean_dec_ref(v_p_612_);
v_tag_620_ = 0;
struct lean_results_1 _res = {v_bs_615_, v_tag_620_};
return _res;
}
else
{
lean_object* v_v_621_; lean_object* v___x_622_; lean_object* v_bs_x27_623_; lean_object* v___y_624_; uint8_t v___y_625_; 
v_v_621_ = lean_array_uget(v_bs_615_, v_i_614_);
v___x_622_ = lean_unsigned_to_nat(0u);
v_bs_x27_623_ = lean_array_uset(v_bs_615_, v_i_614_, v___x_622_);
lean_inc_ref(v_p_612_);
{
struct lean_results_1 _res = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_exposeSubtrees_go(v_p_612_, v_v_621_, v___y_616_, v___y_617_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
if (v___y_625_ == 0)
{
lean_object* v_fst_626_; size_t v___x_627_; size_t v___x_628_; lean_object* v___x_629_; 
v_fst_626_ = lean_ctor_get(v___y_624_, 0);
lean_inc(v_fst_626_);
lean_dec(v___y_624_);
v___x_627_ = ((size_t)1ULL);
v___x_628_ = lean_usize_add(v_i_614_, v___x_627_);
v___x_629_ = lean_array_uset(v_bs_x27_623_, v_i_614_, v_fst_626_);
v_i_614_ = v___x_628_;
v_bs_615_ = v___x_629_;
goto _start;
}
else
{
uint8_t v_tag_632_; 
lean_dec_ref(v_bs_x27_623_);
lean_dec_ref(v_p_612_);
v_tag_632_ = 1;
struct lean_results_1 _res = {v___y_624_, v_tag_632_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_exposeSubtrees_spec__0___boxed(lean_object* v_p_633_, lean_object* v_sz_634_, lean_object* v_i_635_, lean_object* v_bs_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
size_t v_sz_boxed_640_; size_t v_i_boxed_641_; lean_object* v_res_642_; 
v_sz_boxed_640_ = lean_unbox_usize(v_sz_634_);
lean_dec(v_sz_634_);
v_i_boxed_641_ = lean_unbox_usize(v_i_635_);
lean_dec(v_i_635_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_exposeSubtrees_spec__0(v_p_633_, v_sz_boxed_640_, v_i_boxed_641_, v_bs_636_, v___y_637_, v___y_638_);
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
return v_res_642_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_exposeSubtrees(lean_object* v_p_643_, lean_object* v_roots_644_, lean_object* v_a_645_, lean_object* v_a_646_){
_start:
{
size_t v_sz_648_; size_t v___x_649_; 
v_sz_648_ = lean_array_size(v_roots_644_);
v___x_649_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_exposeSubtrees_spec__0(v_p_643_, v_sz_648_, v___x_649_, v_roots_644_, v_a_645_, v_a_646_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_exposeSubtrees___boxed(lean_object* v_p_652_, lean_object* v_roots_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_exposeSubtrees(v_p_652_, v_roots_653_, v_a_654_, v_a_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__2(lean_object* v_as_658_, size_t v_i_659_, size_t v_stop_660_, lean_object* v_b_661_){
_start:
{
uint8_t v___x_662_; 
v___x_662_ = lean_usize_dec_eq(v_i_659_, v_stop_660_);
if (v___x_662_ == 0)
{
lean_object* v___x_663_; lean_object* v_snd_664_; lean_object* v___x_665_; size_t v___x_666_; size_t v___x_667_; 
v___x_663_ = lean_array_uget_borrowed(v_as_658_, v_i_659_);
v_snd_664_ = lean_ctor_get(v___x_663_, 1);
v___x_665_ = lean_nat_add(v_b_661_, v_snd_664_);
lean_dec(v_b_661_);
v___x_666_ = ((size_t)1ULL);
v___x_667_ = lean_usize_add(v_i_659_, v___x_666_);
v_i_659_ = v___x_667_;
v_b_661_ = v___x_665_;
goto _start;
}
else
{
return v_b_661_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__2___boxed(lean_object* v_as_669_, lean_object* v_i_670_, lean_object* v_stop_671_, lean_object* v_b_672_){
_start:
{
size_t v_i_boxed_673_; size_t v_stop_boxed_674_; lean_object* v_res_675_; 
v_i_boxed_673_ = lean_unbox_usize(v_i_670_);
lean_dec(v_i_670_);
v_stop_boxed_674_ = lean_unbox_usize(v_stop_671_);
lean_dec(v_stop_671_);
v_res_675_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__2(v_as_669_, v_i_boxed_673_, v_stop_boxed_674_, v_b_672_);
lean_dec_ref(v_as_669_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__1(size_t v_sz_676_, size_t v_i_677_, lean_object* v_bs_678_){
_start:
{
uint8_t v___x_679_; 
v___x_679_ = lean_usize_dec_lt(v_i_677_, v_sz_676_);
if (v___x_679_ == 0)
{
return v_bs_678_;
}
else
{
lean_object* v_v_680_; lean_object* v_fst_681_; lean_object* v___x_682_; lean_object* v_bs_x27_683_; size_t v___x_684_; size_t v___x_685_; lean_object* v___x_686_; 
v_v_680_ = lean_array_uget_borrowed(v_bs_678_, v_i_677_);
v_fst_681_ = lean_ctor_get(v_v_680_, 0);
lean_inc(v_fst_681_);
v___x_682_ = lean_unsigned_to_nat(0u);
v_bs_x27_683_ = lean_array_uset(v_bs_678_, v_i_677_, v___x_682_);
v___x_684_ = ((size_t)1ULL);
v___x_685_ = lean_usize_add(v_i_677_, v___x_684_);
v___x_686_ = lean_array_uset(v_bs_x27_683_, v_i_677_, v_fst_681_);
v_i_677_ = v___x_685_;
v_bs_678_ = v___x_686_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__1___boxed(lean_object* v_sz_688_, lean_object* v_i_689_, lean_object* v_bs_690_){
_start:
{
size_t v_sz_boxed_691_; size_t v_i_boxed_692_; lean_object* v_res_693_; 
v_sz_boxed_691_ = lean_unbox_usize(v_sz_688_);
lean_dec(v_sz_688_);
v_i_boxed_692_ = lean_unbox_usize(v_i_689_);
lean_dec(v_i_689_);
v_res_693_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__1(v_sz_boxed_691_, v_i_boxed_692_, v_bs_690_);
return v_res_693_;
}
}
static lean_object* _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__1(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_695_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__0));
v___x_696_ = l_Lean_stringToMessageData(v___x_695_);
return v___x_696_;
}
}
static lean_object* _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__3(void){
_start:
{
lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_698_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__2));
v___x_699_ = l_Lean_stringToMessageData(v___x_698_);
return v___x_699_;
}
}
static lean_object* _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5(void){
_start:
{
lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_701_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__4));
v___x_702_ = l_Lean_stringToMessageData(v___x_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go(lean_object* v_a_705_){
_start:
{
if (lean_ptr_tag(v_a_705_) == 0)
{
lean_object* v_data_706_; lean_object* v_msg_707_; lean_object* v_children_708_; lean_object* v_wrap_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_748_; 
v_data_706_ = lean_ctor_get(v_a_705_, 0);
v_msg_707_ = lean_ctor_get(v_a_705_, 1);
v_children_708_ = lean_ctor_get(v_a_705_, 2);
v_wrap_709_ = lean_ctor_get(v_a_705_, 3);
v_isSharedCheck_748_ = !lean_is_exclusive(v_a_705_);
if (v_isSharedCheck_748_ == 0)
{
v___x_711_ = v_a_705_;
v_isShared_712_ = v_isSharedCheck_748_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_wrap_709_);
lean_inc(v_children_708_);
lean_inc(v_msg_707_);
lean_inc(v_data_706_);
lean_dec(v_a_705_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_748_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
size_t v_sz_713_; size_t v___x_714_; lean_object* v_results_715_; lean_object* v___y_717_; lean_object* v___y_718_; lean_object* v___x_737_; lean_object* v___y_739_; lean_object* v___x_743_; lean_object* v___x_744_; uint8_t v___x_745_; 
v_sz_713_ = lean_array_size(v_children_708_);
v___x_714_ = ((size_t)0ULL);
v_results_715_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__0(v_sz_713_, v___x_714_, v_children_708_);
v___x_737_ = lean_unsigned_to_nat(1u);
v___x_743_ = lean_unsigned_to_nat(0u);
v___x_744_ = lean_array_get_size(v_results_715_);
v___x_745_ = lean_nat_dec_lt(v___x_743_, v___x_744_);
if (v___x_745_ == 0)
{
v___y_739_ = v___x_737_;
goto v___jp_738_;
}
else
{
size_t v___x_746_; lean_object* v___x_747_; 
v___x_746_ = lean_usize_of_nat(v___x_744_);
v___x_747_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__2(v_results_715_, v___x_714_, v___x_746_, v___x_737_);
v___y_739_ = v___x_747_;
goto v___jp_738_;
}
v___jp_716_:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; size_t v_sz_731_; lean_object* v___x_732_; lean_object* v___x_734_; 
v___x_719_ = lean_obj_once(&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__1, &l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__1_once, _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__1);
v___x_720_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_720_, 0, v_msg_707_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
v___x_721_ = l_Nat_reprFast(v___y_717_);
v___x_722_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
v___x_723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
v___x_724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_720_);
lean_ctor_set(v___x_724_, 1, v___x_723_);
v___x_725_ = lean_obj_once(&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__3, &l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__3_once, _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__3);
v___x_726_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_724_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
lean_inc_ref(v___y_718_);
v___x_727_ = l_Lean_stringToMessageData(v___y_718_);
v___x_728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_726_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
v___x_729_ = lean_obj_once(&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5, &l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5_once, _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5);
v___x_730_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_728_);
lean_ctor_set(v___x_730_, 1, v___x_729_);
v_sz_731_ = lean_array_size(v_results_715_);
v___x_732_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__1(v_sz_731_, v___x_714_, v_results_715_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 2, v___x_732_);
lean_ctor_set(v___x_711_, 1, v___x_730_);
v___x_734_ = v___x_711_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_data_706_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v___x_730_);
lean_ctor_set(v_reuseFailAlloc_736_, 2, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_736_, 3, v_wrap_709_);
v___x_734_ = v_reuseFailAlloc_736_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_735_; 
v___x_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
lean_ctor_set(v___x_735_, 1, v___y_717_);
return v___x_735_;
}
}
v___jp_738_:
{
uint8_t v___x_740_; 
v___x_740_ = lean_nat_dec_eq(v___y_739_, v___x_737_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; 
v___x_741_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__6));
v___y_717_ = v___y_739_;
v___y_718_ = v___x_741_;
goto v___jp_716_;
}
else
{
lean_object* v___x_742_; 
v___x_742_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__7));
v___y_717_ = v___y_739_;
v___y_718_ = v___x_742_;
goto v___jp_716_;
}
}
}
}
else
{
lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_749_ = lean_unsigned_to_nat(1u);
v___x_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_750_, 0, v_a_705_);
lean_ctor_set(v___x_750_, 1, v___x_749_);
return v___x_750_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__0(size_t v_sz_751_, size_t v_i_752_, lean_object* v_bs_753_){
_start:
{
uint8_t v___x_754_; 
v___x_754_ = lean_usize_dec_lt(v_i_752_, v_sz_751_);
if (v___x_754_ == 0)
{
return v_bs_753_;
}
else
{
lean_object* v_v_755_; lean_object* v___x_756_; lean_object* v_bs_x27_757_; lean_object* v___x_758_; size_t v___x_759_; size_t v___x_760_; lean_object* v___x_761_; 
v_v_755_ = lean_array_uget(v_bs_753_, v_i_752_);
v___x_756_ = lean_unsigned_to_nat(0u);
v_bs_x27_757_ = lean_array_uset(v_bs_753_, v_i_752_, v___x_756_);
v___x_758_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go(v_v_755_);
v___x_759_ = ((size_t)1ULL);
v___x_760_ = lean_usize_add(v_i_752_, v___x_759_);
v___x_761_ = lean_array_uset(v_bs_x27_757_, v_i_752_, v___x_758_);
v_i_752_ = v___x_760_;
v_bs_753_ = v___x_761_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__0___boxed(lean_object* v_sz_763_, lean_object* v_i_764_, lean_object* v_bs_765_){
_start:
{
size_t v_sz_boxed_766_; size_t v_i_boxed_767_; lean_object* v_res_768_; 
v_sz_boxed_766_ = lean_unbox_usize(v_sz_763_);
lean_dec(v_sz_763_);
v_i_boxed_767_ = lean_unbox_usize(v_i_764_);
lean_dec(v_i_764_);
v_res_768_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go_spec__0(v_sz_boxed_766_, v_i_boxed_767_, v_bs_765_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_countNodes_spec__0(size_t v_sz_769_, size_t v_i_770_, lean_object* v_bs_771_){
_start:
{
uint8_t v___x_772_; 
v___x_772_ = lean_usize_dec_lt(v_i_770_, v_sz_769_);
if (v___x_772_ == 0)
{
return v_bs_771_;
}
else
{
lean_object* v_v_773_; lean_object* v___x_774_; lean_object* v_fst_775_; lean_object* v___x_776_; lean_object* v_bs_x27_777_; size_t v___x_778_; size_t v___x_779_; lean_object* v___x_780_; 
v_v_773_ = lean_array_uget_borrowed(v_bs_771_, v_i_770_);
lean_inc(v_v_773_);
v___x_774_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go(v_v_773_);
v_fst_775_ = lean_ctor_get(v___x_774_, 0);
lean_inc(v_fst_775_);
lean_dec_ref(v___x_774_);
v___x_776_ = lean_unsigned_to_nat(0u);
v_bs_x27_777_ = lean_array_uset(v_bs_771_, v_i_770_, v___x_776_);
v___x_778_ = ((size_t)1ULL);
v___x_779_ = lean_usize_add(v_i_770_, v___x_778_);
v___x_780_ = lean_array_uset(v_bs_x27_777_, v_i_770_, v_fst_775_);
v_i_770_ = v___x_779_;
v_bs_771_ = v___x_780_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_countNodes_spec__0___boxed(lean_object* v_sz_782_, lean_object* v_i_783_, lean_object* v_bs_784_){
_start:
{
size_t v_sz_boxed_785_; size_t v_i_boxed_786_; lean_object* v_res_787_; 
v_sz_boxed_785_ = lean_unbox_usize(v_sz_782_);
lean_dec(v_sz_782_);
v_i_boxed_786_ = lean_unbox_usize(v_i_783_);
lean_dec(v_i_783_);
v_res_787_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_countNodes_spec__0(v_sz_boxed_785_, v_i_boxed_786_, v_bs_784_);
return v_res_787_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_countNodes___redArg(lean_object* v_roots_788_){
_start:
{
size_t v_sz_790_; size_t v___x_791_; lean_object* v___x_792_; uint8_t v_tag_793_; 
v_sz_790_ = lean_array_size(v_roots_788_);
v___x_791_ = ((size_t)0ULL);
v___x_792_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PostprocessTraces_countNodes_spec__0(v_sz_790_, v___x_791_, v_roots_788_);
v_tag_793_ = 0;
struct lean_results_1 _res = {v___x_792_, v_tag_793_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_countNodes___redArg___boxed(lean_object* v_roots_794_, lean_object* v_a_795_){
_start:
{
lean_object* v_res_796_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_countNodes___redArg(v_roots_794_);
v_res_796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_796_, 0, _res.v0);
}
return v_res_796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_countNodes(lean_object* v_roots_797_, lean_object* v_a_798_, lean_object* v_a_799_){
_start:
{
return l_Lean_PostprocessTraces_countNodes___redArg(v_roots_797_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_countNodes___boxed(lean_object* v_roots_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
lean_object* v_res_807_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_countNodes(v_roots_803_, v_a_804_, v_a_805_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs(double v_ms_810_){
_start:
{
lean_object* v___x_811_; double v___x_812_; double v___x_813_; double v___x_814_; uint64_t v___x_815_; lean_object* v_tenths_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_811_ = lean_unsigned_to_nat(10u);
v___x_812_ = lean_float_of_bits(4621819117588971520ULL);
v___x_813_ = lean_float_mul(v_ms_810_, v___x_812_);
v___x_814_ = round(v___x_813_);
v___x_815_ = lean_float_to_uint64(v___x_814_);
v_tenths_816_ = lean_uint64_to_nat(v___x_815_);
v___x_817_ = lean_nat_div(v_tenths_816_, v___x_811_);
v___x_818_ = l_Nat_reprFast(v___x_817_);
lean_dec(v___x_817_);
v___x_819_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___closed__0));
v___x_820_ = lean_string_append(v___x_818_, v___x_819_);
v___x_821_ = lean_nat_mod(v_tenths_816_, v___x_811_);
lean_dec(v_tenths_816_);
v___x_822_ = l_Nat_reprFast(v___x_821_);
lean_dec(v___x_821_);
v___x_823_ = lean_string_append(v___x_820_, v___x_822_);
lean_dec_ref(v___x_822_);
v___x_824_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___closed__1));
v___x_825_ = lean_string_append(v___x_823_, v___x_824_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs___boxed(lean_object* v_ms_826_){
_start:
{
double v_ms_boxed_827_; lean_object* v_res_828_; 
v_ms_boxed_827_ = lean_unbox_float(v_ms_826_);
lean_dec_ref(v_ms_826_);
v_res_828_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs(v_ms_boxed_827_);
return v_res_828_;
}
}
static lean_object* _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__1(void){
_start:
{
lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_830_ = ((lean_object*)(l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__0));
v___x_831_ = l_Lean_stringToMessageData(v___x_830_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go(lean_object* v_a_832_){
_start:
{
if (lean_ptr_tag(v_a_832_) == 0)
{
lean_object* v_data_833_; lean_object* v_msg_834_; lean_object* v_children_835_; lean_object* v_wrap_836_; lean_object* v___y_838_; double v_startTime_843_; double v___x_844_; uint8_t v___x_845_; 
v_data_833_ = lean_ctor_get(v_a_832_, 0);
lean_inc_ref(v_data_833_);
v_msg_834_ = lean_ctor_get(v_a_832_, 1);
v_children_835_ = lean_ctor_get(v_a_832_, 2);
lean_inc_ref(v_children_835_);
v_wrap_836_ = lean_ctor_get(v_a_832_, 3);
lean_inc_ref(v_wrap_836_);
v_startTime_843_ = lean_ctor_get_float(v_data_833_, sizeof(void*)*3);
v___x_844_ = lean_float_of_bits(0ULL);
v___x_845_ = lean_float_beq(v_startTime_843_, v___x_844_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; lean_object* v___x_847_; double v___x_848_; double v___x_849_; double v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_846_ = lean_obj_once(&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__1, &l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__1_once, _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go___closed__1);
lean_inc_ref(v_msg_834_);
v___x_847_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_847_, 0, v_msg_834_);
lean_ctor_set(v___x_847_, 1, v___x_846_);
v___x_848_ = l_Lean_PostprocessTraces_TraceTree_selfElapsed(v_a_832_);
lean_dec_ref_known(v_a_832_, 4);
v___x_849_ = lean_float_of_bits(4652007308841189376ULL);
v___x_850_ = lean_float_mul(v___x_848_, v___x_849_);
v___x_851_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_formatMs(v___x_850_);
v___x_852_ = l_Lean_stringToMessageData(v___x_851_);
v___x_853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_853_, 0, v___x_847_);
lean_ctor_set(v___x_853_, 1, v___x_852_);
v___x_854_ = lean_obj_once(&l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5, &l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5_once, _init_l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_countNodes_go___closed__5);
v___x_855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_855_, 0, v___x_853_);
lean_ctor_set(v___x_855_, 1, v___x_854_);
v___y_838_ = v___x_855_;
goto v___jp_837_;
}
else
{
lean_inc_ref(v_msg_834_);
lean_dec_ref_known(v_a_832_, 4);
v___y_838_ = v_msg_834_;
goto v___jp_837_;
}
v___jp_837_:
{
size_t v_sz_839_; size_t v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v_sz_839_ = lean_array_size(v_children_835_);
v___x_840_ = ((size_t)0ULL);
v___x_841_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go_spec__0(v_sz_839_, v___x_840_, v_children_835_);
v___x_842_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_842_, 0, v_data_833_);
lean_ctor_set(v___x_842_, 1, v___y_838_);
lean_ctor_set(v___x_842_, 2, v___x_841_);
lean_ctor_set(v___x_842_, 3, v_wrap_836_);
return v___x_842_;
}
}
else
{
return v_a_832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go_spec__0(size_t v_sz_856_, size_t v_i_857_, lean_object* v_bs_858_){
_start:
{
uint8_t v___x_859_; 
v___x_859_ = lean_usize_dec_lt(v_i_857_, v_sz_856_);
if (v___x_859_ == 0)
{
return v_bs_858_;
}
else
{
lean_object* v_v_860_; lean_object* v___x_861_; lean_object* v_bs_x27_862_; lean_object* v___x_863_; size_t v___x_864_; size_t v___x_865_; lean_object* v___x_866_; 
v_v_860_ = lean_array_uget(v_bs_858_, v_i_857_);
v___x_861_ = lean_unsigned_to_nat(0u);
v_bs_x27_862_ = lean_array_uset(v_bs_858_, v_i_857_, v___x_861_);
v___x_863_ = l___private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go(v_v_860_);
v___x_864_ = ((size_t)1ULL);
v___x_865_ = lean_usize_add(v_i_857_, v___x_864_);
v___x_866_ = lean_array_uset(v_bs_x27_862_, v_i_857_, v___x_863_);
v_i_857_ = v___x_865_;
v_bs_858_ = v___x_866_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go_spec__0___boxed(lean_object* v_sz_868_, lean_object* v_i_869_, lean_object* v_bs_870_){
_start:
{
size_t v_sz_boxed_871_; size_t v_i_boxed_872_; lean_object* v_res_873_; 
v_sz_boxed_871_ = lean_unbox_usize(v_sz_868_);
lean_dec(v_sz_868_);
v_i_boxed_872_ = lean_unbox_usize(v_i_869_);
lean_dec(v_i_869_);
v_res_873_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go_spec__0(v_sz_boxed_871_, v_i_boxed_872_, v_bs_870_);
return v_res_873_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_selfTime___redArg(lean_object* v_roots_874_){
_start:
{
size_t v_sz_876_; size_t v___x_877_; lean_object* v___x_878_; uint8_t v_tag_879_; 
v_sz_876_ = lean_array_size(v_roots_874_);
v___x_877_ = ((size_t)0ULL);
v___x_878_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_PostprocessTraces_Postprocessors_0__Lean_PostprocessTraces_selfTime_go_spec__0(v_sz_876_, v___x_877_, v_roots_874_);
v_tag_879_ = 0;
struct lean_results_1 _res = {v___x_878_, v_tag_879_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_selfTime___redArg___boxed(lean_object* v_roots_880_, lean_object* v_a_881_){
_start:
{
lean_object* v_res_882_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_selfTime___redArg(v_roots_880_);
v_res_882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_882_, 0, _res.v0);
}
return v_res_882_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PostprocessTraces_selfTime(lean_object* v_roots_883_, lean_object* v_a_884_, lean_object* v_a_885_){
_start:
{
return l_Lean_PostprocessTraces_selfTime___redArg(v_roots_883_);
}
}
LEAN_EXPORT lean_object* l_Lean_PostprocessTraces_selfTime___boxed(lean_object* v_roots_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_){
_start:
{
lean_object* v_res_893_; 
{
struct lean_results_1 _res = l_Lean_PostprocessTraces_selfTime(v_roots_889_, v_a_890_, v_a_891_);
v_res_893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_893_, 0, _res.v0);
}
lean_dec(v_a_891_);
lean_dec_ref(v_a_890_);
return v_res_893_;
}
}
lean_object* runtime_initialize_Lean_PostprocessTraces_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_PostprocessTraces_Postprocessors(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_PostprocessTraces_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_PostprocessTraces_Postprocessors(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_PostprocessTraces_Basic(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_PostprocessTraces_Postprocessors(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_PostprocessTraces_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_PostprocessTraces_Postprocessors(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_PostprocessTraces_Postprocessors(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_PostprocessTraces_Postprocessors(builtin);
}
#ifdef __cplusplus
}
#endif
