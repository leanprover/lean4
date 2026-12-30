// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.Diagnostics
// Imports: public import Lean.Meta.Diagnostics public import Lean.Meta.Tactic.Simp.Types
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_of_nat(lean_object*);
extern lean_object* l_Lean_Meta_instInhabitedOrigin_default;
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Meta_Origin_key(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_DiscrTree_keysAsPattern(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Origin_lt___boxed(lean_object*, lean_object*);
extern lean_object* l_Lean_diagnostics_threshold;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Nat_reprFast(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lean_crossEmoji;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkDiagSummary(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Meta_appendSection(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Meta_DiagSummary_isEmpty(lean_object*);
struct lean_results_1 l_Lean_isDiagnosticsEnabled___redArg(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " (builtin simproc)"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_mkSimpDiagSummary___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkSimpDiagSummary___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(195, 61, 75, 186, 44, 210, 52, 194)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ↦ "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = ", succeeded: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Simp_mkSimpDiagSummary___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Origin_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Simp_mkSimpDiagSummary___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_mkSimpDiagSummary___closed__0_value;
static const lean_closure_object l_Lean_Meta_Simp_mkSimpDiagSummary___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Simp_mkSimpDiagSummary___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Simp_mkSimpDiagSummary___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_mkSimpDiagSummary___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Simp_mkSimpDiagSummary___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_mkSimpDiagSummary___closed__2;
static const lean_ctor_object l_Lean_Meta_Simp_mkSimpDiagSummary___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Simp_mkSimpDiagSummary___closed__3 = (const lean_object*)&l_Lean_Meta_Simp_mkSimpDiagSummary___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_mkSimpDiagSummary(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkSimpDiagSummary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ", key: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_mkDiagMessages___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkDiagMessages___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Simp_mkDiagMessages___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Simp_mkDiagMessages___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Simp_mkDiagMessages___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__0_value;
static const lean_string_object l_Lean_Meta_Simp_mkDiagMessages___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "used theorems"};
static const lean_object* l_Lean_Meta_Simp_mkDiagMessages___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__1_value;
static const lean_string_object l_Lean_Meta_Simp_mkDiagMessages___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "tried theorems"};
static const lean_object* l_Lean_Meta_Simp_mkDiagMessages___closed__2 = (const lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__2_value;
static const lean_string_object l_Lean_Meta_Simp_mkDiagMessages___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "tried congruence theorems"};
static const lean_object* l_Lean_Meta_Simp_mkDiagMessages___closed__3 = (const lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__3_value;
static const lean_string_object l_Lean_Meta_Simp_mkDiagMessages___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "theorems with bad keys"};
static const lean_object* l_Lean_Meta_Simp_mkDiagMessages___closed__4 = (const lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__4_value;
static const lean_string_object l_Lean_Meta_Simp_mkDiagMessages___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 89, .m_capacity = 89, .m_length = 88, .m_data = "use `set_option diagnostics.threshold <num>` to control threshold for reporting counters"};
static const lean_object* l_Lean_Meta_Simp_mkDiagMessages___closed__5 = (const lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Simp_mkDiagMessages___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__5_value)}};
static const lean_object* l_Lean_Meta_Simp_mkDiagMessages___closed__6 = (const lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Simp_mkDiagMessages___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__6_value)}};
static const lean_object* l_Lean_Meta_Simp_mkDiagMessages___closed__7 = (const lean_object*)&l_Lean_Meta_Simp_mkDiagMessages___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_mkDiagMessages(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkDiagMessages___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Simp_reportDiag___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Diagnostics"};
static const lean_object* l_Lean_Meta_Simp_reportDiag___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_reportDiag___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Simp_reportDiag___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_reportDiag___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Simp_reportDiag___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_reportDiag___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Simp_reportDiag___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_reportDiag___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Meta_Simp_reportDiag___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Simp_reportDiag___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_reportDiag___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_reportDiag___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__6;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_reportDiag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_reportDiag___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4(lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__0));
v___x_3_ = l_Lean_stringToMessageData(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(lean_object* v_thmId_4_, lean_object* v_a_5_){
_start:
{
switch(lean_ptr_tag(v_thmId_4_))
{
case 0:
{
lean_object* v_declName_7_; lean_object* v___x_8_; lean_object* v_env_9_; uint8_t v___x_10_; uint8_t v___x_11_; 
v_declName_7_ = lean_ctor_get(v_thmId_4_, 0);
lean_inc(v_declName_7_);
lean_dec_ref_known(v_thmId_4_, 1);
v___x_8_ = lean_st_ref_get(v_a_5_);
v_env_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc_ref(v_env_9_);
lean_dec(v___x_8_);
v___x_10_ = 1;
v___x_11_ = l_Lean_Environment_contains(v_env_9_, v_declName_7_, v___x_10_);
lean_dec_ref(v_env_9_);
if (v___x_11_ == 0)
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; uint8_t v_tag_15_; 
v___x_12_ = l_Lean_MessageData_ofName(v_declName_7_);
v___x_13_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__1, &l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___closed__1);
v___x_14_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_14_, 0, v___x_12_);
lean_ctor_set(v___x_14_, 1, v___x_13_);
v_tag_15_ = 0;
struct lean_results_1 _res = {v___x_14_, v_tag_15_};
return _res;
}
else
{
uint8_t v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_16_ = 0;
v___x_17_ = l_Lean_MessageData_ofConstName(v_declName_7_, v___x_16_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
case 1:
{
lean_object* v_fvarId_19_; lean_object* v___x_20_; lean_object* v___x_21_; uint8_t v_tag_22_; 
v_fvarId_19_ = lean_ctor_get(v_thmId_4_, 0);
lean_inc(v_fvarId_19_);
lean_dec_ref_known(v_thmId_4_, 1);
v___x_20_ = l_Lean_mkFVar(v_fvarId_19_);
v___x_21_ = l_Lean_MessageData_ofExpr(v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v___x_21_, v_tag_22_};
return _res;
}
default: 
{
lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v_tag_25_; 
v___x_23_ = l_Lean_Meta_Origin_key(v_thmId_4_);
lean_dec_ref(v_thmId_4_);
v___x_24_ = l_Lean_MessageData_ofName(v___x_23_);
v_tag_25_ = 0;
struct lean_results_1 _res = {v___x_24_, v_tag_25_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg___boxed(lean_object* v_thmId_26_, lean_object* v_a_27_, lean_object* v_a_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(v_thmId_26_, v_a_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v_a_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey(lean_object* v_thmId_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
return l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(v_thmId_30_, v_a_34_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___boxed(lean_object* v_thmId_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey(v_thmId_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v_a_42_);
lean_dec_ref(v_a_41_);
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__0(lean_object* v_opts_45_, lean_object* v_opt_46_){
_start:
{
lean_object* v_name_47_; lean_object* v_defValue_48_; lean_object* v_map_49_; lean_object* v___x_50_; 
v_name_47_ = lean_ctor_get(v_opt_46_, 0);
v_defValue_48_ = lean_ctor_get(v_opt_46_, 1);
v_map_49_ = lean_ctor_get(v_opts_45_, 0);
v___x_50_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_49_, v_name_47_);
if (!lean_is_scalar(v___x_50_))
{
lean_object* v_val_51_; 
v_val_51_ = lean_ctor_get(v___x_50_, 0);
lean_inc(v_val_51_);
lean_dec_ref_known(v___x_50_, 1);
if (lean_obj_tag(v_val_51_) == 3)
{
lean_object* v_v_52_; 
v_v_52_ = lean_ctor_get(v_val_51_, 0);
lean_inc(v_v_52_);
lean_dec_ref_known(v_val_51_, 1);
return v_v_52_;
}
else
{
lean_dec(v_val_51_);
lean_inc(v_defValue_48_);
return v_defValue_48_;
}
}
else
{
lean_inc(v_defValue_48_);
return v_defValue_48_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__0___boxed(lean_object* v_opts_53_, lean_object* v_opt_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l_Lean_Option_get___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__0(v_opts_53_, v_opt_54_);
lean_dec_ref(v_opt_54_);
lean_dec_ref(v_opts_53_);
return v_res_55_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_mkSimpDiagSummary___lam__0(lean_object* v_x_56_){
_start:
{
uint8_t v___x_57_; 
v___x_57_ = 1;
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkSimpDiagSummary___lam__0___boxed(lean_object* v_x_58_){
_start:
{
uint8_t v_res_59_; lean_object* v_r_60_; 
v_res_59_ = l_Lean_Meta_Simp_mkSimpDiagSummary___lam__0(v_x_58_);
lean_dec_ref(v_x_58_);
v_r_60_ = lean_box(v_res_59_);
return v_r_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg___lam__0(lean_object* v_f_61_, lean_object* v_s_62_, lean_object* v_a_63_, lean_object* v_b_64_){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_65_, 0, v_a_63_);
lean_ctor_set(v___x_65_, 1, v_b_64_);
v___x_66_ = lean_apply_2(v_f_61_, v___x_65_, v_s_62_);
if (lean_ptr_tag(v___x_66_) == 0)
{
lean_object* v_a_67_; uint8_t v_tag_68_; 
v_a_67_ = lean_ctor_get(v___x_66_, 0);
lean_inc(v_a_67_);
lean_dec_ref_known(v___x_66_, 1);
v_tag_68_ = 0;
struct lean_results_1 _res = {v_a_67_, v_tag_68_};
return _res;
}
else
{
lean_object* v_a_69_; uint8_t v_tag_70_; 
v_a_69_ = lean_ctor_get(v___x_66_, 0);
lean_inc(v_a_69_);
lean_dec_ref_known(v___x_66_, 1);
v_tag_70_ = 1;
struct lean_results_1 _res = {v_a_69_, v_tag_70_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v_f_71_, lean_object* v_s_72_, lean_object* v_a_73_, lean_object* v_b_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg___lam__0(v_f_71_, v_s_72_, v_a_73_, v_b_74_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___redArg(lean_object* v_f_76_, lean_object* v_keys_77_, lean_object* v_vals_78_, lean_object* v_i_79_, lean_object* v_acc_80_){
_start:
{
lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_81_ = lean_array_get_size(v_keys_77_);
v___x_82_ = lean_nat_dec_lt(v_i_79_, v___x_81_);
if (v___x_82_ == 0)
{
uint8_t v_tag_83_; 
lean_dec(v_i_79_);
lean_dec_ref(v_f_76_);
v_tag_83_ = 1;
struct lean_results_1 _res = {v_acc_80_, v_tag_83_};
return _res;
}
else
{
lean_object* v_k_84_; lean_object* v_v_85_; lean_object* v___x_86_; 
v_k_84_ = lean_array_fget_borrowed(v_keys_77_, v_i_79_);
v_v_85_ = lean_array_fget_borrowed(v_vals_78_, v_i_79_);
lean_inc_ref(v_f_76_);
lean_inc(v_v_85_);
lean_inc(v_k_84_);
v___x_86_ = lean_apply_3(v_f_76_, v_acc_80_, v_k_84_, v_v_85_);
if (lean_ptr_tag(v___x_86_) == 0)
{
lean_dec(v_i_79_);
lean_dec_ref(v_f_76_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_86_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_86_);
lean_dec_ref(v___x_86_);
return _res;
}
else
{
lean_object* v_a_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v_a_87_ = lean_ctor_get(v___x_86_, 0);
lean_inc(v_a_87_);
lean_dec_ref_known(v___x_86_, 1);
v___x_88_ = lean_unsigned_to_nat(1u);
v___x_89_ = lean_nat_add(v_i_79_, v___x_88_);
lean_dec(v_i_79_);
v_i_79_ = v___x_89_;
v_acc_80_ = v_a_87_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___redArg___boxed(lean_object* v_f_92_, lean_object* v_keys_93_, lean_object* v_vals_94_, lean_object* v_i_95_, lean_object* v_acc_96_){
_start:
{
lean_object* v_res_97_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___redArg(v_f_92_, v_keys_93_, v_vals_94_, v_i_95_, v_acc_96_);
v_res_97_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_97_, 0, _res.v0);
}
lean_dec_ref(v_vals_94_);
lean_dec_ref(v_keys_93_);
return v_res_97_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___redArg(lean_object* v_f_98_, lean_object* v_as_99_, size_t v_i_100_, size_t v_stop_101_, lean_object* v_b_102_){
_start:
{
lean_object* v_a_104_; lean_object* v___y_110_; uint8_t v___x_112_; 
v___x_112_ = lean_usize_dec_eq(v_i_100_, v_stop_101_);
if (v___x_112_ == 0)
{
lean_object* v___x_113_; 
v___x_113_ = lean_array_uget_borrowed(v_as_99_, v_i_100_);
switch(lean_obj_tag(v___x_113_))
{
case 0:
{
lean_object* v_key_114_; lean_object* v_val_115_; lean_object* v___x_116_; 
v_key_114_ = lean_ctor_get(v___x_113_, 0);
v_val_115_ = lean_ctor_get(v___x_113_, 1);
lean_inc_ref(v_f_98_);
lean_inc(v_val_115_);
lean_inc(v_key_114_);
v___x_116_ = lean_apply_3(v_f_98_, v_b_102_, v_key_114_, v_val_115_);
v___y_110_ = v___x_116_;
goto v___jp_109_;
}
case 1:
{
lean_object* v_node_117_; lean_object* v___x_118_; 
v_node_117_ = lean_ctor_get(v___x_113_, 0);
lean_inc_ref(v_f_98_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg(v_f_98_, v_node_117_, v_b_102_);
v___x_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_118_, 0, _res.v0);
}
v___y_110_ = v___x_118_;
goto v___jp_109_;
}
case 2:
{
v_a_104_ = v_b_102_;
goto v___jp_103_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_119_; 
lean_dec_ref(v_f_98_);
v_tag_119_ = 1;
struct lean_results_1 _res = {v_b_102_, v_tag_119_};
return _res;
}
v___jp_103_:
{
size_t v___x_105_; size_t v___x_106_; 
v___x_105_ = ((size_t)1ULL);
v___x_106_ = lean_usize_add(v_i_100_, v___x_105_);
v_i_100_ = v___x_106_;
v_b_102_ = v_a_104_;
goto _start;
}
v___jp_109_:
{
if (lean_ptr_tag(v___y_110_) == 0)
{
lean_dec_ref(v_f_98_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_110_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_110_);
lean_dec_ref(v___y_110_);
return _res;
}
else
{
lean_object* v_a_111_; 
v_a_111_ = lean_ctor_get(v___y_110_, 0);
lean_inc(v_a_111_);
lean_dec_ref_known(v___y_110_, 1);
v_a_104_ = v_a_111_;
goto v___jp_103_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg(lean_object* v_f_120_, lean_object* v_x_121_, lean_object* v_x_122_){
_start:
{
if (lean_ptr_tag(v_x_121_) == 0)
{
lean_object* v_es_123_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v___x_126_; 
v_es_123_ = lean_ctor_get(v_x_121_, 0);
v___x_124_ = lean_unsigned_to_nat(0u);
v___x_125_ = lean_array_get_size(v_es_123_);
v___x_126_ = lean_nat_dec_lt(v___x_124_, v___x_125_);
if (v___x_126_ == 0)
{
uint8_t v_tag_127_; 
lean_dec_ref(v_f_120_);
v_tag_127_ = 1;
struct lean_results_1 _res = {v_x_122_, v_tag_127_};
return _res;
}
else
{
size_t v___x_128_; size_t v___x_129_; 
v___x_128_ = ((size_t)0ULL);
v___x_129_ = lean_usize_of_nat(v___x_125_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___redArg(v_f_120_, v_es_123_, v___x_128_, v___x_129_, v_x_122_);
}
}
else
{
lean_object* v_ks_132_; lean_object* v_vs_133_; lean_object* v___x_134_; 
v_ks_132_ = lean_ctor_get(v_x_121_, 0);
v_vs_133_ = lean_ctor_get(v_x_121_, 1);
v___x_134_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___redArg(v_f_120_, v_ks_132_, v_vs_133_, v___x_134_, v_x_122_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_f_137_, lean_object* v_x_138_, lean_object* v_x_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg(v_f_137_, v_x_138_, v_x_139_);
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
lean_dec_ref(v_x_138_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object* v_f_141_, lean_object* v_as_142_, lean_object* v_i_143_, lean_object* v_stop_144_, lean_object* v_b_145_){
_start:
{
size_t v_i_boxed_146_; size_t v_stop_boxed_147_; lean_object* v_res_148_; 
v_i_boxed_146_ = lean_unbox_usize(v_i_143_);
lean_dec(v_i_143_);
v_stop_boxed_147_ = lean_unbox_usize(v_stop_144_);
lean_dec(v_stop_144_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___redArg(v_f_141_, v_as_142_, v_i_boxed_146_, v_stop_boxed_147_, v_b_145_);
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
lean_dec_ref(v_as_142_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg(lean_object* v_map_149_, lean_object* v_init_150_, lean_object* v_f_151_){
_start:
{
lean_object* v___f_152_; lean_object* v___y_153_; uint8_t v___y_154_; 
v___f_152_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_152_, 0, v_f_151_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg(v___f_152_, v_map_149_, v_init_150_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
return v___y_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg___boxed(lean_object* v_map_155_, lean_object* v_init_156_, lean_object* v_f_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg(v_map_155_, v_init_156_, v_f_157_);
lean_dec_ref(v_map_155_);
return v_res_158_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1(lean_object* v_lt_159_, lean_object* v_x_160_, lean_object* v_x_161_){
_start:
{
lean_object* v_fst_162_; lean_object* v_snd_163_; lean_object* v_fst_164_; lean_object* v_snd_165_; uint8_t v___x_166_; 
v_fst_162_ = lean_ctor_get(v_x_160_, 0);
lean_inc(v_fst_162_);
v_snd_163_ = lean_ctor_get(v_x_160_, 1);
lean_inc(v_snd_163_);
lean_dec_ref(v_x_160_);
v_fst_164_ = lean_ctor_get(v_x_161_, 0);
lean_inc(v_fst_164_);
v_snd_165_ = lean_ctor_get(v_x_161_, 1);
lean_inc(v_snd_165_);
lean_dec_ref(v_x_161_);
v___x_166_ = lean_nat_dec_eq(v_snd_163_, v_snd_165_);
if (v___x_166_ == 0)
{
uint8_t v___x_167_; 
lean_dec(v_fst_164_);
lean_dec(v_fst_162_);
lean_dec_ref(v_lt_159_);
v___x_167_ = lean_nat_dec_lt(v_snd_165_, v_snd_163_);
lean_dec(v_snd_163_);
lean_dec(v_snd_165_);
return v___x_167_;
}
else
{
lean_object* v___x_168_; uint8_t v___x_169_; 
lean_dec(v_snd_165_);
lean_dec(v_snd_163_);
v___x_168_ = lean_apply_2(v_lt_159_, v_fst_162_, v_fst_164_);
v___x_169_ = lean_unbox(v___x_168_);
return v___x_169_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1___boxed(lean_object* v_lt_170_, lean_object* v_x_171_, lean_object* v_x_172_){
_start:
{
uint8_t v_res_173_; lean_object* v_r_174_; 
v_res_173_ = l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1(v_lt_170_, v_x_171_, v_x_172_);
v_r_174_ = lean_box(v_res_173_);
return v_r_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__0(lean_object* v_threshold_175_, lean_object* v_p_176_, lean_object* v_x_177_, lean_object* v_____s_178_){
_start:
{
lean_object* v_fst_179_; lean_object* v_snd_180_; uint8_t v___x_181_; 
v_fst_179_ = lean_ctor_get(v_x_177_, 0);
v_snd_180_ = lean_ctor_get(v_x_177_, 1);
v___x_181_ = lean_nat_dec_lt(v_threshold_175_, v_snd_180_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; 
lean_dec_ref(v_x_177_);
lean_dec_ref(v_p_176_);
v___x_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_182_, 0, v_____s_178_);
return v___x_182_;
}
else
{
lean_object* v___x_183_; uint8_t v___x_184_; 
lean_inc(v_fst_179_);
v___x_183_ = lean_apply_1(v_p_176_, v_fst_179_);
v___x_184_ = lean_unbox(v___x_183_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; 
lean_dec_ref(v_x_177_);
v___x_185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_185_, 0, v_____s_178_);
return v___x_185_;
}
else
{
lean_object* v_r_186_; lean_object* v___x_187_; 
v_r_186_ = lean_array_push(v_____s_178_, v_x_177_);
v___x_187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_187_, 0, v_r_186_);
return v___x_187_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__0___boxed(lean_object* v_threshold_188_, lean_object* v_p_189_, lean_object* v_x_190_, lean_object* v_____s_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__0(v_threshold_188_, v_p_189_, v_x_190_, v_____s_191_);
lean_dec(v_threshold_188_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___redArg(lean_object* v_lt_193_, lean_object* v_as_194_, size_t v_lo_195_, size_t v_hi_196_, size_t v_i_197_, size_t v_k_198_){
_start:
{
uint8_t v___x_199_; 
v___x_199_ = lean_usize_dec_lt(v_k_198_, v_hi_196_);
if (v___x_199_ == 0)
{
uint8_t v___x_200_; 
v___x_200_ = lean_usize_dec_eq(v_lo_195_, v_hi_196_);
if (v___x_200_ == 0)
{
lean_object* v_as_201_; uint8_t v___x_202_; 
v_as_201_ = lean_array_uswap(v_as_194_, v_i_197_, v_hi_196_);
v___x_202_ = lean_usize_dec_le(v_hi_196_, v_i_197_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; size_t v___x_204_; size_t v___x_205_; 
lean_inc_ref(v_lt_193_);
v___x_203_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___redArg(v_lt_193_, v_as_201_, v_lo_195_, v_i_197_, v_lo_195_, v_lo_195_);
v___x_204_ = ((size_t)1ULL);
v___x_205_ = lean_usize_add(v_i_197_, v___x_204_);
v_as_194_ = v___x_203_;
v_lo_195_ = v___x_205_;
v_i_197_ = v___x_205_;
v_k_198_ = v___x_205_;
goto _start;
}
else
{
lean_dec_ref(v_lt_193_);
return v_as_201_;
}
}
else
{
lean_dec_ref(v_lt_193_);
return v_as_194_;
}
}
else
{
lean_object* v___y_208_; uint8_t v___x_220_; 
v___x_220_ = lean_usize_dec_eq(v_k_198_, v_lo_195_);
if (v___x_220_ == 0)
{
v___y_208_ = v_as_194_;
goto v___jp_207_;
}
else
{
size_t v___x_221_; size_t v___x_222_; size_t v___x_223_; size_t v_mid_224_; lean_object* v___y_226_; lean_object* v___y_232_; lean_object* v___x_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_221_ = lean_usize_sub(v_hi_196_, v_lo_195_);
v___x_222_ = ((size_t)1ULL);
v___x_223_ = lean_usize_shift_right(v___x_221_, v___x_222_);
v_mid_224_ = lean_usize_add(v_lo_195_, v___x_223_);
v___x_237_ = lean_array_uget_borrowed(v_as_194_, v_mid_224_);
v___x_238_ = lean_array_uget_borrowed(v_as_194_, v_lo_195_);
lean_inc(v___x_238_);
lean_inc(v___x_237_);
lean_inc_ref(v_lt_193_);
v___x_239_ = l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1(v_lt_193_, v___x_237_, v___x_238_);
if (v___x_239_ == 0)
{
v___y_232_ = v_as_194_;
goto v___jp_231_;
}
else
{
lean_object* v___x_240_; 
v___x_240_ = lean_array_uswap(v_as_194_, v_lo_195_, v_mid_224_);
v___y_232_ = v___x_240_;
goto v___jp_231_;
}
v___jp_225_:
{
lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; 
v___x_227_ = lean_array_uget_borrowed(v___y_226_, v_mid_224_);
v___x_228_ = lean_array_uget_borrowed(v___y_226_, v_hi_196_);
lean_inc(v___x_228_);
lean_inc(v___x_227_);
lean_inc_ref(v_lt_193_);
v___x_229_ = l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1(v_lt_193_, v___x_227_, v___x_228_);
if (v___x_229_ == 0)
{
v___y_208_ = v___y_226_;
goto v___jp_207_;
}
else
{
lean_object* v___x_230_; 
v___x_230_ = lean_array_uswap(v___y_226_, v_mid_224_, v_hi_196_);
v___y_208_ = v___x_230_;
goto v___jp_207_;
}
}
v___jp_231_:
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_233_ = lean_array_uget_borrowed(v___y_232_, v_hi_196_);
v___x_234_ = lean_array_uget_borrowed(v___y_232_, v_lo_195_);
lean_inc(v___x_234_);
lean_inc(v___x_233_);
lean_inc_ref(v_lt_193_);
v___x_235_ = l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1(v_lt_193_, v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
v___y_226_ = v___y_232_;
goto v___jp_225_;
}
else
{
lean_object* v___x_236_; 
v___x_236_ = lean_array_uswap(v___y_232_, v_lo_195_, v_hi_196_);
v___y_226_ = v___x_236_;
goto v___jp_225_;
}
}
}
v___jp_207_:
{
lean_object* v___x_209_; lean_object* v___x_210_; uint8_t v___x_211_; 
v___x_209_ = lean_array_uget_borrowed(v___y_208_, v_k_198_);
v___x_210_ = lean_array_uget_borrowed(v___y_208_, v_hi_196_);
lean_inc(v___x_210_);
lean_inc(v___x_209_);
lean_inc_ref(v_lt_193_);
v___x_211_ = l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1(v_lt_193_, v___x_209_, v___x_210_);
if (v___x_211_ == 0)
{
size_t v___x_212_; size_t v___x_213_; 
v___x_212_ = ((size_t)1ULL);
v___x_213_ = lean_usize_add(v_k_198_, v___x_212_);
v_as_194_ = v___y_208_;
v_k_198_ = v___x_213_;
goto _start;
}
else
{
lean_object* v___x_215_; size_t v___x_216_; size_t v___x_217_; size_t v___x_218_; 
v___x_215_ = lean_array_uswap(v___y_208_, v_i_197_, v_k_198_);
v___x_216_ = ((size_t)1ULL);
v___x_217_ = lean_usize_add(v_i_197_, v___x_216_);
v___x_218_ = lean_usize_add(v_k_198_, v___x_216_);
v_as_194_ = v___x_215_;
v_i_197_ = v___x_217_;
v_k_198_ = v___x_218_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___redArg___boxed(lean_object* v_lt_241_, lean_object* v_as_242_, lean_object* v_lo_243_, lean_object* v_hi_244_, lean_object* v_i_245_, lean_object* v_k_246_){
_start:
{
size_t v_lo_boxed_247_; size_t v_hi_boxed_248_; size_t v_i_boxed_249_; size_t v_k_boxed_250_; lean_object* v_res_251_; 
v_lo_boxed_247_ = lean_unbox_usize(v_lo_243_);
lean_dec(v_lo_243_);
v_hi_boxed_248_ = lean_unbox_usize(v_hi_244_);
lean_dec(v_hi_244_);
v_i_boxed_249_ = lean_unbox_usize(v_i_245_);
lean_dec(v_i_245_);
v_k_boxed_250_ = lean_unbox_usize(v_k_246_);
lean_dec(v_k_246_);
v_res_251_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___redArg(v_lt_241_, v_as_242_, v_lo_boxed_247_, v_hi_boxed_248_, v_i_boxed_249_, v_k_boxed_250_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1(lean_object* v_counters_254_, lean_object* v_threshold_255_, lean_object* v_p_256_, lean_object* v_lt_257_){
_start:
{
lean_object* v___f_258_; lean_object* v___x_259_; lean_object* v_r_260_; lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___f_258_ = lean_alloc_closure((void*)(l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__0___boxed), 4, 2);
lean_closure_set(v___f_258_, 0, v_threshold_255_);
lean_closure_set(v___f_258_, 1, v_p_256_);
v___x_259_ = lean_unsigned_to_nat(0u);
v_r_260_ = ((lean_object*)(l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___closed__0));
v___x_261_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg(v_counters_254_, v_r_260_, v___f_258_);
v___x_262_ = lean_array_get_size(v___x_261_);
v___x_263_ = lean_nat_dec_eq(v___x_262_, v___x_259_);
if (v___x_263_ == 0)
{
lean_object* v___f_264_; lean_object* v___y_266_; lean_object* v___y_267_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___y_278_; uint8_t v___x_280_; 
lean_inc_ref(v_lt_257_);
v___f_264_ = lean_alloc_closure((void*)(l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___lam__1___boxed), 3, 1);
lean_closure_set(v___f_264_, 0, v_lt_257_);
v___x_275_ = lean_unsigned_to_nat(1u);
v___x_276_ = lean_nat_sub(v___x_262_, v___x_275_);
v___x_280_ = lean_nat_dec_le(v___x_259_, v___x_276_);
if (v___x_280_ == 0)
{
lean_inc(v___x_276_);
v___y_278_ = v___x_276_;
goto v___jp_277_;
}
else
{
v___y_278_ = v___x_259_;
goto v___jp_277_;
}
v___jp_265_:
{
size_t v___x_268_; lean_object* v___x_269_; uint8_t v___x_270_; 
v___x_268_ = lean_usize_of_nat(v___x_262_);
v___x_269_ = lean_usize_to_nat(v___x_268_);
v___x_270_ = lean_nat_dec_eq(v___x_269_, v___x_262_);
lean_dec(v___x_269_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; 
lean_dec_ref(v_lt_257_);
v___x_271_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_264_, v___x_262_, v___x_261_, v___y_266_, v___y_267_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_267_);
return v___x_271_;
}
else
{
size_t v_lo_272_; size_t v_hi_273_; lean_object* v___x_274_; 
lean_dec_ref(v___f_264_);
v_lo_272_ = lean_usize_of_nat(v___y_266_);
lean_dec(v___y_266_);
v_hi_273_ = lean_usize_of_nat(v___y_267_);
lean_dec(v___y_267_);
v___x_274_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___redArg(v_lt_257_, v___x_261_, v_lo_272_, v_hi_273_, v_lo_272_, v_lo_272_);
return v___x_274_;
}
}
v___jp_277_:
{
uint8_t v___x_279_; 
v___x_279_ = lean_nat_dec_le(v___y_278_, v___x_276_);
if (v___x_279_ == 0)
{
lean_dec(v___x_276_);
lean_inc(v___y_278_);
v___y_266_ = v___y_278_;
v___y_267_ = v___y_278_;
goto v___jp_265_;
}
else
{
v___y_266_ = v___y_278_;
v___y_267_ = v___x_276_;
goto v___jp_265_;
}
}
}
else
{
lean_dec_ref(v_lt_257_);
return v___x_261_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1___boxed(lean_object* v_counters_281_, lean_object* v_threshold_282_, lean_object* v_p_283_, lean_object* v_lt_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1(v_counters_281_, v_threshold_282_, v_p_283_, v_lt_284_);
lean_dec_ref(v_counters_281_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___redArg(lean_object* v_keys_286_, lean_object* v_vals_287_, lean_object* v_k_288_, lean_object* v_miss_289_, size_t v_i_290_){
_start:
{
uint8_t v___y_299_; size_t v___x_300_; uint8_t v___x_301_; 
v___x_300_ = lean_array_size(v_keys_286_);
v___x_301_ = lean_usize_dec_lt(v_i_290_, v___x_300_);
if (v___x_301_ == 0)
{
lean_inc(v_miss_289_);
return v_miss_289_;
}
else
{
lean_object* v_key_302_; 
v_key_302_ = lean_array_uget_borrowed(v_keys_286_, v_i_290_);
if (lean_ptr_tag(v_k_288_) == 0)
{
if (lean_obj_tag(v_key_302_) == 0)
{
lean_object* v_declName_303_; uint8_t v_inv_304_; lean_object* v_declName_305_; uint8_t v_inv_306_; uint8_t v___x_307_; 
v_declName_303_ = lean_ctor_get(v_k_288_, 0);
v_inv_304_ = lean_ctor_get_uint8(v_k_288_, sizeof(void*)*1 + 1);
v_declName_305_ = lean_ctor_get(v_key_302_, 0);
v_inv_306_ = lean_ctor_get_uint8(v_key_302_, sizeof(void*)*1 + 1);
v___x_307_ = lean_name_eq(v_declName_303_, v_declName_305_);
if (v___x_307_ == 0)
{
goto v___jp_291_;
}
else
{
if (v_inv_306_ == 0)
{
if (v_inv_304_ == 0)
{
goto v___jp_295_;
}
else
{
goto v___jp_291_;
}
}
else
{
v___y_299_ = v_inv_304_;
goto v___jp_298_;
}
}
}
else
{
goto v___jp_291_;
}
}
else
{
if (lean_obj_tag(v_key_302_) == 0)
{
goto v___jp_291_;
}
else
{
lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_308_ = l_Lean_Meta_Origin_key(v_k_288_);
v___x_309_ = l_Lean_Meta_Origin_key(v_key_302_);
v___x_310_ = lean_name_eq(v___x_308_, v___x_309_);
lean_dec(v___x_309_);
lean_dec(v___x_308_);
v___y_299_ = v___x_310_;
goto v___jp_298_;
}
}
}
v___jp_291_:
{
size_t v___x_292_; size_t v___x_293_; 
v___x_292_ = ((size_t)1ULL);
v___x_293_ = lean_usize_add(v_i_290_, v___x_292_);
v_i_290_ = v___x_293_;
goto _start;
}
v___jp_295_:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = lean_array_uget_borrowed(v_vals_287_, v_i_290_);
lean_inc(v___x_296_);
v___x_297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
return v___x_297_;
}
v___jp_298_:
{
if (v___y_299_ == 0)
{
goto v___jp_291_;
}
else
{
goto v___jp_295_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_keys_311_, lean_object* v_vals_312_, lean_object* v_k_313_, lean_object* v_miss_314_, lean_object* v_i_315_){
_start:
{
size_t v_i_boxed_316_; lean_object* v_res_317_; 
v_i_boxed_316_ = lean_unbox_usize(v_i_315_);
lean_dec(v_i_315_);
v_res_317_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___redArg(v_keys_311_, v_vals_312_, v_k_313_, v_miss_314_, v_i_boxed_316_);
lean_dec(v_miss_314_);
lean_dec_ref(v_k_313_);
lean_dec_ref(v_vals_312_);
lean_dec_ref(v_keys_311_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___redArg(lean_object* v_x_318_, size_t v_x_319_, lean_object* v_x_320_){
_start:
{
if (lean_ptr_tag(v_x_318_) == 0)
{
lean_object* v_es_321_; lean_object* v___x_322_; size_t v___x_323_; size_t v___x_324_; lean_object* v_j_325_; lean_object* v___x_326_; 
v_es_321_ = lean_ctor_get(v_x_318_, 0);
v___x_322_ = lean_box(2);
v___x_323_ = ((size_t)31ULL);
v___x_324_ = lean_usize_land(v_x_319_, v___x_323_);
v_j_325_ = lean_usize_to_nat(v___x_324_);
v___x_326_ = lean_array_get_borrowed(v___x_322_, v_es_321_, v_j_325_);
lean_dec(v_j_325_);
switch(lean_obj_tag(v___x_326_))
{
case 0:
{
lean_object* v_key_327_; lean_object* v_val_328_; uint8_t v___y_330_; 
v_key_327_ = lean_ctor_get(v___x_326_, 0);
v_val_328_ = lean_ctor_get(v___x_326_, 1);
if (lean_ptr_tag(v_x_320_) == 0)
{
if (lean_obj_tag(v_key_327_) == 0)
{
lean_object* v_declName_333_; uint8_t v_inv_334_; lean_object* v_declName_335_; uint8_t v_inv_336_; uint8_t v___x_337_; 
v_declName_333_ = lean_ctor_get(v_x_320_, 0);
v_inv_334_ = lean_ctor_get_uint8(v_x_320_, sizeof(void*)*1 + 1);
v_declName_335_ = lean_ctor_get(v_key_327_, 0);
v_inv_336_ = lean_ctor_get_uint8(v_key_327_, sizeof(void*)*1 + 1);
v___x_337_ = lean_name_eq(v_declName_333_, v_declName_335_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; 
v___x_338_ = lean_box(0);
return v___x_338_;
}
else
{
if (v_inv_336_ == 0)
{
if (v_inv_334_ == 0)
{
lean_object* v___x_339_; 
lean_inc(v_val_328_);
v___x_339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_339_, 0, v_val_328_);
return v___x_339_;
}
else
{
lean_object* v___x_340_; 
v___x_340_ = lean_box(0);
return v___x_340_;
}
}
else
{
v___y_330_ = v_inv_334_;
goto v___jp_329_;
}
}
}
else
{
lean_object* v___x_341_; 
v___x_341_ = lean_box(0);
return v___x_341_;
}
}
else
{
if (lean_obj_tag(v_key_327_) == 0)
{
lean_object* v___x_342_; 
v___x_342_ = lean_box(0);
return v___x_342_;
}
else
{
lean_object* v___x_343_; lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_343_ = l_Lean_Meta_Origin_key(v_x_320_);
v___x_344_ = l_Lean_Meta_Origin_key(v_key_327_);
v___x_345_ = lean_name_eq(v___x_343_, v___x_344_);
lean_dec(v___x_344_);
lean_dec(v___x_343_);
v___y_330_ = v___x_345_;
goto v___jp_329_;
}
}
v___jp_329_:
{
if (v___y_330_ == 0)
{
lean_object* v___x_331_; 
v___x_331_ = lean_box(0);
return v___x_331_;
}
else
{
lean_object* v___x_332_; 
lean_inc(v_val_328_);
v___x_332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_332_, 0, v_val_328_);
return v___x_332_;
}
}
}
case 1:
{
lean_object* v_node_346_; size_t v___x_347_; size_t v___x_348_; 
v_node_346_ = lean_ctor_get(v___x_326_, 0);
v___x_347_ = ((size_t)5ULL);
v___x_348_ = lean_usize_shift_right(v_x_319_, v___x_347_);
v_x_318_ = v_node_346_;
v_x_319_ = v___x_348_;
goto _start;
}
case 2:
{
lean_object* v___x_350_; 
v___x_350_ = lean_box(0);
return v___x_350_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_351_; lean_object* v_vs_352_; lean_object* v___x_353_; size_t v_i_354_; lean_object* v___x_355_; 
v_ks_351_ = lean_ctor_get(v_x_318_, 0);
v_vs_352_ = lean_ctor_get(v_x_318_, 1);
v___x_353_ = lean_box(0);
v_i_354_ = ((size_t)0ULL);
v___x_355_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___redArg(v_ks_351_, v_vs_352_, v_x_320_, v___x_353_, v_i_354_);
return v___x_355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___redArg___boxed(lean_object* v_x_356_, lean_object* v_x_357_, lean_object* v_x_358_){
_start:
{
size_t v_x_2923__boxed_359_; lean_object* v_res_360_; 
v_x_2923__boxed_359_ = lean_unbox_usize(v_x_357_);
lean_dec(v_x_357_);
v_res_360_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___redArg(v_x_356_, v_x_2923__boxed_359_, v_x_358_);
lean_dec_ref(v_x_358_);
lean_dec_ref(v_x_356_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___redArg(lean_object* v_x_361_, lean_object* v_x_362_){
_start:
{
uint64_t v___y_364_; uint64_t v___y_368_; uint64_t v___y_372_; 
if (lean_ptr_tag(v_x_362_) == 0)
{
uint8_t v_inv_375_; 
v_inv_375_ = lean_ctor_get_uint8(v_x_362_, sizeof(void*)*1 + 1);
if (v_inv_375_ == 0)
{
lean_object* v_declName_376_; 
v_declName_376_ = lean_ctor_get(v_x_362_, 0);
if (lean_obj_tag(v_declName_376_) == 0)
{
uint64_t v___x_377_; 
v___x_377_ = 1723ULL;
v___y_368_ = v___x_377_;
goto v___jp_367_;
}
else
{
uint64_t v_hash_378_; 
v_hash_378_ = lean_ctor_get_uint64(v_declName_376_, sizeof(void*)*2);
v___y_368_ = v_hash_378_;
goto v___jp_367_;
}
}
else
{
lean_object* v_declName_379_; 
v_declName_379_ = lean_ctor_get(v_x_362_, 0);
if (lean_obj_tag(v_declName_379_) == 0)
{
uint64_t v___x_380_; 
v___x_380_ = 1723ULL;
v___y_372_ = v___x_380_;
goto v___jp_371_;
}
else
{
uint64_t v_hash_381_; 
v_hash_381_ = lean_ctor_get_uint64(v_declName_379_, sizeof(void*)*2);
v___y_372_ = v_hash_381_;
goto v___jp_371_;
}
}
}
else
{
lean_object* v___x_382_; 
v___x_382_ = l_Lean_Meta_Origin_key(v_x_362_);
if (lean_obj_tag(v___x_382_) == 0)
{
uint64_t v___x_383_; 
v___x_383_ = 1723ULL;
v___y_364_ = v___x_383_;
goto v___jp_363_;
}
else
{
uint64_t v_hash_384_; 
v_hash_384_ = lean_ctor_get_uint64(v___x_382_, sizeof(void*)*2);
lean_dec(v___x_382_);
v___y_364_ = v_hash_384_;
goto v___jp_363_;
}
}
v___jp_363_:
{
size_t v___x_365_; lean_object* v___x_366_; 
v___x_365_ = lean_uint64_to_usize(v___y_364_);
v___x_366_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___redArg(v_x_361_, v___x_365_, v_x_362_);
return v___x_366_;
}
v___jp_367_:
{
uint64_t v___x_369_; uint64_t v___x_370_; 
v___x_369_ = 13ULL;
v___x_370_ = lean_uint64_mix_hash(v___y_368_, v___x_369_);
v___y_364_ = v___x_370_;
goto v___jp_363_;
}
v___jp_371_:
{
uint64_t v___x_373_; uint64_t v___x_374_; 
v___x_373_ = 11ULL;
v___x_374_ = lean_uint64_mix_hash(v___y_372_, v___x_373_);
v___y_364_ = v___x_374_;
goto v___jp_363_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___redArg___boxed(lean_object* v_x_385_, lean_object* v_x_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___redArg(v_x_385_, v_x_386_);
lean_dec_ref(v_x_386_);
lean_dec_ref(v_x_385_);
return v_res_387_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__4));
v___x_396_ = l_Lean_stringToMessageData(v___x_395_);
return v___x_396_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__8(void){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v___x_399_ = l_Lean_crossEmoji;
v___x_400_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__7));
v___x_401_ = lean_string_append(v___x_400_, v___x_399_);
return v___x_401_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg(lean_object* v_usedCounters_x3f_402_, lean_object* v_as_403_, size_t v_sz_404_, size_t v_i_405_, lean_object* v_b_406_, lean_object* v___y_407_){
_start:
{
uint8_t v___x_409_; 
v___x_409_ = lean_usize_dec_lt(v_i_405_, v_sz_404_);
if (v___x_409_ == 0)
{
uint8_t v_tag_410_; 
v_tag_410_ = 0;
struct lean_results_1 _res = {v_b_406_, v_tag_410_};
return _res;
}
else
{
lean_object* v_a_411_; lean_object* v_fst_412_; lean_object* v_snd_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_452_; 
v_a_411_ = lean_array_uget(v_as_403_, v_i_405_);
v_fst_412_ = lean_ctor_get(v_a_411_, 0);
v_snd_413_ = lean_ctor_get(v_a_411_, 1);
v_isSharedCheck_452_ = !lean_is_exclusive(v_a_411_);
if (v_isSharedCheck_452_ == 0)
{
v___x_415_ = v_a_411_;
v_isShared_416_ = v_isSharedCheck_452_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_snd_413_);
lean_inc(v_fst_412_);
lean_dec(v_a_411_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_452_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_417_; lean_object* v___y_418_; uint8_t v___y_419_; 
v___x_417_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
lean_inc(v_fst_412_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(v_fst_412_, v___y_407_);
v___y_418_ = _res.v0;
v___y_419_ = _res.v1;
}
if (v___y_419_ == 0)
{
lean_object* v_usedMsg_421_; 
if (lean_obj_tag(v_usedCounters_x3f_402_) == 1)
{
lean_object* v_val_443_; lean_object* v___x_444_; 
v_val_443_ = lean_ctor_get(v_usedCounters_x3f_402_, 0);
v___x_444_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___redArg(v_val_443_, v_fst_412_);
lean_dec(v_fst_412_);
if (lean_obj_tag(v___x_444_) == 1)
{
lean_object* v_val_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v_val_445_ = lean_ctor_get(v___x_444_, 0);
lean_inc(v_val_445_);
lean_dec_ref_known(v___x_444_, 1);
v___x_446_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__6));
v___x_447_ = l_Nat_reprFast(v_val_445_);
lean_dec(v_val_445_);
v___x_448_ = lean_string_append(v___x_446_, v___x_447_);
lean_dec_ref(v___x_447_);
v_usedMsg_421_ = v___x_448_;
goto v___jp_420_;
}
else
{
lean_object* v___x_449_; 
lean_dec(v___x_444_);
v___x_449_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__8);
v_usedMsg_421_ = v___x_449_;
goto v___jp_420_;
}
}
else
{
lean_object* v___x_450_; 
lean_dec(v_fst_412_);
v___x_450_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3));
v_usedMsg_421_ = v___x_450_;
goto v___jp_420_;
}
v___jp_420_:
{
lean_object* v___x_422_; lean_object* v___x_423_; double v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_429_; 
v___x_422_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2));
v___x_423_ = lean_box(0);
v___x_424_ = lean_float_of_bits(0ULL);
v___x_425_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3));
v___x_426_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_426_, 0, v___x_422_);
lean_ctor_set(v___x_426_, 1, v___x_423_);
lean_ctor_set(v___x_426_, 2, v___x_425_);
lean_ctor_set_float(v___x_426_, sizeof(void*)*3, v___x_424_);
lean_ctor_set_float(v___x_426_, sizeof(void*)*3 + 8, v___x_424_);
lean_ctor_set_uint8(v___x_426_, sizeof(void*)*3 + 16, v___x_409_);
v___x_427_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__5);
if (v_isShared_416_ == 0)
{
lean_ctor_set_tag(v___x_415_, 8);
lean_ctor_set(v___x_415_, 1, v___x_427_);
lean_ctor_set(v___x_415_, 0, v___y_418_);
v___x_429_ = v___x_415_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___y_418_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v___x_427_);
v___x_429_ = v_reuseFailAlloc_442_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; size_t v___x_438_; size_t v___x_439_; 
v___x_430_ = l_Nat_reprFast(v_snd_413_);
lean_dec(v_snd_413_);
v___x_431_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
v___x_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
v___x_433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_433_, 0, v___x_429_);
lean_ctor_set(v___x_433_, 1, v___x_432_);
v___x_434_ = l_Lean_stringToMessageData(v_usedMsg_421_);
v___x_435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_435_, 0, v___x_433_);
lean_ctor_set(v___x_435_, 1, v___x_434_);
v___x_436_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_436_, 0, v___x_426_);
lean_ctor_set(v___x_436_, 1, v___x_435_);
lean_ctor_set(v___x_436_, 2, v___x_417_);
v___x_437_ = lean_array_push(v_b_406_, v___x_436_);
v___x_438_ = ((size_t)1ULL);
v___x_439_ = lean_usize_add(v_i_405_, v___x_438_);
v_i_405_ = v___x_439_;
v_b_406_ = v___x_437_;
goto _start;
}
}
}
else
{
uint8_t v_tag_451_; 
lean_del_object(v___x_415_);
lean_dec(v_snd_413_);
lean_dec(v_fst_412_);
lean_dec_ref(v_b_406_);
v_tag_451_ = 1;
struct lean_results_1 _res = {v___y_418_, v_tag_451_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___boxed(lean_object* v_usedCounters_x3f_453_, lean_object* v_as_454_, lean_object* v_sz_455_, lean_object* v_i_456_, lean_object* v_b_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
size_t v_sz_boxed_460_; size_t v_i_boxed_461_; lean_object* v_res_462_; 
v_sz_boxed_460_ = lean_unbox_usize(v_sz_455_);
lean_dec(v_sz_455_);
v_i_boxed_461_ = lean_unbox_usize(v_i_456_);
lean_dec(v_i_456_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg(v_usedCounters_x3f_453_, v_as_454_, v_sz_boxed_460_, v_i_boxed_461_, v_b_457_, v___y_458_);
v_res_462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_462_, 0, _res.v0);
}
lean_dec(v___y_458_);
lean_dec_ref(v_as_454_);
lean_dec(v_usedCounters_x3f_453_);
return v_res_462_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_mkSimpDiagSummary___closed__2(void){
_start:
{
lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_465_ = lean_unsigned_to_nat(0u);
v___x_466_ = l_Lean_Meta_instInhabitedOrigin_default;
v___x_467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_467_, 0, v___x_466_);
lean_ctor_set(v___x_467_, 1, v___x_465_);
return v___x_467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_mkSimpDiagSummary(lean_object* v_counters_471_, lean_object* v_usedCounters_x3f_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v___f_478_; lean_object* v___f_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v___f_478_ = ((lean_object*)(l_Lean_Meta_Simp_mkSimpDiagSummary___closed__0));
v___f_479_ = ((lean_object*)(l_Lean_Meta_Simp_mkSimpDiagSummary___closed__1));
v___x_480_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_475_);
v___x_481_ = l_Lean_diagnostics_threshold;
v___x_482_ = l_Lean_Option_get___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__0(v___x_480_, v___x_481_);
lean_dec_ref(v___x_480_);
v___x_483_ = l_Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1(v_counters_471_, v___x_482_, v___f_479_, v___f_478_);
v___x_484_ = lean_array_get_size(v___x_483_);
v___x_485_ = lean_unsigned_to_nat(0u);
v___x_486_ = lean_nat_dec_eq(v___x_484_, v___x_485_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; lean_object* v___x_488_; size_t v_sz_489_; size_t v___x_490_; lean_object* v___y_491_; uint8_t v___y_492_; 
v___x_487_ = lean_obj_once(&l_Lean_Meta_Simp_mkSimpDiagSummary___closed__2, &l_Lean_Meta_Simp_mkSimpDiagSummary___closed__2_once, _init_l_Lean_Meta_Simp_mkSimpDiagSummary___closed__2);
v___x_488_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
v_sz_489_ = lean_array_size(v___x_483_);
v___x_490_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg(v_usedCounters_x3f_472_, v___x_483_, v_sz_489_, v___x_490_, v___x_488_, v_a_476_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
lean_object* v___x_493_; lean_object* v_snd_494_; lean_object* v___x_496_; uint8_t v_isShared_497_; uint8_t v_isSharedCheck_502_; 
v___x_493_ = lean_array_get(v___x_487_, v___x_483_, v___x_485_);
lean_dec_ref(v___x_483_);
v_snd_494_ = lean_ctor_get(v___x_493_, 1);
v_isSharedCheck_502_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_502_ == 0)
{
lean_object* v_unused_503_; 
v_unused_503_ = lean_ctor_get(v___x_493_, 0);
lean_dec(v_unused_503_);
v___x_496_ = v___x_493_;
v_isShared_497_ = v_isSharedCheck_502_;
goto v_resetjp_495_;
}
else
{
lean_inc(v_snd_494_);
lean_dec(v___x_493_);
v___x_496_ = lean_box(0);
v_isShared_497_ = v_isSharedCheck_502_;
goto v_resetjp_495_;
}
v_resetjp_495_:
{
lean_object* v___x_499_; 
if (v_isShared_497_ == 0)
{
lean_ctor_set(v___x_496_, 0, v___y_491_);
v___x_499_ = v___x_496_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v___y_491_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_snd_494_);
v___x_499_ = v_reuseFailAlloc_501_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
uint8_t v_tag_500_; 
v_tag_500_ = 0;
struct lean_results_1 _res = {v___x_499_, v_tag_500_};
return _res;
}
}
}
else
{
uint8_t v_tag_504_; 
lean_dec_ref(v___x_483_);
v_tag_504_ = 1;
struct lean_results_1 _res = {v___y_491_, v_tag_504_};
return _res;
}
}
else
{
lean_object* v___x_505_; uint8_t v_tag_506_; 
lean_dec_ref(v___x_483_);
v___x_505_ = ((lean_object*)(l_Lean_Meta_Simp_mkSimpDiagSummary___closed__3));
v_tag_506_ = 0;
struct lean_results_1 _res = {v___x_505_, v_tag_506_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkSimpDiagSummary___boxed(lean_object* v_counters_507_, lean_object* v_usedCounters_x3f_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_){
_start:
{
lean_object* v_res_514_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkSimpDiagSummary(v_counters_507_, v_usedCounters_x3f_508_, v_a_509_, v_a_510_, v_a_511_, v_a_512_);
v_res_514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_514_, 0, _res.v0);
}
lean_dec(v_a_512_);
lean_dec_ref(v_a_511_);
lean_dec(v_a_510_);
lean_dec_ref(v_a_509_);
lean_dec(v_usedCounters_x3f_508_);
lean_dec_ref(v_counters_507_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2(lean_object* v_00_u03b2_515_, lean_object* v_x_516_, lean_object* v_x_517_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___redArg(v_x_516_, v_x_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2___boxed(lean_object* v_00_u03b2_519_, lean_object* v_x_520_, lean_object* v_x_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2(v_00_u03b2_519_, v_x_520_, v_x_521_);
lean_dec_ref(v_x_521_);
lean_dec_ref(v_x_520_);
return v_res_522_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3(lean_object* v_usedCounters_x3f_523_, lean_object* v_as_524_, size_t v_sz_525_, size_t v_i_526_, lean_object* v_b_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg(v_usedCounters_x3f_523_, v_as_524_, v_sz_525_, v_i_526_, v_b_527_, v___y_531_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___boxed(lean_object* v_usedCounters_x3f_535_, lean_object* v_as_536_, lean_object* v_sz_537_, lean_object* v_i_538_, lean_object* v_b_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
size_t v_sz_boxed_545_; size_t v_i_boxed_546_; lean_object* v_res_547_; 
v_sz_boxed_545_ = lean_unbox_usize(v_sz_537_);
lean_dec(v_sz_537_);
v_i_boxed_546_ = lean_unbox_usize(v_i_538_);
lean_dec(v_i_538_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3(v_usedCounters_x3f_535_, v_as_536_, v_sz_boxed_545_, v_i_boxed_546_, v_b_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_);
v_res_547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_547_, 0, _res.v0);
}
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec_ref(v_as_536_);
lean_dec(v_usedCounters_x3f_535_);
return v_res_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1(lean_object* v_00_u03c3_548_, lean_object* v_00_u03b2_549_, lean_object* v_map_550_, lean_object* v_init_551_, lean_object* v_f_552_){
_start:
{
lean_object* v___x_553_; 
v___x_553_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___redArg(v_map_550_, v_init_551_, v_f_552_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1___boxed(lean_object* v_00_u03c3_554_, lean_object* v_00_u03b2_555_, lean_object* v_map_556_, lean_object* v_init_557_, lean_object* v_f_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1(v_00_u03c3_554_, v_00_u03b2_555_, v_map_556_, v_init_557_, v_f_558_);
lean_dec_ref(v_map_556_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2(lean_object* v_lt_560_, lean_object* v_n_561_, lean_object* v_as_562_, size_t v_lo_563_, size_t v_hi_564_, size_t v_i_565_, size_t v_k_566_, lean_object* v_hli_567_, lean_object* v_hik_568_, lean_object* v_hkh_569_, lean_object* v_hhn_570_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___redArg(v_lt_560_, v_as_562_, v_lo_563_, v_hi_564_, v_i_565_, v_k_566_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2___boxed(lean_object* v_lt_572_, lean_object* v_n_573_, lean_object* v_as_574_, lean_object* v_lo_575_, lean_object* v_hi_576_, lean_object* v_i_577_, lean_object* v_k_578_, lean_object* v_hli_579_, lean_object* v_hik_580_, lean_object* v_hkh_581_, lean_object* v_hhn_582_){
_start:
{
size_t v_lo_boxed_583_; size_t v_hi_boxed_584_; size_t v_i_boxed_585_; size_t v_k_boxed_586_; lean_object* v_res_587_; 
v_lo_boxed_583_ = lean_unbox_usize(v_lo_575_);
lean_dec(v_lo_575_);
v_hi_boxed_584_ = lean_unbox_usize(v_hi_576_);
lean_dec(v_hi_576_);
v_i_boxed_585_ = lean_unbox_usize(v_i_577_);
lean_dec(v_i_577_);
v_k_boxed_586_ = lean_unbox_usize(v_k_578_);
lean_dec(v_k_578_);
v_res_587_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__2(v_lt_572_, v_n_573_, v_as_574_, v_lo_boxed_583_, v_hi_boxed_584_, v_i_boxed_585_, v_k_boxed_586_, v_hli_579_, v_hik_580_, v_hkh_581_, v_hhn_582_);
lean_dec(v_n_573_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4(lean_object* v_00_u03b2_588_, lean_object* v_x_589_, size_t v_x_590_, lean_object* v_x_591_){
_start:
{
lean_object* v___x_592_; 
v___x_592_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___redArg(v_x_589_, v_x_590_, v_x_591_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4___boxed(lean_object* v_00_u03b2_593_, lean_object* v_x_594_, lean_object* v_x_595_, lean_object* v_x_596_){
_start:
{
size_t v_x_3308__boxed_597_; lean_object* v_res_598_; 
v_x_3308__boxed_597_ = lean_unbox_usize(v_x_595_);
lean_dec(v_x_595_);
v_res_598_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4(v_00_u03b2_593_, v_x_594_, v_x_3308__boxed_597_, v_x_596_);
lean_dec_ref(v_x_596_);
lean_dec_ref(v_x_594_);
return v_res_598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2___redArg(lean_object* v_map_599_, lean_object* v_f_600_, lean_object* v_init_601_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg(v_f_600_, v_map_599_, v_init_601_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_map_604_, lean_object* v_f_605_, lean_object* v_init_606_){
_start:
{
lean_object* v_res_607_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2___redArg(v_map_604_, v_f_605_, v_init_606_);
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
lean_dec_ref(v_map_604_);
return v_res_607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2(lean_object* v_00_u03c3_608_, lean_object* v_00_u03c3_609_, lean_object* v_00_u03b2_610_, lean_object* v_map_611_, lean_object* v_f_612_, lean_object* v_init_613_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg(v_f_612_, v_map_611_, v_init_613_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03c3_616_, lean_object* v_00_u03c3_617_, lean_object* v_00_u03b2_618_, lean_object* v_map_619_, lean_object* v_f_620_, lean_object* v_init_621_){
_start:
{
lean_object* v_res_622_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2(v_00_u03c3_616_, v_00_u03c3_617_, v_00_u03b2_618_, v_map_619_, v_f_620_, v_init_621_);
v_res_622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_622_, 0, _res.v0);
}
lean_dec_ref(v_map_619_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_623_, lean_object* v_keys_624_, lean_object* v_vals_625_, lean_object* v_heq_626_, lean_object* v_k_627_, lean_object* v_miss_628_, size_t v_i_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___redArg(v_keys_624_, v_vals_625_, v_k_627_, v_miss_628_, v_i_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b2_631_, lean_object* v_keys_632_, lean_object* v_vals_633_, lean_object* v_heq_634_, lean_object* v_k_635_, lean_object* v_miss_636_, lean_object* v_i_637_){
_start:
{
size_t v_i_boxed_638_; lean_object* v_res_639_; 
v_i_boxed_638_ = lean_unbox_usize(v_i_637_);
lean_dec(v_i_637_);
v_res_639_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__2_spec__4_spec__6(v_00_u03b2_631_, v_keys_632_, v_vals_633_, v_heq_634_, v_k_635_, v_miss_636_, v_i_boxed_638_);
lean_dec(v_miss_636_);
lean_dec_ref(v_k_635_);
lean_dec_ref(v_vals_633_);
lean_dec_ref(v_keys_632_);
return v_res_639_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5(lean_object* v_00_u03c3_640_, lean_object* v_00_u03c3_641_, lean_object* v_00_u03b1_642_, lean_object* v_00_u03b2_643_, lean_object* v_f_644_, lean_object* v_x_645_, lean_object* v_x_646_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___redArg(v_f_644_, v_x_645_, v_x_646_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03c3_649_, lean_object* v_00_u03c3_650_, lean_object* v_00_u03b1_651_, lean_object* v_00_u03b2_652_, lean_object* v_f_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
lean_object* v_res_656_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5(v_00_u03c3_649_, v_00_u03c3_650_, v_00_u03b1_651_, v_00_u03b2_652_, v_f_653_, v_x_654_, v_x_655_);
v_res_656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_656_, 0, _res.v0);
}
lean_dec_ref(v_x_654_);
return v_res_656_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8(lean_object* v_00_u03b1_657_, lean_object* v_00_u03b2_658_, lean_object* v_00_u03c3_659_, lean_object* v_00_u03c3_660_, lean_object* v_f_661_, lean_object* v_as_662_, size_t v_i_663_, size_t v_stop_664_, lean_object* v_b_665_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___redArg(v_f_661_, v_as_662_, v_i_663_, v_stop_664_, v_b_665_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8___boxed(lean_object* v_00_u03b1_668_, lean_object* v_00_u03b2_669_, lean_object* v_00_u03c3_670_, lean_object* v_00_u03c3_671_, lean_object* v_f_672_, lean_object* v_as_673_, lean_object* v_i_674_, lean_object* v_stop_675_, lean_object* v_b_676_){
_start:
{
size_t v_i_boxed_677_; size_t v_stop_boxed_678_; lean_object* v_res_679_; 
v_i_boxed_677_ = lean_unbox_usize(v_i_674_);
lean_dec(v_i_674_);
v_stop_boxed_678_ = lean_unbox_usize(v_stop_675_);
lean_dec(v_stop_675_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__8(v_00_u03b1_668_, v_00_u03b2_669_, v_00_u03c3_670_, v_00_u03c3_671_, v_f_672_, v_as_673_, v_i_boxed_677_, v_stop_boxed_678_, v_b_676_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec_ref(v_as_673_);
return v_res_679_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9(lean_object* v_00_u03c3_680_, lean_object* v_00_u03c3_681_, lean_object* v_00_u03b1_682_, lean_object* v_00_u03b2_683_, lean_object* v_f_684_, lean_object* v_keys_685_, lean_object* v_vals_686_, lean_object* v_heq_687_, lean_object* v_i_688_, lean_object* v_acc_689_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___redArg(v_f_684_, v_keys_685_, v_vals_686_, v_i_688_, v_acc_689_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9___boxed(lean_object* v_00_u03c3_692_, lean_object* v_00_u03c3_693_, lean_object* v_00_u03b1_694_, lean_object* v_00_u03b2_695_, lean_object* v_f_696_, lean_object* v_keys_697_, lean_object* v_vals_698_, lean_object* v_heq_699_, lean_object* v_i_700_, lean_object* v_acc_701_){
_start:
{
lean_object* v_res_702_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_collectAboveThreshold___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__1_spec__1_spec__2_spec__5_spec__9(v_00_u03c3_692_, v_00_u03c3_693_, v_00_u03b1_694_, v_00_u03b2_695_, v_f_696_, v_keys_697_, v_vals_698_, v_heq_699_, v_i_700_, v_acc_701_);
v_res_702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_702_, 0, _res.v0);
}
lean_dec_ref(v_vals_698_);
lean_dec_ref(v_keys_697_);
return v_res_702_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__0));
v___x_705_ = l_Lean_stringToMessageData(v___x_704_);
return v___x_705_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_as_706_, size_t v_sz_707_, size_t v_i_708_, lean_object* v_b_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
uint8_t v___x_713_; 
v___x_713_ = lean_usize_dec_lt(v_i_708_, v_sz_707_);
if (v___x_713_ == 0)
{
uint8_t v_tag_714_; 
v_tag_714_ = 0;
struct lean_results_1 _res = {v_b_709_, v_tag_714_};
return _res;
}
else
{
lean_object* v_snd_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_746_; 
v_snd_715_ = lean_ctor_get(v_b_709_, 1);
v_isSharedCheck_746_ = !lean_is_exclusive(v_b_709_);
if (v_isSharedCheck_746_ == 0)
{
lean_object* v_unused_747_; 
v_unused_747_ = lean_ctor_get(v_b_709_, 0);
lean_dec(v_unused_747_);
v___x_717_ = v_b_709_;
v_isShared_718_ = v_isSharedCheck_746_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_snd_715_);
lean_dec(v_b_709_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_746_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v_a_719_; lean_object* v_keys_720_; lean_object* v_origin_721_; lean_object* v_data_722_; lean_object* v___x_723_; lean_object* v___y_724_; uint8_t v___y_725_; 
v_a_719_ = lean_array_uget_borrowed(v_as_706_, v_i_708_);
v_keys_720_ = lean_ctor_get(v_a_719_, 0);
v_origin_721_ = lean_ctor_get(v_a_719_, 4);
v_data_722_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
v___x_723_ = lean_box(0);
lean_inc_ref(v_origin_721_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(v_origin_721_, v___y_711_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
if (v___y_725_ == 0)
{
lean_object* v___y_726_; uint8_t v___y_727_; 
lean_inc_ref(v_keys_720_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_keysAsPattern(v_keys_720_, v___y_710_, v___y_711_);
v___y_726_ = _res.v0;
v___y_727_ = _res.v1;
}
if (v___y_727_ == 0)
{
lean_object* v___x_728_; double v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_738_; 
v___x_728_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2));
v___x_729_ = lean_float_of_bits(0ULL);
v___x_730_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3));
v___x_731_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_731_, 0, v___x_728_);
lean_ctor_set(v___x_731_, 1, v___x_723_);
lean_ctor_set(v___x_731_, 2, v___x_730_);
lean_ctor_set_float(v___x_731_, sizeof(void*)*3, v___x_729_);
lean_ctor_set_float(v___x_731_, sizeof(void*)*3 + 8, v___x_729_);
lean_ctor_set_uint8(v___x_731_, sizeof(void*)*3 + 16, v___x_713_);
v___x_732_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1);
v___x_733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_733_, 0, v___y_724_);
lean_ctor_set(v___x_733_, 1, v___x_732_);
v___x_734_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
lean_ctor_set(v___x_734_, 1, v___y_726_);
v___x_735_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_735_, 0, v___x_731_);
lean_ctor_set(v___x_735_, 1, v___x_734_);
lean_ctor_set(v___x_735_, 2, v_data_722_);
v___x_736_ = lean_array_push(v_snd_715_, v___x_735_);
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 1, v___x_736_);
lean_ctor_set(v___x_717_, 0, v___x_723_);
v___x_738_ = v___x_717_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v___x_723_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v___x_736_);
v___x_738_ = v_reuseFailAlloc_743_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
size_t v___x_739_; size_t v___x_740_; 
v___x_739_ = ((size_t)1ULL);
v___x_740_ = lean_usize_add(v_i_708_, v___x_739_);
v_i_708_ = v___x_740_;
v_b_709_ = v___x_738_;
goto _start;
}
}
else
{
uint8_t v_tag_744_; 
lean_dec(v___y_724_);
lean_del_object(v___x_717_);
lean_dec(v_snd_715_);
v_tag_744_ = 1;
struct lean_results_1 _res = {v___y_726_, v_tag_744_};
return _res;
}
}
else
{
uint8_t v_tag_745_; 
lean_del_object(v___x_717_);
lean_dec(v_snd_715_);
v_tag_745_ = 1;
struct lean_results_1 _res = {v___y_724_, v_tag_745_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_as_748_, lean_object* v_sz_749_, lean_object* v_i_750_, lean_object* v_b_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
size_t v_sz_boxed_755_; size_t v_i_boxed_756_; lean_object* v_res_757_; 
v_sz_boxed_755_ = lean_unbox_usize(v_sz_749_);
lean_dec(v_sz_749_);
v_i_boxed_756_ = lean_unbox_usize(v_i_750_);
lean_dec(v_i_750_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg(v_as_748_, v_sz_boxed_755_, v_i_boxed_756_, v_b_751_, v___y_752_, v___y_753_);
v_res_757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_757_, 0, _res.v0);
}
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec_ref(v_as_748_);
return v_res_757_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2(lean_object* v_as_758_, size_t v_sz_759_, size_t v_i_760_, lean_object* v_b_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
uint8_t v___x_767_; 
v___x_767_ = lean_usize_dec_lt(v_i_760_, v_sz_759_);
if (v___x_767_ == 0)
{
uint8_t v_tag_768_; 
v_tag_768_ = 0;
struct lean_results_1 _res = {v_b_761_, v_tag_768_};
return _res;
}
else
{
lean_object* v_snd_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_800_; 
v_snd_769_ = lean_ctor_get(v_b_761_, 1);
v_isSharedCheck_800_ = !lean_is_exclusive(v_b_761_);
if (v_isSharedCheck_800_ == 0)
{
lean_object* v_unused_801_; 
v_unused_801_ = lean_ctor_get(v_b_761_, 0);
lean_dec(v_unused_801_);
v___x_771_ = v_b_761_;
v_isShared_772_ = v_isSharedCheck_800_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_snd_769_);
lean_dec(v_b_761_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_800_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v_a_773_; lean_object* v_keys_774_; lean_object* v_origin_775_; lean_object* v_data_776_; lean_object* v___x_777_; lean_object* v___y_778_; uint8_t v___y_779_; 
v_a_773_ = lean_array_uget_borrowed(v_as_758_, v_i_760_);
v_keys_774_ = lean_ctor_get(v_a_773_, 0);
v_origin_775_ = lean_ctor_get(v_a_773_, 4);
v_data_776_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
v___x_777_ = lean_box(0);
lean_inc_ref(v_origin_775_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(v_origin_775_, v___y_765_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
lean_object* v___y_780_; uint8_t v___y_781_; 
lean_inc_ref(v_keys_774_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_keysAsPattern(v_keys_774_, v___y_764_, v___y_765_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
if (v___y_781_ == 0)
{
lean_object* v___x_782_; double v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_792_; 
v___x_782_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2));
v___x_783_ = lean_float_of_bits(0ULL);
v___x_784_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3));
v___x_785_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_785_, 0, v___x_782_);
lean_ctor_set(v___x_785_, 1, v___x_777_);
lean_ctor_set(v___x_785_, 2, v___x_784_);
lean_ctor_set_float(v___x_785_, sizeof(void*)*3, v___x_783_);
lean_ctor_set_float(v___x_785_, sizeof(void*)*3 + 8, v___x_783_);
lean_ctor_set_uint8(v___x_785_, sizeof(void*)*3 + 16, v___x_767_);
v___x_786_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1);
v___x_787_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_787_, 0, v___y_778_);
lean_ctor_set(v___x_787_, 1, v___x_786_);
v___x_788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_788_, 0, v___x_787_);
lean_ctor_set(v___x_788_, 1, v___y_780_);
v___x_789_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_789_, 0, v___x_785_);
lean_ctor_set(v___x_789_, 1, v___x_788_);
lean_ctor_set(v___x_789_, 2, v_data_776_);
v___x_790_ = lean_array_push(v_snd_769_, v___x_789_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 1, v___x_790_);
lean_ctor_set(v___x_771_, 0, v___x_777_);
v___x_792_ = v___x_771_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v___x_777_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v___x_790_);
v___x_792_ = v_reuseFailAlloc_797_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
size_t v___x_793_; size_t v___x_794_; 
v___x_793_ = ((size_t)1ULL);
v___x_794_ = lean_usize_add(v_i_760_, v___x_793_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg(v_as_758_, v_sz_759_, v___x_794_, v___x_792_, v___y_764_, v___y_765_);
}
}
else
{
uint8_t v_tag_798_; 
lean_dec(v___y_778_);
lean_del_object(v___x_771_);
lean_dec(v_snd_769_);
v_tag_798_ = 1;
struct lean_results_1 _res = {v___y_780_, v_tag_798_};
return _res;
}
}
else
{
uint8_t v_tag_799_; 
lean_del_object(v___x_771_);
lean_dec(v_snd_769_);
v_tag_799_ = 1;
struct lean_results_1 _res = {v___y_778_, v_tag_799_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2___boxed(lean_object* v_as_802_, lean_object* v_sz_803_, lean_object* v_i_804_, lean_object* v_b_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_){
_start:
{
size_t v_sz_boxed_811_; size_t v_i_boxed_812_; lean_object* v_res_813_; 
v_sz_boxed_811_ = lean_unbox_usize(v_sz_803_);
lean_dec(v_sz_803_);
v_i_boxed_812_ = lean_unbox_usize(v_i_804_);
lean_dec(v_i_804_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2(v_as_802_, v_sz_boxed_811_, v_i_boxed_812_, v_b_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_);
v_res_813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_813_, 0, _res.v0);
}
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_806_);
lean_dec_ref(v_as_802_);
return v_res_813_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0(lean_object* v_init_814_, lean_object* v_n_815_, lean_object* v_b_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_){
_start:
{
if (lean_ptr_tag(v_n_815_) == 0)
{
lean_object* v_cs_822_; lean_object* v___x_823_; lean_object* v___x_824_; size_t v_sz_825_; size_t v___x_826_; lean_object* v___y_827_; uint8_t v___y_828_; 
v_cs_822_ = lean_ctor_get(v_n_815_, 0);
v___x_823_ = lean_box(0);
v___x_824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v_b_816_);
v_sz_825_ = lean_array_size(v_cs_822_);
v___x_826_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__1(v_init_814_, v_cs_822_, v_sz_825_, v___x_826_, v___x_824_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
v___y_827_ = _res.v0;
v___y_828_ = _res.v1;
}
if (v___y_828_ == 0)
{
lean_object* v_fst_829_; 
v_fst_829_ = lean_ctor_get(v___y_827_, 0);
if (!lean_is_scalar(v_fst_829_))
{
lean_object* v_val_833_; uint8_t v_tag_834_; 
lean_inc_ref(v_fst_829_);
lean_dec(v___y_827_);
v_val_833_ = lean_ctor_get(v_fst_829_, 0);
lean_inc(v_val_833_);
lean_dec_ref_known(v_fst_829_, 1);
v_tag_834_ = 0;
struct lean_results_1 _res = {v_val_833_, v_tag_834_};
return _res;
}
else
{
lean_object* v_snd_830_; lean_object* v___x_831_; uint8_t v_tag_832_; 
v_snd_830_ = lean_ctor_get(v___y_827_, 1);
lean_inc(v_snd_830_);
lean_dec(v___y_827_);
v___x_831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_831_, 0, v_snd_830_);
v_tag_832_ = 0;
struct lean_results_1 _res = {v___x_831_, v_tag_832_};
return _res;
}
}
else
{
uint8_t v_tag_835_; 
v_tag_835_ = 1;
struct lean_results_1 _res = {v___y_827_, v_tag_835_};
return _res;
}
}
else
{
lean_object* v_vs_836_; lean_object* v___x_837_; lean_object* v___x_838_; size_t v_sz_839_; size_t v___x_840_; lean_object* v___y_841_; uint8_t v___y_842_; 
v_vs_836_ = lean_ctor_get(v_n_815_, 0);
v___x_837_ = lean_box(0);
v___x_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_837_);
lean_ctor_set(v___x_838_, 1, v_b_816_);
v_sz_839_ = lean_array_size(v_vs_836_);
v___x_840_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2(v_vs_836_, v_sz_839_, v___x_840_, v___x_838_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
v___y_841_ = _res.v0;
v___y_842_ = _res.v1;
}
if (v___y_842_ == 0)
{
lean_object* v_fst_843_; 
v_fst_843_ = lean_ctor_get(v___y_841_, 0);
if (!lean_is_scalar(v_fst_843_))
{
lean_object* v_val_847_; uint8_t v_tag_848_; 
lean_inc_ref(v_fst_843_);
lean_dec(v___y_841_);
v_val_847_ = lean_ctor_get(v_fst_843_, 0);
lean_inc(v_val_847_);
lean_dec_ref_known(v_fst_843_, 1);
v_tag_848_ = 0;
struct lean_results_1 _res = {v_val_847_, v_tag_848_};
return _res;
}
else
{
lean_object* v_snd_844_; lean_object* v___x_845_; uint8_t v_tag_846_; 
v_snd_844_ = lean_ctor_get(v___y_841_, 1);
lean_inc(v_snd_844_);
lean_dec(v___y_841_);
v___x_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_845_, 0, v_snd_844_);
v_tag_846_ = 0;
struct lean_results_1 _res = {v___x_845_, v_tag_846_};
return _res;
}
}
else
{
uint8_t v_tag_849_; 
v_tag_849_ = 1;
struct lean_results_1 _res = {v___y_841_, v_tag_849_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__1(lean_object* v_init_850_, lean_object* v_as_851_, size_t v_sz_852_, size_t v_i_853_, lean_object* v_b_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
uint8_t v___x_860_; 
v___x_860_ = lean_usize_dec_lt(v_i_853_, v_sz_852_);
if (v___x_860_ == 0)
{
uint8_t v_tag_861_; 
v_tag_861_ = 0;
struct lean_results_1 _res = {v_b_854_, v_tag_861_};
return _res;
}
else
{
lean_object* v_snd_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_884_; 
v_snd_862_ = lean_ctor_get(v_b_854_, 1);
v_isSharedCheck_884_ = !lean_is_exclusive(v_b_854_);
if (v_isSharedCheck_884_ == 0)
{
lean_object* v_unused_885_; 
v_unused_885_ = lean_ctor_get(v_b_854_, 0);
lean_dec(v_unused_885_);
v___x_864_ = v_b_854_;
v_isShared_865_ = v_isSharedCheck_884_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_snd_862_);
lean_dec(v_b_854_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_884_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v___x_866_; lean_object* v_a_867_; lean_object* v___y_868_; uint8_t v___y_869_; 
v___x_866_ = lean_box(0);
v_a_867_ = lean_array_uget_borrowed(v_as_851_, v_i_853_);
lean_inc(v_snd_862_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0(v_init_850_, v_a_867_, v_snd_862_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
if (v___y_869_ == 0)
{
if (lean_obj_tag(v___y_868_) == 0)
{
lean_object* v___x_870_; lean_object* v___x_872_; 
v___x_870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_870_, 0, v___y_868_);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 0, v___x_870_);
v___x_872_ = v___x_864_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v___x_870_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_snd_862_);
v___x_872_ = v_reuseFailAlloc_874_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
uint8_t v_tag_873_; 
v_tag_873_ = 0;
struct lean_results_1 _res = {v___x_872_, v_tag_873_};
return _res;
}
}
else
{
lean_object* v_a_875_; lean_object* v___x_877_; 
lean_dec(v_snd_862_);
v_a_875_ = lean_ctor_get(v___y_868_, 0);
lean_inc(v_a_875_);
lean_dec_ref_known(v___y_868_, 1);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 1, v_a_875_);
lean_ctor_set(v___x_864_, 0, v___x_866_);
v___x_877_ = v___x_864_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_866_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v_a_875_);
v___x_877_ = v_reuseFailAlloc_882_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
size_t v___x_878_; size_t v___x_879_; 
v___x_878_ = ((size_t)1ULL);
v___x_879_ = lean_usize_add(v_i_853_, v___x_878_);
v_i_853_ = v___x_879_;
v_b_854_ = v___x_877_;
goto _start;
}
}
}
else
{
uint8_t v_tag_883_; 
lean_del_object(v___x_864_);
lean_dec(v_snd_862_);
v_tag_883_ = 1;
struct lean_results_1 _res = {v___y_868_, v_tag_883_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__1___boxed(lean_object* v_init_886_, lean_object* v_as_887_, lean_object* v_sz_888_, lean_object* v_i_889_, lean_object* v_b_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
size_t v_sz_boxed_896_; size_t v_i_boxed_897_; lean_object* v_res_898_; 
v_sz_boxed_896_ = lean_unbox_usize(v_sz_888_);
lean_dec(v_sz_888_);
v_i_boxed_897_ = lean_unbox_usize(v_i_889_);
lean_dec(v_i_889_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__1(v_init_886_, v_as_887_, v_sz_boxed_896_, v_i_boxed_897_, v_b_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_);
v_res_898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_898_, 0, _res.v0);
}
lean_dec(v___y_894_);
lean_dec_ref(v___y_893_);
lean_dec(v___y_892_);
lean_dec_ref(v___y_891_);
lean_dec_ref(v_as_887_);
lean_dec_ref(v_init_886_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0___boxed(lean_object* v_init_899_, lean_object* v_n_900_, lean_object* v_b_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_){
_start:
{
lean_object* v_res_907_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0(v_init_899_, v_n_900_, v_b_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_);
v_res_907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_907_, 0, _res.v0);
}
lean_dec(v___y_905_);
lean_dec_ref(v___y_904_);
lean_dec(v___y_903_);
lean_dec_ref(v___y_902_);
lean_dec_ref(v_n_900_);
lean_dec_ref(v_init_899_);
return v_res_907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___redArg(lean_object* v_as_908_, size_t v_sz_909_, size_t v_i_910_, lean_object* v_b_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
uint8_t v___x_915_; 
v___x_915_ = lean_usize_dec_lt(v_i_910_, v_sz_909_);
if (v___x_915_ == 0)
{
uint8_t v_tag_916_; 
v_tag_916_ = 0;
struct lean_results_1 _res = {v_b_911_, v_tag_916_};
return _res;
}
else
{
lean_object* v_snd_917_; lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_948_; 
v_snd_917_ = lean_ctor_get(v_b_911_, 1);
v_isSharedCheck_948_ = !lean_is_exclusive(v_b_911_);
if (v_isSharedCheck_948_ == 0)
{
lean_object* v_unused_949_; 
v_unused_949_ = lean_ctor_get(v_b_911_, 0);
lean_dec(v_unused_949_);
v___x_919_ = v_b_911_;
v_isShared_920_ = v_isSharedCheck_948_;
goto v_resetjp_918_;
}
else
{
lean_inc(v_snd_917_);
lean_dec(v_b_911_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_948_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v_a_921_; lean_object* v_keys_922_; lean_object* v_origin_923_; lean_object* v_data_924_; lean_object* v___x_925_; lean_object* v___y_926_; uint8_t v___y_927_; 
v_a_921_ = lean_array_uget_borrowed(v_as_908_, v_i_910_);
v_keys_922_ = lean_ctor_get(v_a_921_, 0);
v_origin_923_ = lean_ctor_get(v_a_921_, 4);
v_data_924_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
v___x_925_ = lean_box(0);
lean_inc_ref(v_origin_923_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(v_origin_923_, v___y_913_);
v___y_926_ = _res.v0;
v___y_927_ = _res.v1;
}
if (v___y_927_ == 0)
{
lean_object* v___y_928_; uint8_t v___y_929_; 
lean_inc_ref(v_keys_922_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_keysAsPattern(v_keys_922_, v___y_912_, v___y_913_);
v___y_928_ = _res.v0;
v___y_929_ = _res.v1;
}
if (v___y_929_ == 0)
{
lean_object* v___x_930_; double v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_940_; 
v___x_930_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2));
v___x_931_ = lean_float_of_bits(0ULL);
v___x_932_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3));
v___x_933_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_933_, 0, v___x_930_);
lean_ctor_set(v___x_933_, 1, v___x_925_);
lean_ctor_set(v___x_933_, 2, v___x_932_);
lean_ctor_set_float(v___x_933_, sizeof(void*)*3, v___x_931_);
lean_ctor_set_float(v___x_933_, sizeof(void*)*3 + 8, v___x_931_);
lean_ctor_set_uint8(v___x_933_, sizeof(void*)*3 + 16, v___x_915_);
v___x_934_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1);
v___x_935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_935_, 0, v___y_926_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_935_);
lean_ctor_set(v___x_936_, 1, v___y_928_);
v___x_937_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_937_, 0, v___x_933_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
lean_ctor_set(v___x_937_, 2, v_data_924_);
v___x_938_ = lean_array_push(v_snd_917_, v___x_937_);
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 1, v___x_938_);
lean_ctor_set(v___x_919_, 0, v___x_925_);
v___x_940_ = v___x_919_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v___x_925_);
lean_ctor_set(v_reuseFailAlloc_945_, 1, v___x_938_);
v___x_940_ = v_reuseFailAlloc_945_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
size_t v___x_941_; size_t v___x_942_; 
v___x_941_ = ((size_t)1ULL);
v___x_942_ = lean_usize_add(v_i_910_, v___x_941_);
v_i_910_ = v___x_942_;
v_b_911_ = v___x_940_;
goto _start;
}
}
else
{
uint8_t v_tag_946_; 
lean_dec(v___y_926_);
lean_del_object(v___x_919_);
lean_dec(v_snd_917_);
v_tag_946_ = 1;
struct lean_results_1 _res = {v___y_928_, v_tag_946_};
return _res;
}
}
else
{
uint8_t v_tag_947_; 
lean_del_object(v___x_919_);
lean_dec(v_snd_917_);
v_tag_947_ = 1;
struct lean_results_1 _res = {v___y_926_, v_tag_947_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_as_950_, lean_object* v_sz_951_, lean_object* v_i_952_, lean_object* v_b_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
size_t v_sz_boxed_957_; size_t v_i_boxed_958_; lean_object* v_res_959_; 
v_sz_boxed_957_ = lean_unbox_usize(v_sz_951_);
lean_dec(v_sz_951_);
v_i_boxed_958_ = lean_unbox_usize(v_i_952_);
lean_dec(v_i_952_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___redArg(v_as_950_, v_sz_boxed_957_, v_i_boxed_958_, v_b_953_, v___y_954_, v___y_955_);
v_res_959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_959_, 0, _res.v0);
}
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec_ref(v_as_950_);
return v_res_959_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1(lean_object* v_as_960_, size_t v_sz_961_, size_t v_i_962_, lean_object* v_b_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
uint8_t v___x_969_; 
v___x_969_ = lean_usize_dec_lt(v_i_962_, v_sz_961_);
if (v___x_969_ == 0)
{
uint8_t v_tag_970_; 
v_tag_970_ = 0;
struct lean_results_1 _res = {v_b_963_, v_tag_970_};
return _res;
}
else
{
lean_object* v_snd_971_; lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_1002_; 
v_snd_971_ = lean_ctor_get(v_b_963_, 1);
v_isSharedCheck_1002_ = !lean_is_exclusive(v_b_963_);
if (v_isSharedCheck_1002_ == 0)
{
lean_object* v_unused_1003_; 
v_unused_1003_ = lean_ctor_get(v_b_963_, 0);
lean_dec(v_unused_1003_);
v___x_973_ = v_b_963_;
v_isShared_974_ = v_isSharedCheck_1002_;
goto v_resetjp_972_;
}
else
{
lean_inc(v_snd_971_);
lean_dec(v_b_963_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_1002_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v_a_975_; lean_object* v_keys_976_; lean_object* v_origin_977_; lean_object* v_data_978_; lean_object* v___x_979_; lean_object* v___y_980_; uint8_t v___y_981_; 
v_a_975_ = lean_array_uget_borrowed(v_as_960_, v_i_962_);
v_keys_976_ = lean_ctor_get(v_a_975_, 0);
v_origin_977_ = lean_ctor_get(v_a_975_, 4);
v_data_978_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
v___x_979_ = lean_box(0);
lean_inc_ref(v_origin_977_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_originToKey___redArg(v_origin_977_, v___y_967_);
v___y_980_ = _res.v0;
v___y_981_ = _res.v1;
}
if (v___y_981_ == 0)
{
lean_object* v___y_982_; uint8_t v___y_983_; 
lean_inc_ref(v_keys_976_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_keysAsPattern(v_keys_976_, v___y_966_, v___y_967_);
v___y_982_ = _res.v0;
v___y_983_ = _res.v1;
}
if (v___y_983_ == 0)
{
lean_object* v___x_984_; double v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_994_; 
v___x_984_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2));
v___x_985_ = lean_float_of_bits(0ULL);
v___x_986_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3));
v___x_987_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_987_, 0, v___x_984_);
lean_ctor_set(v___x_987_, 1, v___x_979_);
lean_ctor_set(v___x_987_, 2, v___x_986_);
lean_ctor_set_float(v___x_987_, sizeof(void*)*3, v___x_985_);
lean_ctor_set_float(v___x_987_, sizeof(void*)*3 + 8, v___x_985_);
lean_ctor_set_uint8(v___x_987_, sizeof(void*)*3 + 16, v___x_969_);
v___x_988_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg___closed__1);
v___x_989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_989_, 0, v___y_980_);
lean_ctor_set(v___x_989_, 1, v___x_988_);
v___x_990_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
lean_ctor_set(v___x_990_, 1, v___y_982_);
v___x_991_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_991_, 0, v___x_987_);
lean_ctor_set(v___x_991_, 1, v___x_990_);
lean_ctor_set(v___x_991_, 2, v_data_978_);
v___x_992_ = lean_array_push(v_snd_971_, v___x_991_);
if (v_isShared_974_ == 0)
{
lean_ctor_set(v___x_973_, 1, v___x_992_);
lean_ctor_set(v___x_973_, 0, v___x_979_);
v___x_994_ = v___x_973_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_999_, 1, v___x_992_);
v___x_994_ = v_reuseFailAlloc_999_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
size_t v___x_995_; size_t v___x_996_; 
v___x_995_ = ((size_t)1ULL);
v___x_996_ = lean_usize_add(v_i_962_, v___x_995_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___redArg(v_as_960_, v_sz_961_, v___x_996_, v___x_994_, v___y_966_, v___y_967_);
}
}
else
{
uint8_t v_tag_1000_; 
lean_dec(v___y_980_);
lean_del_object(v___x_973_);
lean_dec(v_snd_971_);
v_tag_1000_ = 1;
struct lean_results_1 _res = {v___y_982_, v_tag_1000_};
return _res;
}
}
else
{
uint8_t v_tag_1001_; 
lean_del_object(v___x_973_);
lean_dec(v_snd_971_);
v_tag_1001_ = 1;
struct lean_results_1 _res = {v___y_980_, v_tag_1001_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1___boxed(lean_object* v_as_1004_, lean_object* v_sz_1005_, lean_object* v_i_1006_, lean_object* v_b_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
size_t v_sz_boxed_1013_; size_t v_i_boxed_1014_; lean_object* v_res_1015_; 
v_sz_boxed_1013_ = lean_unbox_usize(v_sz_1005_);
lean_dec(v_sz_1005_);
v_i_boxed_1014_ = lean_unbox_usize(v_i_1006_);
lean_dec(v_i_1006_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1(v_as_1004_, v_sz_boxed_1013_, v_i_boxed_1014_, v_b_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_);
v_res_1015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1015_, 0, _res.v0);
}
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec_ref(v_as_1004_);
return v_res_1015_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0(lean_object* v_t_1016_, lean_object* v_init_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v_root_1023_; lean_object* v_tail_1024_; lean_object* v___y_1025_; uint8_t v___y_1026_; 
v_root_1023_ = lean_ctor_get(v_t_1016_, 0);
v_tail_1024_ = lean_ctor_get(v_t_1016_, 1);
lean_inc_ref(v_init_1017_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0(v_init_1017_, v_root_1023_, v_init_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
v___y_1025_ = _res.v0;
v___y_1026_ = _res.v1;
}
lean_dec_ref(v_init_1017_);
if (v___y_1026_ == 0)
{
if (lean_obj_tag(v___y_1025_) == 0)
{
lean_object* v_a_1027_; uint8_t v_tag_1028_; 
v_a_1027_ = lean_ctor_get(v___y_1025_, 0);
lean_inc(v_a_1027_);
lean_dec_ref_known(v___y_1025_, 1);
v_tag_1028_ = 0;
struct lean_results_1 _res = {v_a_1027_, v_tag_1028_};
return _res;
}
else
{
lean_object* v_a_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; size_t v_sz_1032_; size_t v___x_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; 
v_a_1029_ = lean_ctor_get(v___y_1025_, 0);
lean_inc(v_a_1029_);
lean_dec_ref_known(v___y_1025_, 1);
v___x_1030_ = lean_box(0);
v___x_1031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
lean_ctor_set(v___x_1031_, 1, v_a_1029_);
v_sz_1032_ = lean_array_size(v_tail_1024_);
v___x_1033_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1(v_tail_1024_, v_sz_1032_, v___x_1033_, v___x_1031_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
v___y_1034_ = _res.v0;
v___y_1035_ = _res.v1;
}
if (v___y_1035_ == 0)
{
lean_object* v_fst_1036_; 
v_fst_1036_ = lean_ctor_get(v___y_1034_, 0);
if (!lean_is_scalar(v_fst_1036_))
{
lean_object* v_val_1039_; uint8_t v_tag_1040_; 
lean_inc_ref(v_fst_1036_);
lean_dec(v___y_1034_);
v_val_1039_ = lean_ctor_get(v_fst_1036_, 0);
lean_inc(v_val_1039_);
lean_dec_ref_known(v_fst_1036_, 1);
v_tag_1040_ = 0;
struct lean_results_1 _res = {v_val_1039_, v_tag_1040_};
return _res;
}
else
{
lean_object* v_snd_1037_; uint8_t v_tag_1038_; 
v_snd_1037_ = lean_ctor_get(v___y_1034_, 1);
lean_inc(v_snd_1037_);
lean_dec(v___y_1034_);
v_tag_1038_ = 0;
struct lean_results_1 _res = {v_snd_1037_, v_tag_1038_};
return _res;
}
}
else
{
uint8_t v_tag_1041_; 
v_tag_1041_ = 1;
struct lean_results_1 _res = {v___y_1034_, v_tag_1041_};
return _res;
}
}
}
else
{
uint8_t v_tag_1042_; 
v_tag_1042_ = 1;
struct lean_results_1 _res = {v___y_1025_, v_tag_1042_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0___boxed(lean_object* v_t_1043_, lean_object* v_init_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
lean_object* v_res_1050_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0(v_t_1043_, v_init_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_);
v_res_1050_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1050_, 0, _res.v0);
}
lean_dec(v___y_1048_);
lean_dec_ref(v___y_1047_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec_ref(v_t_1043_);
return v_res_1050_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary(lean_object* v_thms_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_){
_start:
{
uint8_t v___x_1057_; 
v___x_1057_ = l_Lean_PersistentArray_isEmpty___redArg(v_thms_1051_);
if (v___x_1057_ == 0)
{
lean_object* v___x_1058_; lean_object* v_data_1059_; lean_object* v___y_1060_; uint8_t v___y_1061_; 
v___x_1058_ = lean_unsigned_to_nat(0u);
v_data_1059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0(v_thms_1051_, v_data_1059_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_);
v___y_1060_ = _res.v0;
v___y_1061_ = _res.v1;
}
if (v___y_1061_ == 0)
{
lean_object* v___x_1062_; uint8_t v_tag_1063_; 
v___x_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___y_1060_);
lean_ctor_set(v___x_1062_, 1, v___x_1058_);
v_tag_1063_ = 0;
struct lean_results_1 _res = {v___x_1062_, v_tag_1063_};
return _res;
}
else
{
uint8_t v_tag_1064_; 
v_tag_1064_ = 1;
struct lean_results_1 _res = {v___y_1060_, v_tag_1064_};
return _res;
}
}
else
{
lean_object* v___x_1065_; uint8_t v_tag_1066_; 
v___x_1065_ = ((lean_object*)(l_Lean_Meta_Simp_mkSimpDiagSummary___closed__3));
v_tag_1066_ = 0;
struct lean_results_1 _res = {v___x_1065_, v_tag_1066_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary___boxed(lean_object* v_thms_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_){
_start:
{
lean_object* v_res_1073_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary(v_thms_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_);
v_res_1073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1073_, 0, _res.v0);
}
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
lean_dec(v_a_1069_);
lean_dec_ref(v_a_1068_);
lean_dec_ref(v_thms_1067_);
return v_res_1073_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4(lean_object* v_as_1074_, size_t v_sz_1075_, size_t v_i_1076_, lean_object* v_b_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___redArg(v_as_1074_, v_sz_1075_, v_i_1076_, v_b_1077_, v___y_1080_, v___y_1081_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4___boxed(lean_object* v_as_1085_, lean_object* v_sz_1086_, lean_object* v_i_1087_, lean_object* v_b_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
size_t v_sz_boxed_1094_; size_t v_i_boxed_1095_; lean_object* v_res_1096_; 
v_sz_boxed_1094_ = lean_unbox_usize(v_sz_1086_);
lean_dec(v_sz_1086_);
v_i_boxed_1095_ = lean_unbox_usize(v_i_1087_);
lean_dec(v_i_1087_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__1_spec__4(v_as_1085_, v_sz_boxed_1094_, v_i_boxed_1095_, v_b_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1091_);
lean_dec(v___y_1090_);
lean_dec_ref(v___y_1089_);
lean_dec_ref(v_as_1085_);
return v_res_1096_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3(lean_object* v_as_1097_, size_t v_sz_1098_, size_t v_i_1099_, lean_object* v_b_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___redArg(v_as_1097_, v_sz_1098_, v_i_1099_, v_b_1100_, v___y_1103_, v___y_1104_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_as_1108_, lean_object* v_sz_1109_, lean_object* v_i_1110_, lean_object* v_b_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
size_t v_sz_boxed_1117_; size_t v_i_boxed_1118_; lean_object* v_res_1119_; 
v_sz_boxed_1117_ = lean_unbox_usize(v_sz_1109_);
lean_dec(v_sz_1109_);
v_i_boxed_1118_ = lean_unbox_usize(v_i_1110_);
lean_dec(v_i_1110_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary_spec__0_spec__0_spec__2_spec__3(v_as_1108_, v_sz_boxed_1117_, v_i_boxed_1118_, v_b_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
lean_dec_ref(v_as_1108_);
return v_res_1119_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Simp_mkDiagMessages___lam__0(lean_object* v_x_1120_){
_start:
{
uint8_t v___x_1121_; 
v___x_1121_ = 1;
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkDiagMessages___lam__0___boxed(lean_object* v_x_1122_){
_start:
{
uint8_t v_res_1123_; lean_object* v_r_1124_; 
v_res_1123_ = l_Lean_Meta_Simp_mkDiagMessages___lam__0(v_x_1122_);
lean_dec(v_x_1122_);
v_r_1124_ = lean_box(v_res_1123_);
return v_r_1124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_mkDiagMessages(lean_object* v_diag_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_){
_start:
{
lean_object* v_usedThmCounter_1141_; lean_object* v_triedThmCounter_1142_; lean_object* v_congrThmCounter_1143_; lean_object* v_thmsWithBadKeys_1144_; lean_object* v___f_1145_; lean_object* v___x_1146_; lean_object* v___y_1147_; uint8_t v___y_1148_; 
v_usedThmCounter_1141_ = lean_ctor_get(v_diag_1135_, 0);
v_triedThmCounter_1142_ = lean_ctor_get(v_diag_1135_, 1);
v_congrThmCounter_1143_ = lean_ctor_get(v_diag_1135_, 2);
v_thmsWithBadKeys_1144_ = lean_ctor_get(v_diag_1135_, 3);
v___f_1145_ = ((lean_object*)(l_Lean_Meta_Simp_mkDiagMessages___closed__0));
v___x_1146_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkSimpDiagSummary(v_usedThmCounter_1141_, v___x_1146_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_);
v___y_1147_ = _res.v0;
v___y_1148_ = _res.v1;
}
if (v___y_1148_ == 0)
{
lean_object* v___x_1149_; lean_object* v___y_1150_; uint8_t v___y_1151_; 
lean_inc_ref(v_usedThmCounter_1141_);
v___x_1149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1149_, 0, v_usedThmCounter_1141_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkSimpDiagSummary(v_triedThmCounter_1142_, v___x_1149_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_);
v___y_1150_ = _res.v0;
v___y_1151_ = _res.v1;
}
lean_dec_ref_known(v___x_1149_, 1);
if (v___y_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v___y_1153_; uint8_t v___y_1154_; 
v___x_1152_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2));
{
struct lean_results_1 _res = l_Lean_Meta_mkDiagSummary(v___x_1152_, v_congrThmCounter_1143_, v___f_1145_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_);
v___y_1153_ = _res.v0;
v___y_1154_ = _res.v1;
}
if (v___y_1154_ == 0)
{
lean_object* v___y_1155_; uint8_t v___y_1156_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Diagnostics_0__Lean_Meta_Simp_mkTheoremsWithBadKeySummary(v_thmsWithBadKeys_1144_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
uint8_t v___y_1158_; uint8_t v___x_1172_; 
v___x_1172_ = l_Lean_Meta_DiagSummary_isEmpty(v___y_1147_);
if (v___x_1172_ == 0)
{
v___y_1158_ = v___x_1172_;
goto v___jp_1157_;
}
else
{
uint8_t v___x_1173_; 
v___x_1173_ = l_Lean_Meta_DiagSummary_isEmpty(v___y_1150_);
if (v___x_1173_ == 0)
{
v___y_1158_ = v___x_1173_;
goto v___jp_1157_;
}
else
{
uint8_t v___x_1174_; 
v___x_1174_ = l_Lean_Meta_DiagSummary_isEmpty(v___y_1153_);
if (v___x_1174_ == 0)
{
v___y_1158_ = v___x_1174_;
goto v___jp_1157_;
}
else
{
uint8_t v___x_1175_; 
v___x_1175_ = l_Lean_Meta_DiagSummary_isEmpty(v___y_1155_);
if (v___x_1175_ == 0)
{
v___y_1158_ = v___x_1175_;
goto v___jp_1157_;
}
else
{
lean_object* v___x_1176_; uint8_t v_tag_1177_; 
lean_dec(v___y_1155_);
lean_dec(v___y_1153_);
lean_dec(v___y_1150_);
lean_dec(v___y_1147_);
v___x_1176_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
v_tag_1177_ = 0;
struct lean_results_1 _res = {v___x_1176_, v_tag_1177_};
return _res;
}
}
}
}
v___jp_1157_:
{
uint8_t v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; uint8_t v_tag_1171_; 
v___x_1159_ = 1;
v___x_1160_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__0));
v___x_1161_ = ((lean_object*)(l_Lean_Meta_Simp_mkDiagMessages___closed__1));
v___x_1162_ = l_Lean_Meta_appendSection(v___x_1160_, v___x_1152_, v___x_1161_, v___y_1147_, v___x_1159_);
lean_dec(v___y_1147_);
v___x_1163_ = ((lean_object*)(l_Lean_Meta_Simp_mkDiagMessages___closed__2));
v___x_1164_ = l_Lean_Meta_appendSection(v___x_1162_, v___x_1152_, v___x_1163_, v___y_1150_, v___x_1159_);
lean_dec(v___y_1150_);
v___x_1165_ = ((lean_object*)(l_Lean_Meta_Simp_mkDiagMessages___closed__3));
v___x_1166_ = l_Lean_Meta_appendSection(v___x_1164_, v___x_1152_, v___x_1165_, v___y_1153_, v___x_1159_);
lean_dec(v___y_1153_);
v___x_1167_ = ((lean_object*)(l_Lean_Meta_Simp_mkDiagMessages___closed__4));
v___x_1168_ = l_Lean_Meta_appendSection(v___x_1166_, v___x_1152_, v___x_1167_, v___y_1155_, v___y_1158_);
lean_dec(v___y_1155_);
v___x_1169_ = ((lean_object*)(l_Lean_Meta_Simp_mkDiagMessages___closed__7));
v___x_1170_ = lean_array_push(v___x_1168_, v___x_1169_);
v_tag_1171_ = 0;
struct lean_results_1 _res = {v___x_1170_, v_tag_1171_};
return _res;
}
}
else
{
uint8_t v_tag_1178_; 
lean_dec(v___y_1153_);
lean_dec(v___y_1150_);
lean_dec(v___y_1147_);
v_tag_1178_ = 1;
struct lean_results_1 _res = {v___y_1155_, v_tag_1178_};
return _res;
}
}
else
{
uint8_t v_tag_1179_; 
lean_dec(v___y_1150_);
lean_dec(v___y_1147_);
v_tag_1179_ = 1;
struct lean_results_1 _res = {v___y_1153_, v_tag_1179_};
return _res;
}
}
else
{
uint8_t v_tag_1180_; 
lean_dec(v___y_1147_);
v_tag_1180_ = 1;
struct lean_results_1 _res = {v___y_1150_, v_tag_1180_};
return _res;
}
}
else
{
uint8_t v_tag_1181_; 
v_tag_1181_ = 1;
struct lean_results_1 _res = {v___y_1147_, v_tag_1181_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkDiagMessages___boxed(lean_object* v_diag_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_){
_start:
{
lean_object* v_res_1188_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkDiagMessages(v_diag_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_);
v_res_1188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1188_, 0, _res.v0);
}
lean_dec(v_a_1186_);
lean_dec_ref(v_a_1185_);
lean_dec(v_a_1184_);
lean_dec_ref(v_a_1183_);
lean_dec_ref(v_diag_1182_);
return v_res_1188_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_1197_, lean_object* v_x_1198_){
_start:
{
if (lean_obj_tag(v_x_1198_) == 1)
{
lean_object* v_pre_1199_; 
v_pre_1199_ = lean_ctor_get(v_x_1198_, 0);
switch(lean_obj_tag(v_pre_1199_))
{
case 1:
{
lean_object* v_pre_1200_; 
v_pre_1200_ = lean_ctor_get(v_pre_1199_, 0);
switch(lean_obj_tag(v_pre_1200_))
{
case 0:
{
lean_object* v_str_1201_; lean_object* v_str_1202_; lean_object* v___x_1203_; uint8_t v___x_1204_; 
v_str_1201_ = lean_ctor_get(v_x_1198_, 1);
v_str_1202_ = lean_ctor_get(v_pre_1199_, 1);
v___x_1203_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_1204_ = lean_string_dec_eq(v_str_1202_, v___x_1203_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1205_; uint8_t v___x_1206_; 
v___x_1205_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_1206_ = lean_string_dec_eq(v_str_1202_, v___x_1205_);
if (v___x_1206_ == 0)
{
return v___x_1206_;
}
else
{
lean_object* v___x_1207_; uint8_t v___x_1208_; 
v___x_1207_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_1208_ = lean_string_dec_eq(v_str_1201_, v___x_1207_);
if (v___x_1208_ == 0)
{
return v___x_1208_;
}
else
{
return v_suppressElabErrors_1197_;
}
}
}
else
{
lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1209_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_1210_ = lean_string_dec_eq(v_str_1201_, v___x_1209_);
if (v___x_1210_ == 0)
{
return v___x_1210_;
}
else
{
return v_suppressElabErrors_1197_;
}
}
}
case 1:
{
lean_object* v_pre_1211_; 
v_pre_1211_ = lean_ctor_get(v_pre_1200_, 0);
if (lean_obj_tag(v_pre_1211_) == 0)
{
lean_object* v_str_1212_; lean_object* v_str_1213_; lean_object* v_str_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v_str_1212_ = lean_ctor_get(v_x_1198_, 1);
v_str_1213_ = lean_ctor_get(v_pre_1199_, 1);
v_str_1214_ = lean_ctor_get(v_pre_1200_, 1);
v___x_1215_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_1216_ = lean_string_dec_eq(v_str_1214_, v___x_1215_);
if (v___x_1216_ == 0)
{
return v___x_1216_;
}
else
{
lean_object* v___x_1217_; uint8_t v___x_1218_; 
v___x_1217_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_1218_ = lean_string_dec_eq(v_str_1213_, v___x_1217_);
if (v___x_1218_ == 0)
{
return v___x_1218_;
}
else
{
lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1219_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__6));
v___x_1220_ = lean_string_dec_eq(v_str_1212_, v___x_1219_);
if (v___x_1220_ == 0)
{
return v___x_1220_;
}
else
{
return v_suppressElabErrors_1197_;
}
}
}
}
else
{
uint8_t v___x_1221_; 
v___x_1221_ = 0;
return v___x_1221_;
}
}
default: 
{
uint8_t v___x_1222_; 
v___x_1222_ = 0;
return v___x_1222_;
}
}
}
case 0:
{
lean_object* v_str_1223_; lean_object* v___x_1224_; uint8_t v___x_1225_; 
v_str_1223_ = lean_ctor_get(v_x_1198_, 1);
v___x_1224_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___closed__7));
v___x_1225_ = lean_string_dec_eq(v_str_1223_, v___x_1224_);
if (v___x_1225_ == 0)
{
return v___x_1225_;
}
else
{
return v_suppressElabErrors_1197_;
}
}
default: 
{
uint8_t v___x_1226_; 
v___x_1226_ = 0;
return v___x_1226_;
}
}
}
else
{
uint8_t v___x_1227_; 
v___x_1227_ = 0;
return v___x_1227_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_1228_, lean_object* v_x_1229_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1230_; uint8_t v_res_1231_; lean_object* v_r_1232_; 
v_suppressElabErrors_boxed_1230_ = lean_unbox(v_suppressElabErrors_1228_);
v_res_1231_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_1230_, v_x_1229_);
lean_dec(v_x_1229_);
v_r_1232_ = lean_box(v_res_1231_);
return v_r_1232_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__4(lean_object* v_opts_1233_, lean_object* v_opt_1234_){
_start:
{
lean_object* v_name_1235_; lean_object* v_defValue_1236_; lean_object* v_map_1237_; lean_object* v___x_1238_; 
v_name_1235_ = lean_ctor_get(v_opt_1234_, 0);
v_defValue_1236_ = lean_ctor_get(v_opt_1234_, 1);
v_map_1237_ = lean_ctor_get(v_opts_1233_, 0);
v___x_1238_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1237_, v_name_1235_);
if (!lean_is_scalar(v___x_1238_))
{
lean_object* v_val_1240_; 
v_val_1240_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_val_1240_);
lean_dec_ref_known(v___x_1238_, 1);
if (lean_obj_tag(v_val_1240_) == 1)
{
uint8_t v_v_1241_; 
v_v_1241_ = lean_ctor_get_uint8(v_val_1240_, 0);
lean_dec_ref_known(v_val_1240_, 0);
return v_v_1241_;
}
else
{
uint8_t v___x_1242_; 
lean_dec(v_val_1240_);
v___x_1242_ = lean_unbox(v_defValue_1236_);
return v___x_1242_;
}
}
else
{
uint8_t v___x_1239_; 
v___x_1239_ = lean_unbox(v_defValue_1236_);
return v___x_1239_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_opts_1243_, lean_object* v_opt_1244_){
_start:
{
uint8_t v_res_1245_; lean_object* v_r_1246_; 
v_res_1245_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__4(v_opts_1243_, v_opt_1244_);
lean_dec_ref(v_opt_1244_);
lean_dec_ref(v_opts_1243_);
v_r_1246_ = lean_box(v_res_1245_);
return v_r_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__3(lean_object* v_msgData_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v___x_1253_; lean_object* v_env_1254_; uint8_t v___x_1255_; lean_object* v_env_1256_; lean_object* v___x_1257_; lean_object* v_toCold_1258_; lean_object* v_mctx_1259_; lean_object* v_lctx_1260_; lean_object* v_options_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v_tag_1264_; 
v___x_1253_ = lean_st_ref_get(v___y_1251_);
v_env_1254_ = lean_ctor_get(v___x_1253_, 0);
lean_inc_ref(v_env_1254_);
lean_dec(v___x_1253_);
v___x_1255_ = 0;
v_env_1256_ = l_Lean_Environment_setRecordingDeps(v_env_1254_, v___x_1255_);
v___x_1257_ = lean_st_ref_get(v___y_1249_);
v_toCold_1258_ = lean_ctor_get(v___y_1250_, 0);
v_mctx_1259_ = lean_ctor_get(v___x_1257_, 0);
lean_inc_ref(v_mctx_1259_);
lean_dec(v___x_1257_);
v_lctx_1260_ = lean_ctor_get(v___y_1248_, 2);
v_options_1261_ = lean_ctor_get(v_toCold_1258_, 2);
lean_inc_ref(v_options_1261_);
lean_inc_ref(v_lctx_1260_);
v___x_1262_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1262_, 0, v_env_1256_);
lean_ctor_set(v___x_1262_, 1, v_mctx_1259_);
lean_ctor_set(v___x_1262_, 2, v_lctx_1260_);
lean_ctor_set(v___x_1262_, 3, v_options_1261_);
v___x_1263_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1263_, 0, v___x_1262_);
lean_ctor_set(v___x_1263_, 1, v_msgData_1247_);
v_tag_1264_ = 0;
struct lean_results_1 _res = {v___x_1263_, v_tag_1264_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_msgData_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v_res_1271_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__3(v_msgData_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_);
v_res_1271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1271_, 0, _res.v0);
}
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
return v_res_1271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1(lean_object* v_ref_1272_, lean_object* v_msgData_1273_, uint8_t v_severity_1274_, uint8_t v_isSilent_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
uint8_t v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; uint8_t v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v_toCold_1289_; lean_object* v___y_1290_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; uint8_t v___y_1322_; uint8_t v___y_1323_; lean_object* v___y_1324_; uint8_t v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1340_; uint8_t v___y_1341_; lean_object* v___y_1342_; uint8_t v___y_1343_; lean_object* v___y_1344_; uint8_t v___y_1345_; lean_object* v___y_1346_; uint8_t v___y_1350_; uint8_t v___y_1351_; uint8_t v___x_1361_; uint8_t v___y_1363_; uint8_t v___x_1369_; 
v___x_1361_ = 2;
v___x_1369_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1274_, v___x_1361_);
if (v___x_1369_ == 0)
{
v___y_1363_ = v___x_1369_;
goto v___jp_1362_;
}
else
{
uint8_t v___x_1370_; 
lean_inc_ref(v_msgData_1273_);
v___x_1370_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1273_);
if (v___x_1370_ == 0)
{
v___y_1363_ = v___x_1370_;
goto v___jp_1362_;
}
else
{
lean_object* v___x_1371_; uint8_t v_tag_1372_; 
lean_dec_ref(v_msgData_1273_);
v___x_1371_ = lean_box(0);
v_tag_1372_ = 0;
struct lean_results_1 _res = {v___x_1371_, v_tag_1372_};
return _res;
}
}
v___jp_1281_:
{
lean_object* v_currNamespace_1291_; lean_object* v_openDecls_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v_env_1297_; lean_object* v_nextMacroScope_1298_; lean_object* v_ngen_1299_; lean_object* v_auxDeclNGen_1300_; lean_object* v_traceState_1301_; lean_object* v_cache_1302_; lean_object* v_recordedDeps_1303_; lean_object* v_messages_1304_; lean_object* v_infoState_1305_; lean_object* v_snapshotTasks_1306_; lean_object* v___x_1308_; uint8_t v_isShared_1309_; uint8_t v_isSharedCheck_1317_; 
v_currNamespace_1291_ = lean_ctor_get(v_toCold_1289_, 4);
v_openDecls_1292_ = lean_ctor_get(v_toCold_1289_, 5);
lean_inc(v_openDecls_1292_);
lean_inc(v_currNamespace_1291_);
v___x_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1293_, 0, v_currNamespace_1291_);
lean_ctor_set(v___x_1293_, 1, v_openDecls_1292_);
v___x_1294_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
lean_ctor_set(v___x_1294_, 1, v___y_1284_);
lean_inc_ref(v___y_1288_);
lean_inc_ref(v___y_1286_);
v___x_1295_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1295_, 0, v___y_1286_);
lean_ctor_set(v___x_1295_, 1, v___y_1287_);
lean_ctor_set(v___x_1295_, 2, v___y_1283_);
lean_ctor_set(v___x_1295_, 3, v___y_1288_);
lean_ctor_set(v___x_1295_, 4, v___x_1294_);
lean_ctor_set_uint8(v___x_1295_, sizeof(void*)*5, v___y_1285_);
lean_ctor_set_uint8(v___x_1295_, sizeof(void*)*5 + 1, v___y_1282_);
lean_ctor_set_uint8(v___x_1295_, sizeof(void*)*5 + 2, v_isSilent_1275_);
v___x_1296_ = lean_st_ref_take(v___y_1290_);
v_env_1297_ = lean_ctor_get(v___x_1296_, 0);
v_nextMacroScope_1298_ = lean_ctor_get(v___x_1296_, 1);
v_ngen_1299_ = lean_ctor_get(v___x_1296_, 2);
v_auxDeclNGen_1300_ = lean_ctor_get(v___x_1296_, 3);
v_traceState_1301_ = lean_ctor_get(v___x_1296_, 4);
v_cache_1302_ = lean_ctor_get(v___x_1296_, 5);
v_recordedDeps_1303_ = lean_ctor_get(v___x_1296_, 6);
v_messages_1304_ = lean_ctor_get(v___x_1296_, 7);
v_infoState_1305_ = lean_ctor_get(v___x_1296_, 8);
v_snapshotTasks_1306_ = lean_ctor_get(v___x_1296_, 9);
v_isSharedCheck_1317_ = !lean_is_exclusive(v___x_1296_);
if (v_isSharedCheck_1317_ == 0)
{
v___x_1308_ = v___x_1296_;
v_isShared_1309_ = v_isSharedCheck_1317_;
goto v_resetjp_1307_;
}
else
{
lean_inc(v_snapshotTasks_1306_);
lean_inc(v_infoState_1305_);
lean_inc(v_messages_1304_);
lean_inc(v_recordedDeps_1303_);
lean_inc(v_cache_1302_);
lean_inc(v_traceState_1301_);
lean_inc(v_auxDeclNGen_1300_);
lean_inc(v_ngen_1299_);
lean_inc(v_nextMacroScope_1298_);
lean_inc(v_env_1297_);
lean_dec(v___x_1296_);
v___x_1308_ = lean_box(0);
v_isShared_1309_ = v_isSharedCheck_1317_;
goto v_resetjp_1307_;
}
v_resetjp_1307_:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1313_; 
v___x_1310_ = lean_box(0);
v___x_1311_ = l_Lean_MessageLog_add(v___x_1295_, v_messages_1304_);
if (v_isShared_1309_ == 0)
{
lean_ctor_set(v___x_1308_, 7, v___x_1311_);
v___x_1313_ = v___x_1308_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_env_1297_);
lean_ctor_set(v_reuseFailAlloc_1316_, 1, v_nextMacroScope_1298_);
lean_ctor_set(v_reuseFailAlloc_1316_, 2, v_ngen_1299_);
lean_ctor_set(v_reuseFailAlloc_1316_, 3, v_auxDeclNGen_1300_);
lean_ctor_set(v_reuseFailAlloc_1316_, 4, v_traceState_1301_);
lean_ctor_set(v_reuseFailAlloc_1316_, 5, v_cache_1302_);
lean_ctor_set(v_reuseFailAlloc_1316_, 6, v_recordedDeps_1303_);
lean_ctor_set(v_reuseFailAlloc_1316_, 7, v___x_1311_);
lean_ctor_set(v_reuseFailAlloc_1316_, 8, v_infoState_1305_);
lean_ctor_set(v_reuseFailAlloc_1316_, 9, v_snapshotTasks_1306_);
v___x_1313_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
lean_object* v___x_1314_; uint8_t v_tag_1315_; 
v___x_1314_ = lean_st_ref_put(v___y_1290_, v___x_1313_);
v_tag_1315_ = 0;
struct lean_results_1 _res = {v___x_1310_, v_tag_1315_};
return _res;
}
}
}
v___jp_1318_:
{
lean_object* v_fileName_1327_; lean_object* v_fileMap_1328_; lean_object* v___x_1329_; lean_object* v___y_1330_; uint8_t v___y_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; 
v_fileName_1327_ = lean_ctor_get(v___y_1321_, 0);
v_fileMap_1328_ = lean_ctor_get(v___y_1321_, 1);
v___x_1329_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1273_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__3(v___x_1329_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1328_, 2);
v___x_1332_ = l_Lean_FileMap_toPosition(v_fileMap_1328_, v___y_1324_);
lean_dec(v___y_1324_);
v___x_1333_ = l_Lean_FileMap_toPosition(v_fileMap_1328_, v___y_1326_);
lean_dec(v___y_1326_);
v___x_1334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1334_, 0, v___x_1333_);
v___x_1335_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3));
if (v___y_1322_ == 0)
{
lean_dec_ref(v___y_1320_);
v___y_1282_ = v___y_1323_;
v___y_1283_ = v___x_1334_;
v___y_1284_ = v___y_1330_;
v___y_1285_ = v___y_1325_;
v___y_1286_ = v_fileName_1327_;
v___y_1287_ = v___x_1332_;
v___y_1288_ = v___x_1335_;
v_toCold_1289_ = v___y_1319_;
v___y_1290_ = v___y_1279_;
goto v___jp_1281_;
}
else
{
uint8_t v___x_1336_; 
lean_inc(v___y_1330_);
v___x_1336_ = l_Lean_MessageData_hasTag(v___y_1320_, v___y_1330_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; uint8_t v_tag_1338_; 
lean_dec_ref_known(v___x_1334_, 1);
lean_dec_ref(v___x_1332_);
lean_dec(v___y_1330_);
v___x_1337_ = lean_box(0);
v_tag_1338_ = 0;
struct lean_results_1 _res = {v___x_1337_, v_tag_1338_};
return _res;
}
else
{
v___y_1282_ = v___y_1323_;
v___y_1283_ = v___x_1334_;
v___y_1284_ = v___y_1330_;
v___y_1285_ = v___y_1325_;
v___y_1286_ = v_fileName_1327_;
v___y_1287_ = v___x_1332_;
v___y_1288_ = v___x_1335_;
v_toCold_1289_ = v___y_1319_;
v___y_1290_ = v___y_1279_;
goto v___jp_1281_;
}
}
}
v___jp_1339_:
{
lean_object* v___x_1347_; 
v___x_1347_ = l_Lean_Syntax_getTailPos_x3f(v___y_1344_, v___y_1345_);
lean_dec(v___y_1344_);
if (!lean_is_scalar(v___x_1347_))
{
lean_object* v_val_1348_; 
v_val_1348_ = lean_ctor_get(v___x_1347_, 0);
lean_inc(v_val_1348_);
lean_dec_ref_known(v___x_1347_, 1);
v___y_1319_ = v___y_1340_;
v___y_1320_ = v___y_1342_;
v___y_1321_ = v___y_1340_;
v___y_1322_ = v___y_1341_;
v___y_1323_ = v___y_1343_;
v___y_1324_ = v___y_1346_;
v___y_1325_ = v___y_1345_;
v___y_1326_ = v_val_1348_;
goto v___jp_1318_;
}
else
{
lean_inc(v___y_1346_);
v___y_1319_ = v___y_1340_;
v___y_1320_ = v___y_1342_;
v___y_1321_ = v___y_1340_;
v___y_1322_ = v___y_1341_;
v___y_1323_ = v___y_1343_;
v___y_1324_ = v___y_1346_;
v___y_1325_ = v___y_1345_;
v___y_1326_ = v___y_1346_;
goto v___jp_1318_;
}
}
v___jp_1349_:
{
lean_object* v_toCold_1352_; lean_object* v_ref_1353_; uint8_t v_suppressElabErrors_1354_; lean_object* v___x_1355_; lean_object* v___f_1356_; lean_object* v_ref_1357_; lean_object* v___x_1358_; 
v_toCold_1352_ = lean_ctor_get(v___y_1278_, 0);
v_ref_1353_ = lean_ctor_get(v___y_1278_, 2);
v_suppressElabErrors_1354_ = lean_ctor_get_uint8(v___y_1278_, sizeof(void*)*3 + 2);
v___x_1355_ = lean_box(v_suppressElabErrors_1354_);
v___f_1356_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1356_, 0, v___x_1355_);
v_ref_1357_ = l_Lean_replaceRef(v_ref_1272_, v_ref_1353_);
v___x_1358_ = l_Lean_Syntax_getPos_x3f(v_ref_1357_, v___y_1350_);
if (!lean_is_scalar(v___x_1358_))
{
lean_object* v_val_1360_; 
v_val_1360_ = lean_ctor_get(v___x_1358_, 0);
lean_inc(v_val_1360_);
lean_dec_ref_known(v___x_1358_, 1);
v___y_1340_ = v_toCold_1352_;
v___y_1341_ = v_suppressElabErrors_1354_;
v___y_1342_ = v___f_1356_;
v___y_1343_ = v___y_1351_;
v___y_1344_ = v_ref_1357_;
v___y_1345_ = v___y_1350_;
v___y_1346_ = v_val_1360_;
goto v___jp_1339_;
}
else
{
lean_object* v___x_1359_; 
v___x_1359_ = lean_unsigned_to_nat(0u);
v___y_1340_ = v_toCold_1352_;
v___y_1341_ = v_suppressElabErrors_1354_;
v___y_1342_ = v___f_1356_;
v___y_1343_ = v___y_1351_;
v___y_1344_ = v_ref_1357_;
v___y_1345_ = v___y_1350_;
v___y_1346_ = v___x_1359_;
goto v___jp_1339_;
}
}
v___jp_1362_:
{
uint8_t v___x_1364_; uint8_t v___x_1365_; 
v___x_1364_ = 1;
v___x_1365_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1274_, v___x_1364_);
if (v___x_1365_ == 0)
{
v___y_1350_ = v___y_1363_;
v___y_1351_ = v_severity_1274_;
goto v___jp_1349_;
}
else
{
lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1366_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1278_);
v___x_1367_ = l_Lean_warningAsError;
v___x_1368_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1_spec__4(v___x_1366_, v___x_1367_);
lean_dec_ref(v___x_1366_);
if (v___x_1368_ == 0)
{
v___y_1350_ = v___y_1363_;
v___y_1351_ = v_severity_1274_;
goto v___jp_1349_;
}
else
{
v___y_1350_ = v___y_1363_;
v___y_1351_ = v___x_1361_;
goto v___jp_1349_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_1373_, lean_object* v_msgData_1374_, lean_object* v_severity_1375_, lean_object* v_isSilent_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_){
_start:
{
uint8_t v_severity_boxed_1382_; uint8_t v_isSilent_boxed_1383_; lean_object* v_res_1384_; 
v_severity_boxed_1382_ = lean_unbox(v_severity_1375_);
v_isSilent_boxed_1383_ = lean_unbox(v_isSilent_1376_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1(v_ref_1373_, v_msgData_1374_, v_severity_boxed_1382_, v_isSilent_boxed_1383_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_);
v_res_1384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1384_, 0, _res.v0);
}
lean_dec(v___y_1380_);
lean_dec_ref(v___y_1379_);
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec(v_ref_1373_);
return v_res_1384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0(lean_object* v_msgData_1385_, uint8_t v_severity_1386_, uint8_t v_isSilent_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v_ref_1393_; 
v_ref_1393_ = lean_ctor_get(v___y_1390_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0_spec__1(v_ref_1393_, v_msgData_1385_, v_severity_1386_, v_isSilent_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0___boxed(lean_object* v_msgData_1396_, lean_object* v_severity_1397_, lean_object* v_isSilent_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_){
_start:
{
uint8_t v_severity_boxed_1404_; uint8_t v_isSilent_boxed_1405_; lean_object* v_res_1406_; 
v_severity_boxed_1404_ = lean_unbox(v_severity_1397_);
v_isSilent_boxed_1405_ = lean_unbox(v_isSilent_1398_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0(v_msgData_1396_, v_severity_boxed_1404_, v_isSilent_boxed_1405_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v_res_1406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1406_, 0, _res.v0);
}
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
return v_res_1406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0(lean_object* v_msgData_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_){
_start:
{
uint8_t v___x_1413_; uint8_t v___x_1414_; 
v___x_1413_ = 0;
v___x_1414_ = 0;
return l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0_spec__0(v_msgData_1407_, v___x_1413_, v___x_1414_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0___boxed(lean_object* v_msgData_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v_res_1423_; 
{
struct lean_results_1 _res = l_Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0(v_msgData_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
v_res_1423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1423_, 0, _res.v0);
}
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
return v_res_1423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_reportDiag___lam__0(lean_object* v_diag_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_){
_start:
{
lean_object* v___y_1435_; uint8_t v___y_1436_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkDiagMessages(v_diag_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_);
v___y_1435_ = _res.v0;
v___y_1436_ = _res.v1;
}
if (v___y_1436_ == 0)
{
lean_object* v___x_1437_; lean_object* v___x_1438_; uint8_t v___x_1439_; 
v___x_1437_ = lean_array_get_size(v___y_1435_);
v___x_1438_ = lean_unsigned_to_nat(0u);
v___x_1439_ = lean_nat_dec_eq(v___x_1437_, v___x_1438_);
if (v___x_1439_ == 0)
{
lean_object* v___x_1440_; lean_object* v___x_1441_; double v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1440_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__2));
v___x_1441_ = lean_box(0);
v___x_1442_ = lean_float_of_bits(0ULL);
v___x_1443_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkSimpDiagSummary_spec__3___redArg___closed__3));
v___x_1444_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1444_, 0, v___x_1440_);
lean_ctor_set(v___x_1444_, 1, v___x_1441_);
lean_ctor_set(v___x_1444_, 2, v___x_1443_);
lean_ctor_set_float(v___x_1444_, sizeof(void*)*3, v___x_1442_);
lean_ctor_set_float(v___x_1444_, sizeof(void*)*3 + 8, v___x_1442_);
lean_ctor_set_uint8(v___x_1444_, sizeof(void*)*3 + 16, v___x_1439_);
v___x_1445_ = ((lean_object*)(l_Lean_Meta_Simp_reportDiag___lam__0___closed__2));
v___x_1446_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1444_);
lean_ctor_set(v___x_1446_, 1, v___x_1445_);
lean_ctor_set(v___x_1446_, 2, v___y_1435_);
return l_Lean_logInfo___at___00Lean_Meta_Simp_reportDiag_spec__0(v___x_1446_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_);
}
else
{
lean_object* v___x_1449_; uint8_t v_tag_1450_; 
lean_dec(v___y_1435_);
v___x_1449_ = lean_box(0);
v_tag_1450_ = 0;
struct lean_results_1 _res = {v___x_1449_, v_tag_1450_};
return _res;
}
}
else
{
uint8_t v_tag_1451_; 
v_tag_1451_ = 1;
struct lean_results_1 _res = {v___y_1435_, v_tag_1451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_reportDiag___lam__0___boxed(lean_object* v_diag_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_){
_start:
{
lean_object* v_res_1458_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_reportDiag___lam__0(v_diag_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_);
v_res_1458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1458_, 0, _res.v0);
}
lean_dec(v___y_1456_);
lean_dec_ref(v___y_1455_);
lean_dec(v___y_1454_);
lean_dec_ref(v___y_1453_);
lean_dec_ref(v_diag_1452_);
return v_res_1458_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1459_; 
v___x_1459_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1459_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0);
v___x_1461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg(){
_start:
{
lean_object* v___x_1463_; 
v___x_1463_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__1);
return v___x_1463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v___dummy_1464_){
_start:
{
lean_object* v_res_1465_; 
v_res_1465_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg();
return v_res_1465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___lam__0(lean_object* v___y_1466_, uint8_t v_isExporting_1467_, lean_object* v___x_1468_, lean_object* v___y_1469_, lean_object* v___x_1470_, lean_object* v_a_x3f_1471_){
_start:
{
lean_object* v___x_1473_; lean_object* v_env_1474_; lean_object* v_nextMacroScope_1475_; lean_object* v_ngen_1476_; lean_object* v_auxDeclNGen_1477_; lean_object* v_traceState_1478_; lean_object* v_recordedDeps_1479_; lean_object* v_messages_1480_; lean_object* v_infoState_1481_; lean_object* v_snapshotTasks_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1507_; 
v___x_1473_ = lean_st_ref_take(v___y_1466_);
v_env_1474_ = lean_ctor_get(v___x_1473_, 0);
v_nextMacroScope_1475_ = lean_ctor_get(v___x_1473_, 1);
v_ngen_1476_ = lean_ctor_get(v___x_1473_, 2);
v_auxDeclNGen_1477_ = lean_ctor_get(v___x_1473_, 3);
v_traceState_1478_ = lean_ctor_get(v___x_1473_, 4);
v_recordedDeps_1479_ = lean_ctor_get(v___x_1473_, 6);
v_messages_1480_ = lean_ctor_get(v___x_1473_, 7);
v_infoState_1481_ = lean_ctor_get(v___x_1473_, 8);
v_snapshotTasks_1482_ = lean_ctor_get(v___x_1473_, 9);
v_isSharedCheck_1507_ = !lean_is_exclusive(v___x_1473_);
if (v_isSharedCheck_1507_ == 0)
{
lean_object* v_unused_1508_; 
v_unused_1508_ = lean_ctor_get(v___x_1473_, 5);
lean_dec(v_unused_1508_);
v___x_1484_ = v___x_1473_;
v_isShared_1485_ = v_isSharedCheck_1507_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_snapshotTasks_1482_);
lean_inc(v_infoState_1481_);
lean_inc(v_messages_1480_);
lean_inc(v_recordedDeps_1479_);
lean_inc(v_traceState_1478_);
lean_inc(v_auxDeclNGen_1477_);
lean_inc(v_ngen_1476_);
lean_inc(v_nextMacroScope_1475_);
lean_inc(v_env_1474_);
lean_dec(v___x_1473_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1507_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1486_; lean_object* v___x_1488_; 
v___x_1486_ = l_Lean_Environment_setExporting(v_env_1474_, v_isExporting_1467_);
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 5, v___x_1468_);
lean_ctor_set(v___x_1484_, 0, v___x_1486_);
v___x_1488_ = v___x_1484_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v___x_1486_);
lean_ctor_set(v_reuseFailAlloc_1506_, 1, v_nextMacroScope_1475_);
lean_ctor_set(v_reuseFailAlloc_1506_, 2, v_ngen_1476_);
lean_ctor_set(v_reuseFailAlloc_1506_, 3, v_auxDeclNGen_1477_);
lean_ctor_set(v_reuseFailAlloc_1506_, 4, v_traceState_1478_);
lean_ctor_set(v_reuseFailAlloc_1506_, 5, v___x_1468_);
lean_ctor_set(v_reuseFailAlloc_1506_, 6, v_recordedDeps_1479_);
lean_ctor_set(v_reuseFailAlloc_1506_, 7, v_messages_1480_);
lean_ctor_set(v_reuseFailAlloc_1506_, 8, v_infoState_1481_);
lean_ctor_set(v_reuseFailAlloc_1506_, 9, v_snapshotTasks_1482_);
v___x_1488_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v_mctx_1491_; lean_object* v_zetaDeltaFVarIds_1492_; lean_object* v_postponed_1493_; lean_object* v_diag_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1504_; 
v___x_1489_ = lean_st_ref_put(v___y_1466_, v___x_1488_);
v___x_1490_ = lean_st_ref_take(v___y_1469_);
v_mctx_1491_ = lean_ctor_get(v___x_1490_, 0);
v_zetaDeltaFVarIds_1492_ = lean_ctor_get(v___x_1490_, 2);
v_postponed_1493_ = lean_ctor_get(v___x_1490_, 3);
v_diag_1494_ = lean_ctor_get(v___x_1490_, 4);
v_isSharedCheck_1504_ = !lean_is_exclusive(v___x_1490_);
if (v_isSharedCheck_1504_ == 0)
{
lean_object* v_unused_1505_; 
v_unused_1505_ = lean_ctor_get(v___x_1490_, 1);
lean_dec(v_unused_1505_);
v___x_1496_ = v___x_1490_;
v_isShared_1497_ = v_isSharedCheck_1504_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_diag_1494_);
lean_inc(v_postponed_1493_);
lean_inc(v_zetaDeltaFVarIds_1492_);
lean_inc(v_mctx_1491_);
lean_dec(v___x_1490_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1504_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1498_; lean_object* v___x_1500_; 
v___x_1498_ = lean_box(0);
if (v_isShared_1497_ == 0)
{
lean_ctor_set(v___x_1496_, 1, v___x_1470_);
v___x_1500_ = v___x_1496_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v_mctx_1491_);
lean_ctor_set(v_reuseFailAlloc_1503_, 1, v___x_1470_);
lean_ctor_set(v_reuseFailAlloc_1503_, 2, v_zetaDeltaFVarIds_1492_);
lean_ctor_set(v_reuseFailAlloc_1503_, 3, v_postponed_1493_);
lean_ctor_set(v_reuseFailAlloc_1503_, 4, v_diag_1494_);
v___x_1500_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
lean_object* v___x_1501_; uint8_t v_tag_1502_; 
v___x_1501_ = lean_st_ref_put(v___y_1469_, v___x_1500_);
v_tag_1502_ = 0;
struct lean_results_1 _res = {v___x_1498_, v_tag_1502_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v___y_1509_, lean_object* v_isExporting_1510_, lean_object* v___x_1511_, lean_object* v___y_1512_, lean_object* v___x_1513_, lean_object* v_a_x3f_1514_, lean_object* v___y_1515_){
_start:
{
uint8_t v_isExporting_boxed_1516_; lean_object* v_res_1517_; 
v_isExporting_boxed_1516_ = lean_unbox(v_isExporting_1510_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___lam__0(v___y_1509_, v_isExporting_boxed_1516_, v___x_1511_, v___y_1512_, v___x_1513_, v_a_x3f_1514_);
v_res_1517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1517_, 0, _res.v0);
}
lean_dec(v_a_x3f_1514_);
lean_dec(v___y_1512_);
lean_dec(v___y_1509_);
return v_res_1517_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1518_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0);
v___x_1519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1518_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_1521_; 
v___x_1521_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg___closed__0);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v___dummy_1522_){
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg();
return v_res_1523_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1524_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg___closed__0);
v___x_1525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1524_);
return v___x_1525_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; 
v___x_1526_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0);
v___x_1527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1526_);
lean_ctor_set(v___x_1527_, 1, v___x_1526_);
return v___x_1527_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_1528_; 
v___x_1528_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7___redArg();
return v___x_1528_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1529_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0);
v___x_1530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1529_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
return v___x_1530_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___x_1531_ = lean_unsigned_to_nat(0u);
v___x_1532_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0);
v___x_1533_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
lean_ctor_set(v___x_1533_, 2, v___x_1531_);
return v___x_1533_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5___redArg();
return v___x_1534_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5);
v___x_1536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1536_, 0, v___x_1535_);
lean_ctor_set(v___x_1536_, 1, v___x_1535_);
return v___x_1536_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__7(void){
_start:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
v___x_1537_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5);
v___x_1538_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__6);
v___x_1539_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__4);
v___x_1540_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__3);
v___x_1541_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__0);
v___x_1542_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2);
v___x_1543_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1542_);
lean_ctor_set(v___x_1543_, 1, v___x_1541_);
lean_ctor_set(v___x_1543_, 2, v___x_1540_);
lean_ctor_set(v___x_1543_, 3, v___x_1541_);
lean_ctor_set(v___x_1543_, 4, v___x_1541_);
lean_ctor_set(v___x_1543_, 5, v___x_1541_);
lean_ctor_set(v___x_1543_, 6, v___x_1539_);
lean_ctor_set(v___x_1543_, 7, v___x_1538_);
lean_ctor_set(v___x_1543_, 8, v___x_1537_);
return v___x_1543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg(lean_object* v_x_1544_, uint8_t v_isExporting_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
lean_object* v___x_1551_; lean_object* v_env_1552_; lean_object* v___x_1553_; uint8_t v_isModule_1554_; 
v___x_1551_ = lean_st_ref_get(v___y_1549_);
v_env_1552_ = lean_ctor_get(v___x_1551_, 0);
lean_inc_ref(v_env_1552_);
lean_dec(v___x_1551_);
v___x_1553_ = l_Lean_Environment_header(v_env_1552_);
v_isModule_1554_ = lean_ctor_get_uint8(v___x_1553_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1553_);
if (v_isModule_1554_ == 0)
{
lean_object* v___x_1555_; 
lean_dec_ref(v_env_1552_);
lean_inc(v___y_1549_);
lean_inc_ref(v___y_1548_);
lean_inc(v___y_1547_);
lean_inc_ref(v___y_1546_);
v___x_1555_ = lean_apply_5(v_x_1544_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1555_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1555_);
lean_dec_ref(v___x_1555_);
return _res;
}
else
{
uint8_t v_isExporting_1556_; 
v_isExporting_1556_ = lean_ctor_get_uint8(v_env_1552_, sizeof(void*)*13);
lean_dec_ref(v_env_1552_);
if (v_isExporting_1545_ == 0)
{
if (v_isExporting_1556_ == 0)
{
lean_object* v___x_1611_; 
lean_inc(v___y_1549_);
lean_inc_ref(v___y_1548_);
lean_inc(v___y_1547_);
lean_inc_ref(v___y_1546_);
v___x_1611_ = lean_apply_5(v_x_1544_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1611_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1611_);
lean_dec_ref(v___x_1611_);
return _res;
}
else
{
goto v___jp_1557_;
}
}
else
{
if (v_isExporting_1556_ == 0)
{
goto v___jp_1557_;
}
else
{
lean_object* v___x_1612_; 
lean_inc(v___y_1549_);
lean_inc_ref(v___y_1548_);
lean_inc(v___y_1547_);
lean_inc_ref(v___y_1546_);
v___x_1612_ = lean_apply_5(v_x_1544_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1612_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1612_);
lean_dec_ref(v___x_1612_);
return _res;
}
}
v___jp_1557_:
{
lean_object* v___x_1558_; lean_object* v_env_1559_; lean_object* v_nextMacroScope_1560_; lean_object* v_ngen_1561_; lean_object* v_auxDeclNGen_1562_; lean_object* v_traceState_1563_; lean_object* v_recordedDeps_1564_; lean_object* v_messages_1565_; lean_object* v_infoState_1566_; lean_object* v_snapshotTasks_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1609_; 
v___x_1558_ = lean_st_ref_take(v___y_1549_);
v_env_1559_ = lean_ctor_get(v___x_1558_, 0);
v_nextMacroScope_1560_ = lean_ctor_get(v___x_1558_, 1);
v_ngen_1561_ = lean_ctor_get(v___x_1558_, 2);
v_auxDeclNGen_1562_ = lean_ctor_get(v___x_1558_, 3);
v_traceState_1563_ = lean_ctor_get(v___x_1558_, 4);
v_recordedDeps_1564_ = lean_ctor_get(v___x_1558_, 6);
v_messages_1565_ = lean_ctor_get(v___x_1558_, 7);
v_infoState_1566_ = lean_ctor_get(v___x_1558_, 8);
v_snapshotTasks_1567_ = lean_ctor_get(v___x_1558_, 9);
v_isSharedCheck_1609_ = !lean_is_exclusive(v___x_1558_);
if (v_isSharedCheck_1609_ == 0)
{
lean_object* v_unused_1610_; 
v_unused_1610_ = lean_ctor_get(v___x_1558_, 5);
lean_dec(v_unused_1610_);
v___x_1569_ = v___x_1558_;
v_isShared_1570_ = v_isSharedCheck_1609_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_snapshotTasks_1567_);
lean_inc(v_infoState_1566_);
lean_inc(v_messages_1565_);
lean_inc(v_recordedDeps_1564_);
lean_inc(v_traceState_1563_);
lean_inc(v_auxDeclNGen_1562_);
lean_inc(v_ngen_1561_);
lean_inc(v_nextMacroScope_1560_);
lean_inc(v_env_1559_);
lean_dec(v___x_1558_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1609_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1574_; 
v___x_1571_ = l_Lean_Environment_setExporting(v_env_1559_, v_isExporting_1545_);
v___x_1572_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__1);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 5, v___x_1572_);
lean_ctor_set(v___x_1569_, 0, v___x_1571_);
v___x_1574_ = v___x_1569_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v___x_1571_);
lean_ctor_set(v_reuseFailAlloc_1608_, 1, v_nextMacroScope_1560_);
lean_ctor_set(v_reuseFailAlloc_1608_, 2, v_ngen_1561_);
lean_ctor_set(v_reuseFailAlloc_1608_, 3, v_auxDeclNGen_1562_);
lean_ctor_set(v_reuseFailAlloc_1608_, 4, v_traceState_1563_);
lean_ctor_set(v_reuseFailAlloc_1608_, 5, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1608_, 6, v_recordedDeps_1564_);
lean_ctor_set(v_reuseFailAlloc_1608_, 7, v_messages_1565_);
lean_ctor_set(v_reuseFailAlloc_1608_, 8, v_infoState_1566_);
lean_ctor_set(v_reuseFailAlloc_1608_, 9, v_snapshotTasks_1567_);
v___x_1574_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v_mctx_1577_; lean_object* v_zetaDeltaFVarIds_1578_; lean_object* v_postponed_1579_; lean_object* v_diag_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1606_; 
v___x_1575_ = lean_st_ref_put(v___y_1549_, v___x_1574_);
v___x_1576_ = lean_st_ref_take(v___y_1547_);
v_mctx_1577_ = lean_ctor_get(v___x_1576_, 0);
v_zetaDeltaFVarIds_1578_ = lean_ctor_get(v___x_1576_, 2);
v_postponed_1579_ = lean_ctor_get(v___x_1576_, 3);
v_diag_1580_ = lean_ctor_get(v___x_1576_, 4);
v_isSharedCheck_1606_ = !lean_is_exclusive(v___x_1576_);
if (v_isSharedCheck_1606_ == 0)
{
lean_object* v_unused_1607_; 
v_unused_1607_ = lean_ctor_get(v___x_1576_, 1);
lean_dec(v_unused_1607_);
v___x_1582_ = v___x_1576_;
v_isShared_1583_ = v_isSharedCheck_1606_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_diag_1580_);
lean_inc(v_postponed_1579_);
lean_inc(v_zetaDeltaFVarIds_1578_);
lean_inc(v_mctx_1577_);
lean_dec(v___x_1576_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1606_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1584_; lean_object* v___x_1586_; 
v___x_1584_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__7, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__7);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 1, v___x_1584_);
v___x_1586_ = v___x_1582_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v_mctx_1577_);
lean_ctor_set(v_reuseFailAlloc_1605_, 1, v___x_1584_);
lean_ctor_set(v_reuseFailAlloc_1605_, 2, v_zetaDeltaFVarIds_1578_);
lean_ctor_set(v_reuseFailAlloc_1605_, 3, v_postponed_1579_);
lean_ctor_set(v_reuseFailAlloc_1605_, 4, v_diag_1580_);
v___x_1586_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
lean_object* v___x_1587_; lean_object* v_r_1588_; 
v___x_1587_ = lean_st_ref_put(v___y_1547_, v___x_1586_);
lean_inc(v___y_1549_);
lean_inc_ref(v___y_1548_);
lean_inc(v___y_1547_);
lean_inc_ref(v___y_1546_);
v_r_1588_ = lean_apply_5(v_x_1544_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, lean_box(0));
if (lean_ptr_tag(v_r_1588_) == 0)
{
lean_object* v_a_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1599_; 
v_a_1589_ = lean_ctor_get(v_r_1588_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v_r_1588_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1591_ = v_r_1588_;
v_isShared_1592_ = v_isSharedCheck_1599_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_a_1589_);
lean_dec(v_r_1588_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1599_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1594_; 
lean_inc(v_a_1589_);
if (v_isShared_1592_ == 0)
{
lean_ctor_set_tag(v___x_1591_, 1);
v___x_1594_ = v___x_1591_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v_a_1589_);
v___x_1594_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
lean_object* v___y_1595_; uint8_t v___y_1596_; uint8_t v_tag_1597_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___lam__0(v___y_1549_, v_isExporting_1556_, v___x_1572_, v___y_1547_, v___x_1584_, v___x_1594_);
v___y_1595_ = _res.v0;
v___y_1596_ = _res.v1;
}
lean_dec_ref(v___x_1594_);
lean_dec(v___y_1595_);
v_tag_1597_ = 0;
struct lean_results_1 _res = {v_a_1589_, v_tag_1597_};
return _res;
}
}
}
else
{
lean_object* v_a_1600_; lean_object* v___x_1601_; lean_object* v___y_1602_; uint8_t v___y_1603_; uint8_t v_tag_1604_; 
v_a_1600_ = lean_ctor_get(v_r_1588_, 0);
lean_inc(v_a_1600_);
lean_dec_ref_known(v_r_1588_, 1);
v___x_1601_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___lam__0(v___y_1549_, v_isExporting_1556_, v___x_1572_, v___y_1547_, v___x_1584_, v___x_1601_);
v___y_1602_ = _res.v0;
v___y_1603_ = _res.v1;
}
lean_dec(v___y_1602_);
v_tag_1604_ = 1;
struct lean_results_1 _res = {v_a_1600_, v_tag_1604_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___boxed(lean_object* v_x_1613_, lean_object* v_isExporting_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
uint8_t v_isExporting_boxed_1620_; lean_object* v_res_1621_; 
v_isExporting_boxed_1620_ = lean_unbox(v_isExporting_1614_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg(v_x_1613_, v_isExporting_boxed_1620_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
v_res_1621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1621_, 0, _res.v0);
}
lean_dec(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
return v_res_1621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___redArg(lean_object* v_x_1622_, uint8_t v_when_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_){
_start:
{
if (v_when_1623_ == 0)
{
lean_object* v___x_1629_; 
lean_inc(v___y_1627_);
lean_inc_ref(v___y_1626_);
lean_inc(v___y_1625_);
lean_inc_ref(v___y_1624_);
v___x_1629_ = lean_apply_5(v_x_1622_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1629_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1629_);
lean_dec_ref(v___x_1629_);
return _res;
}
else
{
uint8_t v___x_1630_; 
v___x_1630_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg(v_x_1622_, v___x_1630_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___redArg___boxed(lean_object* v_x_1633_, lean_object* v_when_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
uint8_t v_when_boxed_1640_; lean_object* v_res_1641_; 
v_when_boxed_1640_ = lean_unbox(v_when_1634_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___redArg(v_x_1633_, v_when_boxed_1640_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_);
v_res_1641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1641_, 0, _res.v0);
}
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
return v_res_1641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_reportDiag(lean_object* v_diag_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_){
_start:
{
lean_object* v___f_1648_; lean_object* v___y_1649_; uint8_t v___y_1650_; 
v___f_1648_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_reportDiag___lam__0___boxed), 6, 1);
lean_closure_set(v___f_1648_, 0, v_diag_1642_);
{
struct lean_results_1 _res = l_Lean_isDiagnosticsEnabled___redArg(v_a_1645_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
if (v___y_1650_ == 0)
{
uint8_t v___x_1651_; 
v___x_1651_ = lean_unbox(v___y_1649_);
if (v___x_1651_ == 0)
{
lean_object* v___x_1652_; uint8_t v_tag_1653_; 
lean_dec(v___y_1649_);
lean_dec_ref(v___f_1648_);
v___x_1652_ = lean_box(0);
v_tag_1653_ = 0;
struct lean_results_1 _res = {v___x_1652_, v_tag_1653_};
return _res;
}
else
{
uint8_t v___x_1654_; 
v___x_1654_ = lean_unbox(v___y_1649_);
lean_dec(v___y_1649_);
return l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___redArg(v___f_1648_, v___x_1654_, v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_);
}
}
else
{
uint8_t v_tag_1657_; 
lean_dec_ref(v___f_1648_);
v_tag_1657_ = 1;
struct lean_results_1 _res = {v___y_1649_, v_tag_1657_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_reportDiag___boxed(lean_object* v_diag_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_){
_start:
{
lean_object* v_res_1664_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_reportDiag(v_diag_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_);
v_res_1664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1664_, 0, _res.v0);
}
lean_dec(v_a_1662_);
lean_dec_ref(v_a_1661_);
lean_dec(v_a_1660_);
lean_dec_ref(v_a_1659_);
return v_res_1664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1(lean_object* v_00_u03b1_1665_, lean_object* v_x_1666_, uint8_t v_when_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___redArg(v_x_1666_, v_when_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1___boxed(lean_object* v_00_u03b1_1675_, lean_object* v_x_1676_, lean_object* v_when_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_){
_start:
{
uint8_t v_when_boxed_1683_; lean_object* v_res_1684_; 
v_when_boxed_1683_ = lean_unbox(v_when_1677_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1(v_00_u03b1_1675_, v_x_1676_, v_when_boxed_1683_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v_res_1684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1684_, 0, _res.v0);
}
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1685_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__5);
return v___x_1686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2(lean_object* v_00_u03b1_1687_, lean_object* v_x_1688_, uint8_t v_isExporting_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg(v_x_1688_, v_isExporting_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1697_, lean_object* v_x_1698_, lean_object* v_isExporting_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
uint8_t v_isExporting_boxed_1705_; lean_object* v_res_1706_; 
v_isExporting_boxed_1705_ = lean_unbox(v_isExporting_1699_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2(v_00_u03b1_1697_, v_x_1698_, v_isExporting_boxed_1705_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_);
v_res_1706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1706_, 0, _res.v0);
}
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
lean_dec(v___y_1701_);
lean_dec_ref(v___y_1700_);
return v_res_1706_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4___redArg(){
_start:
{
lean_object* v___x_1710_; 
v___x_1710_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2);
return v___x_1710_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v___dummy_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4___redArg();
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1713_){
_start:
{
lean_object* v___x_1714_; 
v___x_1714_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_Simp_reportDiag_spec__1_spec__2___redArg___closed__2);
return v___x_1714_;
}
}
lean_object* runtime_initialize_Lean_Meta_Diagnostics(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Diagnostics(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_Diagnostics(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Diagnostics(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_Diagnostics(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_Diagnostics(builtin);
}
#ifdef __cplusplus
}
#endif
