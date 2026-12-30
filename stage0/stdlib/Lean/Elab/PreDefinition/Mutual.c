// Lean compiler output
// Module: Lean.Elab.PreDefinition.Mutual
// Imports: public import Lean.Elab.PreDefinition.Basic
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_applyAttributesOf(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_eraseRecAppSyntax(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_abstractNestedProofs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
uint8_t l_Lean_Elab_DefKind_isTheorem(uint8_t);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedPreDefinition_default;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_PreDefinition_filterAttrs(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Lean_Elab_addNonRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_addNonRec(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_allowUnsafeReducibility;
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
struct lean_results_1 l_Lean_Meta_saveEqnAffectingOptions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "implemented_by"};
static const lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 249, 143, 128, 101, 138, 146, 72)}};
static const lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__3(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__0 = (const lean_object*)&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1;
static lean_once_cell_t l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2;
static lean_once_cell_t l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Mutual_addPreDefsFromUnary(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Mutual_cleanPreDef(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Mutual_cleanPreDef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__2;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reducible"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 67, 225, 118, 155, 2, 197, 97)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "semireducible"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(106, 254, 211, 230, 8, 182, 79, 36)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "instance_reducible"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(125, 180, 213, 185, 56, 77, 23, 14)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "implicit_reducible"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(138, 100, 121, 167, 26, 160, 176, 156)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__7_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Mutual_addPreDefAttributes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Mutual_addPreDefAttributes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__1(lean_object* v_opts_1_, lean_object* v_opt_2_){
_start:
{
lean_object* v_name_3_; lean_object* v_defValue_4_; lean_object* v_map_5_; lean_object* v___x_6_; 
v_name_3_ = lean_ctor_get(v_opt_2_, 0);
v_defValue_4_ = lean_ctor_get(v_opt_2_, 1);
v_map_5_ = lean_ctor_get(v_opts_1_, 0);
v___x_6_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5_, v_name_3_);
if (!lean_is_scalar(v___x_6_))
{
lean_object* v_val_7_; 
v_val_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc(v_val_7_);
lean_dec_ref_known(v___x_6_, 1);
if (lean_obj_tag(v_val_7_) == 3)
{
lean_object* v_v_8_; 
v_v_8_ = lean_ctor_get(v_val_7_, 0);
lean_inc(v_v_8_);
lean_dec_ref_known(v_val_7_, 1);
return v_v_8_;
}
else
{
lean_dec(v_val_7_);
lean_inc(v_defValue_4_);
return v_defValue_4_;
}
}
else
{
lean_inc(v_defValue_4_);
return v_defValue_4_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__1___boxed(lean_object* v_opts_9_, lean_object* v_opt_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Option_get___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__1(v_opts_9_, v_opt_10_);
lean_dec_ref(v_opt_10_);
lean_dec_ref(v_opts_9_);
return v_res_11_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0(lean_object* v_attr_15_){
_start:
{
lean_object* v_name_16_; lean_object* v___x_17_; uint8_t v___x_18_; 
v_name_16_ = lean_ctor_get(v_attr_15_, 0);
v___x_17_ = ((lean_object*)(l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___closed__1));
v___x_18_ = lean_name_eq(v_name_16_, v___x_17_);
if (v___x_18_ == 0)
{
uint8_t v___x_19_; 
v___x_19_ = 1;
return v___x_19_;
}
else
{
uint8_t v___x_20_; 
v___x_20_ = 0;
return v___x_20_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0___boxed(lean_object* v_attr_21_){
_start:
{
uint8_t v_res_22_; lean_object* v_r_23_; 
v_res_22_ = l_Lean_Elab_Mutual_addPreDefsFromUnary___lam__0(v_attr_21_);
lean_dec_ref(v_attr_21_);
v_r_23_ = lean_box(v_res_22_);
return v_r_23_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__3(lean_object* v_docCtx_24_, uint8_t v___x_25_, lean_object* v_declNames_26_, uint8_t v_cacheProofs_27_, lean_object* v_as_28_, size_t v_i_29_, size_t v_stop_30_, lean_object* v_b_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
uint8_t v___x_39_; 
v___x_39_ = lean_usize_dec_eq(v_i_29_, v_stop_30_);
if (v___x_39_ == 0)
{
uint8_t v___x_40_; lean_object* v___x_41_; lean_object* v___y_42_; uint8_t v___y_43_; 
v___x_40_ = 1;
v___x_41_ = lean_array_uget_borrowed(v_as_28_, v_i_29_);
lean_inc(v_declNames_26_);
lean_inc(v___x_41_);
lean_inc_ref(v_docCtx_24_);
{
struct lean_results_1 _res = l_Lean_Elab_addNonRec(v_docCtx_24_, v___x_41_, v___x_25_, v_declNames_26_, v_cacheProofs_27_, v___x_25_, v___x_40_, v___x_40_, v___y_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_, v___y_37_);
v___y_42_ = _res.v0;
v___y_43_ = _res.v1;
}
if (v___y_43_ == 0)
{
size_t v___x_44_; size_t v___x_45_; 
v___x_44_ = ((size_t)1ULL);
v___x_45_ = lean_usize_add(v_i_29_, v___x_44_);
v_i_29_ = v___x_45_;
v_b_31_ = v___y_42_;
goto _start;
}
else
{
lean_dec(v_declNames_26_);
lean_dec_ref(v_docCtx_24_);
struct lean_results_1 _res = {v___y_42_, v___y_43_};
return _res;
}
}
else
{
uint8_t v_tag_48_; 
lean_dec(v_declNames_26_);
lean_dec_ref(v_docCtx_24_);
v_tag_48_ = 0;
struct lean_results_1 _res = {v_b_31_, v_tag_48_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__3___boxed(lean_object* v_docCtx_49_, lean_object* v___x_50_, lean_object* v_declNames_51_, lean_object* v_cacheProofs_52_, lean_object* v_as_53_, lean_object* v_i_54_, lean_object* v_stop_55_, lean_object* v_b_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
uint8_t v___x_4278__boxed_64_; uint8_t v_cacheProofs_boxed_65_; size_t v_i_boxed_66_; size_t v_stop_boxed_67_; lean_object* v_res_68_; 
v___x_4278__boxed_64_ = lean_unbox(v___x_50_);
v_cacheProofs_boxed_65_ = lean_unbox(v_cacheProofs_52_);
v_i_boxed_66_ = lean_unbox_usize(v_i_54_);
lean_dec(v_i_54_);
v_stop_boxed_67_ = lean_unbox_usize(v_stop_55_);
lean_dec(v_stop_55_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__3(v_docCtx_49_, v___x_4278__boxed_64_, v_declNames_51_, v_cacheProofs_boxed_65_, v_as_53_, v_i_boxed_66_, v_stop_boxed_67_, v_b_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_);
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
lean_dec(v___y_58_);
lean_dec_ref(v___y_57_);
lean_dec_ref(v_as_53_);
return v_res_68_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg(uint8_t v_flag_69_, lean_object* v___y_70_){
_start:
{
lean_object* v___x_72_; lean_object* v_infoState_73_; lean_object* v_env_74_; lean_object* v_nextMacroScope_75_; lean_object* v_ngen_76_; lean_object* v_auxDeclNGen_77_; lean_object* v_traceState_78_; lean_object* v_cache_79_; lean_object* v_recordedDeps_80_; lean_object* v_messages_81_; lean_object* v_snapshotTasks_82_; lean_object* v___x_84_; uint8_t v_isShared_85_; uint8_t v_isSharedCheck_102_; 
v___x_72_ = lean_st_ref_take(v___y_70_);
v_infoState_73_ = lean_ctor_get(v___x_72_, 8);
v_env_74_ = lean_ctor_get(v___x_72_, 0);
v_nextMacroScope_75_ = lean_ctor_get(v___x_72_, 1);
v_ngen_76_ = lean_ctor_get(v___x_72_, 2);
v_auxDeclNGen_77_ = lean_ctor_get(v___x_72_, 3);
v_traceState_78_ = lean_ctor_get(v___x_72_, 4);
v_cache_79_ = lean_ctor_get(v___x_72_, 5);
v_recordedDeps_80_ = lean_ctor_get(v___x_72_, 6);
v_messages_81_ = lean_ctor_get(v___x_72_, 7);
v_snapshotTasks_82_ = lean_ctor_get(v___x_72_, 9);
v_isSharedCheck_102_ = !lean_is_exclusive(v___x_72_);
if (v_isSharedCheck_102_ == 0)
{
v___x_84_ = v___x_72_;
v_isShared_85_ = v_isSharedCheck_102_;
goto v_resetjp_83_;
}
else
{
lean_inc(v_snapshotTasks_82_);
lean_inc(v_infoState_73_);
lean_inc(v_messages_81_);
lean_inc(v_recordedDeps_80_);
lean_inc(v_cache_79_);
lean_inc(v_traceState_78_);
lean_inc(v_auxDeclNGen_77_);
lean_inc(v_ngen_76_);
lean_inc(v_nextMacroScope_75_);
lean_inc(v_env_74_);
lean_dec(v___x_72_);
v___x_84_ = lean_box(0);
v_isShared_85_ = v_isSharedCheck_102_;
goto v_resetjp_83_;
}
v_resetjp_83_:
{
lean_object* v_assignment_86_; lean_object* v_lazyAssignment_87_; lean_object* v_trees_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_101_; 
v_assignment_86_ = lean_ctor_get(v_infoState_73_, 0);
v_lazyAssignment_87_ = lean_ctor_get(v_infoState_73_, 1);
v_trees_88_ = lean_ctor_get(v_infoState_73_, 2);
v_isSharedCheck_101_ = !lean_is_exclusive(v_infoState_73_);
if (v_isSharedCheck_101_ == 0)
{
v___x_90_ = v_infoState_73_;
v_isShared_91_ = v_isSharedCheck_101_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_trees_88_);
lean_inc(v_lazyAssignment_87_);
lean_inc(v_assignment_86_);
lean_dec(v_infoState_73_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_101_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v___x_92_; lean_object* v___x_94_; 
v___x_92_ = lean_box(0);
if (v_isShared_91_ == 0)
{
v___x_94_ = v___x_90_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_assignment_86_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v_lazyAssignment_87_);
lean_ctor_set(v_reuseFailAlloc_100_, 2, v_trees_88_);
v___x_94_ = v_reuseFailAlloc_100_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
lean_object* v___x_96_; 
lean_ctor_set_uint8(v___x_94_, sizeof(void*)*3, v_flag_69_);
if (v_isShared_85_ == 0)
{
lean_ctor_set(v___x_84_, 8, v___x_94_);
v___x_96_ = v___x_84_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v_env_74_);
lean_ctor_set(v_reuseFailAlloc_99_, 1, v_nextMacroScope_75_);
lean_ctor_set(v_reuseFailAlloc_99_, 2, v_ngen_76_);
lean_ctor_set(v_reuseFailAlloc_99_, 3, v_auxDeclNGen_77_);
lean_ctor_set(v_reuseFailAlloc_99_, 4, v_traceState_78_);
lean_ctor_set(v_reuseFailAlloc_99_, 5, v_cache_79_);
lean_ctor_set(v_reuseFailAlloc_99_, 6, v_recordedDeps_80_);
lean_ctor_set(v_reuseFailAlloc_99_, 7, v_messages_81_);
lean_ctor_set(v_reuseFailAlloc_99_, 8, v___x_94_);
lean_ctor_set(v_reuseFailAlloc_99_, 9, v_snapshotTasks_82_);
v___x_96_ = v_reuseFailAlloc_99_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
lean_object* v___x_97_; uint8_t v_tag_98_; 
v___x_97_ = lean_st_ref_put(v___y_70_, v___x_96_);
v_tag_98_ = 0;
struct lean_results_1 _res = {v___x_92_, v_tag_98_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg___boxed(lean_object* v_flag_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
uint8_t v_flag_boxed_106_; lean_object* v_res_107_; 
v_flag_boxed_106_ = lean_unbox(v_flag_103_);
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg(v_flag_boxed_106_, v___y_104_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v___y_104_);
return v_res_107_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___redArg(uint8_t v_flag_108_, lean_object* v_x_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v___x_117_; lean_object* v_infoState_118_; uint8_t v_enabled_119_; lean_object* v_a_121_; lean_object* v___y_125_; uint8_t v___y_126_; lean_object* v___x_127_; 
v___x_117_ = lean_st_ref_get(v___y_115_);
v_infoState_118_ = lean_ctor_get(v___x_117_, 8);
lean_inc_ref(v_infoState_118_);
lean_dec(v___x_117_);
v_enabled_119_ = lean_ctor_get_uint8(v_infoState_118_, sizeof(void*)*3);
lean_dec_ref(v_infoState_118_);
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg(v_flag_108_, v___y_115_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
lean_dec(v___y_125_);
lean_inc(v___y_115_);
lean_inc_ref(v___y_114_);
lean_inc(v___y_113_);
lean_inc_ref(v___y_112_);
lean_inc(v___y_111_);
lean_inc_ref(v___y_110_);
v___x_127_ = lean_apply_7(v_x_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, lean_box(0));
if (lean_ptr_tag(v___x_127_) == 0)
{
lean_object* v_a_128_; lean_object* v___y_129_; uint8_t v___y_130_; uint8_t v_tag_131_; 
v_a_128_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_127_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg(v_enabled_119_, v___y_115_);
v___y_129_ = _res.v0;
v___y_130_ = _res.v1;
}
lean_dec(v___y_129_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v_a_128_, v_tag_131_};
return _res;
}
else
{
lean_object* v_a_132_; 
v_a_132_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_a_132_);
lean_dec_ref_known(v___x_127_, 1);
v_a_121_ = v_a_132_;
goto v___jp_120_;
}
v___jp_120_:
{
lean_object* v___y_122_; uint8_t v___y_123_; uint8_t v_tag_124_; 
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg(v_enabled_119_, v___y_115_);
v___y_122_ = _res.v0;
v___y_123_ = _res.v1;
}
lean_dec(v___y_122_);
v_tag_124_ = 1;
struct lean_results_1 _res = {v_a_121_, v_tag_124_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___redArg___boxed(lean_object* v_flag_133_, lean_object* v_x_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
uint8_t v_flag_boxed_142_; lean_object* v_res_143_; 
v_flag_boxed_142_ = lean_unbox(v_flag_133_);
{
struct lean_results_1 _res = l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___redArg(v_flag_boxed_142_, v_x_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
v_res_143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_143_, 0, _res.v0);
}
lean_dec(v___y_140_);
lean_dec_ref(v___y_139_);
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__0(lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
if (!lean_is_scalar(v_a_144_))
{
lean_object* v_head_147_; lean_object* v_tail_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_157_; 
v_head_147_ = lean_ctor_get(v_a_144_, 0);
v_tail_148_ = lean_ctor_get(v_a_144_, 1);
v_isSharedCheck_157_ = !lean_is_exclusive(v_a_144_);
if (v_isSharedCheck_157_ == 0)
{
v___x_150_ = v_a_144_;
v_isShared_151_ = v_isSharedCheck_157_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_tail_148_);
lean_inc(v_head_147_);
lean_dec(v_a_144_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_157_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v_declName_152_; lean_object* v___x_154_; 
v_declName_152_ = lean_ctor_get(v_head_147_, 3);
lean_inc(v_declName_152_);
lean_dec(v_head_147_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 1, v_a_145_);
lean_ctor_set(v___x_150_, 0, v_declName_152_);
v___x_154_ = v___x_150_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_declName_152_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_a_145_);
v___x_154_ = v_reuseFailAlloc_156_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
v_a_144_ = v_tail_148_;
v_a_145_ = v___x_154_;
goto _start;
}
}
}
else
{
lean_object* v___x_146_; 
v___x_146_ = l_List_reverse___redArg(v_a_145_);
return v___x_146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5(lean_object* v_o_161_, lean_object* v_k_162_, uint8_t v_v_163_){
_start:
{
lean_object* v_map_164_; uint8_t v_hasTrace_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_179_; 
v_map_164_ = lean_ctor_get(v_o_161_, 0);
v_hasTrace_165_ = lean_ctor_get_uint8(v_o_161_, sizeof(void*)*1);
v_isSharedCheck_179_ = !lean_is_exclusive(v_o_161_);
if (v_isSharedCheck_179_ == 0)
{
v___x_167_ = v_o_161_;
v_isShared_168_ = v_isSharedCheck_179_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_map_164_);
lean_dec(v_o_161_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_179_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_169_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_169_, 0, v_v_163_);
lean_inc(v_k_162_);
v___x_170_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_162_, v___x_169_, v_map_164_);
if (v_hasTrace_165_ == 0)
{
lean_object* v___x_171_; uint8_t v___x_172_; lean_object* v___x_174_; 
v___x_171_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___closed__1));
v___x_172_ = l_Lean_Name_isPrefixOf(v___x_171_, v_k_162_);
lean_dec(v_k_162_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 0, v___x_170_);
v___x_174_ = v___x_167_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_170_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
lean_ctor_set_uint8(v___x_174_, sizeof(void*)*1, v___x_172_);
return v___x_174_;
}
}
else
{
lean_object* v___x_177_; 
lean_dec(v_k_162_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 0, v___x_170_);
v___x_177_ = v___x_167_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v___x_170_);
lean_ctor_set_uint8(v_reuseFailAlloc_178_, sizeof(void*)*1, v_hasTrace_165_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5___boxed(lean_object* v_o_180_, lean_object* v_k_181_, lean_object* v_v_182_){
_start:
{
uint8_t v_v_boxed_183_; lean_object* v_res_184_; 
v_v_boxed_183_ = lean_unbox(v_v_182_);
v_res_184_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5(v_o_180_, v_k_181_, v_v_boxed_183_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4(lean_object* v_opts_185_, lean_object* v_opt_186_, uint8_t v_val_187_){
_start:
{
lean_object* v_name_188_; lean_object* v___x_189_; 
v_name_188_ = lean_ctor_get(v_opt_186_, 0);
lean_inc(v_name_188_);
lean_dec_ref(v_opt_186_);
v___x_189_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4_spec__5(v_opts_185_, v_name_188_, v_val_187_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4___boxed(lean_object* v_opts_190_, lean_object* v_opt_191_, lean_object* v_val_192_){
_start:
{
uint8_t v_val_boxed_193_; lean_object* v_res_194_; 
v_val_boxed_193_ = lean_unbox(v_val_192_);
v_res_194_ = l_Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4(v_opts_190_, v_opt_191_, v_val_boxed_193_);
return v_res_194_;
}
}
static lean_object* _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1(void){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_196_;
}
}
static lean_object* _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2(void){
_start:
{
lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_197_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1);
v___x_198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
return v___x_198_;
}
}
static lean_object* _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2);
v___x_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___x_199_);
return v___x_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Mutual_addPreDefsFromUnary(lean_object* v_docCtx_201_, lean_object* v_preDefs_202_, lean_object* v_preDefsNonrec_203_, lean_object* v_unaryPreDefNonRec_204_, uint8_t v_cacheProofs_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
lean_object* v_declName_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v_toCold_217_; lean_object* v_declName_218_; lean_object* v_currRecDepth_219_; lean_object* v_ref_220_; uint8_t v_suppressElabErrors_221_; uint8_t v_checkDeprecated_222_; uint8_t v_isRecordingDeps_223_; lean_object* v_fileName_224_; lean_object* v_fileMap_225_; lean_object* v_options_226_; lean_object* v_currNamespace_227_; lean_object* v_openDecls_228_; lean_object* v_initHeartbeats_229_; lean_object* v_maxHeartbeats_230_; lean_object* v_quotContext_231_; lean_object* v_currMacroScope_232_; lean_object* v_cancelTk_x3f_233_; lean_object* v_inheritedTraceOptions_234_; lean_object* v___f_235_; lean_object* v_preDefNonRec_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v_declNames_239_; uint8_t v___x_240_; lean_object* v___y_242_; uint16_t v___y_243_; lean_object* v_fileName_244_; lean_object* v_fileMap_245_; lean_object* v_currNamespace_246_; lean_object* v_openDecls_247_; lean_object* v_initHeartbeats_248_; lean_object* v_maxHeartbeats_249_; lean_object* v_quotContext_250_; lean_object* v_currMacroScope_251_; lean_object* v_cancelTk_x3f_252_; lean_object* v_inheritedTraceOptions_253_; lean_object* v_currRecDepth_254_; lean_object* v_ref_255_; uint8_t v_suppressElabErrors_256_; uint8_t v_checkDeprecated_257_; uint8_t v_isRecordingDeps_258_; lean_object* v___y_259_; uint8_t v___y_321_; lean_object* v___y_322_; uint16_t v___y_323_; lean_object* v___y_346_; 
v_declName_213_ = lean_ctor_get(v_unaryPreDefNonRec_204_, 3);
lean_inc(v_declName_213_);
v___x_214_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_array_get_borrowed(v___x_214_, v_preDefs_202_, v___x_215_);
v_toCold_217_ = lean_ctor_get(v_a_210_, 0);
v_declName_218_ = lean_ctor_get(v___x_216_, 3);
lean_inc(v_declName_218_);
v_currRecDepth_219_ = lean_ctor_get(v_a_210_, 1);
v_ref_220_ = lean_ctor_get(v_a_210_, 2);
v_suppressElabErrors_221_ = lean_ctor_get_uint8(v_a_210_, sizeof(void*)*3 + 2);
v_checkDeprecated_222_ = lean_ctor_get_uint8(v_a_210_, sizeof(void*)*3 + 3);
v_isRecordingDeps_223_ = lean_ctor_get_uint8(v_a_210_, sizeof(void*)*3 + 4);
v_fileName_224_ = lean_ctor_get(v_toCold_217_, 0);
v_fileMap_225_ = lean_ctor_get(v_toCold_217_, 1);
v_options_226_ = lean_ctor_get(v_toCold_217_, 2);
v_currNamespace_227_ = lean_ctor_get(v_toCold_217_, 4);
v_openDecls_228_ = lean_ctor_get(v_toCold_217_, 5);
v_initHeartbeats_229_ = lean_ctor_get(v_toCold_217_, 6);
v_maxHeartbeats_230_ = lean_ctor_get(v_toCold_217_, 7);
v_quotContext_231_ = lean_ctor_get(v_toCold_217_, 8);
v_currMacroScope_232_ = lean_ctor_get(v_toCold_217_, 9);
v_cancelTk_x3f_233_ = lean_ctor_get(v_toCold_217_, 10);
v_inheritedTraceOptions_234_ = lean_ctor_get(v_toCold_217_, 11);
v___f_235_ = ((lean_object*)(l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__0));
v_preDefNonRec_236_ = l_Lean_Elab_PreDefinition_filterAttrs(v_unaryPreDefNonRec_204_, v___f_235_);
v___x_237_ = lean_array_to_list(v_preDefs_202_);
v___x_238_ = lean_box(0);
v_declNames_239_ = l_List_mapTR_loop___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__0(v___x_237_, v___x_238_);
v___x_240_ = lean_name_eq(v_declName_213_, v_declName_218_);
lean_dec(v_declName_218_);
lean_dec(v_declName_213_);
if (v_isRecordingDeps_223_ == 0)
{
lean_object* v___x_357_; uint8_t v___x_358_; lean_object* v___x_359_; 
v___x_357_ = l_Lean_allowUnsafeReducibility;
v___x_358_ = 1;
lean_inc_ref(v_options_226_);
v___x_359_ = l_Lean_Option_set___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__4(v_options_226_, v___x_357_, v___x_358_);
v___y_346_ = v___x_359_;
goto v___jp_345_;
}
else
{
lean_object* v___x_360_; 
lean_inc_ref(v_options_226_);
v___x_360_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_226_);
v___y_346_ = v___x_360_;
goto v___jp_345_;
}
v___jp_241_:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_260_ = l_Lean_maxRecDepth;
v___x_261_ = l_Lean_Option_get___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__1(v___y_242_, v___x_260_);
v___x_262_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_262_, 0, v_fileName_244_);
lean_ctor_set(v___x_262_, 1, v_fileMap_245_);
lean_ctor_set(v___x_262_, 2, v___y_242_);
lean_ctor_set(v___x_262_, 3, v___x_261_);
lean_ctor_set(v___x_262_, 4, v_currNamespace_246_);
lean_ctor_set(v___x_262_, 5, v_openDecls_247_);
lean_ctor_set(v___x_262_, 6, v_initHeartbeats_248_);
lean_ctor_set(v___x_262_, 7, v_maxHeartbeats_249_);
lean_ctor_set(v___x_262_, 8, v_quotContext_250_);
lean_ctor_set(v___x_262_, 9, v_currMacroScope_251_);
lean_ctor_set(v___x_262_, 10, v_cancelTk_x3f_252_);
lean_ctor_set(v___x_262_, 11, v_inheritedTraceOptions_253_);
lean_inc(v_ref_255_);
lean_inc(v_currRecDepth_254_);
v___x_263_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_263_, 0, v___x_262_);
lean_ctor_set(v___x_263_, 1, v_currRecDepth_254_);
lean_ctor_set(v___x_263_, 2, v_ref_255_);
lean_ctor_set_uint16(v___x_263_, sizeof(void*)*3, v___y_243_);
lean_ctor_set_uint8(v___x_263_, sizeof(void*)*3 + 2, v_suppressElabErrors_256_);
lean_ctor_set_uint8(v___x_263_, sizeof(void*)*3 + 3, v_checkDeprecated_257_);
lean_ctor_set_uint8(v___x_263_, sizeof(void*)*3 + 4, v_isRecordingDeps_258_);
if (v___x_240_ == 0)
{
lean_object* v_modifiers_264_; lean_object* v_ref_265_; uint8_t v_kind_266_; lean_object* v_levelParams_267_; lean_object* v_declName_268_; lean_object* v_binders_269_; lean_object* v_numSectionVars_270_; lean_object* v_type_271_; lean_object* v_value_272_; lean_object* v_termination_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_314_; 
v_modifiers_264_ = lean_ctor_get(v_preDefNonRec_236_, 2);
v_ref_265_ = lean_ctor_get(v_preDefNonRec_236_, 0);
v_kind_266_ = lean_ctor_get_uint8(v_preDefNonRec_236_, sizeof(void*)*9);
v_levelParams_267_ = lean_ctor_get(v_preDefNonRec_236_, 1);
v_declName_268_ = lean_ctor_get(v_preDefNonRec_236_, 3);
v_binders_269_ = lean_ctor_get(v_preDefNonRec_236_, 4);
v_numSectionVars_270_ = lean_ctor_get(v_preDefNonRec_236_, 5);
v_type_271_ = lean_ctor_get(v_preDefNonRec_236_, 6);
v_value_272_ = lean_ctor_get(v_preDefNonRec_236_, 7);
v_termination_273_ = lean_ctor_get(v_preDefNonRec_236_, 8);
v_isSharedCheck_314_ = !lean_is_exclusive(v_preDefNonRec_236_);
if (v_isSharedCheck_314_ == 0)
{
v___x_275_ = v_preDefNonRec_236_;
v_isShared_276_ = v_isSharedCheck_314_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_termination_273_);
lean_inc(v_value_272_);
lean_inc(v_type_271_);
lean_inc(v_numSectionVars_270_);
lean_inc(v_binders_269_);
lean_inc(v_declName_268_);
lean_inc(v_modifiers_264_);
lean_inc(v_levelParams_267_);
lean_inc(v_ref_265_);
lean_dec(v_preDefNonRec_236_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_314_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v_stx_277_; uint8_t v_visibility_278_; uint8_t v_isProtected_279_; uint8_t v_computeKind_280_; uint8_t v_recKind_281_; uint8_t v_isUnsafe_282_; lean_object* v_attrs_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_312_; 
v_stx_277_ = lean_ctor_get(v_modifiers_264_, 0);
v_visibility_278_ = lean_ctor_get_uint8(v_modifiers_264_, sizeof(void*)*3);
v_isProtected_279_ = lean_ctor_get_uint8(v_modifiers_264_, sizeof(void*)*3 + 1);
v_computeKind_280_ = lean_ctor_get_uint8(v_modifiers_264_, sizeof(void*)*3 + 2);
v_recKind_281_ = lean_ctor_get_uint8(v_modifiers_264_, sizeof(void*)*3 + 3);
v_isUnsafe_282_ = lean_ctor_get_uint8(v_modifiers_264_, sizeof(void*)*3 + 4);
v_attrs_283_ = lean_ctor_get(v_modifiers_264_, 2);
v_isSharedCheck_312_ = !lean_is_exclusive(v_modifiers_264_);
if (v_isSharedCheck_312_ == 0)
{
lean_object* v_unused_313_; 
v_unused_313_ = lean_ctor_get(v_modifiers_264_, 1);
lean_dec(v_unused_313_);
v___x_285_ = v_modifiers_264_;
v_isShared_286_ = v_isSharedCheck_312_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_attrs_283_);
lean_inc(v_stx_277_);
lean_dec(v_modifiers_264_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_312_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_287_ = lean_box(0);
if (v_isShared_286_ == 0)
{
lean_ctor_set(v___x_285_, 1, v___x_287_);
v___x_289_ = v___x_285_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v_stx_277_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_311_, 2, v_attrs_283_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*3, v_visibility_278_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*3 + 1, v_isProtected_279_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*3 + 2, v_computeKind_280_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*3 + 3, v_recKind_281_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*3 + 4, v_isUnsafe_282_);
v___x_289_ = v_reuseFailAlloc_311_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
lean_object* v___x_291_; 
lean_inc(v_declName_268_);
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 2, v___x_289_);
v___x_291_ = v___x_275_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_ref_265_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v_levelParams_267_);
lean_ctor_set(v_reuseFailAlloc_310_, 2, v___x_289_);
lean_ctor_set(v_reuseFailAlloc_310_, 3, v_declName_268_);
lean_ctor_set(v_reuseFailAlloc_310_, 4, v_binders_269_);
lean_ctor_set(v_reuseFailAlloc_310_, 5, v_numSectionVars_270_);
lean_ctor_set(v_reuseFailAlloc_310_, 6, v_type_271_);
lean_ctor_set(v_reuseFailAlloc_310_, 7, v_value_272_);
lean_ctor_set(v_reuseFailAlloc_310_, 8, v_termination_273_);
lean_ctor_set_uint8(v_reuseFailAlloc_310_, sizeof(void*)*9, v_kind_266_);
v___x_291_ = v_reuseFailAlloc_310_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
lean_object* v___x_292_; uint8_t v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___y_300_; uint8_t v___y_301_; 
v___x_292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_292_, 0, v_declName_268_);
lean_ctor_set(v___x_292_, 1, v___x_238_);
v___x_293_ = 1;
v___x_294_ = lean_box(v___x_240_);
v___x_295_ = lean_box(v_cacheProofs_205_);
v___x_296_ = lean_box(v___x_240_);
v___x_297_ = lean_box(v___x_293_);
v___x_298_ = lean_box(v___x_293_);
lean_inc_ref(v_docCtx_201_);
v___x_299_ = lean_alloc_closure((void*)(l_Lean_Elab_addNonRec___boxed), 15, 8);
lean_closure_set(v___x_299_, 0, v_docCtx_201_);
lean_closure_set(v___x_299_, 1, v___x_291_);
lean_closure_set(v___x_299_, 2, v___x_294_);
lean_closure_set(v___x_299_, 3, v___x_292_);
lean_closure_set(v___x_299_, 4, v___x_295_);
lean_closure_set(v___x_299_, 5, v___x_296_);
lean_closure_set(v___x_299_, 6, v___x_297_);
lean_closure_set(v___x_299_, 7, v___x_298_);
{
struct lean_results_1 _res = l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___redArg(v___x_240_, v___x_299_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v___x_263_, v___y_259_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
lean_dec(v___y_300_);
v___x_302_ = lean_array_get_size(v_preDefsNonrec_203_);
v___x_303_ = lean_box(0);
v___x_304_ = lean_nat_dec_lt(v___x_215_, v___x_302_);
if (v___x_304_ == 0)
{
uint8_t v_tag_305_; 
lean_dec_ref_known(v___x_263_, 3);
lean_dec(v_declNames_239_);
lean_dec_ref(v_docCtx_201_);
v_tag_305_ = 0;
struct lean_results_1 _res = {v___x_303_, v_tag_305_};
return _res;
}
else
{
size_t v___x_306_; size_t v___x_307_; lean_object* v___y_308_; uint8_t v___y_309_; 
v___x_306_ = ((size_t)0ULL);
v___x_307_ = lean_usize_of_nat(v___x_302_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__3(v_docCtx_201_, v___x_240_, v_declNames_239_, v_cacheProofs_205_, v_preDefsNonrec_203_, v___x_306_, v___x_307_, v___x_303_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v___x_263_, v___y_259_);
v___y_308_ = _res.v0;
v___y_309_ = _res.v1;
}
lean_dec_ref_known(v___x_263_, 3);
struct lean_results_1 _res = {v___y_308_, v___y_309_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_263_, 3);
lean_dec(v_declNames_239_);
lean_dec_ref(v_docCtx_201_);
struct lean_results_1 _res = {v___y_300_, v___y_301_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_declName_315_; uint8_t v___x_316_; lean_object* v___x_317_; lean_object* v___y_318_; uint8_t v___y_319_; 
lean_dec(v_declNames_239_);
v_declName_315_ = lean_ctor_get(v_preDefNonRec_236_, 3);
v___x_316_ = 0;
lean_inc(v_declName_315_);
v___x_317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_317_, 0, v_declName_315_);
lean_ctor_set(v___x_317_, 1, v___x_238_);
{
struct lean_results_1 _res = l_Lean_Elab_addNonRec(v_docCtx_201_, v_preDefNonRec_236_, v___x_316_, v___x_317_, v_cacheProofs_205_, v___x_316_, v___x_240_, v___x_240_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v___x_263_, v___y_259_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
lean_dec_ref_known(v___x_263_, 3);
struct lean_results_1 _res = {v___y_318_, v___y_319_};
return _res;
}
}
v___jp_320_:
{
lean_object* v___x_324_; lean_object* v_env_325_; lean_object* v_nextMacroScope_326_; lean_object* v_ngen_327_; lean_object* v_auxDeclNGen_328_; lean_object* v_traceState_329_; lean_object* v_recordedDeps_330_; lean_object* v_messages_331_; lean_object* v_infoState_332_; lean_object* v_snapshotTasks_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_343_; 
v___x_324_ = lean_st_ref_take(v_a_211_);
v_env_325_ = lean_ctor_get(v___x_324_, 0);
v_nextMacroScope_326_ = lean_ctor_get(v___x_324_, 1);
v_ngen_327_ = lean_ctor_get(v___x_324_, 2);
v_auxDeclNGen_328_ = lean_ctor_get(v___x_324_, 3);
v_traceState_329_ = lean_ctor_get(v___x_324_, 4);
v_recordedDeps_330_ = lean_ctor_get(v___x_324_, 6);
v_messages_331_ = lean_ctor_get(v___x_324_, 7);
v_infoState_332_ = lean_ctor_get(v___x_324_, 8);
v_snapshotTasks_333_ = lean_ctor_get(v___x_324_, 9);
v_isSharedCheck_343_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_343_ == 0)
{
lean_object* v_unused_344_; 
v_unused_344_ = lean_ctor_get(v___x_324_, 5);
lean_dec(v_unused_344_);
v___x_335_ = v___x_324_;
v_isShared_336_ = v_isSharedCheck_343_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_snapshotTasks_333_);
lean_inc(v_infoState_332_);
lean_inc(v_messages_331_);
lean_inc(v_recordedDeps_330_);
lean_inc(v_traceState_329_);
lean_inc(v_auxDeclNGen_328_);
lean_inc(v_ngen_327_);
lean_inc(v_nextMacroScope_326_);
lean_inc(v_env_325_);
lean_dec(v___x_324_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_343_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_337_ = l_Lean_Kernel_enableDiag(v_env_325_, v___y_321_);
v___x_338_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 5, v___x_338_);
lean_ctor_set(v___x_335_, 0, v___x_337_);
v___x_340_ = v___x_335_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_337_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v_nextMacroScope_326_);
lean_ctor_set(v_reuseFailAlloc_342_, 2, v_ngen_327_);
lean_ctor_set(v_reuseFailAlloc_342_, 3, v_auxDeclNGen_328_);
lean_ctor_set(v_reuseFailAlloc_342_, 4, v_traceState_329_);
lean_ctor_set(v_reuseFailAlloc_342_, 5, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_342_, 6, v_recordedDeps_330_);
lean_ctor_set(v_reuseFailAlloc_342_, 7, v_messages_331_);
lean_ctor_set(v_reuseFailAlloc_342_, 8, v_infoState_332_);
lean_ctor_set(v_reuseFailAlloc_342_, 9, v_snapshotTasks_333_);
v___x_340_ = v_reuseFailAlloc_342_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
lean_object* v___x_341_; 
v___x_341_ = lean_st_ref_put(v_a_211_, v___x_340_);
lean_inc_ref(v_inheritedTraceOptions_234_);
lean_inc(v_cancelTk_x3f_233_);
lean_inc(v_currMacroScope_232_);
lean_inc(v_quotContext_231_);
lean_inc(v_maxHeartbeats_230_);
lean_inc(v_initHeartbeats_229_);
lean_inc(v_openDecls_228_);
lean_inc(v_currNamespace_227_);
lean_inc_ref(v_fileMap_225_);
lean_inc_ref(v_fileName_224_);
v___y_242_ = v___y_322_;
v___y_243_ = v___y_323_;
v_fileName_244_ = v_fileName_224_;
v_fileMap_245_ = v_fileMap_225_;
v_currNamespace_246_ = v_currNamespace_227_;
v_openDecls_247_ = v_openDecls_228_;
v_initHeartbeats_248_ = v_initHeartbeats_229_;
v_maxHeartbeats_249_ = v_maxHeartbeats_230_;
v_quotContext_250_ = v_quotContext_231_;
v_currMacroScope_251_ = v_currMacroScope_232_;
v_cancelTk_x3f_252_ = v_cancelTk_x3f_233_;
v_inheritedTraceOptions_253_ = v_inheritedTraceOptions_234_;
v_currRecDepth_254_ = v_currRecDepth_219_;
v_ref_255_ = v_ref_220_;
v_suppressElabErrors_256_ = v_suppressElabErrors_221_;
v_checkDeprecated_257_ = v_checkDeprecated_222_;
v_isRecordingDeps_258_ = v_isRecordingDeps_223_;
v___y_259_ = v_a_211_;
goto v___jp_241_;
}
}
}
v___jp_345_:
{
uint16_t v___x_347_; lean_object* v___x_348_; lean_object* v_env_349_; uint8_t v___x_350_; uint16_t v___x_351_; uint16_t v___x_352_; uint16_t v___x_353_; uint8_t v___x_354_; 
v___x_347_ = l_Lean_OptionFlags_ofOptions(v___y_346_);
v___x_348_ = lean_st_ref_get(v_a_211_);
v_env_349_ = lean_ctor_get(v___x_348_, 0);
lean_inc_ref(v_env_349_);
lean_dec(v___x_348_);
v___x_350_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_349_);
lean_dec_ref(v_env_349_);
v___x_351_ = 512;
v___x_352_ = lean_uint16_land(v___x_347_, v___x_351_);
v___x_353_ = 0;
v___x_354_ = lean_uint16_dec_eq(v___x_352_, v___x_353_);
if (v___x_354_ == 0)
{
if (v___x_350_ == 0)
{
uint8_t v___x_355_; 
v___x_355_ = 1;
v___y_321_ = v___x_355_;
v___y_322_ = v___y_346_;
v___y_323_ = v___x_347_;
goto v___jp_320_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_234_);
lean_inc(v_cancelTk_x3f_233_);
lean_inc(v_currMacroScope_232_);
lean_inc(v_quotContext_231_);
lean_inc(v_maxHeartbeats_230_);
lean_inc(v_initHeartbeats_229_);
lean_inc(v_openDecls_228_);
lean_inc(v_currNamespace_227_);
lean_inc_ref(v_fileMap_225_);
lean_inc_ref(v_fileName_224_);
v___y_242_ = v___y_346_;
v___y_243_ = v___x_347_;
v_fileName_244_ = v_fileName_224_;
v_fileMap_245_ = v_fileMap_225_;
v_currNamespace_246_ = v_currNamespace_227_;
v_openDecls_247_ = v_openDecls_228_;
v_initHeartbeats_248_ = v_initHeartbeats_229_;
v_maxHeartbeats_249_ = v_maxHeartbeats_230_;
v_quotContext_250_ = v_quotContext_231_;
v_currMacroScope_251_ = v_currMacroScope_232_;
v_cancelTk_x3f_252_ = v_cancelTk_x3f_233_;
v_inheritedTraceOptions_253_ = v_inheritedTraceOptions_234_;
v_currRecDepth_254_ = v_currRecDepth_219_;
v_ref_255_ = v_ref_220_;
v_suppressElabErrors_256_ = v_suppressElabErrors_221_;
v_checkDeprecated_257_ = v_checkDeprecated_222_;
v_isRecordingDeps_258_ = v_isRecordingDeps_223_;
v___y_259_ = v_a_211_;
goto v___jp_241_;
}
}
else
{
if (v___x_350_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_234_);
lean_inc(v_cancelTk_x3f_233_);
lean_inc(v_currMacroScope_232_);
lean_inc(v_quotContext_231_);
lean_inc(v_maxHeartbeats_230_);
lean_inc(v_initHeartbeats_229_);
lean_inc(v_openDecls_228_);
lean_inc(v_currNamespace_227_);
lean_inc_ref(v_fileMap_225_);
lean_inc_ref(v_fileName_224_);
v___y_242_ = v___y_346_;
v___y_243_ = v___x_347_;
v_fileName_244_ = v_fileName_224_;
v_fileMap_245_ = v_fileMap_225_;
v_currNamespace_246_ = v_currNamespace_227_;
v_openDecls_247_ = v_openDecls_228_;
v_initHeartbeats_248_ = v_initHeartbeats_229_;
v_maxHeartbeats_249_ = v_maxHeartbeats_230_;
v_quotContext_250_ = v_quotContext_231_;
v_currMacroScope_251_ = v_currMacroScope_232_;
v_cancelTk_x3f_252_ = v_cancelTk_x3f_233_;
v_inheritedTraceOptions_253_ = v_inheritedTraceOptions_234_;
v_currRecDepth_254_ = v_currRecDepth_219_;
v_ref_255_ = v_ref_220_;
v_suppressElabErrors_256_ = v_suppressElabErrors_221_;
v_checkDeprecated_257_ = v_checkDeprecated_222_;
v_isRecordingDeps_258_ = v_isRecordingDeps_223_;
v___y_259_ = v_a_211_;
goto v___jp_241_;
}
else
{
uint8_t v___x_356_; 
v___x_356_ = 0;
v___y_321_ = v___x_356_;
v___y_322_ = v___y_346_;
v___y_323_ = v___x_347_;
goto v___jp_320_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary___boxed(lean_object* v_docCtx_361_, lean_object* v_preDefs_362_, lean_object* v_preDefsNonrec_363_, lean_object* v_unaryPreDefNonRec_364_, lean_object* v_cacheProofs_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_){
_start:
{
uint8_t v_cacheProofs_boxed_373_; lean_object* v_res_374_; 
v_cacheProofs_boxed_373_ = lean_unbox(v_cacheProofs_365_);
{
struct lean_results_1 _res = l_Lean_Elab_Mutual_addPreDefsFromUnary(v_docCtx_361_, v_preDefs_362_, v_preDefsNonrec_363_, v_unaryPreDefNonRec_364_, v_cacheProofs_boxed_373_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v_a_371_);
lean_dec_ref(v_a_370_);
lean_dec(v_a_369_);
lean_dec_ref(v_a_368_);
lean_dec(v_a_367_);
lean_dec_ref(v_a_366_);
lean_dec_ref(v_preDefsNonrec_363_);
return v_res_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2(uint8_t v_flag_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
return l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___redArg(v_flag_375_, v___y_381_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2___boxed(lean_object* v_flag_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
uint8_t v_flag_boxed_393_; lean_object* v_res_394_; 
v_flag_boxed_393_ = lean_unbox(v_flag_385_);
{
struct lean_results_1 _res = l_Lean_Elab_enableInfoTree___at___00Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2_spec__2(v_flag_boxed_393_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v_res_394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_394_, 0, _res.v0);
}
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
return v_res_394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2(lean_object* v_00_u03b1_395_, uint8_t v_flag_396_, lean_object* v_x_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
return l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___redArg(v_flag_396_, v_x_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2___boxed(lean_object* v_00_u03b1_407_, lean_object* v_flag_408_, lean_object* v_x_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_){
_start:
{
uint8_t v_flag_boxed_417_; lean_object* v_res_418_; 
v_flag_boxed_417_ = lean_unbox(v_flag_408_);
{
struct lean_results_1 _res = l_Lean_Elab_withEnableInfoTree___at___00Lean_Elab_Mutual_addPreDefsFromUnary_spec__2(v_00_u03b1_407_, v_flag_boxed_417_, v_x_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_);
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
lean_dec_ref(v___y_412_);
lean_dec(v___y_411_);
lean_dec_ref(v___y_410_);
return v_res_418_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Mutual_cleanPreDef(lean_object* v_preDef_419_, uint8_t v_cacheProofs_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_){
_start:
{
lean_object* v___y_426_; uint8_t v___y_427_; 
{
struct lean_results_1 _res = l_Lean_Elab_eraseRecAppSyntax(v_preDef_419_, v_a_423_, v_a_424_);
v___y_426_ = _res.v0;
v___y_427_ = _res.v1;
}
if (v___y_427_ == 0)
{
return l_Lean_Elab_abstractNestedProofs(v___y_426_, v_cacheProofs_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_);
}
else
{
struct lean_results_1 _res = {v___y_426_, v___y_427_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Mutual_cleanPreDef___boxed(lean_object* v_preDef_430_, lean_object* v_cacheProofs_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_){
_start:
{
uint8_t v_cacheProofs_boxed_437_; lean_object* v_res_438_; 
v_cacheProofs_boxed_437_ = lean_unbox(v_cacheProofs_431_);
{
struct lean_results_1 _res = l_Lean_Elab_Mutual_cleanPreDef(v_preDef_430_, v_cacheProofs_boxed_437_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
v_res_438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_438_, 0, _res.v0);
}
lean_dec(v_a_435_);
lean_dec_ref(v_a_434_);
lean_dec(v_a_433_);
lean_dec_ref(v_a_432_);
return v_res_438_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___redArg(lean_object* v_as_439_, size_t v_sz_440_, size_t v_i_441_, lean_object* v_b_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
uint8_t v___x_446_; 
v___x_446_ = lean_usize_dec_lt(v_i_441_, v_sz_440_);
if (v___x_446_ == 0)
{
uint8_t v_tag_447_; 
v_tag_447_ = 0;
struct lean_results_1 _res = {v_b_442_, v_tag_447_};
return _res;
}
else
{
lean_object* v_a_448_; lean_object* v_declName_449_; lean_object* v___x_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
v_a_448_ = lean_array_uget_borrowed(v_as_439_, v_i_441_);
v_declName_449_ = lean_ctor_get(v_a_448_, 3);
v___x_450_ = lean_box(0);
lean_inc(v_declName_449_);
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v_declName_449_, v___y_443_, v___y_444_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
size_t v___x_453_; size_t v___x_454_; 
lean_dec(v___y_451_);
v___x_453_ = ((size_t)1ULL);
v___x_454_ = lean_usize_add(v_i_441_, v___x_453_);
v_i_441_ = v___x_454_;
v_b_442_ = v___x_450_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_451_, v___y_452_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___redArg___boxed(lean_object* v_as_457_, lean_object* v_sz_458_, lean_object* v_i_459_, lean_object* v_b_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_){
_start:
{
size_t v_sz_boxed_464_; size_t v_i_boxed_465_; lean_object* v_res_466_; 
v_sz_boxed_464_ = lean_unbox_usize(v_sz_458_);
lean_dec(v_sz_458_);
v_i_boxed_465_ = lean_unbox_usize(v_i_459_);
lean_dec(v_i_459_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___redArg(v_as_457_, v_sz_boxed_464_, v_i_boxed_465_, v_b_460_, v___y_461_, v___y_462_);
v_res_466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_466_, 0, _res.v0);
}
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec_ref(v_as_457_);
return v_res_466_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___redArg(lean_object* v_as_467_, size_t v_sz_468_, size_t v_i_469_, lean_object* v_b_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
uint8_t v___x_476_; 
v___x_476_ = lean_usize_dec_lt(v_i_469_, v_sz_468_);
if (v___x_476_ == 0)
{
uint8_t v_tag_477_; 
v_tag_477_ = 0;
struct lean_results_1 _res = {v_b_470_, v_tag_477_};
return _res;
}
else
{
lean_object* v_a_478_; lean_object* v_declName_479_; lean_object* v___x_480_; lean_object* v___y_481_; uint8_t v___y_482_; 
v_a_478_ = lean_array_uget_borrowed(v_as_467_, v_i_469_);
v_declName_479_ = lean_ctor_get(v_a_478_, 3);
v___x_480_ = lean_box(0);
lean_inc(v_declName_479_);
{
struct lean_results_1 _res = l_Lean_Meta_saveEqnAffectingOptions(v_declName_479_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
v___y_481_ = _res.v0;
v___y_482_ = _res.v1;
}
if (v___y_482_ == 0)
{
size_t v___x_483_; size_t v___x_484_; 
lean_dec(v___y_481_);
v___x_483_ = ((size_t)1ULL);
v___x_484_ = lean_usize_add(v_i_469_, v___x_483_);
v_i_469_ = v___x_484_;
v_b_470_ = v___x_480_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_481_, v___y_482_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___redArg___boxed(lean_object* v_as_487_, lean_object* v_sz_488_, lean_object* v_i_489_, lean_object* v_b_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
size_t v_sz_boxed_496_; size_t v_i_boxed_497_; lean_object* v_res_498_; 
v_sz_boxed_496_ = lean_unbox_usize(v_sz_488_);
lean_dec(v_sz_488_);
v_i_boxed_497_ = lean_unbox_usize(v_i_489_);
lean_dec(v_i_489_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___redArg(v_as_487_, v_sz_boxed_496_, v_i_boxed_497_, v_b_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_);
v_res_498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_498_, 0, _res.v0);
}
lean_dec(v___y_494_);
lean_dec_ref(v___y_493_);
lean_dec(v___y_492_);
lean_dec_ref(v___y_491_);
lean_dec_ref(v_as_487_);
return v_res_498_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__5(lean_object* v_as_499_, size_t v_sz_500_, size_t v_i_501_, lean_object* v_b_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
uint8_t v___x_510_; 
v___x_510_ = lean_usize_dec_lt(v_i_501_, v_sz_500_);
if (v___x_510_ == 0)
{
uint8_t v_tag_511_; 
v_tag_511_ = 0;
struct lean_results_1 _res = {v_b_502_, v_tag_511_};
return _res;
}
else
{
lean_object* v___x_512_; lean_object* v_a_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; uint8_t v___x_517_; lean_object* v___y_518_; uint8_t v___y_519_; 
v___x_512_ = lean_box(0);
v_a_513_ = lean_array_uget_borrowed(v_as_499_, v_i_501_);
v___x_514_ = lean_unsigned_to_nat(1u);
v___x_515_ = lean_mk_empty_array_with_capacity(v___x_514_);
lean_inc(v_a_513_);
v___x_516_ = lean_array_push(v___x_515_, v_a_513_);
v___x_517_ = 1;
{
struct lean_results_1 _res = l_Lean_Elab_applyAttributesOf(v___x_516_, v___x_517_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_);
v___y_518_ = _res.v0;
v___y_519_ = _res.v1;
}
lean_dec_ref(v___x_516_);
if (v___y_519_ == 0)
{
size_t v___x_520_; size_t v___x_521_; 
lean_dec(v___y_518_);
v___x_520_ = ((size_t)1ULL);
v___x_521_ = lean_usize_add(v_i_501_, v___x_520_);
v_i_501_ = v___x_521_;
v_b_502_ = v___x_512_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_518_, v___y_519_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__5___boxed(lean_object* v_as_524_, lean_object* v_sz_525_, lean_object* v_i_526_, lean_object* v_b_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_){
_start:
{
size_t v_sz_boxed_535_; size_t v_i_boxed_536_; lean_object* v_res_537_; 
v_sz_boxed_535_ = lean_unbox_usize(v_sz_525_);
lean_dec(v_sz_525_);
v_i_boxed_536_ = lean_unbox_usize(v_i_526_);
lean_dec(v_i_526_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__5(v_as_524_, v_sz_boxed_535_, v_i_boxed_536_, v_b_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_);
v_res_537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_537_, 0, _res.v0);
}
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
lean_dec(v___y_531_);
lean_dec_ref(v___y_530_);
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
lean_dec_ref(v_as_524_);
return v_res_537_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1);
v___x_539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_539_, 0, v___x_538_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg(){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg___closed__0);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg___boxed(lean_object* v___dummy_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg();
return v_res_543_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__1);
v___x_545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_545_, 0, v___x_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg(){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg___closed__0);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v___dummy_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg();
return v_res_549_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_550_; 
v___x_550_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7___redArg();
return v___x_550_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2);
v___x_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_552_, 0, v___x_551_);
lean_ctor_set(v___x_552_, 1, v___x_551_);
return v___x_552_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_553_ = lean_unsigned_to_nat(0u);
v___x_554_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2);
v___x_555_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_555_, 0, v___x_554_);
lean_ctor_set(v___x_555_, 1, v___x_554_);
lean_ctor_set(v___x_555_, 2, v___x_553_);
return v___x_555_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_556_; 
v___x_556_ = l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2___redArg();
return v___x_556_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_557_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3);
v___x_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
lean_ctor_set(v___x_558_, 1, v___x_557_);
return v___x_558_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_559_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3);
v___x_560_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__4);
v___x_561_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__2);
v___x_562_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__1);
v___x_563_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__2);
v___x_564_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0);
v___x_565_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
lean_ctor_set(v___x_565_, 1, v___x_563_);
lean_ctor_set(v___x_565_, 2, v___x_562_);
lean_ctor_set(v___x_565_, 3, v___x_563_);
lean_ctor_set(v___x_565_, 4, v___x_563_);
lean_ctor_set(v___x_565_, 5, v___x_563_);
lean_ctor_set(v___x_565_, 6, v___x_561_);
lean_ctor_set(v___x_565_, 7, v___x_560_);
lean_ctor_set(v___x_565_, 8, v___x_559_);
return v___x_565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg(lean_object* v_declName_566_, uint8_t v_s_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
lean_object* v___x_571_; lean_object* v_env_572_; lean_object* v_nextMacroScope_573_; lean_object* v_ngen_574_; lean_object* v_auxDeclNGen_575_; lean_object* v_traceState_576_; lean_object* v_recordedDeps_577_; lean_object* v_messages_578_; lean_object* v_infoState_579_; lean_object* v_snapshotTasks_580_; lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_609_; 
v___x_571_ = lean_st_ref_take(v___y_569_);
v_env_572_ = lean_ctor_get(v___x_571_, 0);
v_nextMacroScope_573_ = lean_ctor_get(v___x_571_, 1);
v_ngen_574_ = lean_ctor_get(v___x_571_, 2);
v_auxDeclNGen_575_ = lean_ctor_get(v___x_571_, 3);
v_traceState_576_ = lean_ctor_get(v___x_571_, 4);
v_recordedDeps_577_ = lean_ctor_get(v___x_571_, 6);
v_messages_578_ = lean_ctor_get(v___x_571_, 7);
v_infoState_579_ = lean_ctor_get(v___x_571_, 8);
v_snapshotTasks_580_ = lean_ctor_get(v___x_571_, 9);
v_isSharedCheck_609_ = !lean_is_exclusive(v___x_571_);
if (v_isSharedCheck_609_ == 0)
{
lean_object* v_unused_610_; 
v_unused_610_ = lean_ctor_get(v___x_571_, 5);
lean_dec(v_unused_610_);
v___x_582_ = v___x_571_;
v_isShared_583_ = v_isSharedCheck_609_;
goto v_resetjp_581_;
}
else
{
lean_inc(v_snapshotTasks_580_);
lean_inc(v_infoState_579_);
lean_inc(v_messages_578_);
lean_inc(v_recordedDeps_577_);
lean_inc(v_traceState_576_);
lean_inc(v_auxDeclNGen_575_);
lean_inc(v_ngen_574_);
lean_inc(v_nextMacroScope_573_);
lean_inc(v_env_572_);
lean_dec(v___x_571_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_609_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
uint8_t v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_584_ = 0;
v___x_585_ = lean_box(0);
v___x_586_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_572_, v_declName_566_, v_s_567_, v___x_584_, v___x_585_);
v___x_587_ = lean_obj_once(&l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3, &l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3_once, _init_l_Lean_Elab_Mutual_addPreDefsFromUnary___closed__3);
if (v_isShared_583_ == 0)
{
lean_ctor_set(v___x_582_, 5, v___x_587_);
lean_ctor_set(v___x_582_, 0, v___x_586_);
v___x_589_ = v___x_582_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_586_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_nextMacroScope_573_);
lean_ctor_set(v_reuseFailAlloc_608_, 2, v_ngen_574_);
lean_ctor_set(v_reuseFailAlloc_608_, 3, v_auxDeclNGen_575_);
lean_ctor_set(v_reuseFailAlloc_608_, 4, v_traceState_576_);
lean_ctor_set(v_reuseFailAlloc_608_, 5, v___x_587_);
lean_ctor_set(v_reuseFailAlloc_608_, 6, v_recordedDeps_577_);
lean_ctor_set(v_reuseFailAlloc_608_, 7, v_messages_578_);
lean_ctor_set(v_reuseFailAlloc_608_, 8, v_infoState_579_);
lean_ctor_set(v_reuseFailAlloc_608_, 9, v_snapshotTasks_580_);
v___x_589_ = v_reuseFailAlloc_608_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v_mctx_592_; lean_object* v_zetaDeltaFVarIds_593_; lean_object* v_postponed_594_; lean_object* v_diag_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_606_; 
v___x_590_ = lean_st_ref_put(v___y_569_, v___x_589_);
v___x_591_ = lean_st_ref_take(v___y_568_);
v_mctx_592_ = lean_ctor_get(v___x_591_, 0);
v_zetaDeltaFVarIds_593_ = lean_ctor_get(v___x_591_, 2);
v_postponed_594_ = lean_ctor_get(v___x_591_, 3);
v_diag_595_ = lean_ctor_get(v___x_591_, 4);
v_isSharedCheck_606_ = !lean_is_exclusive(v___x_591_);
if (v_isSharedCheck_606_ == 0)
{
lean_object* v_unused_607_; 
v_unused_607_ = lean_ctor_get(v___x_591_, 1);
lean_dec(v_unused_607_);
v___x_597_ = v___x_591_;
v_isShared_598_ = v_isSharedCheck_606_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_diag_595_);
lean_inc(v_postponed_594_);
lean_inc(v_zetaDeltaFVarIds_593_);
lean_inc(v_mctx_592_);
lean_dec(v___x_591_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_606_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_602_; 
v___x_599_ = lean_box(0);
v___x_600_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__5);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 1, v___x_600_);
v___x_602_ = v___x_597_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_605_; 
v_reuseFailAlloc_605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_605_, 0, v_mctx_592_);
lean_ctor_set(v_reuseFailAlloc_605_, 1, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_605_, 2, v_zetaDeltaFVarIds_593_);
lean_ctor_set(v_reuseFailAlloc_605_, 3, v_postponed_594_);
lean_ctor_set(v_reuseFailAlloc_605_, 4, v_diag_595_);
v___x_602_ = v_reuseFailAlloc_605_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_603_; uint8_t v_tag_604_; 
v___x_603_ = lean_st_ref_put(v___y_568_, v___x_602_);
v_tag_604_ = 0;
struct lean_results_1 _res = {v___x_599_, v_tag_604_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___boxed(lean_object* v_declName_611_, lean_object* v_s_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
uint8_t v_s_boxed_616_; lean_object* v_res_617_; 
v_s_boxed_616_ = lean_unbox(v_s_612_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg(v_declName_611_, v_s_boxed_616_, v___y_613_, v___y_614_);
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
lean_dec(v___y_614_);
lean_dec(v___y_613_);
return v_res_617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0(lean_object* v_declName_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
uint8_t v___x_626_; 
v___x_626_ = 2;
return l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg(v_declName_618_, v___x_626_, v___y_622_, v___y_624_);
}
}
LEAN_EXPORT lean_object* l_Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0___boxed(lean_object* v_declName_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
lean_object* v_res_637_; 
{
struct lean_results_1 _res = l_Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0(v_declName_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_);
v_res_637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_637_, 0, _res.v0);
}
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec(v___y_633_);
lean_dec_ref(v___y_632_);
lean_dec(v___y_631_);
lean_dec_ref(v___y_630_);
return v_res_637_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1(lean_object* v___x_650_, lean_object* v_as_651_, size_t v_i_652_, size_t v_stop_653_){
_start:
{
uint8_t v___x_654_; 
v___x_654_ = lean_usize_dec_eq(v_i_652_, v_stop_653_);
if (v___x_654_ == 0)
{
lean_object* v___x_655_; lean_object* v_name_656_; lean_object* v___x_657_; uint8_t v___x_658_; uint8_t v___x_659_; uint8_t v___y_661_; lean_object* v___x_665_; uint8_t v___x_666_; 
v___x_655_ = lean_array_uget_borrowed(v_as_651_, v_i_652_);
v_name_656_ = lean_ctor_get(v___x_655_, 0);
v___x_657_ = lean_unsigned_to_nat(0u);
v___x_658_ = lean_nat_dec_lt(v___x_657_, v___x_650_);
v___x_659_ = 1;
v___x_665_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__1));
v___x_666_ = lean_name_eq(v_name_656_, v___x_665_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_667_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__3));
v___x_668_ = lean_name_eq(v_name_656_, v___x_667_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_669_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__5));
v___x_670_ = lean_name_eq(v_name_656_, v___x_669_);
if (v___x_670_ == 0)
{
lean_object* v___x_671_; uint8_t v___x_672_; 
v___x_671_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___closed__7));
v___x_672_ = lean_name_eq(v_name_656_, v___x_671_);
v___y_661_ = v___x_672_;
goto v___jp_660_;
}
else
{
v___y_661_ = v___x_658_;
goto v___jp_660_;
}
}
else
{
v___y_661_ = v___x_658_;
goto v___jp_660_;
}
}
else
{
v___y_661_ = v___x_658_;
goto v___jp_660_;
}
v___jp_660_:
{
if (v___y_661_ == 0)
{
size_t v___x_662_; size_t v___x_663_; 
v___x_662_ = ((size_t)1ULL);
v___x_663_ = lean_usize_add(v_i_652_, v___x_662_);
v_i_652_ = v___x_663_;
goto _start;
}
else
{
return v___x_659_;
}
}
}
else
{
uint8_t v___x_673_; 
v___x_673_ = 0;
return v___x_673_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1___boxed(lean_object* v___x_674_, lean_object* v_as_675_, lean_object* v_i_676_, lean_object* v_stop_677_){
_start:
{
size_t v_i_boxed_678_; size_t v_stop_boxed_679_; uint8_t v_res_680_; lean_object* v_r_681_; 
v_i_boxed_678_ = lean_unbox_usize(v_i_676_);
lean_dec(v_i_676_);
v_stop_boxed_679_ = lean_unbox_usize(v_stop_677_);
lean_dec(v_stop_677_);
v_res_680_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1(v___x_674_, v_as_675_, v_i_boxed_678_, v_stop_boxed_679_);
lean_dec_ref(v_as_675_);
lean_dec(v___x_674_);
v_r_681_ = lean_box(v_res_680_);
return v_r_681_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__2(lean_object* v_as_682_, size_t v_sz_683_, size_t v_i_684_, lean_object* v_b_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_){
_start:
{
lean_object* v_a_694_; uint8_t v___x_699_; 
v___x_699_ = lean_usize_dec_lt(v_i_684_, v_sz_683_);
if (v___x_699_ == 0)
{
uint8_t v_tag_700_; 
v_tag_700_ = 0;
struct lean_results_1 _res = {v_b_685_, v_tag_700_};
return _res;
}
else
{
lean_object* v_a_701_; uint8_t v_kind_702_; lean_object* v_modifiers_703_; lean_object* v_declName_704_; lean_object* v___x_705_; uint8_t v___x_709_; 
v_a_701_ = lean_array_uget_borrowed(v_as_682_, v_i_684_);
v_kind_702_ = lean_ctor_get_uint8(v_a_701_, sizeof(void*)*9);
v_modifiers_703_ = lean_ctor_get(v_a_701_, 2);
v_declName_704_ = lean_ctor_get(v_a_701_, 3);
v___x_705_ = lean_box(0);
v___x_709_ = l_Lean_Elab_DefKind_isTheorem(v_kind_702_);
if (v___x_709_ == 0)
{
lean_object* v_attrs_710_; lean_object* v___x_711_; lean_object* v___x_712_; uint8_t v___x_713_; 
v_attrs_710_ = lean_ctor_get(v_modifiers_703_, 2);
v___x_711_ = lean_unsigned_to_nat(0u);
v___x_712_ = lean_array_get_size(v_attrs_710_);
v___x_713_ = lean_nat_dec_lt(v___x_711_, v___x_712_);
if (v___x_713_ == 0)
{
goto v___jp_706_;
}
else
{
if (v___x_713_ == 0)
{
goto v___jp_706_;
}
else
{
size_t v___x_714_; size_t v___x_715_; uint8_t v___x_716_; 
v___x_714_ = ((size_t)0ULL);
v___x_715_ = lean_usize_of_nat(v___x_712_);
v___x_716_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__1(v___x_712_, v_attrs_710_, v___x_714_, v___x_715_);
if (v___x_716_ == 0)
{
goto v___jp_706_;
}
else
{
v_a_694_ = v___x_705_;
goto v___jp_693_;
}
}
}
}
else
{
v_a_694_ = v___x_705_;
goto v___jp_693_;
}
v___jp_706_:
{
lean_object* v___y_707_; uint8_t v___y_708_; 
lean_inc(v_declName_704_);
{
struct lean_results_1 _res = l_Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0(v_declName_704_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
lean_dec(v___y_707_);
v_a_694_ = v___x_705_;
goto v___jp_693_;
}
else
{
struct lean_results_1 _res = {v___y_707_, v___y_708_};
return _res;
}
}
}
v___jp_693_:
{
size_t v___x_695_; size_t v___x_696_; 
v___x_695_ = ((size_t)1ULL);
v___x_696_ = lean_usize_add(v_i_684_, v___x_695_);
v_i_684_ = v___x_696_;
v_b_685_ = v_a_694_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__2___boxed(lean_object* v_as_717_, lean_object* v_sz_718_, lean_object* v_i_719_, lean_object* v_b_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_){
_start:
{
size_t v_sz_boxed_728_; size_t v_i_boxed_729_; lean_object* v_res_730_; 
v_sz_boxed_728_ = lean_unbox_usize(v_sz_718_);
lean_dec(v_sz_718_);
v_i_boxed_729_ = lean_unbox_usize(v_i_719_);
lean_dec(v_i_719_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__2(v_as_717_, v_sz_boxed_728_, v_i_boxed_729_, v_b_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec_ref(v_as_717_);
return v_res_730_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Mutual_addPreDefAttributes(lean_object* v_preDefs_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_){
_start:
{
lean_object* v___x_739_; size_t v_sz_740_; size_t v___x_741_; lean_object* v___y_742_; uint8_t v___y_743_; 
v___x_739_ = lean_box(0);
v_sz_740_ = lean_array_size(v_preDefs_731_);
v___x_741_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__2(v_preDefs_731_, v_sz_740_, v___x_741_, v___x_739_, v_a_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
if (v___y_743_ == 0)
{
lean_object* v___y_744_; uint8_t v___y_745_; 
lean_dec(v___y_742_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___redArg(v_preDefs_731_, v_sz_740_, v___x_741_, v___x_739_, v_a_734_, v_a_735_, v_a_736_, v_a_737_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
lean_object* v___x_746_; size_t v_sz_747_; lean_object* v___y_748_; uint8_t v___y_749_; 
lean_dec(v___y_744_);
lean_inc_ref(v_preDefs_731_);
v___x_746_ = l_Array_reverse___redArg(v_preDefs_731_);
v_sz_747_ = lean_array_size(v___x_746_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___redArg(v___x_746_, v_sz_747_, v___x_741_, v___x_739_, v_a_736_, v_a_737_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
lean_dec_ref(v___x_746_);
if (v___y_749_ == 0)
{
lean_object* v___y_750_; uint8_t v___y_751_; 
lean_dec(v___y_748_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__5(v_preDefs_731_, v_sz_740_, v___x_741_, v___x_739_, v_a_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
lean_dec_ref(v_preDefs_731_);
if (v___y_751_ == 0)
{
uint8_t v_tag_752_; 
lean_dec(v___y_750_);
v_tag_752_ = 0;
struct lean_results_1 _res = {v___x_739_, v_tag_752_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_750_, v___y_751_};
return _res;
}
}
else
{
lean_dec_ref(v_preDefs_731_);
struct lean_results_1 _res = {v___y_748_, v___y_749_};
return _res;
}
}
else
{
lean_dec_ref(v_preDefs_731_);
struct lean_results_1 _res = {v___y_744_, v___y_745_};
return _res;
}
}
else
{
lean_dec_ref(v_preDefs_731_);
struct lean_results_1 _res = {v___y_742_, v___y_743_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Mutual_addPreDefAttributes___boxed(lean_object* v_preDefs_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_){
_start:
{
lean_object* v_res_761_; 
{
struct lean_results_1 _res = l_Lean_Elab_Mutual_addPreDefAttributes(v_preDefs_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v_a_759_);
lean_dec_ref(v_a_758_);
lean_dec(v_a_757_);
lean_dec_ref(v_a_756_);
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
return v_res_761_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3(lean_object* v_as_762_, size_t v_sz_763_, size_t v_i_764_, lean_object* v_b_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___redArg(v_as_762_, v_sz_763_, v_i_764_, v_b_765_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3___boxed(lean_object* v_as_775_, lean_object* v_sz_776_, lean_object* v_i_777_, lean_object* v_b_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
size_t v_sz_boxed_786_; size_t v_i_boxed_787_; lean_object* v_res_788_; 
v_sz_boxed_786_ = lean_unbox_usize(v_sz_776_);
lean_dec(v_sz_776_);
v_i_boxed_787_ = lean_unbox_usize(v_i_777_);
lean_dec(v_i_777_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__3(v_as_775_, v_sz_boxed_786_, v_i_boxed_787_, v_b_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v___y_782_);
lean_dec_ref(v___y_781_);
lean_dec(v___y_780_);
lean_dec_ref(v___y_779_);
lean_dec_ref(v_as_775_);
return v_res_788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4(lean_object* v_as_789_, size_t v_sz_790_, size_t v_i_791_, lean_object* v_b_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___redArg(v_as_789_, v_sz_790_, v_i_791_, v_b_792_, v___y_797_, v___y_798_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4___boxed(lean_object* v_as_802_, lean_object* v_sz_803_, lean_object* v_i_804_, lean_object* v_b_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_){
_start:
{
size_t v_sz_boxed_813_; size_t v_i_boxed_814_; lean_object* v_res_815_; 
v_sz_boxed_813_ = lean_unbox_usize(v_sz_803_);
lean_dec(v_sz_803_);
v_i_boxed_814_ = lean_unbox_usize(v_i_804_);
lean_dec(v_i_804_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__4(v_as_802_, v_sz_boxed_813_, v_i_boxed_814_, v_b_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v_res_815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_815_, 0, _res.v0);
}
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_806_);
lean_dec_ref(v_as_802_);
return v_res_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__3);
return v___x_817_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0(lean_object* v_declName_818_, uint8_t v_s_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
return l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg(v_declName_818_, v_s_819_, v___y_823_, v___y_825_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___boxed(lean_object* v_declName_829_, lean_object* v_s_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
uint8_t v_s_boxed_838_; lean_object* v_res_839_; 
v_s_boxed_838_ = lean_unbox(v_s_830_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0(v_declName_829_, v_s_boxed_838_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_);
v_res_839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_839_, 0, _res.v0);
}
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1_spec__7(lean_object* v_00_u03b2_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1___redArg(){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___dummy_844_){
_start:
{
lean_object* v_res_845_; 
v_res_845_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1___redArg();
return v_res_845_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_846_){
_start:
{
lean_object* v___x_847_; 
v___x_847_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setIrreducibleAttribute___at___00Lean_Elab_Mutual_addPreDefAttributes_spec__0_spec__0___redArg___closed__0);
return v___x_847_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_Mutual(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_Mutual(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_Mutual(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Mutual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_Mutual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_Mutual(builtin);
}
#ifdef __cplusplus
}
#endif
