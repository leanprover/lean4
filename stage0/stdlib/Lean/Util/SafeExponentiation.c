// Lean compiler output
// Module: Lean.Util.SafeExponentiation
// Imports: public import Lean.CoreM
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_CoreM_0__Lean_recordOptionAccess(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_logMessageKind___redArg(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "exponentiation"};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "threshold"};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(83, 126, 177, 93, 34, 88, 85, 55)}};
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(59, 127, 45, 106, 162, 118, 90, 191)}};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__3_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 300, .m_capacity = 300, .m_length = 299, .m_data = "maximum value for which exponentiation operations are safe to evaluate. When an exponent is a value greater than this threshold, the exponentiation will not be evaluated, and a warning will be logged. This helps to prevent the system from becoming unresponsive due to excessively large computations."};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__3_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__3_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(256) << 1) | 1)),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__3_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__5_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__5_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__5_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__6_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__5_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__6_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__6_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(66, 195, 247, 99, 191, 194, 19, 186)}};
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__6_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__6_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(246, 37, 3, 64, 108, 254, 216, 252)}};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__6_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__6_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_exponentiation_threshold;
LEAN_EXPORT struct lean_results_1 l_Lean_getRecordedOption___at___00Lean_checkExponent_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRecordedOption___at___00Lean_checkExponent_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkExponent_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkExponent_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkExponent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unsafe"};
static const lean_object* l_Lean_checkExponent___closed__0 = (const lean_object*)&l_Lean_checkExponent___closed__0_value;
static const lean_ctor_object l_Lean_checkExponent___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkExponent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 101, 119, 170, 15, 163, 222, 21)}};
static const lean_ctor_object l_Lean_checkExponent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_checkExponent___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(50, 3, 22, 131, 26, 69, 126, 0)}};
static const lean_object* l_Lean_checkExponent___closed__1 = (const lean_object*)&l_Lean_checkExponent___closed__1_value;
static const lean_string_object l_Lean_checkExponent___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "exponent "};
static const lean_object* l_Lean_checkExponent___closed__2 = (const lean_object*)&l_Lean_checkExponent___closed__2_value;
static const lean_string_object l_Lean_checkExponent___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = " does not fit in 32 bits, exponentiation operation was not evaluated"};
static const lean_object* l_Lean_checkExponent___closed__3 = (const lean_object*)&l_Lean_checkExponent___closed__3_value;
static const lean_string_object l_Lean_checkExponent___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = " exceeds the threshold "};
static const lean_object* l_Lean_checkExponent___closed__4 = (const lean_object*)&l_Lean_checkExponent___closed__4_value;
static const lean_string_object l_Lean_checkExponent___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = ", exponentiation operation was not evaluated, use `set_option "};
static const lean_object* l_Lean_checkExponent___closed__5 = (const lean_object*)&l_Lean_checkExponent___closed__5_value;
static const lean_string_object l_Lean_checkExponent___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = " <num>` to set a new threshold"};
static const lean_object* l_Lean_checkExponent___closed__6 = (const lean_object*)&l_Lean_checkExponent___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_checkExponent(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkExponent___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "shiftLeft"};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 147, 85, 140, 103, 207, 89, 242)}};
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(221, 244, 199, 136, 228, 20, 63, 23)}};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 302, .m_capacity = 302, .m_length = 301, .m_data = "maximum shift amount for which left shift operations are safe to evaluate. When a shift amount is a value greater than this threshold, the left shift will not be evaluated, and a warning will be logged. This helps to prevent the system from becoming unresponsive due to excessively large computations."};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__3_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(65536) << 1) | 1)),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__3_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__3_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__5_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(76, 167, 142, 156, 174, 5, 31, 231)}};
static const lean_ctor_object l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(208, 235, 54, 61, 82, 167, 191, 135)}};
static const lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_shiftLeft_threshold;
LEAN_EXPORT uint8_t l_Lean_isSafeShiftLeft(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isSafeShiftLeft___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_checkShiftLeft___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_checkExponent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 101, 119, 170, 15, 163, 222, 21)}};
static const lean_ctor_object l_Lean_checkShiftLeft___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_checkShiftLeft___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__0_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(60, 255, 250, 177, 77, 198, 198, 144)}};
static const lean_object* l_Lean_checkShiftLeft___closed__0 = (const lean_object*)&l_Lean_checkShiftLeft___closed__0_value;
static const lean_string_object l_Lean_checkShiftLeft___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "shift amount "};
static const lean_object* l_Lean_checkShiftLeft___closed__1 = (const lean_object*)&l_Lean_checkShiftLeft___closed__1_value;
static const lean_string_object l_Lean_checkShiftLeft___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = " does not fit in 32 bits, left shift operation was not evaluated"};
static const lean_object* l_Lean_checkShiftLeft___closed__2 = (const lean_object*)&l_Lean_checkShiftLeft___closed__2_value;
static const lean_string_object l_Lean_checkShiftLeft___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = ", left shift operation was not evaluated, use `set_option "};
static const lean_object* l_Lean_checkShiftLeft___closed__3 = (const lean_object*)&l_Lean_checkShiftLeft___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_checkShiftLeft(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkShiftLeft___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_isSafeBitVecWidth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isSafeBitVecWidth___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
lean_inc(v_defValue_5_);
v___x_8_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_8_, 0, v_defValue_5_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_9_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_9_, 0, v_name_1_);
lean_ctor_set(v___x_9_, 1, v_ref_3_);
lean_ctor_set(v___x_9_, 2, v___x_8_);
lean_ctor_set(v___x_9_, 3, v_descr_6_);
lean_ctor_set(v___x_9_, 4, v_deprecation_x3f_7_);
v___x_10_ = lean_register_option(v_name_1_, v___x_9_);
if (lean_ptr_tag(v___x_10_) == 0)
{
lean_object* v___x_11_; uint8_t v_tag_12_; 
lean_dec_ref_known(v___x_10_, 1);
lean_inc(v_defValue_5_);
v___x_11_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_11_, 0, v_name_1_);
lean_ctor_set(v___x_11_, 1, v_defValue_5_);
v_tag_12_ = 0;
struct lean_results_1 _res = {v___x_11_, v_tag_12_};
return _res;
}
else
{
lean_object* v_a_13_; uint8_t v_tag_14_; 
lean_dec(v_name_1_);
v_a_13_ = lean_ctor_get(v___x_10_, 0);
lean_inc(v_a_13_);
lean_dec_ref_known(v___x_10_, 1);
v_tag_14_ = 1;
struct lean_results_1 _res = {v_a_13_, v_tag_14_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_15_, lean_object* v_decl_16_, lean_object* v_ref_17_, lean_object* v_a_18_){
_start:
{
lean_object* v_res_19_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__spec__0(v_name_15_, v_decl_16_, v_ref_17_);
v_res_19_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_19_, 0, _res.v0);
}
lean_dec_ref(v_decl_16_);
return v_res_19_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_36_ = ((lean_object*)(l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__2_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_));
v___x_37_ = ((lean_object*)(l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_));
v___x_38_ = ((lean_object*)(l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__6_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__spec__0(v___x_36_, v___x_37_, v___x_38_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4____boxed(lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4_();
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
return v_res_42_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getRecordedOption___at___00Lean_checkExponent_spec__0(lean_object* v_opt_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_toCold_47_; lean_object* v_options_48_; lean_object* v_name_49_; lean_object* v_defValue_50_; lean_object* v_map_51_; lean_object* v___x_52_; lean_object* v___y_53_; uint8_t v___y_54_; 
v_toCold_47_ = lean_ctor_get(v_a_44_, 0);
v_options_48_ = lean_ctor_get(v_toCold_47_, 2);
v_name_49_ = lean_ctor_get(v_opt_43_, 0);
lean_inc(v_name_49_);
v_defValue_50_ = lean_ctor_get(v_opt_43_, 1);
lean_inc(v_defValue_50_);
lean_dec_ref(v_opt_43_);
v_map_51_ = lean_ctor_get(v_options_48_, 0);
v___x_52_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_51_, v_name_49_);
{
struct lean_results_1 _res = l___private_Lean_CoreM_0__Lean_recordOptionAccess(v_name_49_, v___x_52_, v_a_44_, v_a_45_);
v___y_53_ = _res.v0;
v___y_54_ = _res.v1;
}
if (v___y_54_ == 0)
{
lean_dec(v___y_53_);
if (!lean_is_scalar(v___x_52_))
{
lean_object* v_val_56_; 
v_val_56_ = lean_ctor_get(v___x_52_, 0);
lean_inc(v_val_56_);
lean_dec_ref_known(v___x_52_, 1);
if (lean_obj_tag(v_val_56_) == 3)
{
lean_object* v_v_57_; uint8_t v_tag_58_; 
lean_dec(v_defValue_50_);
v_v_57_ = lean_ctor_get(v_val_56_, 0);
lean_inc(v_v_57_);
lean_dec_ref_known(v_val_56_, 1);
v_tag_58_ = 0;
struct lean_results_1 _res = {v_v_57_, v_tag_58_};
return _res;
}
else
{
uint8_t v_tag_59_; 
lean_dec(v_val_56_);
v_tag_59_ = 0;
struct lean_results_1 _res = {v_defValue_50_, v_tag_59_};
return _res;
}
}
else
{
uint8_t v_tag_55_; 
v_tag_55_ = 0;
struct lean_results_1 _res = {v_defValue_50_, v_tag_55_};
return _res;
}
}
else
{
uint8_t v_tag_60_; 
lean_dec(v___x_52_);
lean_dec(v_defValue_50_);
v_tag_60_ = 1;
struct lean_results_1 _res = {v___y_53_, v_tag_60_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getRecordedOption___at___00Lean_checkExponent_spec__0___boxed(lean_object* v_opt_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l_Lean_getRecordedOption___at___00Lean_checkExponent_spec__0(v_opt_61_, v_a_62_, v_a_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
return v_res_65_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__4(lean_object* v_opts_66_, lean_object* v_opt_67_){
_start:
{
lean_object* v_name_68_; lean_object* v_defValue_69_; lean_object* v_map_70_; lean_object* v___x_71_; 
v_name_68_ = lean_ctor_get(v_opt_67_, 0);
v_defValue_69_ = lean_ctor_get(v_opt_67_, 1);
v_map_70_ = lean_ctor_get(v_opts_66_, 0);
v___x_71_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_70_, v_name_68_);
if (!lean_is_scalar(v___x_71_))
{
lean_object* v_val_73_; 
v_val_73_ = lean_ctor_get(v___x_71_, 0);
lean_inc(v_val_73_);
lean_dec_ref_known(v___x_71_, 1);
if (lean_obj_tag(v_val_73_) == 1)
{
uint8_t v_v_74_; 
v_v_74_ = lean_ctor_get_uint8(v_val_73_, 0);
lean_dec_ref_known(v_val_73_, 0);
return v_v_74_;
}
else
{
uint8_t v___x_75_; 
lean_dec(v_val_73_);
v___x_75_ = lean_unbox(v_defValue_69_);
return v___x_75_;
}
}
else
{
uint8_t v___x_72_; 
v___x_72_ = lean_unbox(v_defValue_69_);
return v___x_72_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_opts_76_, lean_object* v_opt_77_){
_start:
{
uint8_t v_res_78_; lean_object* v_r_79_; 
v_res_78_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__4(v_opts_76_, v_opt_77_);
lean_dec_ref(v_opt_77_);
lean_dec_ref(v_opts_76_);
v_r_79_ = lean_box(v_res_78_);
return v_r_79_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_80_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_81_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__0);
v___x_82_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
return v___x_82_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__2(void){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_83_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1);
v___x_84_ = lean_unsigned_to_nat(0u);
v___x_85_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set(v___x_85_, 1, v___x_84_);
lean_ctor_set(v___x_85_, 2, v___x_84_);
lean_ctor_set(v___x_85_, 3, v___x_84_);
lean_ctor_set(v___x_85_, 4, v___x_83_);
lean_ctor_set(v___x_85_, 5, v___x_83_);
lean_ctor_set(v___x_85_, 6, v___x_83_);
lean_ctor_set(v___x_85_, 7, v___x_83_);
lean_ctor_set(v___x_85_, 8, v___x_83_);
lean_ctor_set(v___x_85_, 9, v___x_83_);
lean_ctor_set(v___x_85_, 10, v___x_83_);
return v___x_85_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_86_ = lean_unsigned_to_nat(32u);
v___x_87_ = lean_mk_empty_array_with_capacity(v___x_86_);
v___x_88_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
return v___x_88_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__4(void){
_start:
{
size_t v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_89_ = ((size_t)5ULL);
v___x_90_ = lean_unsigned_to_nat(0u);
v___x_91_ = lean_unsigned_to_nat(32u);
v___x_92_ = lean_mk_empty_array_with_capacity(v___x_91_);
v___x_93_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__3);
v___x_94_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_94_, 0, v___x_93_);
lean_ctor_set(v___x_94_, 1, v___x_92_);
lean_ctor_set(v___x_94_, 2, v___x_90_);
lean_ctor_set(v___x_94_, 3, v___x_90_);
lean_ctor_set_usize(v___x_94_, 4, v___x_89_);
return v___x_94_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__5(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_95_ = lean_box(1);
v___x_96_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__4);
v___x_97_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__1);
v___x_98_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___x_96_);
lean_ctor_set(v___x_98_, 2, v___x_95_);
return v___x_98_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3(lean_object* v_msgData_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v___x_103_; lean_object* v_toCold_104_; lean_object* v_env_105_; lean_object* v_options_106_; uint8_t v___x_107_; lean_object* v_env_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; uint8_t v_tag_113_; 
v___x_103_ = lean_st_ref_get(v___y_101_);
v_toCold_104_ = lean_ctor_get(v___y_100_, 0);
v_env_105_ = lean_ctor_get(v___x_103_, 0);
lean_inc_ref(v_env_105_);
lean_dec(v___x_103_);
v_options_106_ = lean_ctor_get(v_toCold_104_, 2);
v___x_107_ = 0;
v_env_108_ = l_Lean_Environment_setRecordingDeps(v_env_105_, v___x_107_);
v___x_109_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__2);
v___x_110_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___closed__5);
lean_inc_ref(v_options_106_);
v___x_111_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_111_, 0, v_env_108_);
lean_ctor_set(v___x_111_, 1, v___x_109_);
lean_ctor_set(v___x_111_, 2, v___x_110_);
lean_ctor_set(v___x_111_, 3, v_options_106_);
v___x_112_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
lean_ctor_set(v___x_112_, 1, v_msgData_99_);
v_tag_113_ = 0;
struct lean_results_1 _res = {v___x_112_, v_tag_113_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_msgData_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3(v_msgData_114_, v___y_115_, v___y_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
return v_res_118_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0(uint8_t v_suppressElabErrors_127_, lean_object* v_x_128_){
_start:
{
if (lean_obj_tag(v_x_128_) == 1)
{
lean_object* v_pre_129_; 
v_pre_129_ = lean_ctor_get(v_x_128_, 0);
switch(lean_obj_tag(v_pre_129_))
{
case 1:
{
lean_object* v_pre_130_; 
v_pre_130_ = lean_ctor_get(v_pre_129_, 0);
switch(lean_obj_tag(v_pre_130_))
{
case 0:
{
lean_object* v_str_131_; lean_object* v_str_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v_str_131_ = lean_ctor_get(v_x_128_, 1);
v_str_132_ = lean_ctor_get(v_pre_129_, 1);
v___x_133_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__0));
v___x_134_ = lean_string_dec_eq(v_str_132_, v___x_133_);
if (v___x_134_ == 0)
{
lean_object* v___x_135_; uint8_t v___x_136_; 
v___x_135_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__1));
v___x_136_ = lean_string_dec_eq(v_str_132_, v___x_135_);
if (v___x_136_ == 0)
{
return v___x_136_;
}
else
{
lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_137_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__2));
v___x_138_ = lean_string_dec_eq(v_str_131_, v___x_137_);
if (v___x_138_ == 0)
{
return v___x_138_;
}
else
{
return v_suppressElabErrors_127_;
}
}
}
else
{
lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_139_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__3));
v___x_140_ = lean_string_dec_eq(v_str_131_, v___x_139_);
if (v___x_140_ == 0)
{
return v___x_140_;
}
else
{
return v_suppressElabErrors_127_;
}
}
}
case 1:
{
lean_object* v_pre_141_; 
v_pre_141_ = lean_ctor_get(v_pre_130_, 0);
if (lean_obj_tag(v_pre_141_) == 0)
{
lean_object* v_str_142_; lean_object* v_str_143_; lean_object* v_str_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v_str_142_ = lean_ctor_get(v_x_128_, 1);
v_str_143_ = lean_ctor_get(v_pre_129_, 1);
v_str_144_ = lean_ctor_get(v_pre_130_, 1);
v___x_145_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__4));
v___x_146_ = lean_string_dec_eq(v_str_144_, v___x_145_);
if (v___x_146_ == 0)
{
return v___x_146_;
}
else
{
lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_147_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__5));
v___x_148_ = lean_string_dec_eq(v_str_143_, v___x_147_);
if (v___x_148_ == 0)
{
return v___x_148_;
}
else
{
lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_149_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__6));
v___x_150_ = lean_string_dec_eq(v_str_142_, v___x_149_);
if (v___x_150_ == 0)
{
return v___x_150_;
}
else
{
return v_suppressElabErrors_127_;
}
}
}
}
else
{
uint8_t v___x_151_; 
v___x_151_ = 0;
return v___x_151_;
}
}
default: 
{
uint8_t v___x_152_; 
v___x_152_ = 0;
return v___x_152_;
}
}
}
case 0:
{
lean_object* v_str_153_; lean_object* v___x_154_; uint8_t v___x_155_; 
v_str_153_ = lean_ctor_get(v_x_128_, 1);
v___x_154_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___closed__7));
v___x_155_ = lean_string_dec_eq(v_str_153_, v___x_154_);
if (v___x_155_ == 0)
{
return v___x_155_;
}
else
{
return v_suppressElabErrors_127_;
}
}
default: 
{
uint8_t v___x_156_; 
v___x_156_ = 0;
return v___x_156_;
}
}
}
else
{
uint8_t v___x_157_; 
v___x_157_ = 0;
return v___x_157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___boxed(lean_object* v_suppressElabErrors_158_, lean_object* v_x_159_){
_start:
{
uint8_t v_suppressElabErrors_boxed_160_; uint8_t v_res_161_; lean_object* v_r_162_; 
v_suppressElabErrors_boxed_160_ = lean_unbox(v_suppressElabErrors_158_);
v_res_161_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0(v_suppressElabErrors_boxed_160_, v_x_159_);
lean_dec(v_x_159_);
v_r_162_ = lean_box(v_res_161_);
return v_r_162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2(lean_object* v_ref_164_, lean_object* v_msgData_165_, uint8_t v_severity_166_, uint8_t v_isSilent_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v___y_172_; uint8_t v___y_173_; lean_object* v___y_174_; lean_object* v___y_175_; lean_object* v___y_176_; lean_object* v___y_177_; uint8_t v___y_178_; lean_object* v_toCold_179_; lean_object* v___y_180_; lean_object* v___y_209_; lean_object* v___y_210_; uint8_t v___y_211_; lean_object* v___y_212_; lean_object* v___y_213_; uint8_t v___y_214_; uint8_t v___y_215_; lean_object* v___y_216_; lean_object* v___y_230_; lean_object* v___y_231_; uint8_t v___y_232_; uint8_t v___y_233_; lean_object* v___y_234_; uint8_t v___y_235_; lean_object* v___y_236_; uint8_t v___y_240_; uint8_t v___y_241_; uint8_t v___x_251_; uint8_t v___y_253_; uint8_t v___x_259_; 
v___x_251_ = 2;
v___x_259_ = l_Lean_instBEqMessageSeverity_beq(v_severity_166_, v___x_251_);
if (v___x_259_ == 0)
{
v___y_253_ = v___x_259_;
goto v___jp_252_;
}
else
{
uint8_t v___x_260_; 
lean_inc_ref(v_msgData_165_);
v___x_260_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_165_);
if (v___x_260_ == 0)
{
v___y_253_ = v___x_260_;
goto v___jp_252_;
}
else
{
lean_object* v___x_261_; uint8_t v_tag_262_; 
lean_dec_ref(v_msgData_165_);
v___x_261_ = lean_box(0);
v_tag_262_ = 0;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
}
v___jp_171_:
{
lean_object* v_currNamespace_181_; lean_object* v_openDecls_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v_env_187_; lean_object* v_nextMacroScope_188_; lean_object* v_ngen_189_; lean_object* v_auxDeclNGen_190_; lean_object* v_traceState_191_; lean_object* v_cache_192_; lean_object* v_recordedDeps_193_; lean_object* v_messages_194_; lean_object* v_infoState_195_; lean_object* v_snapshotTasks_196_; lean_object* v___x_198_; uint8_t v_isShared_199_; uint8_t v_isSharedCheck_207_; 
v_currNamespace_181_ = lean_ctor_get(v_toCold_179_, 4);
v_openDecls_182_ = lean_ctor_get(v_toCold_179_, 5);
lean_inc(v_openDecls_182_);
lean_inc(v_currNamespace_181_);
v___x_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_183_, 0, v_currNamespace_181_);
lean_ctor_set(v___x_183_, 1, v_openDecls_182_);
v___x_184_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
lean_ctor_set(v___x_184_, 1, v___y_176_);
lean_inc_ref(v___y_177_);
lean_inc_ref(v___y_172_);
v___x_185_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_185_, 0, v___y_172_);
lean_ctor_set(v___x_185_, 1, v___y_174_);
lean_ctor_set(v___x_185_, 2, v___y_175_);
lean_ctor_set(v___x_185_, 3, v___y_177_);
lean_ctor_set(v___x_185_, 4, v___x_184_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*5, v___y_173_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*5 + 1, v___y_178_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*5 + 2, v_isSilent_167_);
v___x_186_ = lean_st_ref_take(v___y_180_);
v_env_187_ = lean_ctor_get(v___x_186_, 0);
v_nextMacroScope_188_ = lean_ctor_get(v___x_186_, 1);
v_ngen_189_ = lean_ctor_get(v___x_186_, 2);
v_auxDeclNGen_190_ = lean_ctor_get(v___x_186_, 3);
v_traceState_191_ = lean_ctor_get(v___x_186_, 4);
v_cache_192_ = lean_ctor_get(v___x_186_, 5);
v_recordedDeps_193_ = lean_ctor_get(v___x_186_, 6);
v_messages_194_ = lean_ctor_get(v___x_186_, 7);
v_infoState_195_ = lean_ctor_get(v___x_186_, 8);
v_snapshotTasks_196_ = lean_ctor_get(v___x_186_, 9);
v_isSharedCheck_207_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_207_ == 0)
{
v___x_198_ = v___x_186_;
v_isShared_199_ = v_isSharedCheck_207_;
goto v_resetjp_197_;
}
else
{
lean_inc(v_snapshotTasks_196_);
lean_inc(v_infoState_195_);
lean_inc(v_messages_194_);
lean_inc(v_recordedDeps_193_);
lean_inc(v_cache_192_);
lean_inc(v_traceState_191_);
lean_inc(v_auxDeclNGen_190_);
lean_inc(v_ngen_189_);
lean_inc(v_nextMacroScope_188_);
lean_inc(v_env_187_);
lean_dec(v___x_186_);
v___x_198_ = lean_box(0);
v_isShared_199_ = v_isSharedCheck_207_;
goto v_resetjp_197_;
}
v_resetjp_197_:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_203_; 
v___x_200_ = lean_box(0);
v___x_201_ = l_Lean_MessageLog_add(v___x_185_, v_messages_194_);
if (v_isShared_199_ == 0)
{
lean_ctor_set(v___x_198_, 7, v___x_201_);
v___x_203_ = v___x_198_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_env_187_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_nextMacroScope_188_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v_ngen_189_);
lean_ctor_set(v_reuseFailAlloc_206_, 3, v_auxDeclNGen_190_);
lean_ctor_set(v_reuseFailAlloc_206_, 4, v_traceState_191_);
lean_ctor_set(v_reuseFailAlloc_206_, 5, v_cache_192_);
lean_ctor_set(v_reuseFailAlloc_206_, 6, v_recordedDeps_193_);
lean_ctor_set(v_reuseFailAlloc_206_, 7, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_206_, 8, v_infoState_195_);
lean_ctor_set(v_reuseFailAlloc_206_, 9, v_snapshotTasks_196_);
v___x_203_ = v_reuseFailAlloc_206_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
v___x_204_ = lean_st_ref_put(v___y_180_, v___x_203_);
v_tag_205_ = 0;
struct lean_results_1 _res = {v___x_200_, v_tag_205_};
return _res;
}
}
}
v___jp_208_:
{
lean_object* v_fileName_217_; lean_object* v_fileMap_218_; lean_object* v___x_219_; lean_object* v___y_220_; uint8_t v___y_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v_fileName_217_ = lean_ctor_get(v___y_212_, 0);
v_fileMap_218_ = lean_ctor_get(v___y_212_, 1);
v___x_219_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_165_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__3(v___x_219_, v___y_168_, v___y_169_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_218_, 2);
v___x_222_ = l_Lean_FileMap_toPosition(v_fileMap_218_, v___y_213_);
lean_dec(v___y_213_);
v___x_223_ = l_Lean_FileMap_toPosition(v_fileMap_218_, v___y_216_);
lean_dec(v___y_216_);
v___x_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_224_, 0, v___x_223_);
v___x_225_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___closed__0));
if (v___y_214_ == 0)
{
lean_dec_ref(v___y_209_);
v___y_172_ = v_fileName_217_;
v___y_173_ = v___y_211_;
v___y_174_ = v___x_222_;
v___y_175_ = v___x_224_;
v___y_176_ = v___y_220_;
v___y_177_ = v___x_225_;
v___y_178_ = v___y_215_;
v_toCold_179_ = v___y_210_;
v___y_180_ = v___y_169_;
goto v___jp_171_;
}
else
{
uint8_t v___x_226_; 
lean_inc(v___y_220_);
v___x_226_ = l_Lean_MessageData_hasTag(v___y_209_, v___y_220_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; uint8_t v_tag_228_; 
lean_dec_ref_known(v___x_224_, 1);
lean_dec_ref(v___x_222_);
lean_dec(v___y_220_);
v___x_227_ = lean_box(0);
v_tag_228_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_228_};
return _res;
}
else
{
v___y_172_ = v_fileName_217_;
v___y_173_ = v___y_211_;
v___y_174_ = v___x_222_;
v___y_175_ = v___x_224_;
v___y_176_ = v___y_220_;
v___y_177_ = v___x_225_;
v___y_178_ = v___y_215_;
v_toCold_179_ = v___y_210_;
v___y_180_ = v___y_169_;
goto v___jp_171_;
}
}
}
v___jp_229_:
{
lean_object* v___x_237_; 
v___x_237_ = l_Lean_Syntax_getTailPos_x3f(v___y_234_, v___y_233_);
lean_dec(v___y_234_);
if (!lean_is_scalar(v___x_237_))
{
lean_object* v_val_238_; 
v_val_238_ = lean_ctor_get(v___x_237_, 0);
lean_inc(v_val_238_);
lean_dec_ref_known(v___x_237_, 1);
v___y_209_ = v___y_230_;
v___y_210_ = v___y_231_;
v___y_211_ = v___y_233_;
v___y_212_ = v___y_231_;
v___y_213_ = v___y_236_;
v___y_214_ = v___y_232_;
v___y_215_ = v___y_235_;
v___y_216_ = v_val_238_;
goto v___jp_208_;
}
else
{
lean_inc(v___y_236_);
v___y_209_ = v___y_230_;
v___y_210_ = v___y_231_;
v___y_211_ = v___y_233_;
v___y_212_ = v___y_231_;
v___y_213_ = v___y_236_;
v___y_214_ = v___y_232_;
v___y_215_ = v___y_235_;
v___y_216_ = v___y_236_;
goto v___jp_208_;
}
}
v___jp_239_:
{
lean_object* v_toCold_242_; lean_object* v_ref_243_; uint8_t v_suppressElabErrors_244_; lean_object* v___x_245_; lean_object* v___f_246_; lean_object* v_ref_247_; lean_object* v___x_248_; 
v_toCold_242_ = lean_ctor_get(v___y_168_, 0);
v_ref_243_ = lean_ctor_get(v___y_168_, 2);
v_suppressElabErrors_244_ = lean_ctor_get_uint8(v___y_168_, sizeof(void*)*3 + 2);
v___x_245_ = lean_box(v_suppressElabErrors_244_);
v___f_246_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_246_, 0, v___x_245_);
v_ref_247_ = l_Lean_replaceRef(v_ref_164_, v_ref_243_);
v___x_248_ = l_Lean_Syntax_getPos_x3f(v_ref_247_, v___y_240_);
if (!lean_is_scalar(v___x_248_))
{
lean_object* v_val_250_; 
v_val_250_ = lean_ctor_get(v___x_248_, 0);
lean_inc(v_val_250_);
lean_dec_ref_known(v___x_248_, 1);
v___y_230_ = v___f_246_;
v___y_231_ = v_toCold_242_;
v___y_232_ = v_suppressElabErrors_244_;
v___y_233_ = v___y_240_;
v___y_234_ = v_ref_247_;
v___y_235_ = v___y_241_;
v___y_236_ = v_val_250_;
goto v___jp_229_;
}
else
{
lean_object* v___x_249_; 
v___x_249_ = lean_unsigned_to_nat(0u);
v___y_230_ = v___f_246_;
v___y_231_ = v_toCold_242_;
v___y_232_ = v_suppressElabErrors_244_;
v___y_233_ = v___y_240_;
v___y_234_ = v_ref_247_;
v___y_235_ = v___y_241_;
v___y_236_ = v___x_249_;
goto v___jp_229_;
}
}
v___jp_252_:
{
uint8_t v___x_254_; uint8_t v___x_255_; 
v___x_254_ = 1;
v___x_255_ = l_Lean_instBEqMessageSeverity_beq(v_severity_166_, v___x_254_);
if (v___x_255_ == 0)
{
v___y_240_ = v___y_253_;
v___y_241_ = v_severity_166_;
goto v___jp_239_;
}
else
{
lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_256_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_168_);
v___x_257_ = l_Lean_warningAsError;
v___x_258_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2_spec__4(v___x_256_, v___x_257_);
lean_dec_ref(v___x_256_);
if (v___x_258_ == 0)
{
v___y_240_ = v___y_253_;
v___y_241_ = v_severity_166_;
goto v___jp_239_;
}
else
{
v___y_240_ = v___y_253_;
v___y_241_ = v___x_251_;
goto v___jp_239_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2___boxed(lean_object* v_ref_263_, lean_object* v_msgData_264_, lean_object* v_severity_265_, lean_object* v_isSilent_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
uint8_t v_severity_boxed_270_; uint8_t v_isSilent_boxed_271_; lean_object* v_res_272_; 
v_severity_boxed_270_ = lean_unbox(v_severity_265_);
v_isSilent_boxed_271_ = lean_unbox(v_isSilent_266_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2(v_ref_263_, v_msgData_264_, v_severity_boxed_270_, v_isSilent_boxed_271_, v___y_267_, v___y_268_);
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v_ref_263_);
return v_res_272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1(lean_object* v_msgData_273_, uint8_t v_severity_274_, uint8_t v_isSilent_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_ref_279_; 
v_ref_279_ = lean_ctor_get(v___y_276_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1_spec__2(v_ref_279_, v_msgData_273_, v_severity_274_, v_isSilent_275_, v___y_276_, v___y_277_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1___boxed(lean_object* v_msgData_282_, lean_object* v_severity_283_, lean_object* v_isSilent_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_){
_start:
{
uint8_t v_severity_boxed_288_; uint8_t v_isSilent_boxed_289_; lean_object* v_res_290_; 
v_severity_boxed_288_ = lean_unbox(v_severity_283_);
v_isSilent_boxed_289_ = lean_unbox(v_isSilent_284_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1(v_msgData_282_, v_severity_boxed_288_, v_isSilent_boxed_289_, v___y_285_, v___y_286_);
v_res_290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_290_, 0, _res.v0);
}
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
return v_res_290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkExponent_spec__1(lean_object* v_msgData_291_, lean_object* v___y_292_, lean_object* v___y_293_){
_start:
{
uint8_t v___x_295_; uint8_t v___x_296_; 
v___x_295_ = 1;
v___x_296_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_checkExponent_spec__1_spec__1(v_msgData_291_, v___x_295_, v___x_296_, v___y_292_, v___y_293_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkExponent_spec__1___boxed(lean_object* v_msgData_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkExponent_spec__1(v_msgData_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_checkExponent(lean_object* v_n_313_, uint8_t v_warning_314_, lean_object* v_a_315_, lean_object* v_a_316_){
_start:
{
lean_object* v___x_322_; lean_object* v___y_323_; uint8_t v___y_324_; 
v___x_322_ = l_Lean_exponentiation_threshold;
{
struct lean_results_1 _res = l_Lean_getRecordedOption___at___00Lean_checkExponent_spec__0(v___x_322_, v_a_315_, v_a_316_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
if (v___y_324_ == 0)
{
uint8_t v___x_325_; 
v___x_325_ = lean_nat_dec_lt(v___y_323_, v_n_313_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; uint8_t v___x_327_; 
lean_dec(v___y_323_);
v___x_326_ = lean_uint64_to_nat(4294967296ULL);
v___x_327_ = lean_nat_dec_le(v___x_326_, v_n_313_);
lean_dec(v___x_326_);
if (v___x_327_ == 0)
{
uint8_t v___x_328_; uint8_t v_tag_329_; lean_object* v___x_330_; 
v___x_328_ = 1;
v_tag_329_ = 0;
v___x_330_ = lean_box(v___x_328_);
struct lean_results_1 _res = {v___x_330_, v_tag_329_};
return _res;
}
else
{
if (v_warning_314_ == 0)
{
uint8_t v_tag_331_; lean_object* v___x_332_; 
v_tag_331_ = 0;
v___x_332_ = lean_box(v___x_325_);
struct lean_results_1 _res = {v___x_332_, v_tag_331_};
return _res;
}
else
{
lean_object* v___x_333_; lean_object* v___y_334_; uint8_t v___y_335_; 
v___x_333_ = ((lean_object*)(l_Lean_checkExponent___closed__1));
{
struct lean_results_1 _res = l_Lean_logMessageKind___redArg(v___x_333_, v_a_316_);
v___y_334_ = _res.v0;
v___y_335_ = _res.v1;
}
if (v___y_335_ == 0)
{
uint8_t v___x_336_; 
v___x_336_ = lean_unbox(v___y_334_);
lean_dec(v___y_334_);
if (v___x_336_ == 0)
{
uint8_t v_tag_337_; lean_object* v___x_338_; 
v_tag_337_ = 0;
v___x_338_ = lean_box(v___x_325_);
struct lean_results_1 _res = {v___x_338_, v_tag_337_};
return _res;
}
else
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___y_346_; uint8_t v___y_347_; 
v___x_339_ = ((lean_object*)(l_Lean_checkExponent___closed__2));
v___x_340_ = l_Nat_reprFast(v_n_313_);
v___x_341_ = lean_string_append(v___x_339_, v___x_340_);
lean_dec_ref(v___x_340_);
v___x_342_ = ((lean_object*)(l_Lean_checkExponent___closed__3));
v___x_343_ = lean_string_append(v___x_341_, v___x_342_);
v___x_344_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_344_, 0, v___x_343_);
v___x_345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkExponent_spec__1(v___x_345_, v_a_315_, v_a_316_);
v___y_346_ = _res.v0;
v___y_347_ = _res.v1;
}
if (v___y_347_ == 0)
{
uint8_t v_tag_348_; lean_object* v___x_349_; 
lean_dec(v___y_346_);
v_tag_348_ = 0;
v___x_349_ = lean_box(v___x_325_);
struct lean_results_1 _res = {v___x_349_, v_tag_348_};
return _res;
}
else
{
uint8_t v_tag_350_; 
v_tag_350_ = 1;
struct lean_results_1 _res = {v___y_346_, v_tag_350_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_334_, v___y_335_};
return _res;
}
}
}
}
else
{
if (v_warning_314_ == 0)
{
lean_dec(v___y_323_);
goto v___jp_318_;
}
else
{
lean_object* v___x_351_; lean_object* v___y_352_; uint8_t v___y_353_; 
v___x_351_ = ((lean_object*)(l_Lean_checkExponent___closed__1));
{
struct lean_results_1 _res = l_Lean_logMessageKind___redArg(v___x_351_, v_a_316_);
v___y_352_ = _res.v0;
v___y_353_ = _res.v1;
}
if (v___y_353_ == 0)
{
uint8_t v___x_354_; 
v___x_354_ = lean_unbox(v___y_352_);
if (v___x_354_ == 0)
{
lean_dec(v___y_352_);
lean_dec(v___y_323_);
goto v___jp_318_;
}
else
{
lean_object* v_name_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; uint8_t v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___y_372_; uint8_t v___y_373_; 
v_name_355_ = lean_ctor_get(v___x_322_, 0);
v___x_356_ = ((lean_object*)(l_Lean_checkExponent___closed__2));
v___x_357_ = l_Nat_reprFast(v_n_313_);
v___x_358_ = lean_string_append(v___x_356_, v___x_357_);
lean_dec_ref(v___x_357_);
v___x_359_ = ((lean_object*)(l_Lean_checkExponent___closed__4));
v___x_360_ = lean_string_append(v___x_358_, v___x_359_);
v___x_361_ = l_Nat_reprFast(v___y_323_);
lean_dec(v___y_323_);
v___x_362_ = lean_string_append(v___x_360_, v___x_361_);
lean_dec_ref(v___x_361_);
v___x_363_ = ((lean_object*)(l_Lean_checkExponent___closed__5));
v___x_364_ = lean_string_append(v___x_362_, v___x_363_);
v___x_365_ = lean_unbox(v___y_352_);
lean_dec(v___y_352_);
lean_inc(v_name_355_);
v___x_366_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_355_, v___x_365_);
v___x_367_ = lean_string_append(v___x_364_, v___x_366_);
lean_dec_ref(v___x_366_);
v___x_368_ = ((lean_object*)(l_Lean_checkExponent___closed__6));
v___x_369_ = lean_string_append(v___x_367_, v___x_368_);
v___x_370_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
v___x_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkExponent_spec__1(v___x_371_, v_a_315_, v_a_316_);
v___y_372_ = _res.v0;
v___y_373_ = _res.v1;
}
if (v___y_373_ == 0)
{
lean_dec(v___y_372_);
goto v___jp_318_;
}
else
{
uint8_t v_tag_374_; 
v_tag_374_ = 1;
struct lean_results_1 _res = {v___y_372_, v_tag_374_};
return _res;
}
}
}
else
{
lean_dec(v___y_323_);
struct lean_results_1 _res = {v___y_352_, v___y_353_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_375_; 
v_tag_375_ = 1;
struct lean_results_1 _res = {v___y_323_, v_tag_375_};
return _res;
}
v___jp_318_:
{
uint8_t v___x_319_; uint8_t v_tag_320_; lean_object* v___x_321_; 
v___x_319_ = 0;
v_tag_320_ = 0;
v___x_321_ = lean_box(v___x_319_);
struct lean_results_1 _res = {v___x_321_, v_tag_320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkExponent___boxed(lean_object* v_n_376_, lean_object* v_warning_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_){
_start:
{
uint8_t v_warning_boxed_381_; lean_object* v_res_382_; 
v_warning_boxed_381_ = lean_unbox(v_warning_377_);
{
struct lean_results_1 _res = l_Lean_checkExponent(v_n_376_, v_warning_boxed_381_, v_a_378_, v_a_379_);
v_res_382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_382_, 0, _res.v0);
}
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec(v_n_376_);
return v_res_382_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_397_ = ((lean_object*)(l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__1_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_));
v___x_398_ = ((lean_object*)(l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__3_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_));
v___x_399_ = ((lean_object*)(l___private_Lean_Util_SafeExponentiation_0__Lean_initFn___closed__4_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4__spec__0(v___x_397_, v___x_398_, v___x_399_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4____boxed(lean_object* v_a_402_){
_start:
{
lean_object* v_res_403_; 
{
struct lean_results_1 _res = l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4_();
v_res_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_403_, 0, _res.v0);
}
return v_res_403_;
}
}
LEAN_EXPORT uint8_t l_Lean_isSafeShiftLeft(lean_object* v_a_404_, lean_object* v_n_405_, lean_object* v_maxShift_406_){
_start:
{
lean_object* v___x_407_; uint8_t v___x_408_; 
v___x_407_ = lean_unsigned_to_nat(0u);
v___x_408_ = lean_nat_dec_eq(v_a_404_, v___x_407_);
if (v___x_408_ == 0)
{
uint8_t v___x_409_; 
v___x_409_ = lean_nat_dec_le(v_n_405_, v_maxShift_406_);
if (v___x_409_ == 0)
{
return v___x_409_;
}
else
{
lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_410_ = lean_uint64_to_nat(4294967296ULL);
v___x_411_ = lean_nat_dec_lt(v_n_405_, v___x_410_);
lean_dec(v___x_410_);
return v___x_411_;
}
}
else
{
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isSafeShiftLeft___boxed(lean_object* v_a_412_, lean_object* v_n_413_, lean_object* v_maxShift_414_){
_start:
{
uint8_t v_res_415_; lean_object* v_r_416_; 
v_res_415_ = l_Lean_isSafeShiftLeft(v_a_412_, v_n_413_, v_maxShift_414_);
lean_dec(v_maxShift_414_);
lean_dec(v_n_413_);
lean_dec(v_a_412_);
v_r_416_ = lean_box(v_res_415_);
return v_r_416_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_checkShiftLeft(lean_object* v_a_423_, lean_object* v_n_424_, uint8_t v_warning_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v___x_429_; uint8_t v___x_430_; uint8_t v___x_431_; 
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = lean_nat_dec_eq(v_a_423_, v___x_429_);
v___x_431_ = 1;
if (v___x_430_ == 0)
{
lean_object* v___x_432_; lean_object* v___y_433_; uint8_t v___y_434_; 
v___x_432_ = l_Lean_shiftLeft_threshold;
{
struct lean_results_1 _res = l_Lean_getRecordedOption___at___00Lean_checkExponent_spec__0(v___x_432_, v_a_426_, v_a_427_);
v___y_433_ = _res.v0;
v___y_434_ = _res.v1;
}
if (v___y_434_ == 0)
{
uint8_t v___x_435_; 
v___x_435_ = lean_nat_dec_lt(v___y_433_, v_n_424_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; uint8_t v___x_437_; 
lean_dec(v___y_433_);
v___x_436_ = lean_uint64_to_nat(4294967296ULL);
v___x_437_ = lean_nat_dec_le(v___x_436_, v_n_424_);
lean_dec(v___x_436_);
if (v___x_437_ == 0)
{
uint8_t v_tag_438_; lean_object* v___x_439_; 
v_tag_438_ = 0;
v___x_439_ = lean_box(v___x_431_);
struct lean_results_1 _res = {v___x_439_, v_tag_438_};
return _res;
}
else
{
if (v_warning_425_ == 0)
{
uint8_t v_tag_440_; lean_object* v___x_441_; 
v_tag_440_ = 0;
v___x_441_ = lean_box(v___x_435_);
struct lean_results_1 _res = {v___x_441_, v_tag_440_};
return _res;
}
else
{
lean_object* v___x_442_; lean_object* v___y_443_; uint8_t v___y_444_; 
v___x_442_ = ((lean_object*)(l_Lean_checkShiftLeft___closed__0));
{
struct lean_results_1 _res = l_Lean_logMessageKind___redArg(v___x_442_, v_a_427_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
uint8_t v___x_445_; 
v___x_445_ = lean_unbox(v___y_443_);
lean_dec(v___y_443_);
if (v___x_445_ == 0)
{
uint8_t v_tag_446_; lean_object* v___x_447_; 
v_tag_446_ = 0;
v___x_447_ = lean_box(v___x_435_);
struct lean_results_1 _res = {v___x_447_, v_tag_446_};
return _res;
}
else
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___y_455_; uint8_t v___y_456_; 
v___x_448_ = ((lean_object*)(l_Lean_checkShiftLeft___closed__1));
v___x_449_ = l_Nat_reprFast(v_n_424_);
v___x_450_ = lean_string_append(v___x_448_, v___x_449_);
lean_dec_ref(v___x_449_);
v___x_451_ = ((lean_object*)(l_Lean_checkShiftLeft___closed__2));
v___x_452_ = lean_string_append(v___x_450_, v___x_451_);
v___x_453_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
v___x_454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_454_, 0, v___x_453_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkExponent_spec__1(v___x_454_, v_a_426_, v_a_427_);
v___y_455_ = _res.v0;
v___y_456_ = _res.v1;
}
if (v___y_456_ == 0)
{
uint8_t v_tag_457_; lean_object* v___x_458_; 
lean_dec(v___y_455_);
v_tag_457_ = 0;
v___x_458_ = lean_box(v___x_435_);
struct lean_results_1 _res = {v___x_458_, v_tag_457_};
return _res;
}
else
{
uint8_t v_tag_459_; 
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_455_, v_tag_459_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_443_, v___y_444_};
return _res;
}
}
}
}
else
{
if (v_warning_425_ == 0)
{
uint8_t v_tag_460_; lean_object* v___x_461_; 
lean_dec(v___y_433_);
v_tag_460_ = 0;
v___x_461_ = lean_box(v___x_430_);
struct lean_results_1 _res = {v___x_461_, v_tag_460_};
return _res;
}
else
{
lean_object* v___x_462_; lean_object* v___y_463_; uint8_t v___y_464_; 
v___x_462_ = ((lean_object*)(l_Lean_checkShiftLeft___closed__0));
{
struct lean_results_1 _res = l_Lean_logMessageKind___redArg(v___x_462_, v_a_427_);
v___y_463_ = _res.v0;
v___y_464_ = _res.v1;
}
if (v___y_464_ == 0)
{
uint8_t v___x_465_; 
v___x_465_ = lean_unbox(v___y_463_);
if (v___x_465_ == 0)
{
uint8_t v_tag_466_; lean_object* v___x_467_; 
lean_dec(v___y_463_);
lean_dec(v___y_433_);
v_tag_466_ = 0;
v___x_467_ = lean_box(v___x_430_);
struct lean_results_1 _res = {v___x_467_, v_tag_466_};
return _res;
}
else
{
lean_object* v_name_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___y_485_; uint8_t v___y_486_; 
v_name_468_ = lean_ctor_get(v___x_432_, 0);
v___x_469_ = ((lean_object*)(l_Lean_checkShiftLeft___closed__1));
v___x_470_ = l_Nat_reprFast(v_n_424_);
v___x_471_ = lean_string_append(v___x_469_, v___x_470_);
lean_dec_ref(v___x_470_);
v___x_472_ = ((lean_object*)(l_Lean_checkExponent___closed__4));
v___x_473_ = lean_string_append(v___x_471_, v___x_472_);
v___x_474_ = l_Nat_reprFast(v___y_433_);
lean_dec(v___y_433_);
v___x_475_ = lean_string_append(v___x_473_, v___x_474_);
lean_dec_ref(v___x_474_);
v___x_476_ = ((lean_object*)(l_Lean_checkShiftLeft___closed__3));
v___x_477_ = lean_string_append(v___x_475_, v___x_476_);
v___x_478_ = lean_unbox(v___y_463_);
lean_dec(v___y_463_);
lean_inc(v_name_468_);
v___x_479_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_468_, v___x_478_);
v___x_480_ = lean_string_append(v___x_477_, v___x_479_);
lean_dec_ref(v___x_479_);
v___x_481_ = ((lean_object*)(l_Lean_checkExponent___closed__6));
v___x_482_ = lean_string_append(v___x_480_, v___x_481_);
v___x_483_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_483_, 0, v___x_482_);
v___x_484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_484_, 0, v___x_483_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkExponent_spec__1(v___x_484_, v_a_426_, v_a_427_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
if (v___y_486_ == 0)
{
uint8_t v_tag_487_; lean_object* v___x_488_; 
lean_dec(v___y_485_);
v_tag_487_ = 0;
v___x_488_ = lean_box(v___x_430_);
struct lean_results_1 _res = {v___x_488_, v_tag_487_};
return _res;
}
else
{
uint8_t v_tag_489_; 
v_tag_489_ = 1;
struct lean_results_1 _res = {v___y_485_, v_tag_489_};
return _res;
}
}
}
else
{
lean_dec(v___y_433_);
struct lean_results_1 _res = {v___y_463_, v___y_464_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_490_; 
v_tag_490_ = 1;
struct lean_results_1 _res = {v___y_433_, v_tag_490_};
return _res;
}
}
else
{
uint8_t v_tag_491_; lean_object* v___x_492_; 
v_tag_491_ = 0;
v___x_492_ = lean_box(v___x_431_);
struct lean_results_1 _res = {v___x_492_, v_tag_491_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkShiftLeft___boxed(lean_object* v_a_493_, lean_object* v_n_494_, lean_object* v_warning_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
uint8_t v_warning_boxed_499_; lean_object* v_res_500_; 
v_warning_boxed_499_ = lean_unbox(v_warning_495_);
{
struct lean_results_1 _res = l_Lean_checkShiftLeft(v_a_493_, v_n_494_, v_warning_boxed_499_, v_a_496_, v_a_497_);
v_res_500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_500_, 0, _res.v0);
}
lean_dec(v_a_497_);
lean_dec_ref(v_a_496_);
lean_dec(v_n_494_);
lean_dec(v_a_493_);
return v_res_500_;
}
}
LEAN_EXPORT uint8_t l_Lean_isSafeBitVecWidth(lean_object* v_w_501_){
_start:
{
lean_object* v___x_502_; uint8_t v___x_503_; 
v___x_502_ = lean_uint64_to_nat(4294967296ULL);
v___x_503_ = lean_nat_dec_lt(v_w_501_, v___x_502_);
lean_dec(v___x_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_isSafeBitVecWidth___boxed(lean_object* v_w_504_){
_start:
{
uint8_t v_res_505_; lean_object* v_r_506_; 
v_res_505_ = l_Lean_isSafeBitVecWidth(v_w_504_);
lean_dec(v_w_504_);
v_r_506_ = lean_box(v_res_505_);
return v_r_506_;
}
}
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_SafeExponentiation(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3025597618____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_exponentiation_threshold = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_exponentiation_threshold);
lean_dec_ref(res);
res = l___private_Lean_Util_SafeExponentiation_0__Lean_initFn_00___x40_Lean_Util_SafeExponentiation_3113594732____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_shiftLeft_threshold = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_shiftLeft_threshold);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_SafeExponentiation(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_CoreM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_SafeExponentiation(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_SafeExponentiation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_SafeExponentiation(builtin);
}
#ifdef __cplusplus
}
#endif
