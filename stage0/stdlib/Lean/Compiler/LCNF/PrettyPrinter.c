// Lean compiler output
// Module: Lean.Compiler.LCNF.PrettyPrinter
// Imports: public import Lean.PrettyPrinter.Delaborator.Options public import Lean.Compiler.LCNF.Internalize import Init.Data.Format.Macro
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
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_pp_funBinderTypes;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_run___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
extern lean_object* l_Lean_pp_letVarTypes;
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_String_quote(lean_object*);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* lean_uint16_to_nat(uint16_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_ByteArray_quote(lean_object*);
double lean_float_of_bits(uint64_t);
lean_object* lean_float_to_string(double);
float lean_float32_of_bits(uint32_t);
lean_object* lean_float32_to_string(float);
struct lean_results_1 l_Lean_Compiler_LCNF_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
extern lean_object* l_Lean_pp_explicit;
uint8_t l_Lean_Expr_isConst(lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
uint8_t l_Lean_Expr_isType0(lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint8_t l_Lean_Expr_isErased(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Format_indentD(lean_object*);
extern lean_object* l_Lean_pp_all;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_pp_sanitizeNames;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_internalize(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_internalize(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_indentD(lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__0_value)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppFVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppFVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg___boxed(lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__2;
static const lean_array_object l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__5;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__7;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__8;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__9;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__10;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__11;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__12;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__13;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__14;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Compiler_LCNF_PP_ppArg_spec__1(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "◾"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__2_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__4_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__6;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__4_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__5_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppArg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppArgs(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppLitValue___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppLitValue___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppLitValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__2_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ctor_"};
static const lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__4_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__5_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__6_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__6_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo___private__1(lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo___private__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo = (const lean_object*)&l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " # "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "oproj["};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__2_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "] "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__4_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__5_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "uproj["};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__6_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__7_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "sproj["};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__8_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__9_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__10_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__10_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__11_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pap "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__12 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__12_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__12_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__13 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__13_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "reset["};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__14 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__14_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__14_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__15 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__15_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "reuse"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__16 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__16_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__16_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__17 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__17_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__18 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__18_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__18_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__19 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__19_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__20 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__20_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__20_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__21 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__21_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "!"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__22 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__22_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__22_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__23 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__23_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "box "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__24 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__24_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__24_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__25 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__25_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "unbox "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__26 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__26_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__26_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__27 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__27_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "isShared "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__28 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__28_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetValue___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__28_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___closed__29 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetValue___closed__29_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppLetValue(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@&"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppParam___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppParam___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppParam(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "let "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__2_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_PP_getFunType_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_PP_getFunType_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_getFunType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_getFunType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " :="};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "fun "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__2_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "jp "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__4_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__5_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "goto "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__6_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__7_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "| "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppAlt___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppAlt___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppAlt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " =>"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppAlt___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppAlt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__2_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppAlt___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppAlt___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "| _ =>"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppAlt___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppAlt___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__4_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppAlt___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppAlt___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppAlt(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cases "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__8_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__9_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "return "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__10_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__10_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__11_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⊥"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__12 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__12_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__12_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__13 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__13_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 4, .m_data = "⊥ : "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__14 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__14_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__14_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__15 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__15_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "oset "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__16 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__16_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__16_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__17 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__17_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ["};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__18 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__18_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__18_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__19 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__19_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "] := "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__20 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__20_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__20_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__21 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__21_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "uset "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__22 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__22_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__22_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__23 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__23_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sset "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__24 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__24_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__24_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__25 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__25_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "] : "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__26 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__26_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__26_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__27 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__27_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "setTag "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__28 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__28_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__28_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__29 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__29_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "inc["};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__30 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__30_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__30_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__31 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__31_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inc"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__32 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__32_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__32_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__33 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__33_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "[ref]"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__34 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__34_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "[persistent]"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__35 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__35_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dec["};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__36 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__36_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__36_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__37 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__37_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dec"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__38 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__38_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__38_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__39 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__39_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " objs]"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__40 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__40_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "del "};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__41 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__41_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__41_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__42 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__42_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letValues"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__43 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__43_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__43_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__44 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__44_value;
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppCode___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "returnValues"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__45 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__45_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppCode___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__45_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppCode___closed__46 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppCode___closed__46_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppCode(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_PP_ppDeclValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "extern"};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppDeclValue___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppDeclValue___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_PP_ppDeclValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_PP_ppDeclValue___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_PP_ppDeclValue___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_PP_ppDeclValue___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppDeclValue(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppDeclValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_run_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_run_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_run___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_PP_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_PP_run___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppCode(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppCode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppLetValue(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_ppDecl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "def "};
static const lean_object* l_Lean_Compiler_LCNF_ppDecl___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ppDecl___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ppDecl___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_ppDecl___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_ppDecl___lam__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ppDecl___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppDecl___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppFunDecl___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppFunDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppDecl_x27___lam__0(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppDecl_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppDecl_x27(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppDecl_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppCode_x27___lam__0(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppCode_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppCode_x27(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppCode_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_indentD(lean_object* v_f_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = l_Std_Format_indentD(v_f_1_);
return v___x_2_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg(lean_object* v_f_6_, lean_object* v_a_7_, lean_object* v_b_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_){
_start:
{
lean_object* v_array_15_; lean_object* v_start_16_; lean_object* v_stop_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_36_; 
v_array_15_ = lean_ctor_get(v_a_7_, 0);
v_start_16_ = lean_ctor_get(v_a_7_, 1);
v_stop_17_ = lean_ctor_get(v_a_7_, 2);
v_isSharedCheck_36_ = !lean_is_exclusive(v_a_7_);
if (v_isSharedCheck_36_ == 0)
{
v___x_19_ = v_a_7_;
v_isShared_20_ = v_isSharedCheck_36_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_stop_17_);
lean_inc(v_start_16_);
lean_inc(v_array_15_);
lean_dec(v_a_7_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_36_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
uint8_t v___x_21_; 
v___x_21_ = lean_nat_dec_lt(v_start_16_, v_stop_17_);
if (v___x_21_ == 0)
{
uint8_t v_tag_22_; 
lean_del_object(v___x_19_);
lean_dec(v_stop_17_);
lean_dec(v_start_16_);
lean_dec_ref(v_array_15_);
lean_dec_ref(v_f_6_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_b_8_, v_tag_22_};
return _res;
}
else
{
lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_26_; 
v___x_23_ = lean_unsigned_to_nat(1u);
v___x_24_ = lean_nat_add(v_start_16_, v___x_23_);
lean_inc_ref(v_array_15_);
if (v_isShared_20_ == 0)
{
lean_ctor_set(v___x_19_, 1, v___x_24_);
v___x_26_ = v___x_19_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v_array_15_);
lean_ctor_set(v_reuseFailAlloc_35_, 1, v___x_24_);
lean_ctor_set(v_reuseFailAlloc_35_, 2, v_stop_17_);
v___x_26_ = v_reuseFailAlloc_35_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = lean_array_fget(v_array_15_, v_start_16_);
lean_dec(v_start_16_);
lean_dec_ref(v_array_15_);
lean_inc_ref(v_f_6_);
lean_inc(v___y_13_);
lean_inc_ref(v___y_12_);
lean_inc(v___y_11_);
lean_inc_ref(v___y_10_);
lean_inc_ref(v___y_9_);
v___x_28_ = lean_apply_7(v_f_6_, v___x_27_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, v___y_13_, lean_box(0));
if (lean_ptr_tag(v___x_28_) == 0)
{
lean_object* v_a_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v_a_29_ = lean_ctor_get(v___x_28_, 0);
lean_inc(v_a_29_);
lean_dec_ref_known(v___x_28_, 1);
v___x_30_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1));
v___x_31_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_31_, 0, v_b_8_);
lean_ctor_set(v___x_31_, 1, v___x_30_);
v___x_32_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
lean_ctor_set(v___x_32_, 1, v_a_29_);
v_a_7_ = v___x_26_;
v_b_8_ = v___x_32_;
goto _start;
}
else
{
lean_dec_ref(v___x_26_);
lean_dec(v_b_8_);
lean_dec_ref(v_f_6_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_28_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_28_);
lean_dec_ref(v___x_28_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___boxed(lean_object* v_f_37_, lean_object* v_a_38_, lean_object* v_b_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg(v_f_37_, v_a_38_, v_b_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec_ref(v___y_40_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join___redArg(lean_object* v_as_47_, lean_object* v_f_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_55_ = lean_unsigned_to_nat(0u);
v___x_56_ = lean_array_get_size(v_as_47_);
v___x_57_ = lean_nat_dec_lt(v___x_55_, v___x_56_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; uint8_t v_tag_59_; 
lean_dec_ref(v_f_48_);
lean_dec_ref(v_as_47_);
v___x_58_ = lean_box(0);
v_tag_59_ = 0;
struct lean_results_1 _res = {v___x_58_, v_tag_59_};
return _res;
}
else
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_array_fget_borrowed(v_as_47_, v___x_55_);
lean_inc_ref(v_f_48_);
lean_inc(v_a_53_);
lean_inc_ref(v_a_52_);
lean_inc(v_a_51_);
lean_inc_ref(v_a_50_);
lean_inc_ref(v_a_49_);
lean_inc(v___x_60_);
v___x_61_ = lean_apply_7(v_f_48_, v___x_60_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, lean_box(0));
if (lean_ptr_tag(v___x_61_) == 0)
{
lean_object* v_a_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v_a_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_a_62_);
lean_dec_ref_known(v___x_61_, 1);
v___x_63_ = lean_unsigned_to_nat(1u);
v___x_64_ = l_Array_toSubarray___redArg(v_as_47_, v___x_63_, v___x_56_);
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg(v_f_48_, v___x_64_, v_a_62_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_);
}
else
{
lean_dec_ref(v_f_48_);
lean_dec_ref(v_as_47_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_61_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_61_);
lean_dec_ref(v___x_61_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join___redArg___boxed(lean_object* v_as_67_, lean_object* v_f_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join___redArg(v_as_67_, v_f_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v_a_73_);
lean_dec_ref(v_a_72_);
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec_ref(v_a_69_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join(lean_object* v_00_u03b1_76_, lean_object* v_as_77_, lean_object* v_f_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
return l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join___redArg(v_as_77_, v_f_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join___boxed(lean_object* v_00_u03b1_87_, lean_object* v_as_88_, lean_object* v_f_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join(v_00_u03b1_87_, v_as_88_, v_f_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_);
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
lean_dec(v_a_94_);
lean_dec_ref(v_a_93_);
lean_dec(v_a_92_);
lean_dec_ref(v_a_91_);
lean_dec_ref(v_a_90_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0(lean_object* v_00_u03b1_97_, lean_object* v_f_98_, lean_object* v_inst_99_, lean_object* v_R_100_, lean_object* v_a_101_, lean_object* v_b_102_, lean_object* v_c_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg(v_f_98_, v_a_101_, v_b_102_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___boxed(lean_object* v_00_u03b1_112_, lean_object* v_f_113_, lean_object* v_inst_114_, lean_object* v_R_115_, lean_object* v_a_116_, lean_object* v_b_117_, lean_object* v_c_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_){
_start:
{
lean_object* v_res_125_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0(v_00_u03b1_112_, v_f_113_, v_inst_114_, v_R_115_, v_a_116_, v_b_117_, v_c_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_, v___y_123_);
v_res_125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_125_, 0, _res.v0);
}
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
lean_dec(v___y_121_);
lean_dec_ref(v___y_120_);
lean_dec_ref(v___y_119_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___redArg(lean_object* v_f_126_, lean_object* v_pre_127_, lean_object* v_as_128_, size_t v_sz_129_, size_t v_i_130_, lean_object* v_b_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
uint8_t v___x_138_; 
v___x_138_ = lean_usize_dec_lt(v_i_130_, v_sz_129_);
if (v___x_138_ == 0)
{
uint8_t v_tag_139_; 
lean_dec(v_pre_127_);
lean_dec_ref(v_f_126_);
v_tag_139_ = 0;
struct lean_results_1 _res = {v_b_131_, v_tag_139_};
return _res;
}
else
{
lean_object* v_a_140_; lean_object* v___x_141_; 
v_a_140_ = lean_array_uget_borrowed(v_as_128_, v_i_130_);
lean_inc_ref(v_f_126_);
lean_inc(v___y_136_);
lean_inc_ref(v___y_135_);
lean_inc(v___y_134_);
lean_inc_ref(v___y_133_);
lean_inc_ref(v___y_132_);
lean_inc(v_a_140_);
v___x_141_ = lean_apply_7(v_f_126_, v_a_140_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, lean_box(0));
if (lean_ptr_tag(v___x_141_) == 0)
{
lean_object* v_a_142_; lean_object* v___x_143_; lean_object* v___x_144_; size_t v___x_145_; size_t v___x_146_; 
v_a_142_ = lean_ctor_get(v___x_141_, 0);
lean_inc(v_a_142_);
lean_dec_ref_known(v___x_141_, 1);
lean_inc(v_pre_127_);
v___x_143_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_143_, 0, v_b_131_);
lean_ctor_set(v___x_143_, 1, v_pre_127_);
v___x_144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
lean_ctor_set(v___x_144_, 1, v_a_142_);
v___x_145_ = ((size_t)1ULL);
v___x_146_ = lean_usize_add(v_i_130_, v___x_145_);
v_i_130_ = v___x_146_;
v_b_131_ = v___x_144_;
goto _start;
}
else
{
lean_dec(v_b_131_);
lean_dec(v_pre_127_);
lean_dec_ref(v_f_126_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_141_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_141_);
lean_dec_ref(v___x_141_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___redArg___boxed(lean_object* v_f_149_, lean_object* v_pre_150_, lean_object* v_as_151_, lean_object* v_sz_152_, lean_object* v_i_153_, lean_object* v_b_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_){
_start:
{
size_t v_sz_boxed_161_; size_t v_i_boxed_162_; lean_object* v_res_163_; 
v_sz_boxed_161_ = lean_unbox_usize(v_sz_152_);
lean_dec(v_sz_152_);
v_i_boxed_162_ = lean_unbox_usize(v_i_153_);
lean_dec(v_i_153_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___redArg(v_f_149_, v_pre_150_, v_as_151_, v_sz_boxed_161_, v_i_boxed_162_, v_b_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_);
v_res_163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_163_, 0, _res.v0);
}
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec_ref(v_as_151_);
return v_res_163_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg(lean_object* v_pre_164_, lean_object* v_as_165_, lean_object* v_f_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_result_173_; size_t v_sz_174_; size_t v___x_175_; 
v_result_173_ = lean_box(0);
v_sz_174_ = lean_array_size(v_as_165_);
v___x_175_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___redArg(v_f_166_, v_pre_164_, v_as_165_, v_sz_174_, v___x_175_, v_result_173_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg___boxed(lean_object* v_pre_178_, lean_object* v_as_179_, lean_object* v_f_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_){
_start:
{
lean_object* v_res_187_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg(v_pre_178_, v_as_179_, v_f_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_);
v_res_187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_187_, 0, _res.v0);
}
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec_ref(v_a_181_);
lean_dec_ref(v_as_179_);
return v_res_187_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin(lean_object* v_00_u03b1_188_, lean_object* v_pre_189_, lean_object* v_as_190_, lean_object* v_f_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
return l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg(v_pre_189_, v_as_190_, v_f_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___boxed(lean_object* v_00_u03b1_200_, lean_object* v_pre_201_, lean_object* v_as_202_, lean_object* v_f_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin(v_00_u03b1_200_, v_pre_201_, v_as_202_, v_f_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_);
v_res_210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_210_, 0, _res.v0);
}
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
lean_dec_ref(v_a_204_);
lean_dec_ref(v_as_202_);
return v_res_210_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0(lean_object* v_00_u03b1_211_, lean_object* v_f_212_, lean_object* v_pre_213_, lean_object* v_as_214_, size_t v_sz_215_, size_t v_i_216_, lean_object* v_b_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___redArg(v_f_212_, v_pre_213_, v_as_214_, v_sz_215_, v_i_216_, v_b_217_, v___y_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0___boxed(lean_object* v_00_u03b1_226_, lean_object* v_f_227_, lean_object* v_pre_228_, lean_object* v_as_229_, lean_object* v_sz_230_, lean_object* v_i_231_, lean_object* v_b_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_){
_start:
{
size_t v_sz_boxed_239_; size_t v_i_boxed_240_; lean_object* v_res_241_; 
v_sz_boxed_239_ = lean_unbox_usize(v_sz_230_);
lean_dec(v_sz_230_);
v_i_boxed_240_ = lean_unbox_usize(v_i_231_);
lean_dec(v_i_231_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin_spec__0(v_00_u03b1_226_, v_f_227_, v_pre_228_, v_as_229_, v_sz_boxed_239_, v_i_boxed_240_, v_b_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_);
v_res_241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_241_, 0, _res.v0);
}
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec_ref(v___y_233_);
lean_dec_ref(v_as_229_);
return v_res_241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppFVar___redArg(lean_object* v_fvarId_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v___y_248_; uint8_t v___y_249_; 
lean_inc(v_fvarId_242_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getBinderName(v_fvarId_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
uint8_t v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v_tag_253_; 
lean_dec(v_fvarId_242_);
v___x_250_ = 1;
v___x_251_ = l_Lean_Name_toString(v___y_248_, v___x_250_);
v___x_252_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
v_tag_253_ = 0;
struct lean_results_1 _res = {v___x_252_, v_tag_253_};
return _res;
}
else
{
uint8_t v___x_254_; 
v___x_254_ = l_Lean_Exception_isInterrupt(v___y_248_);
if (v___x_254_ == 0)
{
uint8_t v___x_255_; 
lean_inc(v___y_248_);
v___x_255_ = l_Lean_Exception_isRuntime(v___y_248_);
if (v___x_255_ == 0)
{
uint8_t v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v_tag_259_; 
lean_dec(v___y_248_);
v___x_256_ = 1;
v___x_257_ = l_Lean_Name_toString(v_fvarId_242_, v___x_256_);
v___x_258_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_258_, 0, v___x_257_);
v_tag_259_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
else
{
uint8_t v_tag_260_; 
lean_dec(v_fvarId_242_);
v_tag_260_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_260_};
return _res;
}
}
else
{
uint8_t v_tag_261_; 
lean_dec(v_fvarId_242_);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_261_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppFVar___redArg___boxed(lean_object* v_fvarId_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_);
v_res_268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_268_, 0, _res.v0);
}
lean_dec(v_a_266_);
lean_dec_ref(v_a_265_);
lean_dec(v_a_264_);
lean_dec_ref(v_a_263_);
return v_res_268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppFVar(lean_object* v_fvarId_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_){
_start:
{
return l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_269_, v_a_271_, v_a_272_, v_a_273_, v_a_274_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppFVar___boxed(lean_object* v_fvarId_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar(v_fvarId_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec(v_a_283_);
lean_dec_ref(v_a_282_);
lean_dec(v_a_281_);
lean_dec_ref(v_a_280_);
lean_dec_ref(v_a_279_);
return v_res_285_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_286_; 
v___x_286_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_286_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0);
v___x_288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg(){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__1);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___boxed(lean_object* v___dummy_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg();
return v_res_292_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0(void){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg();
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1(lean_object* v_00_u03b2_294_){
_start:
{
lean_object* v___x_295_; 
v___x_295_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0);
return v___x_295_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0);
v___x_297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_299_; 
v___x_299_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg___closed__0);
return v___x_299_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg();
return v_res_301_;
}
}
static uint64_t _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__1(void){
_start:
{
lean_object* v___x_308_; uint64_t v___x_309_; 
v___x_308_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__0));
v___x_309_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_308_);
return v___x_309_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__2(void){
_start:
{
uint64_t v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_310_ = lean_uint64_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__1, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__1);
v___x_311_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__0));
v___x_312_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set_uint64(v___x_312_, sizeof(void*)*1, v___x_310_);
return v___x_312_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4(void){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_315_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0);
v___x_316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
return v___x_316_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__5(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_317_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4);
v___x_318_ = lean_unsigned_to_nat(0u);
v___x_319_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
lean_ctor_set(v___x_319_, 1, v___x_318_);
lean_ctor_set(v___x_319_, 2, v___x_318_);
lean_ctor_set(v___x_319_, 3, v___x_318_);
lean_ctor_set(v___x_319_, 4, v___x_317_);
lean_ctor_set(v___x_319_, 5, v___x_317_);
lean_ctor_set(v___x_319_, 6, v___x_317_);
lean_ctor_set(v___x_319_, 7, v___x_317_);
lean_ctor_set(v___x_319_, 8, v___x_317_);
lean_ctor_set(v___x_319_, 9, v___x_317_);
lean_ctor_set(v___x_319_, 10, v___x_317_);
return v___x_319_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6(void){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0___redArg();
return v___x_320_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__7(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4);
v___x_322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
lean_ctor_set(v___x_322_, 1, v___x_321_);
return v___x_322_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__8(void){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_323_ = lean_unsigned_to_nat(0u);
v___x_324_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4);
v___x_325_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_325_, 0, v___x_324_);
lean_ctor_set(v___x_325_, 1, v___x_324_);
lean_ctor_set(v___x_325_, 2, v___x_323_);
return v___x_325_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__9(void){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0);
v___x_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
return v___x_327_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__10(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_328_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___closed__0);
v___x_329_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__9, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__9_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__9);
v___x_330_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__8, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__8_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__8);
v___x_331_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__7, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__7_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__7);
v___x_332_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4);
v___x_333_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6);
v___x_334_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
lean_ctor_set(v___x_334_, 1, v___x_332_);
lean_ctor_set(v___x_334_, 2, v___x_331_);
lean_ctor_set(v___x_334_, 3, v___x_332_);
lean_ctor_set(v___x_334_, 4, v___x_332_);
lean_ctor_set(v___x_334_, 5, v___x_332_);
lean_ctor_set(v___x_334_, 6, v___x_330_);
lean_ctor_set(v___x_334_, 7, v___x_329_);
lean_ctor_set(v___x_334_, 8, v___x_328_);
return v___x_334_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__11(void){
_start:
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_335_ = lean_unsigned_to_nat(32u);
v___x_336_ = lean_mk_empty_array_with_capacity(v___x_335_);
v___x_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
return v___x_337_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__12(void){
_start:
{
size_t v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_338_ = ((size_t)5ULL);
v___x_339_ = lean_unsigned_to_nat(0u);
v___x_340_ = lean_unsigned_to_nat(32u);
v___x_341_ = lean_mk_empty_array_with_capacity(v___x_340_);
v___x_342_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__11, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__11_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__11);
v___x_343_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_343_, 0, v___x_342_);
lean_ctor_set(v___x_343_, 1, v___x_341_);
lean_ctor_set(v___x_343_, 2, v___x_339_);
lean_ctor_set(v___x_343_, 3, v___x_339_);
lean_ctor_set_usize(v___x_343_, 4, v___x_338_);
return v___x_343_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__13(void){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__4);
v___x_345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
lean_ctor_set(v___x_345_, 1, v___x_344_);
lean_ctor_set(v___x_345_, 2, v___x_344_);
lean_ctor_set(v___x_345_, 3, v___x_344_);
lean_ctor_set(v___x_345_, 4, v___x_344_);
return v___x_345_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__14(void){
_start:
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_346_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__13, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__13_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__13);
v___x_347_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__12, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__12_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__12);
v___x_348_ = lean_box(1);
v___x_349_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__10, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__10_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__10);
v___x_350_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__5, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__5_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__5);
v___x_351_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
lean_ctor_set(v___x_351_, 1, v___x_349_);
lean_ctor_set(v___x_351_, 2, v___x_348_);
lean_ctor_set(v___x_351_, 3, v___x_347_);
lean_ctor_set(v___x_351_, 4, v___x_346_);
return v___x_351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppExpr___redArg(lean_object* v_e_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v___x_357_; uint8_t v___x_358_; uint8_t v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___y_367_; uint8_t v___y_368_; 
v___x_357_ = lean_box(1);
v___x_358_ = 0;
v___x_359_ = 1;
v___x_360_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__2, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__2);
v___x_361_ = lean_unsigned_to_nat(0u);
v___x_362_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__3));
v___x_363_ = lean_box(0);
lean_inc_ref(v_a_353_);
v___x_364_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_364_, 0, v___x_360_);
lean_ctor_set(v___x_364_, 1, v___x_357_);
lean_ctor_set(v___x_364_, 2, v_a_353_);
lean_ctor_set(v___x_364_, 3, v___x_362_);
lean_ctor_set(v___x_364_, 4, v___x_363_);
lean_ctor_set(v___x_364_, 5, v___x_361_);
lean_ctor_set(v___x_364_, 6, v___x_363_);
lean_ctor_set_uint8(v___x_364_, sizeof(void*)*7, v___x_358_);
lean_ctor_set_uint8(v___x_364_, sizeof(void*)*7 + 1, v___x_358_);
lean_ctor_set_uint8(v___x_364_, sizeof(void*)*7 + 2, v___x_358_);
lean_ctor_set_uint8(v___x_364_, sizeof(void*)*7 + 3, v___x_359_);
v___x_365_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__14, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__14_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__14);
v___x_366_ = lean_st_mk_ref(v___x_365_);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_e_352_, v___x_364_, v___x_366_, v_a_354_, v_a_355_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
lean_dec_ref_known(v___x_364_, 7);
if (v___y_368_ == 0)
{
lean_object* v___x_369_; uint8_t v_tag_370_; 
v___x_369_ = lean_st_ref_get(v___x_366_);
lean_dec(v___x_366_);
lean_dec(v___x_369_);
v_tag_370_ = 0;
struct lean_results_1 _res = {v___y_367_, v_tag_370_};
return _res;
}
else
{
lean_dec(v___x_366_);
struct lean_results_1 _res = {v___y_367_, v___y_368_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___redArg___boxed(lean_object* v_e_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v_res_376_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_e_371_, v_a_372_, v_a_373_, v_a_374_);
v_res_376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_376_, 0, _res.v0);
}
lean_dec(v_a_374_);
lean_dec_ref(v_a_373_);
lean_dec_ref(v_a_372_);
return v_res_376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppExpr(lean_object* v_e_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
return l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_e_377_, v_a_378_, v_a_381_, v_a_382_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppExpr___boxed(lean_object* v_e_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr(v_e_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
lean_dec(v_a_391_);
lean_dec_ref(v_a_390_);
lean_dec(v_a_389_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0_spec__0(lean_object* v_00_u03b2_394_){
_start:
{
lean_object* v___x_395_; 
v___x_395_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0___redArg(){
_start:
{
lean_object* v___x_397_; 
v___x_397_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0___redArg___boxed(lean_object* v___dummy_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0___redArg();
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__0(lean_object* v_00_u03b2_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6, &l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_PP_ppExpr___redArg___closed__6);
return v___x_401_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0(lean_object* v_opts_402_, lean_object* v_opt_403_){
_start:
{
lean_object* v_name_404_; lean_object* v_defValue_405_; lean_object* v_map_406_; lean_object* v___x_407_; 
v_name_404_ = lean_ctor_get(v_opt_403_, 0);
v_defValue_405_ = lean_ctor_get(v_opt_403_, 1);
v_map_406_ = lean_ctor_get(v_opts_402_, 0);
v___x_407_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_406_, v_name_404_);
if (!lean_is_scalar(v___x_407_))
{
lean_object* v_val_409_; 
v_val_409_ = lean_ctor_get(v___x_407_, 0);
lean_inc(v_val_409_);
lean_dec_ref_known(v___x_407_, 1);
if (lean_obj_tag(v_val_409_) == 1)
{
uint8_t v_v_410_; 
v_v_410_ = lean_ctor_get_uint8(v_val_409_, 0);
lean_dec_ref_known(v_val_409_, 0);
return v_v_410_;
}
else
{
uint8_t v___x_411_; 
lean_dec(v_val_409_);
v___x_411_ = lean_unbox(v_defValue_405_);
return v___x_411_;
}
}
else
{
uint8_t v___x_408_; 
v___x_408_ = lean_unbox(v_defValue_405_);
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0___boxed(lean_object* v_opts_412_, lean_object* v_opt_413_){
_start:
{
uint8_t v_res_414_; lean_object* v_r_415_; 
v_res_414_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0(v_opts_412_, v_opt_413_);
lean_dec_ref(v_opt_413_);
lean_dec_ref(v_opts_412_);
v_r_415_ = lean_box(v_res_414_);
return v_r_415_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Compiler_LCNF_PP_ppArg_spec__1(lean_object* v_a_416_){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = lean_nat_to_int(v_a_416_);
return v___x_417_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__6(void){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_426_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__4));
v___x_427_ = lean_string_length(v___x_426_);
return v___x_427_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__6, &l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__6);
v___x_429_ = lean_nat_to_int(v___x_428_);
return v___x_429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppArg___redArg(lean_object* v_e_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
switch(lean_obj_tag(v_e_434_))
{
case 0:
{
lean_object* v___x_441_; uint8_t v_tag_442_; 
v___x_441_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__1));
v_tag_442_ = 0;
struct lean_results_1 _res = {v___x_441_, v_tag_442_};
return _res;
}
case 1:
{
lean_object* v_fvarId_443_; 
v_fvarId_443_ = lean_ctor_get(v_e_434_, 0);
lean_inc(v_fvarId_443_);
lean_dec_ref_known(v_e_434_, 1);
return l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_443_, v_a_436_, v_a_437_, v_a_438_, v_a_439_);
}
case 2:
{
lean_object* v_expr_446_; lean_object* v___x_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v_expr_446_ = lean_ctor_get(v_e_434_, 0);
lean_inc_ref(v_expr_446_);
lean_dec_ref_known(v_e_434_, 1);
v___x_447_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_438_);
v___x_448_ = l_Lean_pp_explicit;
v___x_449_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0(v___x_447_, v___x_448_);
lean_dec_ref(v___x_447_);
if (v___x_449_ == 0)
{
lean_object* v___x_450_; uint8_t v_tag_451_; 
lean_dec_ref(v_expr_446_);
v___x_450_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__3));
v_tag_451_ = 0;
struct lean_results_1 _res = {v___x_450_, v_tag_451_};
return _res;
}
else
{
uint8_t v___x_452_; 
v___x_452_ = l_Lean_Expr_isConst(v_expr_446_);
if (v___x_452_ == 0)
{
uint8_t v___x_453_; 
v___x_453_ = l_Lean_Expr_isProp(v_expr_446_);
if (v___x_453_ == 0)
{
uint8_t v___x_454_; 
v___x_454_ = l_Lean_Expr_isType0(v_expr_446_);
if (v___x_454_ == 0)
{
uint8_t v___x_455_; 
v___x_455_ = l_Lean_Expr_isFVar(v_expr_446_);
if (v___x_455_ == 0)
{
lean_object* v___y_456_; uint8_t v___y_457_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_expr_446_, v_a_435_, v_a_438_, v_a_439_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
if (v___y_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; uint8_t v___x_464_; lean_object* v___x_465_; uint8_t v_tag_466_; 
v___x_458_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7, &l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7_once, _init_l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7);
v___x_459_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__8));
v___x_460_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v___y_456_);
v___x_461_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__9));
v___x_462_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_462_, 0, v___x_460_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
v___x_463_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_458_);
lean_ctor_set(v___x_463_, 1, v___x_462_);
v___x_464_ = 0;
v___x_465_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_465_, 0, v___x_463_);
lean_ctor_set_uint8(v___x_465_, sizeof(void*)*1, v___x_464_);
v_tag_466_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_466_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_456_, v___y_457_};
return _res;
}
}
else
{
return l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_expr_446_, v_a_435_, v_a_438_, v_a_439_);
}
}
else
{
return l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_expr_446_, v_a_435_, v_a_438_, v_a_439_);
}
}
else
{
return l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_expr_446_, v_a_435_, v_a_438_, v_a_439_);
}
}
else
{
return l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_expr_446_, v_a_435_, v_a_438_, v_a_439_);
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppArg___redArg___boxed(lean_object* v_e_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
lean_object* v_res_482_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArg___redArg(v_e_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_);
v_res_482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_482_, 0, _res.v0);
}
lean_dec(v_a_480_);
lean_dec_ref(v_a_479_);
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
lean_dec_ref(v_a_476_);
return v_res_482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppArg(uint8_t v_pu_483_, lean_object* v_e_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
return l_Lean_Compiler_LCNF_PP_ppArg___redArg(v_e_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppArg___boxed(lean_object* v_pu_493_, lean_object* v_e_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_){
_start:
{
uint8_t v_pu_boxed_501_; lean_object* v_res_502_; 
v_pu_boxed_501_ = lean_unbox(v_pu_493_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArg(v_pu_boxed_501_, v_e_494_, v_a_495_, v_a_496_, v_a_497_, v_a_498_, v_a_499_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v_a_499_);
lean_dec_ref(v_a_498_);
lean_dec(v_a_497_);
lean_dec_ref(v_a_496_);
lean_dec_ref(v_a_495_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppArgs(uint8_t v_pu_503_, lean_object* v_args_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_511_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1));
v___x_512_ = lean_box(v_pu_503_);
v___x_513_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_PP_ppArg___boxed), 8, 1);
lean_closure_set(v___x_513_, 0, v___x_512_);
return l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg(v___x_511_, v_args_504_, v___x_513_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppArgs___boxed(lean_object* v_pu_516_, lean_object* v_args_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
uint8_t v_pu_boxed_524_; lean_object* v_res_525_; 
v_pu_boxed_524_ = lean_unbox(v_pu_516_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_boxed_524_, v_args_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_);
v_res_525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_525_, 0, _res.v0);
}
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec_ref(v_a_518_);
lean_dec_ref(v_args_517_);
return v_res_525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppLitValue___redArg(lean_object* v_lit_526_){
_start:
{
uint64_t v_v_529_; 
switch(lean_ptr_tag(v_lit_526_))
{
case 0:
{
lean_object* v_val_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_543_; 
v_val_534_ = lean_ctor_get(v_lit_526_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v_lit_526_);
if (v_isSharedCheck_543_ == 0)
{
v___x_536_ = v_lit_526_;
v_isShared_537_ = v_isSharedCheck_543_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_val_534_);
lean_dec(v_lit_526_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_543_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v___x_538_; lean_object* v___x_540_; 
v___x_538_ = l_Nat_reprFast(v_val_534_);
lean_dec(v_val_534_);
if (v_isShared_537_ == 0)
{
lean_ctor_set_tag(v___x_536_, 3);
lean_ctor_set(v___x_536_, 0, v___x_538_);
v___x_540_ = v___x_536_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_538_);
v___x_540_ = v_reuseFailAlloc_542_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
uint8_t v_tag_541_; 
v_tag_541_ = 0;
struct lean_results_1 _res = {v___x_540_, v_tag_541_};
return _res;
}
}
}
case 1:
{
lean_object* v_val_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_553_; 
v_val_544_ = lean_ctor_get(v_lit_526_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v_lit_526_);
if (v_isSharedCheck_553_ == 0)
{
v___x_546_ = v_lit_526_;
v_isShared_547_ = v_isSharedCheck_553_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_val_544_);
lean_dec(v_lit_526_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_553_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_548_ = l_String_quote(v_val_544_);
if (v_isShared_547_ == 0)
{
lean_ctor_set_tag(v___x_546_, 3);
lean_ctor_set(v___x_546_, 0, v___x_548_);
v___x_550_ = v___x_546_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_548_);
v___x_550_ = v_reuseFailAlloc_552_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
uint8_t v_tag_551_; 
v_tag_551_ = 0;
struct lean_results_1 _res = {v___x_550_, v_tag_551_};
return _res;
}
}
}
case 2:
{
uint8_t v_val_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; uint8_t v_tag_558_; 
v_val_554_ = lean_ctor_get_uint8(v_lit_526_, 0);
lean_dec_ref_known(v_lit_526_, 0);
v___x_555_ = lean_uint8_to_nat(v_val_554_);
v___x_556_ = l_Nat_reprFast(v___x_555_);
v___x_557_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_557_, 0, v___x_556_);
v_tag_558_ = 0;
struct lean_results_1 _res = {v___x_557_, v_tag_558_};
return _res;
}
case 3:
{
uint16_t v_val_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; uint8_t v_tag_563_; 
v_val_559_ = lean_ctor_get_uint16(v_lit_526_, 0);
lean_dec_ref_known(v_lit_526_, 0);
v___x_560_ = lean_uint16_to_nat(v_val_559_);
v___x_561_ = l_Nat_reprFast(v___x_560_);
v___x_562_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_562_, 0, v___x_561_);
v_tag_563_ = 0;
struct lean_results_1 _res = {v___x_562_, v_tag_563_};
return _res;
}
case 4:
{
uint32_t v_val_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; uint8_t v_tag_568_; 
v_val_564_ = lean_ctor_get_uint32(v_lit_526_, 0);
lean_dec_ref_known(v_lit_526_, 0);
v___x_565_ = lean_uint32_to_nat(v_val_564_);
v___x_566_ = l_Nat_reprFast(v___x_565_);
lean_dec(v___x_565_);
v___x_567_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_567_, 0, v___x_566_);
v_tag_568_ = 0;
struct lean_results_1 _res = {v___x_567_, v_tag_568_};
return _res;
}
case 7:
{
lean_object* v_val_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_578_; 
v_val_569_ = lean_ctor_get(v_lit_526_, 0);
v_isSharedCheck_578_ = !lean_is_exclusive(v_lit_526_);
if (v_isSharedCheck_578_ == 0)
{
v___x_571_ = v_lit_526_;
v_isShared_572_ = v_isSharedCheck_578_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_val_569_);
lean_dec(v_lit_526_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_578_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v___x_573_; lean_object* v___x_575_; 
v___x_573_ = l_ByteArray_quote(v_val_569_);
lean_dec_ref(v_val_569_);
if (v_isShared_572_ == 0)
{
lean_ctor_set_tag(v___x_571_, 3);
lean_ctor_set(v___x_571_, 0, v___x_573_);
v___x_575_ = v___x_571_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_573_);
v___x_575_ = v_reuseFailAlloc_577_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
uint8_t v_tag_576_; 
v_tag_576_ = 0;
struct lean_results_1 _res = {v___x_575_, v_tag_576_};
return _res;
}
}
}
case 8:
{
uint64_t v_bits_579_; double v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; uint8_t v_tag_583_; 
v_bits_579_ = lean_ctor_get_uint64(v_lit_526_, 0);
lean_dec_ref_known(v_lit_526_, 0);
v___x_580_ = lean_float_of_bits(v_bits_579_);
v___x_581_ = lean_float_to_string(v___x_580_);
v___x_582_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
v_tag_583_ = 0;
struct lean_results_1 _res = {v___x_582_, v_tag_583_};
return _res;
}
case 9:
{
uint32_t v_bits_584_; float v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v_tag_588_; 
v_bits_584_ = lean_ctor_get_uint32(v_lit_526_, 0);
lean_dec_ref_known(v_lit_526_, 0);
v___x_585_ = lean_float32_of_bits(v_bits_584_);
v___x_586_ = lean_float32_to_string(v___x_585_);
v___x_587_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
v_tag_588_ = 0;
struct lean_results_1 _res = {v___x_587_, v_tag_588_};
return _res;
}
default: 
{
uint64_t v_val_589_; 
v_val_589_ = lean_ctor_get_uint64(v_lit_526_, 0);
lean_dec_ref(v_lit_526_);
v_v_529_ = v_val_589_;
goto v___jp_528_;
}
}
v___jp_528_:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v_tag_533_; 
v___x_530_ = lean_uint64_to_nat(v_v_529_);
v___x_531_ = l_Nat_reprFast(v___x_530_);
lean_dec(v___x_530_);
v___x_532_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_532_, 0, v___x_531_);
v_tag_533_ = 0;
struct lean_results_1 _res = {v___x_532_, v_tag_533_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppLitValue___redArg___boxed(lean_object* v_lit_590_, lean_object* v_a_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppLitValue___redArg(v_lit_590_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppLitValue(lean_object* v_lit_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_){
_start:
{
return l_Lean_Compiler_LCNF_PP_ppLitValue___redArg(v_lit_593_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppLitValue___boxed(lean_object* v_lit_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_){
_start:
{
lean_object* v_res_609_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppLitValue(v_lit_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v_a_607_);
lean_dec_ref(v_a_606_);
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec_ref(v_a_603_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo(lean_object* v_x_622_){
_start:
{
lean_object* v_name_623_; lean_object* v_cidx_624_; lean_object* v_usize_625_; lean_object* v_ssize_626_; lean_object* v_r_628_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v_r_642_; lean_object* v___x_653_; uint8_t v___x_654_; 
v_name_623_ = lean_ctor_get(v_x_622_, 0);
lean_inc(v_name_623_);
v_cidx_624_ = lean_ctor_get(v_x_622_, 1);
lean_inc(v_cidx_624_);
v_usize_625_ = lean_ctor_get(v_x_622_, 3);
lean_inc(v_usize_625_);
v_ssize_626_ = lean_ctor_get(v_x_622_, 4);
lean_inc(v_ssize_626_);
lean_dec_ref(v_x_622_);
v___x_639_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__5));
v___x_640_ = l_Nat_reprFast(v_cidx_624_);
lean_dec(v_cidx_624_);
v___x_641_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_641_, 0, v___x_640_);
v_r_642_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_r_642_, 0, v___x_639_);
lean_ctor_set(v_r_642_, 1, v___x_641_);
v___x_653_ = lean_unsigned_to_nat(0u);
v___x_654_ = lean_nat_dec_lt(v___x_653_, v_usize_625_);
if (v___x_654_ == 0)
{
uint8_t v___x_655_; 
v___x_655_ = lean_nat_dec_lt(v___x_653_, v_ssize_626_);
if (v___x_655_ == 0)
{
lean_dec(v_ssize_626_);
lean_dec(v_usize_625_);
v_r_628_ = v_r_642_;
goto v___jp_627_;
}
else
{
goto v___jp_643_;
}
}
else
{
goto v___jp_643_;
}
v___jp_627_:
{
lean_object* v___x_629_; uint8_t v___x_630_; 
v___x_629_ = lean_box(0);
v___x_630_ = lean_name_eq(v_name_623_, v___x_629_);
if (v___x_630_ == 0)
{
uint8_t v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v_r_638_; 
v___x_631_ = 1;
v___x_632_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__1));
v___x_633_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_633_, 0, v_r_628_);
lean_ctor_set(v___x_633_, 1, v___x_632_);
v___x_634_ = l_Lean_Name_toString(v_name_623_, v___x_631_);
v___x_635_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
v___x_636_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_633_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
v___x_637_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__3));
v_r_638_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_r_638_, 0, v___x_636_);
lean_ctor_set(v_r_638_, 1, v___x_637_);
return v_r_638_;
}
else
{
lean_dec(v_name_623_);
return v_r_628_;
}
}
v___jp_643_:
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v_r_652_; 
v___x_644_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__7));
v___x_645_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_645_, 0, v_r_642_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
v___x_646_ = l_Nat_reprFast(v_usize_625_);
lean_dec(v_usize_625_);
v___x_647_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_647_, 0, v___x_646_);
v___x_648_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_648_, 0, v___x_645_);
lean_ctor_set(v___x_648_, 1, v___x_647_);
v___x_649_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_649_, 0, v___x_648_);
lean_ctor_set(v___x_649_, 1, v___x_644_);
v___x_650_ = l_Nat_reprFast(v_ssize_626_);
lean_dec(v_ssize_626_);
v___x_651_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
v_r_652_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_r_652_, 0, v___x_649_);
lean_ctor_set(v_r_652_, 1, v___x_651_);
v_r_628_ = v_r_652_;
goto v___jp_627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_instToFormatCtorInfo___private__1(lean_object* v_a_656_){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo(v_a_656_);
return v___x_657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppLetValue(uint8_t v_pu_705_, lean_object* v_e_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
switch(lean_obj_tag(v_e_706_))
{
case 0:
{
lean_object* v_value_713_; 
v_value_713_ = lean_ctor_get(v_e_706_, 0);
lean_inc_ref(v_value_713_);
lean_dec_ref_known(v_e_706_, 1);
return l_Lean_Compiler_LCNF_PP_ppLitValue___redArg(v_value_713_);
}
case 1:
{
lean_object* v___x_716_; uint8_t v_tag_717_; 
v___x_716_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__1));
v_tag_717_ = 0;
struct lean_results_1 _res = {v___x_716_, v_tag_717_};
return _res;
}
case 2:
{
lean_object* v_idx_718_; lean_object* v_struct_719_; lean_object* v___y_720_; uint8_t v___y_721_; 
v_idx_718_ = lean_ctor_get(v_e_706_, 1);
lean_inc(v_idx_718_);
v_struct_719_ = lean_ctor_get(v_e_706_, 2);
lean_inc(v_struct_719_);
lean_dec_ref_known(v_e_706_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_struct_719_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_720_ = _res.v0;
v___y_721_ = _res.v1;
}
if (v___y_721_ == 0)
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v_tag_727_; 
v___x_722_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__1));
v___x_723_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_723_, 0, v___y_720_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
v___x_724_ = l_Nat_reprFast(v_idx_718_);
lean_dec(v_idx_718_);
v___x_725_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_725_, 0, v___x_724_);
v___x_726_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_723_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
v_tag_727_ = 0;
struct lean_results_1 _res = {v___x_726_, v_tag_727_};
return _res;
}
else
{
lean_dec(v_idx_718_);
struct lean_results_1 _res = {v___y_720_, v___y_721_};
return _res;
}
}
case 3:
{
lean_object* v_declName_728_; lean_object* v_us_729_; lean_object* v_args_730_; lean_object* v___x_731_; lean_object* v___y_732_; uint8_t v___y_733_; 
v_declName_728_ = lean_ctor_get(v_e_706_, 0);
lean_inc(v_declName_728_);
v_us_729_ = lean_ctor_get(v_e_706_, 1);
lean_inc(v_us_729_);
v_args_730_ = lean_ctor_get(v_e_706_, 2);
lean_inc_ref(v_args_730_);
lean_dec_ref_known(v_e_706_, 3);
v___x_731_ = l_Lean_Expr_const___override(v_declName_728_, v_us_729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v___x_731_, v_a_707_, v_a_710_, v_a_711_);
v___y_732_ = _res.v0;
v___y_733_ = _res.v1;
}
if (v___y_733_ == 0)
{
lean_object* v___y_734_; uint8_t v___y_735_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_705_, v_args_730_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
lean_dec_ref(v_args_730_);
if (v___y_735_ == 0)
{
lean_object* v___x_736_; uint8_t v_tag_737_; 
v___x_736_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_736_, 0, v___y_732_);
lean_ctor_set(v___x_736_, 1, v___y_734_);
v_tag_737_ = 0;
struct lean_results_1 _res = {v___x_736_, v_tag_737_};
return _res;
}
else
{
lean_dec(v___y_732_);
struct lean_results_1 _res = {v___y_734_, v___y_735_};
return _res;
}
}
else
{
lean_dec_ref(v_args_730_);
struct lean_results_1 _res = {v___y_732_, v___y_733_};
return _res;
}
}
case 4:
{
lean_object* v_fvarId_738_; lean_object* v_args_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_751_; 
v_fvarId_738_ = lean_ctor_get(v_e_706_, 0);
v_args_739_ = lean_ctor_get(v_e_706_, 1);
v_isSharedCheck_751_ = !lean_is_exclusive(v_e_706_);
if (v_isSharedCheck_751_ == 0)
{
v___x_741_ = v_e_706_;
v_isShared_742_ = v_isSharedCheck_751_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_args_739_);
lean_inc(v_fvarId_738_);
lean_dec(v_e_706_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_751_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___y_743_; uint8_t v___y_744_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_738_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_743_ = _res.v0;
v___y_744_ = _res.v1;
}
if (v___y_744_ == 0)
{
lean_object* v___y_745_; uint8_t v___y_746_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_705_, v_args_739_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
lean_dec_ref(v_args_739_);
if (v___y_746_ == 0)
{
lean_object* v___x_748_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set_tag(v___x_741_, 5);
lean_ctor_set(v___x_741_, 1, v___y_745_);
lean_ctor_set(v___x_741_, 0, v___y_743_);
v___x_748_ = v___x_741_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___y_743_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v___y_745_);
v___x_748_ = v_reuseFailAlloc_750_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
uint8_t v_tag_749_; 
v_tag_749_ = 0;
struct lean_results_1 _res = {v___x_748_, v_tag_749_};
return _res;
}
}
else
{
lean_dec(v___y_743_);
lean_del_object(v___x_741_);
struct lean_results_1 _res = {v___y_745_, v___y_746_};
return _res;
}
}
else
{
lean_del_object(v___x_741_);
lean_dec_ref(v_args_739_);
struct lean_results_1 _res = {v___y_743_, v___y_744_};
return _res;
}
}
}
case 5:
{
lean_object* v_i_752_; lean_object* v_args_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_764_; 
v_i_752_ = lean_ctor_get(v_e_706_, 0);
v_args_753_ = lean_ctor_get(v_e_706_, 1);
v_isSharedCheck_764_ = !lean_is_exclusive(v_e_706_);
if (v_isSharedCheck_764_ == 0)
{
v___x_755_ = v_e_706_;
v_isShared_756_ = v_isSharedCheck_764_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_args_753_);
lean_inc(v_i_752_);
lean_dec(v_e_706_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_764_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v___y_757_; uint8_t v___y_758_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_705_, v_args_753_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_757_ = _res.v0;
v___y_758_ = _res.v1;
}
lean_dec_ref(v_args_753_);
if (v___y_758_ == 0)
{
lean_object* v___x_759_; lean_object* v___x_761_; 
v___x_759_ = l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo(v_i_752_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 1, v___y_757_);
lean_ctor_set(v___x_755_, 0, v___x_759_);
v___x_761_ = v___x_755_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_763_, 1, v___y_757_);
v___x_761_ = v_reuseFailAlloc_763_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
uint8_t v_tag_762_; 
v_tag_762_ = 0;
struct lean_results_1 _res = {v___x_761_, v_tag_762_};
return _res;
}
}
else
{
lean_del_object(v___x_755_);
lean_dec_ref(v_i_752_);
struct lean_results_1 _res = {v___y_757_, v___y_758_};
return _res;
}
}
}
case 6:
{
lean_object* v_i_765_; lean_object* v_var_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_782_; 
v_i_765_ = lean_ctor_get(v_e_706_, 0);
v_var_766_ = lean_ctor_get(v_e_706_, 1);
v_isSharedCheck_782_ = !lean_is_exclusive(v_e_706_);
if (v_isSharedCheck_782_ == 0)
{
v___x_768_ = v_e_706_;
v_isShared_769_ = v_isSharedCheck_782_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_var_766_);
lean_inc(v_i_765_);
lean_dec(v_e_706_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_782_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___y_770_; uint8_t v___y_771_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_var_766_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_776_; 
v___x_772_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__3));
v___x_773_ = l_Nat_reprFast(v_i_765_);
lean_dec(v_i_765_);
v___x_774_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
if (v_isShared_769_ == 0)
{
lean_ctor_set_tag(v___x_768_, 5);
lean_ctor_set(v___x_768_, 1, v___x_774_);
lean_ctor_set(v___x_768_, 0, v___x_772_);
v___x_776_ = v___x_768_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v___x_772_);
lean_ctor_set(v_reuseFailAlloc_781_, 1, v___x_774_);
v___x_776_ = v_reuseFailAlloc_781_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; uint8_t v_tag_780_; 
v___x_777_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__5));
v___x_778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_778_, 0, v___x_776_);
lean_ctor_set(v___x_778_, 1, v___x_777_);
v___x_779_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v___y_770_);
v_tag_780_ = 0;
struct lean_results_1 _res = {v___x_779_, v_tag_780_};
return _res;
}
}
else
{
lean_del_object(v___x_768_);
lean_dec(v_i_765_);
struct lean_results_1 _res = {v___y_770_, v___y_771_};
return _res;
}
}
}
case 7:
{
lean_object* v_i_783_; lean_object* v_var_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_800_; 
v_i_783_ = lean_ctor_get(v_e_706_, 0);
v_var_784_ = lean_ctor_get(v_e_706_, 1);
v_isSharedCheck_800_ = !lean_is_exclusive(v_e_706_);
if (v_isSharedCheck_800_ == 0)
{
v___x_786_ = v_e_706_;
v_isShared_787_ = v_isSharedCheck_800_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_var_784_);
lean_inc(v_i_783_);
lean_dec(v_e_706_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_800_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___y_788_; uint8_t v___y_789_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_var_784_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
if (v___y_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_790_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__7));
v___x_791_ = l_Nat_reprFast(v_i_783_);
lean_dec(v_i_783_);
v___x_792_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_792_, 0, v___x_791_);
if (v_isShared_787_ == 0)
{
lean_ctor_set_tag(v___x_786_, 5);
lean_ctor_set(v___x_786_, 1, v___x_792_);
lean_ctor_set(v___x_786_, 0, v___x_790_);
v___x_794_ = v___x_786_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_790_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v___x_792_);
v___x_794_ = v_reuseFailAlloc_799_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v_tag_798_; 
v___x_795_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__5));
v___x_796_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_796_, 0, v___x_794_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
v___x_797_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_797_, 0, v___x_796_);
lean_ctor_set(v___x_797_, 1, v___y_788_);
v_tag_798_ = 0;
struct lean_results_1 _res = {v___x_797_, v_tag_798_};
return _res;
}
}
else
{
lean_del_object(v___x_786_);
lean_dec(v_i_783_);
struct lean_results_1 _res = {v___y_788_, v___y_789_};
return _res;
}
}
}
case 8:
{
lean_object* v_n_801_; lean_object* v_offset_802_; lean_object* v_var_803_; lean_object* v___y_804_; uint8_t v___y_805_; 
v_n_801_ = lean_ctor_get(v_e_706_, 0);
lean_inc(v_n_801_);
v_offset_802_ = lean_ctor_get(v_e_706_, 1);
lean_inc(v_offset_802_);
v_var_803_ = lean_ctor_get(v_e_706_, 2);
lean_inc(v_var_803_);
lean_dec_ref_known(v_e_706_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_var_803_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; uint8_t v_tag_818_; 
v___x_806_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__9));
v___x_807_ = l_Nat_reprFast(v_n_801_);
lean_dec(v_n_801_);
v___x_808_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
v___x_809_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_806_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
v___x_810_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__11));
v___x_811_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_811_, 0, v___x_809_);
lean_ctor_set(v___x_811_, 1, v___x_810_);
v___x_812_ = l_Nat_reprFast(v_offset_802_);
lean_dec(v_offset_802_);
v___x_813_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_813_, 0, v___x_812_);
v___x_814_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_814_, 0, v___x_811_);
lean_ctor_set(v___x_814_, 1, v___x_813_);
v___x_815_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__5));
v___x_816_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_816_, 0, v___x_814_);
lean_ctor_set(v___x_816_, 1, v___x_815_);
v___x_817_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_817_, 0, v___x_816_);
lean_ctor_set(v___x_817_, 1, v___y_804_);
v_tag_818_ = 0;
struct lean_results_1 _res = {v___x_817_, v_tag_818_};
return _res;
}
else
{
lean_dec(v_offset_802_);
lean_dec(v_n_801_);
struct lean_results_1 _res = {v___y_804_, v___y_805_};
return _res;
}
}
case 9:
{
lean_object* v_fn_819_; lean_object* v_args_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_833_; 
v_fn_819_ = lean_ctor_get(v_e_706_, 0);
v_args_820_ = lean_ctor_get(v_e_706_, 1);
v_isSharedCheck_833_ = !lean_is_exclusive(v_e_706_);
if (v_isSharedCheck_833_ == 0)
{
v___x_822_ = v_e_706_;
v_isShared_823_ = v_isSharedCheck_833_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_args_820_);
lean_inc(v_fn_819_);
lean_dec(v_e_706_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_833_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v___y_824_; uint8_t v___y_825_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_705_, v_args_820_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_824_ = _res.v0;
v___y_825_ = _res.v1;
}
lean_dec_ref(v_args_820_);
if (v___y_825_ == 0)
{
uint8_t v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_826_ = 1;
v___x_827_ = l_Lean_Name_toString(v_fn_819_, v___x_826_);
v___x_828_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
if (v_isShared_823_ == 0)
{
lean_ctor_set_tag(v___x_822_, 5);
lean_ctor_set(v___x_822_, 1, v___y_824_);
lean_ctor_set(v___x_822_, 0, v___x_828_);
v___x_830_ = v___x_822_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v___x_828_);
lean_ctor_set(v_reuseFailAlloc_832_, 1, v___y_824_);
v___x_830_ = v_reuseFailAlloc_832_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
uint8_t v_tag_831_; 
v_tag_831_ = 0;
struct lean_results_1 _res = {v___x_830_, v_tag_831_};
return _res;
}
}
else
{
lean_del_object(v___x_822_);
lean_dec(v_fn_819_);
struct lean_results_1 _res = {v___y_824_, v___y_825_};
return _res;
}
}
}
case 10:
{
lean_object* v_fn_834_; lean_object* v_args_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_850_; 
v_fn_834_ = lean_ctor_get(v_e_706_, 0);
v_args_835_ = lean_ctor_get(v_e_706_, 1);
v_isSharedCheck_850_ = !lean_is_exclusive(v_e_706_);
if (v_isSharedCheck_850_ == 0)
{
v___x_837_ = v_e_706_;
v_isShared_838_ = v_isSharedCheck_850_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_args_835_);
lean_inc(v_fn_834_);
lean_dec(v_e_706_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_850_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v___y_839_; uint8_t v___y_840_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_705_, v_args_835_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
lean_dec_ref(v_args_835_);
if (v___y_840_ == 0)
{
lean_object* v___x_841_; uint8_t v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_841_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__13));
v___x_842_ = 1;
v___x_843_ = l_Lean_Name_toString(v_fn_834_, v___x_842_);
v___x_844_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_844_, 0, v___x_843_);
if (v_isShared_838_ == 0)
{
lean_ctor_set_tag(v___x_837_, 5);
lean_ctor_set(v___x_837_, 1, v___x_844_);
lean_ctor_set(v___x_837_, 0, v___x_841_);
v___x_846_ = v___x_837_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_841_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v___x_844_);
v___x_846_ = v_reuseFailAlloc_849_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_847_; uint8_t v_tag_848_; 
v___x_847_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_847_, 0, v___x_846_);
lean_ctor_set(v___x_847_, 1, v___y_839_);
v_tag_848_ = 0;
struct lean_results_1 _res = {v___x_847_, v_tag_848_};
return _res;
}
}
else
{
lean_del_object(v___x_837_);
lean_dec(v_fn_834_);
struct lean_results_1 _res = {v___y_839_, v___y_840_};
return _res;
}
}
}
case 11:
{
lean_object* v_n_851_; lean_object* v_var_852_; lean_object* v___x_854_; uint8_t v_isShared_855_; uint8_t v_isSharedCheck_868_; 
v_n_851_ = lean_ctor_get(v_e_706_, 0);
v_var_852_ = lean_ctor_get(v_e_706_, 1);
v_isSharedCheck_868_ = !lean_is_exclusive(v_e_706_);
if (v_isSharedCheck_868_ == 0)
{
v___x_854_ = v_e_706_;
v_isShared_855_ = v_isSharedCheck_868_;
goto v_resetjp_853_;
}
else
{
lean_inc(v_var_852_);
lean_inc(v_n_851_);
lean_dec(v_e_706_);
v___x_854_ = lean_box(0);
v_isShared_855_ = v_isSharedCheck_868_;
goto v_resetjp_853_;
}
v_resetjp_853_:
{
lean_object* v___y_856_; uint8_t v___y_857_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_var_852_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_856_ = _res.v0;
v___y_857_ = _res.v1;
}
if (v___y_857_ == 0)
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_862_; 
v___x_858_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__15));
v___x_859_ = l_Nat_reprFast(v_n_851_);
lean_dec(v_n_851_);
v___x_860_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_860_, 0, v___x_859_);
if (v_isShared_855_ == 0)
{
lean_ctor_set_tag(v___x_854_, 5);
lean_ctor_set(v___x_854_, 1, v___x_860_);
lean_ctor_set(v___x_854_, 0, v___x_858_);
v___x_862_ = v___x_854_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v___x_858_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v___x_860_);
v___x_862_ = v_reuseFailAlloc_867_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; uint8_t v_tag_866_; 
v___x_863_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__5));
v___x_864_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_862_);
lean_ctor_set(v___x_864_, 1, v___x_863_);
v___x_865_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
lean_ctor_set(v___x_865_, 1, v___y_856_);
v_tag_866_ = 0;
struct lean_results_1 _res = {v___x_865_, v_tag_866_};
return _res;
}
}
else
{
lean_del_object(v___x_854_);
lean_dec(v_n_851_);
struct lean_results_1 _res = {v___y_856_, v___y_857_};
return _res;
}
}
}
case 12:
{
lean_object* v_var_869_; lean_object* v_i_870_; uint8_t v_updateHeader_871_; lean_object* v_args_872_; lean_object* v___y_873_; uint8_t v___y_874_; 
v_var_869_ = lean_ctor_get(v_e_706_, 0);
lean_inc(v_var_869_);
v_i_870_ = lean_ctor_get(v_e_706_, 1);
lean_inc_ref(v_i_870_);
v_updateHeader_871_ = lean_ctor_get_uint8(v_e_706_, sizeof(void*)*3);
v_args_872_ = lean_ctor_get(v_e_706_, 2);
lean_inc_ref(v_args_872_);
lean_dec_ref_known(v_e_706_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_var_869_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_873_ = _res.v0;
v___y_874_ = _res.v1;
}
if (v___y_874_ == 0)
{
lean_object* v___y_875_; uint8_t v___y_876_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_705_, v_args_872_, v_a_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_875_ = _res.v0;
v___y_876_ = _res.v1;
}
lean_dec_ref(v_args_872_);
if (v___y_876_ == 0)
{
lean_object* v___x_877_; lean_object* v___y_879_; 
v___x_877_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__17));
if (v_updateHeader_871_ == 0)
{
lean_object* v___x_890_; 
v___x_890_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__21));
v___y_879_ = v___x_890_;
goto v___jp_878_;
}
else
{
lean_object* v___x_891_; 
v___x_891_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__23));
v___y_879_ = v___x_891_;
goto v___jp_878_;
}
v___jp_878_:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v_tag_889_; 
lean_inc(v___y_879_);
v___x_880_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_877_);
lean_ctor_set(v___x_880_, 1, v___y_879_);
v___x_881_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1));
v___x_882_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_882_, 0, v___x_881_);
lean_ctor_set(v___x_882_, 1, v___y_873_);
v___x_883_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__19));
v___x_884_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_884_, 0, v___x_882_);
lean_ctor_set(v___x_884_, 1, v___x_883_);
v___x_885_ = l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo(v_i_870_);
v___x_886_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_884_);
lean_ctor_set(v___x_886_, 1, v___x_885_);
v___x_887_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_886_);
lean_ctor_set(v___x_887_, 1, v___y_875_);
v___x_888_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_888_, 0, v___x_880_);
lean_ctor_set(v___x_888_, 1, v___x_887_);
v_tag_889_ = 0;
struct lean_results_1 _res = {v___x_888_, v_tag_889_};
return _res;
}
}
else
{
lean_dec(v___y_873_);
lean_dec_ref(v_i_870_);
struct lean_results_1 _res = {v___y_875_, v___y_876_};
return _res;
}
}
else
{
lean_dec_ref(v_args_872_);
lean_dec_ref(v_i_870_);
struct lean_results_1 _res = {v___y_873_, v___y_874_};
return _res;
}
}
case 13:
{
lean_object* v_fvarId_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_903_; 
v_fvarId_892_ = lean_ctor_get(v_e_706_, 1);
v_isSharedCheck_903_ = !lean_is_exclusive(v_e_706_);
if (v_isSharedCheck_903_ == 0)
{
lean_object* v_unused_904_; 
v_unused_904_ = lean_ctor_get(v_e_706_, 0);
lean_dec(v_unused_904_);
v___x_894_ = v_e_706_;
v_isShared_895_ = v_isSharedCheck_903_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_fvarId_892_);
lean_dec(v_e_706_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_903_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___y_896_; uint8_t v___y_897_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_892_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_896_ = _res.v0;
v___y_897_ = _res.v1;
}
if (v___y_897_ == 0)
{
lean_object* v___x_898_; lean_object* v___x_900_; 
v___x_898_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__25));
if (v_isShared_895_ == 0)
{
lean_ctor_set_tag(v___x_894_, 5);
lean_ctor_set(v___x_894_, 1, v___y_896_);
lean_ctor_set(v___x_894_, 0, v___x_898_);
v___x_900_ = v___x_894_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v___x_898_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v___y_896_);
v___x_900_ = v_reuseFailAlloc_902_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
uint8_t v_tag_901_; 
v_tag_901_ = 0;
struct lean_results_1 _res = {v___x_900_, v_tag_901_};
return _res;
}
}
else
{
lean_del_object(v___x_894_);
struct lean_results_1 _res = {v___y_896_, v___y_897_};
return _res;
}
}
}
case 14:
{
lean_object* v_fvarId_905_; lean_object* v___y_906_; uint8_t v___y_907_; 
v_fvarId_905_ = lean_ctor_get(v_e_706_, 0);
lean_inc(v_fvarId_905_);
lean_dec_ref_known(v_e_706_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_905_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_906_ = _res.v0;
v___y_907_ = _res.v1;
}
if (v___y_907_ == 0)
{
lean_object* v___x_908_; lean_object* v___x_909_; uint8_t v_tag_910_; 
v___x_908_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__27));
v___x_909_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
lean_ctor_set(v___x_909_, 1, v___y_906_);
v_tag_910_ = 0;
struct lean_results_1 _res = {v___x_909_, v_tag_910_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_906_, v___y_907_};
return _res;
}
}
case 15:
{
lean_object* v_fvarId_911_; lean_object* v___y_912_; uint8_t v___y_913_; 
v_fvarId_911_ = lean_ctor_get(v_e_706_, 0);
lean_inc(v_fvarId_911_);
lean_dec_ref_known(v_e_706_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_911_, v_a_708_, v_a_709_, v_a_710_, v_a_711_);
v___y_912_ = _res.v0;
v___y_913_ = _res.v1;
}
if (v___y_913_ == 0)
{
lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v_tag_916_; 
v___x_914_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__29));
v___x_915_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
lean_ctor_set(v___x_915_, 1, v___y_912_);
v_tag_916_ = 0;
struct lean_results_1 _res = {v___x_915_, v_tag_916_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_912_, v___y_913_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppLetValue___boxed(lean_object* v_pu_917_, lean_object* v_e_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
uint8_t v_pu_boxed_925_; lean_object* v_res_926_; 
v_pu_boxed_925_ = lean_unbox(v_pu_917_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppLetValue(v_pu_boxed_925_, v_e_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v_a_923_);
lean_dec_ref(v_a_922_);
lean_dec(v_a_921_);
lean_dec_ref(v_a_920_);
lean_dec_ref(v_a_919_);
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppParam___redArg(lean_object* v_param_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_){
_start:
{
lean_object* v_binderName_936_; lean_object* v_type_937_; uint8_t v_borrow_938_; lean_object* v___y_940_; 
v_binderName_936_ = lean_ctor_get(v_param_931_, 1);
lean_inc(v_binderName_936_);
v_type_937_ = lean_ctor_get(v_param_931_, 2);
lean_inc_ref(v_type_937_);
v_borrow_938_ = lean_ctor_get_uint8(v_param_931_, sizeof(void*)*3);
lean_dec_ref(v_param_931_);
if (v_borrow_938_ == 0)
{
lean_object* v___x_967_; 
v___x_967_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__20));
v___y_940_ = v___x_967_;
goto v___jp_939_;
}
else
{
lean_object* v___x_968_; 
v___x_968_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__2));
v___y_940_ = v___x_968_;
goto v___jp_939_;
}
v___jp_939_:
{
lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v___x_941_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_933_);
v___x_942_ = l_Lean_pp_funBinderTypes;
v___x_943_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0(v___x_941_, v___x_942_);
lean_dec_ref(v___x_941_);
if (v___x_943_ == 0)
{
uint8_t v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; uint8_t v_tag_948_; 
lean_dec_ref(v_type_937_);
v___x_944_ = 1;
v___x_945_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_binderName_936_, v___x_944_);
lean_inc_ref(v___y_940_);
v___x_946_ = lean_string_append(v___y_940_, v___x_945_);
lean_dec_ref(v___x_945_);
v___x_947_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_947_, 0, v___x_946_);
v_tag_948_ = 0;
struct lean_results_1 _res = {v___x_947_, v_tag_948_};
return _res;
}
else
{
lean_object* v___y_949_; uint8_t v___y_950_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_type_937_, v_a_932_, v_a_933_, v_a_934_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; uint8_t v___x_964_; lean_object* v___x_965_; uint8_t v_tag_966_; 
v___x_951_ = l_Lean_Name_toString(v_binderName_936_, v___x_943_);
v___x_952_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_952_, 0, v___x_951_);
v___x_953_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__1));
v___x_954_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_954_, 0, v___x_952_);
lean_ctor_set(v___x_954_, 1, v___x_953_);
lean_inc_ref(v___y_940_);
v___x_955_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_955_, 0, v___y_940_);
v___x_956_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_956_, 0, v___x_954_);
lean_ctor_set(v___x_956_, 1, v___x_955_);
v___x_957_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_957_, 0, v___x_956_);
lean_ctor_set(v___x_957_, 1, v___y_949_);
v___x_958_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7, &l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7_once, _init_l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__7);
v___x_959_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__8));
v___x_960_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_960_, 0, v___x_959_);
lean_ctor_set(v___x_960_, 1, v___x_957_);
v___x_961_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppArg___redArg___closed__9));
v___x_962_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_962_, 0, v___x_960_);
lean_ctor_set(v___x_962_, 1, v___x_961_);
v___x_963_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_963_, 0, v___x_958_);
lean_ctor_set(v___x_963_, 1, v___x_962_);
v___x_964_ = 0;
v___x_965_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_965_, 0, v___x_963_);
lean_ctor_set_uint8(v___x_965_, sizeof(void*)*1, v___x_964_);
v_tag_966_ = 0;
struct lean_results_1 _res = {v___x_965_, v_tag_966_};
return _res;
}
else
{
lean_dec(v_binderName_936_);
struct lean_results_1 _res = {v___y_949_, v___y_950_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppParam___redArg___boxed(lean_object* v_param_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_){
_start:
{
lean_object* v_res_974_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppParam___redArg(v_param_969_, v_a_970_, v_a_971_, v_a_972_);
v_res_974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_974_, 0, _res.v0);
}
lean_dec(v_a_972_);
lean_dec_ref(v_a_971_);
lean_dec_ref(v_a_970_);
return v_res_974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppParam(uint8_t v_pu_975_, lean_object* v_param_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_){
_start:
{
return l_Lean_Compiler_LCNF_PP_ppParam___redArg(v_param_976_, v_a_977_, v_a_980_, v_a_981_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppParam___boxed(lean_object* v_pu_985_, lean_object* v_param_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_){
_start:
{
uint8_t v_pu_boxed_993_; lean_object* v_res_994_; 
v_pu_boxed_993_ = lean_unbox(v_pu_985_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppParam(v_pu_boxed_993_, v_param_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_);
v_res_994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_994_, 0, _res.v0);
}
lean_dec(v_a_991_);
lean_dec_ref(v_a_990_);
lean_dec(v_a_989_);
lean_dec_ref(v_a_988_);
lean_dec_ref(v_a_987_);
return v_res_994_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppParams(uint8_t v_pu_995_, lean_object* v_params_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1003_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1));
v___x_1004_ = lean_box(v_pu_995_);
v___x_1005_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_PP_ppParam___boxed), 8, 1);
lean_closure_set(v___x_1005_, 0, v___x_1004_);
return l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg(v___x_1003_, v_params_996_, v___x_1005_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppParams___boxed(lean_object* v_pu_1008_, lean_object* v_params_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_){
_start:
{
uint8_t v_pu_boxed_1016_; lean_object* v_res_1017_; 
v_pu_boxed_1016_ = lean_unbox(v_pu_1008_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppParams(v_pu_boxed_1016_, v_params_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v_res_1017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1017_, 0, _res.v0);
}
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec_ref(v_a_1010_);
lean_dec_ref(v_params_1009_);
return v_res_1017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppLetDecl(uint8_t v_pu_1024_, lean_object* v_letDecl_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_){
_start:
{
lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; 
v___x_1032_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1029_);
v___x_1033_ = l_Lean_pp_letVarTypes;
v___x_1034_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0(v___x_1032_, v___x_1033_);
lean_dec_ref(v___x_1032_);
if (v___x_1034_ == 0)
{
lean_object* v_binderName_1035_; lean_object* v_value_1036_; lean_object* v___y_1037_; uint8_t v___y_1038_; 
v_binderName_1035_ = lean_ctor_get(v_letDecl_1025_, 1);
lean_inc(v_binderName_1035_);
v_value_1036_ = lean_ctor_get(v_letDecl_1025_, 3);
lean_inc(v_value_1036_);
lean_dec_ref(v_letDecl_1025_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppLetValue(v_pu_1024_, v_value_1036_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_);
v___y_1037_ = _res.v0;
v___y_1038_ = _res.v1;
}
if (v___y_1038_ == 0)
{
lean_object* v___x_1039_; uint8_t v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; uint8_t v_tag_1047_; 
v___x_1039_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__1));
v___x_1040_ = 1;
v___x_1041_ = l_Lean_Name_toString(v_binderName_1035_, v___x_1040_);
v___x_1042_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1041_);
v___x_1043_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1039_);
lean_ctor_set(v___x_1043_, 1, v___x_1042_);
v___x_1044_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__3));
v___x_1045_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1043_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v___x_1046_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1046_, 0, v___x_1045_);
lean_ctor_set(v___x_1046_, 1, v___y_1037_);
v_tag_1047_ = 0;
struct lean_results_1 _res = {v___x_1046_, v_tag_1047_};
return _res;
}
else
{
lean_dec(v_binderName_1035_);
struct lean_results_1 _res = {v___y_1037_, v___y_1038_};
return _res;
}
}
else
{
lean_object* v_binderName_1048_; lean_object* v_type_1049_; lean_object* v_value_1050_; lean_object* v___y_1051_; uint8_t v___y_1052_; 
v_binderName_1048_ = lean_ctor_get(v_letDecl_1025_, 1);
lean_inc(v_binderName_1048_);
v_type_1049_ = lean_ctor_get(v_letDecl_1025_, 2);
lean_inc_ref(v_type_1049_);
v_value_1050_ = lean_ctor_get(v_letDecl_1025_, 3);
lean_inc(v_value_1050_);
lean_dec_ref(v_letDecl_1025_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_type_1049_, v_a_1026_, v_a_1029_, v_a_1030_);
v___y_1051_ = _res.v0;
v___y_1052_ = _res.v1;
}
if (v___y_1052_ == 0)
{
lean_object* v___y_1053_; uint8_t v___y_1054_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppLetValue(v_pu_1024_, v_value_1050_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
if (v___y_1054_ == 0)
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; uint8_t v_tag_1065_; 
v___x_1055_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__1));
v___x_1056_ = l_Lean_Name_toString(v_binderName_1048_, v___x_1034_);
v___x_1057_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1057_, 0, v___x_1056_);
v___x_1058_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1055_);
lean_ctor_set(v___x_1058_, 1, v___x_1057_);
v___x_1059_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__1));
v___x_1060_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1058_);
lean_ctor_set(v___x_1060_, 1, v___x_1059_);
v___x_1061_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
lean_ctor_set(v___x_1061_, 1, v___y_1051_);
v___x_1062_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__3));
v___x_1063_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1061_);
lean_ctor_set(v___x_1063_, 1, v___x_1062_);
v___x_1064_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
lean_ctor_set(v___x_1064_, 1, v___y_1053_);
v_tag_1065_ = 0;
struct lean_results_1 _res = {v___x_1064_, v_tag_1065_};
return _res;
}
else
{
lean_dec(v___y_1051_);
lean_dec(v_binderName_1048_);
struct lean_results_1 _res = {v___y_1053_, v___y_1054_};
return _res;
}
}
else
{
lean_dec(v_value_1050_);
lean_dec(v_binderName_1048_);
struct lean_results_1 _res = {v___y_1051_, v___y_1052_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppLetDecl___boxed(lean_object* v_pu_1066_, lean_object* v_letDecl_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_){
_start:
{
uint8_t v_pu_boxed_1074_; lean_object* v_res_1075_; 
v_pu_boxed_1074_ = lean_unbox(v_pu_1066_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppLetDecl(v_pu_boxed_1074_, v_letDecl_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_);
v_res_1075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1075_, 0, _res.v0);
}
lean_dec(v_a_1072_);
lean_dec_ref(v_a_1071_);
lean_dec(v_a_1070_);
lean_dec_ref(v_a_1069_);
lean_dec_ref(v_a_1068_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_PP_getFunType_spec__0(size_t v_sz_1076_, size_t v_i_1077_, lean_object* v_bs_1078_){
_start:
{
uint8_t v___x_1079_; 
v___x_1079_ = lean_usize_dec_lt(v_i_1077_, v_sz_1076_);
if (v___x_1079_ == 0)
{
return v_bs_1078_;
}
else
{
lean_object* v_v_1080_; lean_object* v_fvarId_1081_; lean_object* v___x_1082_; lean_object* v_bs_x27_1083_; lean_object* v___x_1084_; size_t v___x_1085_; size_t v___x_1086_; lean_object* v___x_1087_; 
v_v_1080_ = lean_array_uget_borrowed(v_bs_1078_, v_i_1077_);
v_fvarId_1081_ = lean_ctor_get(v_v_1080_, 0);
lean_inc(v_fvarId_1081_);
v___x_1082_ = lean_unsigned_to_nat(0u);
v_bs_x27_1083_ = lean_array_uset(v_bs_1078_, v_i_1077_, v___x_1082_);
v___x_1084_ = l_Lean_mkFVar(v_fvarId_1081_);
v___x_1085_ = ((size_t)1ULL);
v___x_1086_ = lean_usize_add(v_i_1077_, v___x_1085_);
v___x_1087_ = lean_array_uset(v_bs_x27_1083_, v_i_1077_, v___x_1084_);
v_i_1077_ = v___x_1086_;
v_bs_1078_ = v___x_1087_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_PP_getFunType_spec__0___boxed(lean_object* v_sz_1089_, lean_object* v_i_1090_, lean_object* v_bs_1091_){
_start:
{
size_t v_sz_boxed_1092_; size_t v_i_boxed_1093_; lean_object* v_res_1094_; 
v_sz_boxed_1092_ = lean_unbox_usize(v_sz_1089_);
lean_dec(v_sz_1089_);
v_i_boxed_1093_ = lean_unbox_usize(v_i_1090_);
lean_dec(v_i_1090_);
v_res_1094_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_PP_getFunType_spec__0(v_sz_boxed_1092_, v_i_boxed_1093_, v_bs_1091_);
return v_res_1094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_getFunType(uint8_t v_pu_1095_, lean_object* v_ps_1096_, lean_object* v_type_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_){
_start:
{
uint8_t v___x_1101_; 
v___x_1101_ = l_Lean_Expr_isErased(v_type_1097_);
if (v___x_1101_ == 0)
{
if (v_pu_1095_ == 0)
{
size_t v_sz_1102_; size_t v___x_1103_; lean_object* v___x_1104_; lean_object* v___y_1105_; uint8_t v___y_1106_; 
v_sz_1102_ = lean_array_size(v_ps_1096_);
v___x_1103_ = ((size_t)0ULL);
v___x_1104_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_PP_getFunType_spec__0(v_sz_1102_, v___x_1103_, v_ps_1096_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_instantiateForall(v_type_1097_, v___x_1104_, v_a_1098_, v_a_1099_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
lean_dec_ref(v___x_1104_);
struct lean_results_1 _res = {v___y_1105_, v___y_1106_};
return _res;
}
else
{
uint8_t v_tag_1107_; 
lean_dec_ref(v_ps_1096_);
v_tag_1107_ = 0;
struct lean_results_1 _res = {v_type_1097_, v_tag_1107_};
return _res;
}
}
else
{
uint8_t v_tag_1108_; 
lean_dec_ref(v_ps_1096_);
v_tag_1108_ = 0;
struct lean_results_1 _res = {v_type_1097_, v_tag_1108_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_getFunType___boxed(lean_object* v_pu_1109_, lean_object* v_ps_1110_, lean_object* v_type_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_){
_start:
{
uint8_t v_pu_boxed_1115_; lean_object* v_res_1116_; 
v_pu_boxed_1115_ = lean_unbox(v_pu_1109_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_getFunType(v_pu_boxed_1115_, v_ps_1110_, v_type_1111_, v_a_1112_, v_a_1113_);
v_res_1116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1116_, 0, _res.v0);
}
lean_dec(v_a_1113_);
lean_dec_ref(v_a_1112_);
return v_res_1116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppAlt(uint8_t v_pu_1141_, lean_object* v_alt_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_){
_start:
{
switch(lean_ptr_tag(v_alt_1142_))
{
case 0:
{
lean_object* v_ctorName_1149_; lean_object* v_params_1150_; lean_object* v_code_1151_; lean_object* v___y_1152_; uint8_t v___y_1153_; 
v_ctorName_1149_ = lean_ctor_get(v_alt_1142_, 0);
lean_inc(v_ctorName_1149_);
v_params_1150_ = lean_ctor_get(v_alt_1142_, 1);
lean_inc_ref(v_params_1150_);
v_code_1151_ = lean_ctor_get(v_alt_1142_, 2);
lean_inc_ref(v_code_1151_);
lean_dec_ref_known(v_alt_1142_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppParams(v_pu_1141_, v_params_1150_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_);
v___y_1152_ = _res.v0;
v___y_1153_ = _res.v1;
}
lean_dec_ref(v_params_1150_);
if (v___y_1153_ == 0)
{
lean_object* v___y_1154_; uint8_t v___y_1155_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1141_, v_code_1151_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
if (v___y_1155_ == 0)
{
lean_object* v___x_1156_; uint8_t v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v_tag_1166_; 
v___x_1156_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppAlt___closed__1));
v___x_1157_ = 1;
v___x_1158_ = l_Lean_Name_toString(v_ctorName_1149_, v___x_1157_);
v___x_1159_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
v___x_1160_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1156_);
lean_ctor_set(v___x_1160_, 1, v___x_1159_);
v___x_1161_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
lean_ctor_set(v___x_1161_, 1, v___y_1152_);
v___x_1162_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppAlt___closed__3));
v___x_1163_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1161_);
lean_ctor_set(v___x_1163_, 1, v___x_1162_);
v___x_1164_ = l_Std_Format_indentD(v___y_1154_);
v___x_1165_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1165_, 0, v___x_1163_);
lean_ctor_set(v___x_1165_, 1, v___x_1164_);
v_tag_1166_ = 0;
struct lean_results_1 _res = {v___x_1165_, v_tag_1166_};
return _res;
}
else
{
lean_dec(v___y_1152_);
lean_dec(v_ctorName_1149_);
struct lean_results_1 _res = {v___y_1154_, v___y_1155_};
return _res;
}
}
else
{
lean_dec_ref(v_code_1151_);
lean_dec(v_ctorName_1149_);
struct lean_results_1 _res = {v___y_1152_, v___y_1153_};
return _res;
}
}
case 1:
{
lean_object* v_info_1167_; lean_object* v_code_1168_; lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1187_; 
v_info_1167_ = lean_ctor_get(v_alt_1142_, 0);
v_code_1168_ = lean_ctor_get(v_alt_1142_, 1);
v_isSharedCheck_1187_ = !lean_is_exclusive(v_alt_1142_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1170_ = v_alt_1142_;
v_isShared_1171_ = v_isSharedCheck_1187_;
goto v_resetjp_1169_;
}
else
{
lean_inc(v_code_1168_);
lean_inc(v_info_1167_);
lean_dec(v_alt_1142_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1187_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v___y_1172_; uint8_t v___y_1173_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1141_, v_code_1168_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_);
v___y_1172_ = _res.v0;
v___y_1173_ = _res.v1;
}
if (v___y_1173_ == 0)
{
lean_object* v_name_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1180_; 
v_name_1174_ = lean_ctor_get(v_info_1167_, 0);
lean_inc(v_name_1174_);
lean_dec_ref(v_info_1167_);
v___x_1175_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppAlt___closed__1));
v___x_1176_ = 1;
v___x_1177_ = l_Lean_Name_toString(v_name_1174_, v___x_1176_);
v___x_1178_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1177_);
if (v_isShared_1171_ == 0)
{
lean_ctor_set_tag(v___x_1170_, 5);
lean_ctor_set(v___x_1170_, 1, v___x_1178_);
lean_ctor_set(v___x_1170_, 0, v___x_1175_);
v___x_1180_ = v___x_1170_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v___x_1175_);
lean_ctor_set(v_reuseFailAlloc_1186_, 1, v___x_1178_);
v___x_1180_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; uint8_t v_tag_1185_; 
v___x_1181_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppAlt___closed__3));
v___x_1182_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1180_);
lean_ctor_set(v___x_1182_, 1, v___x_1181_);
v___x_1183_ = l_Std_Format_indentD(v___y_1172_);
v___x_1184_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___x_1182_);
lean_ctor_set(v___x_1184_, 1, v___x_1183_);
v_tag_1185_ = 0;
struct lean_results_1 _res = {v___x_1184_, v_tag_1185_};
return _res;
}
}
else
{
lean_del_object(v___x_1170_);
lean_dec_ref(v_info_1167_);
struct lean_results_1 _res = {v___y_1172_, v___y_1173_};
return _res;
}
}
}
case 2:
{
lean_object* v_code_1188_; lean_object* v___y_1189_; uint8_t v___y_1190_; 
v_code_1188_ = lean_ctor_get(v_alt_1142_, 0);
lean_inc_ref(v_code_1188_);
lean_dec_ref_known(v_alt_1142_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1141_, v_code_1188_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
if (v___y_1190_ == 0)
{
lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; uint8_t v_tag_1194_; 
v___x_1191_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppAlt___closed__5));
v___x_1192_ = l_Std_Format_indentD(v___y_1189_);
v___x_1193_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1193_, 0, v___x_1191_);
lean_ctor_set(v___x_1193_, 1, v___x_1192_);
v_tag_1194_ = 0;
struct lean_results_1 _res = {v___x_1193_, v_tag_1194_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1189_, v___y_1190_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppAlt___boxed(lean_object* v_pu_1195_, lean_object* v_alt_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_){
_start:
{
uint8_t v_pu_boxed_1203_; lean_object* v_res_1204_; 
v_pu_boxed_1203_ = lean_unbox(v_pu_1195_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppAlt(v_pu_boxed_1203_, v_alt_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_);
v_res_1204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1204_, 0, _res.v0);
}
lean_dec(v_a_1201_);
lean_dec_ref(v_a_1200_);
lean_dec(v_a_1199_);
lean_dec_ref(v_a_1198_);
lean_dec_ref(v_a_1197_);
return v_res_1204_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppCode(uint8_t v_pu_1262_, lean_object* v_c_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_){
_start:
{
switch(lean_ptr_tag(v_c_1263_))
{
case 0:
{
lean_object* v_decl_1270_; lean_object* v_k_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1287_; 
v_decl_1270_ = lean_ctor_get(v_c_1263_, 0);
v_k_1271_ = lean_ctor_get(v_c_1263_, 1);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_c_1263_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1273_ = v_c_1263_;
v_isShared_1274_ = v_isSharedCheck_1287_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_k_1271_);
lean_inc(v_decl_1270_);
lean_dec(v_c_1263_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1287_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___y_1275_; uint8_t v___y_1276_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppLetDecl(v_pu_1262_, v_decl_1270_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1275_ = _res.v0;
v___y_1276_ = _res.v1;
}
if (v___y_1276_ == 0)
{
lean_object* v___y_1277_; uint8_t v___y_1278_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1271_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
if (v___y_1278_ == 0)
{
lean_object* v___x_1279_; lean_object* v___x_1281_; 
v___x_1279_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
if (v_isShared_1274_ == 0)
{
lean_ctor_set_tag(v___x_1273_, 5);
lean_ctor_set(v___x_1273_, 1, v___x_1279_);
lean_ctor_set(v___x_1273_, 0, v___y_1275_);
v___x_1281_ = v___x_1273_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v___y_1275_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v___x_1279_);
v___x_1281_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; uint8_t v_tag_1285_; 
v___x_1282_ = lean_box(1);
v___x_1283_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1281_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
v___x_1284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
lean_ctor_set(v___x_1284_, 1, v___y_1277_);
v_tag_1285_ = 0;
struct lean_results_1 _res = {v___x_1284_, v_tag_1285_};
return _res;
}
}
else
{
lean_dec(v___y_1275_);
lean_del_object(v___x_1273_);
struct lean_results_1 _res = {v___y_1277_, v___y_1278_};
return _res;
}
}
else
{
lean_del_object(v___x_1273_);
lean_dec_ref(v_k_1271_);
struct lean_results_1 _res = {v___y_1275_, v___y_1276_};
return _res;
}
}
}
case 1:
{
lean_object* v_decl_1288_; lean_object* v_k_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1307_; 
v_decl_1288_ = lean_ctor_get(v_c_1263_, 0);
v_k_1289_ = lean_ctor_get(v_c_1263_, 1);
v_isSharedCheck_1307_ = !lean_is_exclusive(v_c_1263_);
if (v_isSharedCheck_1307_ == 0)
{
v___x_1291_ = v_c_1263_;
v_isShared_1292_ = v_isSharedCheck_1307_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_k_1289_);
lean_inc(v_decl_1288_);
lean_dec(v_c_1263_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1307_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v___y_1293_; uint8_t v___y_1294_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFunDecl(v_pu_1262_, v_decl_1288_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1293_ = _res.v0;
v___y_1294_ = _res.v1;
}
if (v___y_1294_ == 0)
{
lean_object* v___y_1295_; uint8_t v___y_1296_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1289_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1295_ = _res.v0;
v___y_1296_ = _res.v1;
}
if (v___y_1296_ == 0)
{
lean_object* v___x_1297_; lean_object* v___x_1299_; 
v___x_1297_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__3));
if (v_isShared_1292_ == 0)
{
lean_ctor_set_tag(v___x_1291_, 5);
lean_ctor_set(v___x_1291_, 1, v___y_1293_);
lean_ctor_set(v___x_1291_, 0, v___x_1297_);
v___x_1299_ = v___x_1291_;
goto v_reusejp_1298_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1297_);
lean_ctor_set(v_reuseFailAlloc_1306_, 1, v___y_1293_);
v___x_1299_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1298_;
}
v_reusejp_1298_:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v_tag_1305_; 
v___x_1300_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1301_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1299_);
lean_ctor_set(v___x_1301_, 1, v___x_1300_);
v___x_1302_ = lean_box(1);
v___x_1303_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1301_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
v___x_1304_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1303_);
lean_ctor_set(v___x_1304_, 1, v___y_1295_);
v_tag_1305_ = 0;
struct lean_results_1 _res = {v___x_1304_, v_tag_1305_};
return _res;
}
}
else
{
lean_dec(v___y_1293_);
lean_del_object(v___x_1291_);
struct lean_results_1 _res = {v___y_1295_, v___y_1296_};
return _res;
}
}
else
{
lean_del_object(v___x_1291_);
lean_dec_ref(v_k_1289_);
struct lean_results_1 _res = {v___y_1293_, v___y_1294_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_1308_; lean_object* v_k_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1327_; 
v_decl_1308_ = lean_ctor_get(v_c_1263_, 0);
v_k_1309_ = lean_ctor_get(v_c_1263_, 1);
v_isSharedCheck_1327_ = !lean_is_exclusive(v_c_1263_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1311_ = v_c_1263_;
v_isShared_1312_ = v_isSharedCheck_1327_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_k_1309_);
lean_inc(v_decl_1308_);
lean_dec(v_c_1263_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1327_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
lean_object* v___y_1313_; uint8_t v___y_1314_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFunDecl(v_pu_1262_, v_decl_1308_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1313_ = _res.v0;
v___y_1314_ = _res.v1;
}
if (v___y_1314_ == 0)
{
lean_object* v___y_1315_; uint8_t v___y_1316_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1309_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1315_ = _res.v0;
v___y_1316_ = _res.v1;
}
if (v___y_1316_ == 0)
{
lean_object* v___x_1317_; lean_object* v___x_1319_; 
v___x_1317_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__5));
if (v_isShared_1312_ == 0)
{
lean_ctor_set_tag(v___x_1311_, 5);
lean_ctor_set(v___x_1311_, 1, v___y_1313_);
lean_ctor_set(v___x_1311_, 0, v___x_1317_);
v___x_1319_ = v___x_1311_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v___x_1317_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v___y_1313_);
v___x_1319_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; uint8_t v_tag_1325_; 
v___x_1320_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1321_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1319_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
v___x_1322_ = lean_box(1);
v___x_1323_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1323_, 0, v___x_1321_);
lean_ctor_set(v___x_1323_, 1, v___x_1322_);
v___x_1324_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1324_, 0, v___x_1323_);
lean_ctor_set(v___x_1324_, 1, v___y_1315_);
v_tag_1325_ = 0;
struct lean_results_1 _res = {v___x_1324_, v_tag_1325_};
return _res;
}
}
else
{
lean_dec(v___y_1313_);
lean_del_object(v___x_1311_);
struct lean_results_1 _res = {v___y_1315_, v___y_1316_};
return _res;
}
}
else
{
lean_del_object(v___x_1311_);
lean_dec_ref(v_k_1309_);
struct lean_results_1 _res = {v___y_1313_, v___y_1314_};
return _res;
}
}
}
case 3:
{
lean_object* v_fvarId_1328_; lean_object* v_args_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1343_; 
v_fvarId_1328_ = lean_ctor_get(v_c_1263_, 0);
v_args_1329_ = lean_ctor_get(v_c_1263_, 1);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_c_1263_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1331_ = v_c_1263_;
v_isShared_1332_ = v_isSharedCheck_1343_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_args_1329_);
lean_inc(v_fvarId_1328_);
lean_dec(v_c_1263_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1343_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___y_1333_; uint8_t v___y_1334_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1328_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1333_ = _res.v0;
v___y_1334_ = _res.v1;
}
if (v___y_1334_ == 0)
{
lean_object* v___y_1335_; uint8_t v___y_1336_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_1262_, v_args_1329_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1335_ = _res.v0;
v___y_1336_ = _res.v1;
}
lean_dec_ref(v_args_1329_);
if (v___y_1336_ == 0)
{
lean_object* v___x_1337_; lean_object* v___x_1339_; 
v___x_1337_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__7));
if (v_isShared_1332_ == 0)
{
lean_ctor_set_tag(v___x_1331_, 5);
lean_ctor_set(v___x_1331_, 1, v___y_1333_);
lean_ctor_set(v___x_1331_, 0, v___x_1337_);
v___x_1339_ = v___x_1331_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1337_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v___y_1333_);
v___x_1339_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
lean_object* v___x_1340_; uint8_t v_tag_1341_; 
v___x_1340_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1339_);
lean_ctor_set(v___x_1340_, 1, v___y_1335_);
v_tag_1341_ = 0;
struct lean_results_1 _res = {v___x_1340_, v_tag_1341_};
return _res;
}
}
else
{
lean_dec(v___y_1333_);
lean_del_object(v___x_1331_);
struct lean_results_1 _res = {v___y_1335_, v___y_1336_};
return _res;
}
}
else
{
lean_del_object(v___x_1331_);
lean_dec_ref(v_args_1329_);
struct lean_results_1 _res = {v___y_1333_, v___y_1334_};
return _res;
}
}
}
case 4:
{
lean_object* v_cases_1344_; lean_object* v_resultType_1345_; lean_object* v_discr_1346_; lean_object* v_alts_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
v_cases_1344_ = lean_ctor_get(v_c_1263_, 0);
lean_inc_ref(v_cases_1344_);
lean_dec_ref_known(v_c_1263_, 1);
v_resultType_1345_ = lean_ctor_get(v_cases_1344_, 1);
lean_inc_ref(v_resultType_1345_);
v_discr_1346_ = lean_ctor_get(v_cases_1344_, 2);
lean_inc(v_discr_1346_);
v_alts_1347_ = lean_ctor_get(v_cases_1344_, 3);
lean_inc_ref(v_alts_1347_);
lean_dec_ref(v_cases_1344_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_discr_1346_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
lean_object* v___y_1350_; uint8_t v___y_1351_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_resultType_1345_, v_a_1264_, v_a_1267_, v_a_1268_);
v___y_1350_ = _res.v0;
v___y_1351_ = _res.v1;
}
if (v___y_1351_ == 0)
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___y_1355_; uint8_t v___y_1356_; 
v___x_1352_ = lean_box(1);
v___x_1353_ = lean_box(v_pu_1262_);
v___x_1354_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_PP_ppAlt___boxed), 8, 1);
lean_closure_set(v___x_1354_, 0, v___x_1353_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_prefixJoin___redArg(v___x_1352_, v_alts_1347_, v___x_1354_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
lean_dec_ref(v_alts_1347_);
if (v___y_1356_ == 0)
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; uint8_t v_tag_1363_; 
v___x_1357_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__9));
v___x_1358_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1357_);
lean_ctor_set(v___x_1358_, 1, v___y_1348_);
v___x_1359_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__1));
v___x_1360_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1358_);
lean_ctor_set(v___x_1360_, 1, v___x_1359_);
v___x_1361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1360_);
lean_ctor_set(v___x_1361_, 1, v___y_1350_);
v___x_1362_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1362_, 0, v___x_1361_);
lean_ctor_set(v___x_1362_, 1, v___y_1355_);
v_tag_1363_ = 0;
struct lean_results_1 _res = {v___x_1362_, v_tag_1363_};
return _res;
}
else
{
lean_dec(v___y_1350_);
lean_dec(v___y_1348_);
struct lean_results_1 _res = {v___y_1355_, v___y_1356_};
return _res;
}
}
else
{
lean_dec(v___y_1348_);
lean_dec_ref(v_alts_1347_);
struct lean_results_1 _res = {v___y_1350_, v___y_1351_};
return _res;
}
}
else
{
lean_dec_ref(v_alts_1347_);
lean_dec_ref(v_resultType_1345_);
struct lean_results_1 _res = {v___y_1348_, v___y_1349_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_1364_; lean_object* v___y_1365_; uint8_t v___y_1366_; 
v_fvarId_1364_ = lean_ctor_get(v_c_1263_, 0);
lean_inc(v_fvarId_1364_);
lean_dec_ref_known(v_c_1263_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1364_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
lean_object* v___x_1367_; lean_object* v___x_1368_; uint8_t v_tag_1369_; 
v___x_1367_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__11));
v___x_1368_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1368_, 0, v___x_1367_);
lean_ctor_set(v___x_1368_, 1, v___y_1365_);
v_tag_1369_ = 0;
struct lean_results_1 _res = {v___x_1368_, v_tag_1369_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1365_, v___y_1366_};
return _res;
}
}
case 6:
{
lean_object* v_type_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; uint8_t v___x_1373_; 
v_type_1370_ = lean_ctor_get(v_c_1263_, 0);
lean_inc_ref(v_type_1370_);
lean_dec_ref_known(v_c_1263_, 1);
v___x_1371_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1267_);
v___x_1372_ = l_Lean_pp_all;
v___x_1373_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0(v___x_1371_, v___x_1372_);
lean_dec_ref(v___x_1371_);
if (v___x_1373_ == 0)
{
lean_object* v___x_1374_; uint8_t v_tag_1375_; 
lean_dec_ref(v_type_1370_);
v___x_1374_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__13));
v_tag_1375_ = 0;
struct lean_results_1 _res = {v___x_1374_, v_tag_1375_};
return _res;
}
else
{
lean_object* v___y_1376_; uint8_t v___y_1377_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_type_1370_, v_a_1264_, v_a_1267_, v_a_1268_);
v___y_1376_ = _res.v0;
v___y_1377_ = _res.v1;
}
if (v___y_1377_ == 0)
{
lean_object* v___x_1378_; lean_object* v___x_1379_; uint8_t v_tag_1380_; 
v___x_1378_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__15));
v___x_1379_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1378_);
lean_ctor_set(v___x_1379_, 1, v___y_1376_);
v_tag_1380_ = 0;
struct lean_results_1 _res = {v___x_1379_, v_tag_1380_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1376_, v___y_1377_};
return _res;
}
}
}
case 7:
{
lean_object* v_fvarId_1381_; lean_object* v_i_1382_; lean_object* v_y_1383_; lean_object* v_k_1384_; lean_object* v___y_1385_; uint8_t v___y_1386_; 
v_fvarId_1381_ = lean_ctor_get(v_c_1263_, 0);
lean_inc(v_fvarId_1381_);
v_i_1382_ = lean_ctor_get(v_c_1263_, 1);
lean_inc(v_i_1382_);
v_y_1383_ = lean_ctor_get(v_c_1263_, 2);
lean_inc(v_y_1383_);
v_k_1384_ = lean_ctor_get(v_c_1263_, 3);
lean_inc_ref(v_k_1384_);
lean_dec_ref_known(v_c_1263_, 4);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1381_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1385_ = _res.v0;
v___y_1386_ = _res.v1;
}
if (v___y_1386_ == 0)
{
lean_object* v___y_1387_; uint8_t v___y_1388_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArg___redArg(v_y_1383_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1387_ = _res.v0;
v___y_1388_ = _res.v1;
}
if (v___y_1388_ == 0)
{
lean_object* v___y_1389_; uint8_t v___y_1390_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1384_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1389_ = _res.v0;
v___y_1390_ = _res.v1;
}
if (v___y_1390_ == 0)
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; uint8_t v_tag_1406_; 
v___x_1391_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__17));
v___x_1392_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1391_);
lean_ctor_set(v___x_1392_, 1, v___y_1385_);
v___x_1393_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__19));
v___x_1394_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1394_, 0, v___x_1392_);
lean_ctor_set(v___x_1394_, 1, v___x_1393_);
v___x_1395_ = l_Nat_reprFast(v_i_1382_);
lean_dec(v_i_1382_);
v___x_1396_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1395_);
v___x_1397_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1397_, 0, v___x_1394_);
lean_ctor_set(v___x_1397_, 1, v___x_1396_);
v___x_1398_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__21));
v___x_1399_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1397_);
lean_ctor_set(v___x_1399_, 1, v___x_1398_);
v___x_1400_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
lean_ctor_set(v___x_1400_, 1, v___y_1387_);
v___x_1401_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1402_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1400_);
lean_ctor_set(v___x_1402_, 1, v___x_1401_);
v___x_1403_ = lean_box(1);
v___x_1404_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1402_);
lean_ctor_set(v___x_1404_, 1, v___x_1403_);
v___x_1405_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
lean_ctor_set(v___x_1405_, 1, v___y_1389_);
v_tag_1406_ = 0;
struct lean_results_1 _res = {v___x_1405_, v_tag_1406_};
return _res;
}
else
{
lean_dec(v___y_1387_);
lean_dec(v___y_1385_);
lean_dec(v_i_1382_);
struct lean_results_1 _res = {v___y_1389_, v___y_1390_};
return _res;
}
}
else
{
lean_dec(v___y_1385_);
lean_dec_ref(v_k_1384_);
lean_dec(v_i_1382_);
struct lean_results_1 _res = {v___y_1387_, v___y_1388_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1384_);
lean_dec(v_y_1383_);
lean_dec(v_i_1382_);
struct lean_results_1 _res = {v___y_1385_, v___y_1386_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_1407_; lean_object* v_i_1408_; lean_object* v_y_1409_; lean_object* v_k_1410_; lean_object* v___y_1411_; uint8_t v___y_1412_; 
v_fvarId_1407_ = lean_ctor_get(v_c_1263_, 0);
lean_inc(v_fvarId_1407_);
v_i_1408_ = lean_ctor_get(v_c_1263_, 1);
lean_inc(v_i_1408_);
v_y_1409_ = lean_ctor_get(v_c_1263_, 2);
lean_inc(v_y_1409_);
v_k_1410_ = lean_ctor_get(v_c_1263_, 3);
lean_inc_ref(v_k_1410_);
lean_dec_ref_known(v_c_1263_, 4);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1407_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1411_ = _res.v0;
v___y_1412_ = _res.v1;
}
if (v___y_1412_ == 0)
{
lean_object* v___y_1413_; uint8_t v___y_1414_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_y_1409_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1413_ = _res.v0;
v___y_1414_ = _res.v1;
}
if (v___y_1414_ == 0)
{
lean_object* v___y_1415_; uint8_t v___y_1416_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1410_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
if (v___y_1416_ == 0)
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; uint8_t v_tag_1432_; 
v___x_1417_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__23));
v___x_1418_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1418_, 0, v___x_1417_);
lean_ctor_set(v___x_1418_, 1, v___y_1411_);
v___x_1419_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__1));
v___x_1420_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1418_);
lean_ctor_set(v___x_1420_, 1, v___x_1419_);
v___x_1421_ = l_Nat_reprFast(v_i_1408_);
lean_dec(v_i_1408_);
v___x_1422_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1421_);
v___x_1423_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1420_);
lean_ctor_set(v___x_1423_, 1, v___x_1422_);
v___x_1424_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__21));
v___x_1425_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1423_);
lean_ctor_set(v___x_1425_, 1, v___x_1424_);
v___x_1426_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1425_);
lean_ctor_set(v___x_1426_, 1, v___y_1413_);
v___x_1427_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1428_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1428_, 0, v___x_1426_);
lean_ctor_set(v___x_1428_, 1, v___x_1427_);
v___x_1429_ = lean_box(1);
v___x_1430_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1428_);
lean_ctor_set(v___x_1430_, 1, v___x_1429_);
v___x_1431_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1430_);
lean_ctor_set(v___x_1431_, 1, v___y_1415_);
v_tag_1432_ = 0;
struct lean_results_1 _res = {v___x_1431_, v_tag_1432_};
return _res;
}
else
{
lean_dec(v___y_1413_);
lean_dec(v___y_1411_);
lean_dec(v_i_1408_);
struct lean_results_1 _res = {v___y_1415_, v___y_1416_};
return _res;
}
}
else
{
lean_dec(v___y_1411_);
lean_dec_ref(v_k_1410_);
lean_dec(v_i_1408_);
struct lean_results_1 _res = {v___y_1413_, v___y_1414_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1410_);
lean_dec(v_y_1409_);
lean_dec(v_i_1408_);
struct lean_results_1 _res = {v___y_1411_, v___y_1412_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_1433_; lean_object* v_i_1434_; lean_object* v_offset_1435_; lean_object* v_y_1436_; lean_object* v_ty_1437_; lean_object* v_k_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; uint8_t v___x_1441_; 
v_fvarId_1433_ = lean_ctor_get(v_c_1263_, 0);
lean_inc(v_fvarId_1433_);
v_i_1434_ = lean_ctor_get(v_c_1263_, 1);
lean_inc(v_i_1434_);
v_offset_1435_ = lean_ctor_get(v_c_1263_, 2);
lean_inc(v_offset_1435_);
v_y_1436_ = lean_ctor_get(v_c_1263_, 3);
lean_inc(v_y_1436_);
v_ty_1437_ = lean_ctor_get(v_c_1263_, 4);
lean_inc_ref(v_ty_1437_);
v_k_1438_ = lean_ctor_get(v_c_1263_, 5);
lean_inc_ref(v_k_1438_);
lean_dec_ref_known(v_c_1263_, 6);
v___x_1439_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_1267_);
v___x_1440_ = l_Lean_pp_letVarTypes;
v___x_1441_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_ppArg_spec__0(v___x_1439_, v___x_1440_);
lean_dec_ref(v___x_1439_);
if (v___x_1441_ == 0)
{
lean_object* v___y_1442_; uint8_t v___y_1443_; 
lean_dec_ref(v_ty_1437_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1433_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1442_ = _res.v0;
v___y_1443_ = _res.v1;
}
if (v___y_1443_ == 0)
{
lean_object* v___y_1444_; uint8_t v___y_1445_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_y_1436_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1444_ = _res.v0;
v___y_1445_ = _res.v1;
}
if (v___y_1445_ == 0)
{
lean_object* v___y_1446_; uint8_t v___y_1447_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1438_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1446_ = _res.v0;
v___y_1447_ = _res.v1;
}
if (v___y_1447_ == 0)
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v_tag_1468_; 
v___x_1448_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__25));
v___x_1449_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1449_, 0, v___x_1448_);
lean_ctor_set(v___x_1449_, 1, v___y_1442_);
v___x_1450_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__1));
v___x_1451_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1449_);
lean_ctor_set(v___x_1451_, 1, v___x_1450_);
v___x_1452_ = l_Nat_reprFast(v_i_1434_);
lean_dec(v_i_1434_);
v___x_1453_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1452_);
v___x_1454_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1454_, 0, v___x_1451_);
lean_ctor_set(v___x_1454_, 1, v___x_1453_);
v___x_1455_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__11));
v___x_1456_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1454_);
lean_ctor_set(v___x_1456_, 1, v___x_1455_);
v___x_1457_ = l_Nat_reprFast(v_offset_1435_);
lean_dec(v_offset_1435_);
v___x_1458_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
v___x_1459_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1459_, 0, v___x_1456_);
lean_ctor_set(v___x_1459_, 1, v___x_1458_);
v___x_1460_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__21));
v___x_1461_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1459_);
lean_ctor_set(v___x_1461_, 1, v___x_1460_);
v___x_1462_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1461_);
lean_ctor_set(v___x_1462_, 1, v___y_1444_);
v___x_1463_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1464_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1462_);
lean_ctor_set(v___x_1464_, 1, v___x_1463_);
v___x_1465_ = lean_box(1);
v___x_1466_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1464_);
lean_ctor_set(v___x_1466_, 1, v___x_1465_);
v___x_1467_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set(v___x_1467_, 1, v___y_1446_);
v_tag_1468_ = 0;
struct lean_results_1 _res = {v___x_1467_, v_tag_1468_};
return _res;
}
else
{
lean_dec(v___y_1444_);
lean_dec(v___y_1442_);
lean_dec(v_offset_1435_);
lean_dec(v_i_1434_);
struct lean_results_1 _res = {v___y_1446_, v___y_1447_};
return _res;
}
}
else
{
lean_dec(v___y_1442_);
lean_dec_ref(v_k_1438_);
lean_dec(v_offset_1435_);
lean_dec(v_i_1434_);
struct lean_results_1 _res = {v___y_1444_, v___y_1445_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1438_);
lean_dec(v_y_1436_);
lean_dec(v_offset_1435_);
lean_dec(v_i_1434_);
struct lean_results_1 _res = {v___y_1442_, v___y_1443_};
return _res;
}
}
else
{
lean_object* v___y_1469_; uint8_t v___y_1470_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1433_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v___y_1470_ == 0)
{
lean_object* v___y_1471_; uint8_t v___y_1472_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v_ty_1437_, v_a_1264_, v_a_1267_, v_a_1268_);
v___y_1471_ = _res.v0;
v___y_1472_ = _res.v1;
}
if (v___y_1472_ == 0)
{
lean_object* v___y_1473_; uint8_t v___y_1474_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_y_1436_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1473_ = _res.v0;
v___y_1474_ = _res.v1;
}
if (v___y_1474_ == 0)
{
lean_object* v___y_1475_; uint8_t v___y_1476_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1438_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
if (v___y_1476_ == 0)
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; uint8_t v_tag_1500_; 
v___x_1477_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__25));
v___x_1478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
lean_ctor_set(v___x_1478_, 1, v___y_1469_);
v___x_1479_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__1));
v___x_1480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1478_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
v___x_1481_ = l_Nat_reprFast(v_i_1434_);
lean_dec(v_i_1434_);
v___x_1482_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
v___x_1483_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1480_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v___x_1484_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__11));
v___x_1485_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1483_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
v___x_1486_ = l_Nat_reprFast(v_offset_1435_);
lean_dec(v_offset_1435_);
v___x_1487_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1486_);
v___x_1488_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1488_, 0, v___x_1485_);
lean_ctor_set(v___x_1488_, 1, v___x_1487_);
v___x_1489_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__27));
v___x_1490_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1490_, 0, v___x_1488_);
lean_ctor_set(v___x_1490_, 1, v___x_1489_);
v___x_1491_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1490_);
lean_ctor_set(v___x_1491_, 1, v___y_1471_);
v___x_1492_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__3));
v___x_1493_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1493_, 0, v___x_1491_);
lean_ctor_set(v___x_1493_, 1, v___x_1492_);
v___x_1494_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1493_);
lean_ctor_set(v___x_1494_, 1, v___y_1473_);
v___x_1495_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1496_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1494_);
lean_ctor_set(v___x_1496_, 1, v___x_1495_);
v___x_1497_ = lean_box(1);
v___x_1498_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1498_, 0, v___x_1496_);
lean_ctor_set(v___x_1498_, 1, v___x_1497_);
v___x_1499_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1498_);
lean_ctor_set(v___x_1499_, 1, v___y_1475_);
v_tag_1500_ = 0;
struct lean_results_1 _res = {v___x_1499_, v_tag_1500_};
return _res;
}
else
{
lean_dec(v___y_1473_);
lean_dec(v___y_1471_);
lean_dec(v___y_1469_);
lean_dec(v_offset_1435_);
lean_dec(v_i_1434_);
struct lean_results_1 _res = {v___y_1475_, v___y_1476_};
return _res;
}
}
else
{
lean_dec(v___y_1471_);
lean_dec(v___y_1469_);
lean_dec_ref(v_k_1438_);
lean_dec(v_offset_1435_);
lean_dec(v_i_1434_);
struct lean_results_1 _res = {v___y_1473_, v___y_1474_};
return _res;
}
}
else
{
lean_dec(v___y_1469_);
lean_dec_ref(v_k_1438_);
lean_dec(v_y_1436_);
lean_dec(v_offset_1435_);
lean_dec(v_i_1434_);
struct lean_results_1 _res = {v___y_1471_, v___y_1472_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1438_);
lean_dec_ref(v_ty_1437_);
lean_dec(v_y_1436_);
lean_dec(v_offset_1435_);
lean_dec(v_i_1434_);
struct lean_results_1 _res = {v___y_1469_, v___y_1470_};
return _res;
}
}
}
case 10:
{
lean_object* v_fvarId_1501_; lean_object* v_cidx_1502_; lean_object* v_k_1503_; lean_object* v___y_1504_; uint8_t v___y_1505_; 
v_fvarId_1501_ = lean_ctor_get(v_c_1263_, 0);
lean_inc(v_fvarId_1501_);
v_cidx_1502_ = lean_ctor_get(v_c_1263_, 1);
lean_inc(v_cidx_1502_);
v_k_1503_ = lean_ctor_get(v_c_1263_, 2);
lean_inc_ref(v_k_1503_);
lean_dec_ref_known(v_c_1263_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1501_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
if (v___y_1505_ == 0)
{
lean_object* v___y_1506_; uint8_t v___y_1507_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1503_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1506_ = _res.v0;
v___y_1507_ = _res.v1;
}
if (v___y_1507_ == 0)
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; uint8_t v_tag_1520_; 
v___x_1508_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__29));
v___x_1509_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1509_, 0, v___x_1508_);
lean_ctor_set(v___x_1509_, 1, v___y_1504_);
v___x_1510_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__3));
v___x_1511_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1509_);
lean_ctor_set(v___x_1511_, 1, v___x_1510_);
v___x_1512_ = l_Nat_reprFast(v_cidx_1502_);
lean_dec(v_cidx_1502_);
v___x_1513_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1513_, 0, v___x_1512_);
v___x_1514_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1511_);
lean_ctor_set(v___x_1514_, 1, v___x_1513_);
v___x_1515_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1516_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1514_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
v___x_1517_ = lean_box(1);
v___x_1518_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1516_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
v___x_1519_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1518_);
lean_ctor_set(v___x_1519_, 1, v___y_1506_);
v_tag_1520_ = 0;
struct lean_results_1 _res = {v___x_1519_, v_tag_1520_};
return _res;
}
else
{
lean_dec(v___y_1504_);
lean_dec(v_cidx_1502_);
struct lean_results_1 _res = {v___y_1506_, v___y_1507_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1503_);
lean_dec(v_cidx_1502_);
struct lean_results_1 _res = {v___y_1504_, v___y_1505_};
return _res;
}
}
case 11:
{
lean_object* v_fvarId_1521_; lean_object* v_n_1522_; uint8_t v_check_1523_; uint8_t v_persistent_1524_; lean_object* v_k_1525_; lean_object* v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1570_; 
v_fvarId_1521_ = lean_ctor_get(v_c_1263_, 0);
lean_inc(v_fvarId_1521_);
v_n_1522_ = lean_ctor_get(v_c_1263_, 1);
lean_inc(v_n_1522_);
v_check_1523_ = lean_ctor_get_uint8(v_c_1263_, sizeof(void*)*3);
v_persistent_1524_ = lean_ctor_get_uint8(v_c_1263_, sizeof(void*)*3 + 1);
v_k_1525_ = lean_ctor_get(v_c_1263_, 2);
lean_inc_ref(v_k_1525_);
lean_dec_ref_known(v_c_1263_, 3);
if (v_persistent_1524_ == 0)
{
lean_object* v___x_1573_; 
v___x_1573_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__20));
v___y_1570_ = v___x_1573_;
goto v___jp_1569_;
}
else
{
lean_object* v___x_1574_; 
v___x_1574_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__35));
v___y_1570_ = v___x_1574_;
goto v___jp_1569_;
}
v___jp_1526_:
{
lean_object* v_ann_1529_; lean_object* v___x_1530_; uint8_t v___x_1531_; 
lean_inc_ref(v___y_1527_);
v_ann_1529_ = lean_string_append(v___y_1527_, v___y_1528_);
v___x_1530_ = lean_unsigned_to_nat(1u);
v___x_1531_ = lean_nat_dec_eq(v_n_1522_, v___x_1530_);
if (v___x_1531_ == 0)
{
lean_object* v___y_1532_; uint8_t v___y_1533_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1521_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
if (v___y_1533_ == 0)
{
lean_object* v___y_1534_; uint8_t v___y_1535_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1525_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; uint8_t v_tag_1552_; 
v___x_1536_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__31));
v___x_1537_ = l_Nat_reprFast(v_n_1522_);
lean_dec(v_n_1522_);
v___x_1538_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
v___x_1539_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1536_);
lean_ctor_set(v___x_1539_, 1, v___x_1538_);
v___x_1540_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__3));
v___x_1541_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1541_, 0, v___x_1539_);
lean_ctor_set(v___x_1541_, 1, v___x_1540_);
v___x_1542_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1542_, 0, v_ann_1529_);
v___x_1543_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1541_);
lean_ctor_set(v___x_1543_, 1, v___x_1542_);
v___x_1544_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1));
v___x_1545_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1543_);
lean_ctor_set(v___x_1545_, 1, v___x_1544_);
v___x_1546_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1545_);
lean_ctor_set(v___x_1546_, 1, v___y_1532_);
v___x_1547_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1548_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1546_);
lean_ctor_set(v___x_1548_, 1, v___x_1547_);
v___x_1549_ = lean_box(1);
v___x_1550_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1548_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
v___x_1551_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1550_);
lean_ctor_set(v___x_1551_, 1, v___y_1534_);
v_tag_1552_ = 0;
struct lean_results_1 _res = {v___x_1551_, v_tag_1552_};
return _res;
}
else
{
lean_dec(v___y_1532_);
lean_dec_ref(v_ann_1529_);
lean_dec(v_n_1522_);
struct lean_results_1 _res = {v___y_1534_, v___y_1535_};
return _res;
}
}
else
{
lean_dec_ref(v_ann_1529_);
lean_dec_ref(v_k_1525_);
lean_dec(v_n_1522_);
struct lean_results_1 _res = {v___y_1532_, v___y_1533_};
return _res;
}
}
else
{
lean_object* v___y_1553_; uint8_t v___y_1554_; 
lean_dec(v_n_1522_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1521_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1553_ = _res.v0;
v___y_1554_ = _res.v1;
}
if (v___y_1554_ == 0)
{
lean_object* v___y_1555_; uint8_t v___y_1556_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1525_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1555_ = _res.v0;
v___y_1556_ = _res.v1;
}
if (v___y_1556_ == 0)
{
lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; uint8_t v_tag_1568_; 
v___x_1557_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__33));
v___x_1558_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1558_, 0, v_ann_1529_);
v___x_1559_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1557_);
lean_ctor_set(v___x_1559_, 1, v___x_1558_);
v___x_1560_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1));
v___x_1561_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1561_, 0, v___x_1559_);
lean_ctor_set(v___x_1561_, 1, v___x_1560_);
v___x_1562_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1561_);
lean_ctor_set(v___x_1562_, 1, v___y_1553_);
v___x_1563_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1564_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1562_);
lean_ctor_set(v___x_1564_, 1, v___x_1563_);
v___x_1565_ = lean_box(1);
v___x_1566_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1566_, 0, v___x_1564_);
lean_ctor_set(v___x_1566_, 1, v___x_1565_);
v___x_1567_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1566_);
lean_ctor_set(v___x_1567_, 1, v___y_1555_);
v_tag_1568_ = 0;
struct lean_results_1 _res = {v___x_1567_, v_tag_1568_};
return _res;
}
else
{
lean_dec(v___y_1553_);
lean_dec_ref(v_ann_1529_);
struct lean_results_1 _res = {v___y_1555_, v___y_1556_};
return _res;
}
}
else
{
lean_dec_ref(v_ann_1529_);
lean_dec_ref(v_k_1525_);
struct lean_results_1 _res = {v___y_1553_, v___y_1554_};
return _res;
}
}
}
v___jp_1569_:
{
if (v_check_1523_ == 0)
{
lean_object* v___x_1571_; 
v___x_1571_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__34));
v___y_1527_ = v___y_1570_;
v___y_1528_ = v___x_1571_;
goto v___jp_1526_;
}
else
{
lean_object* v___x_1572_; 
v___x_1572_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__20));
v___y_1527_ = v___y_1570_;
v___y_1528_ = v___x_1572_;
goto v___jp_1526_;
}
}
}
case 12:
{
lean_object* v_fvarId_1575_; lean_object* v_n_1576_; uint8_t v_check_1577_; uint8_t v_persistent_1578_; lean_object* v_objs_x3f_1579_; lean_object* v_k_1580_; lean_object* v_ann_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___y_1587_; lean_object* v_ann_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v_ann_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; 
v_fvarId_1575_ = lean_ctor_get(v_c_1263_, 0);
lean_inc(v_fvarId_1575_);
v_n_1576_ = lean_ctor_get(v_c_1263_, 1);
lean_inc(v_n_1576_);
v_check_1577_ = lean_ctor_get_uint8(v_c_1263_, sizeof(void*)*4);
v_persistent_1578_ = lean_ctor_get_uint8(v_c_1263_, sizeof(void*)*4 + 1);
v_objs_x3f_1579_ = lean_ctor_get(v_c_1263_, 2);
lean_inc(v_objs_x3f_1579_);
v_k_1580_ = lean_ctor_get(v_c_1263_, 3);
lean_inc_ref(v_k_1580_);
lean_dec_ref_known(v_c_1263_, 4);
if (v_persistent_1578_ == 0)
{
lean_object* v_ann_1650_; 
v_ann_1650_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetValue___closed__20));
v_ann_1642_ = v_ann_1650_;
v___y_1643_ = v_a_1264_;
v___y_1644_ = v_a_1265_;
v___y_1645_ = v_a_1266_;
v___y_1646_ = v_a_1267_;
v___y_1647_ = v_a_1268_;
goto v___jp_1641_;
}
else
{
lean_object* v_ann_1651_; 
v_ann_1651_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__35));
v_ann_1642_ = v_ann_1651_;
v___y_1643_ = v_a_1264_;
v___y_1644_ = v_a_1265_;
v___y_1645_ = v_a_1266_;
v___y_1646_ = v_a_1267_;
v___y_1647_ = v_a_1268_;
goto v___jp_1641_;
}
v___jp_1581_:
{
lean_object* v___x_1588_; uint8_t v___x_1589_; 
v___x_1588_ = lean_unsigned_to_nat(1u);
v___x_1589_ = lean_nat_dec_eq(v_n_1576_, v___x_1588_);
if (v___x_1589_ == 0)
{
lean_object* v___y_1590_; uint8_t v___y_1591_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1575_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_);
v___y_1590_ = _res.v0;
v___y_1591_ = _res.v1;
}
if (v___y_1591_ == 0)
{
lean_object* v___y_1592_; uint8_t v___y_1593_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1580_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_);
v___y_1592_ = _res.v0;
v___y_1593_ = _res.v1;
}
if (v___y_1593_ == 0)
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; uint8_t v_tag_1610_; 
v___x_1594_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__37));
v___x_1595_ = l_Nat_reprFast(v_n_1576_);
lean_dec(v_n_1576_);
v___x_1596_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1595_);
v___x_1597_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1594_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__3));
v___x_1599_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1599_, 0, v___x_1597_);
lean_ctor_set(v___x_1599_, 1, v___x_1598_);
v___x_1600_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1600_, 0, v_ann_1582_);
v___x_1601_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1601_, 0, v___x_1599_);
lean_ctor_set(v___x_1601_, 1, v___x_1600_);
v___x_1602_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1));
v___x_1603_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1601_);
lean_ctor_set(v___x_1603_, 1, v___x_1602_);
v___x_1604_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1604_, 0, v___x_1603_);
lean_ctor_set(v___x_1604_, 1, v___y_1590_);
v___x_1605_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1606_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1604_);
lean_ctor_set(v___x_1606_, 1, v___x_1605_);
v___x_1607_ = lean_box(1);
v___x_1608_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1606_);
lean_ctor_set(v___x_1608_, 1, v___x_1607_);
v___x_1609_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1608_);
lean_ctor_set(v___x_1609_, 1, v___y_1592_);
v_tag_1610_ = 0;
struct lean_results_1 _res = {v___x_1609_, v_tag_1610_};
return _res;
}
else
{
lean_dec(v___y_1590_);
lean_dec_ref(v_ann_1582_);
lean_dec(v_n_1576_);
struct lean_results_1 _res = {v___y_1592_, v___y_1593_};
return _res;
}
}
else
{
lean_dec_ref(v_ann_1582_);
lean_dec_ref(v_k_1580_);
lean_dec(v_n_1576_);
struct lean_results_1 _res = {v___y_1590_, v___y_1591_};
return _res;
}
}
else
{
lean_object* v___y_1611_; uint8_t v___y_1612_; 
lean_dec(v_n_1576_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1575_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_);
v___y_1611_ = _res.v0;
v___y_1612_ = _res.v1;
}
if (v___y_1612_ == 0)
{
lean_object* v___y_1613_; uint8_t v___y_1614_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1580_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
if (v___y_1614_ == 0)
{
lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; uint8_t v_tag_1626_; 
v___x_1615_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__39));
v___x_1616_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1616_, 0, v_ann_1582_);
v___x_1617_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1617_, 0, v___x_1615_);
lean_ctor_set(v___x_1617_, 1, v___x_1616_);
v___x_1618_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_join_spec__0___redArg___closed__1));
v___x_1619_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1619_, 0, v___x_1617_);
lean_ctor_set(v___x_1619_, 1, v___x_1618_);
v___x_1620_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___x_1619_);
lean_ctor_set(v___x_1620_, 1, v___y_1611_);
v___x_1621_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1622_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1622_, 0, v___x_1620_);
lean_ctor_set(v___x_1622_, 1, v___x_1621_);
v___x_1623_ = lean_box(1);
v___x_1624_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1624_, 0, v___x_1622_);
lean_ctor_set(v___x_1624_, 1, v___x_1623_);
v___x_1625_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1624_);
lean_ctor_set(v___x_1625_, 1, v___y_1613_);
v_tag_1626_ = 0;
struct lean_results_1 _res = {v___x_1625_, v_tag_1626_};
return _res;
}
else
{
lean_dec(v___y_1611_);
lean_dec_ref(v_ann_1582_);
struct lean_results_1 _res = {v___y_1613_, v___y_1614_};
return _res;
}
}
else
{
lean_dec_ref(v_ann_1582_);
lean_dec_ref(v_k_1580_);
struct lean_results_1 _res = {v___y_1611_, v___y_1612_};
return _res;
}
}
}
v___jp_1627_:
{
if (lean_obj_tag(v_objs_x3f_1579_) == 1)
{
lean_object* v_val_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v_ann_1640_; 
v_val_1634_ = lean_ctor_get(v_objs_x3f_1579_, 0);
lean_inc(v_val_1634_);
lean_dec_ref_known(v_objs_x3f_1579_, 1);
v___x_1635_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_PrettyPrinter_0__Lean_Compiler_LCNF_PP_formatCtorInfo___closed__0));
v___x_1636_ = l_Nat_reprFast(v_val_1634_);
lean_dec(v_val_1634_);
v___x_1637_ = lean_string_append(v___x_1635_, v___x_1636_);
lean_dec_ref(v___x_1636_);
v___x_1638_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__40));
v___x_1639_ = lean_string_append(v___x_1637_, v___x_1638_);
v_ann_1640_ = lean_string_append(v_ann_1628_, v___x_1639_);
lean_dec_ref(v___x_1639_);
v_ann_1582_ = v_ann_1640_;
v___y_1583_ = v___y_1629_;
v___y_1584_ = v___y_1630_;
v___y_1585_ = v___y_1631_;
v___y_1586_ = v___y_1632_;
v___y_1587_ = v___y_1633_;
goto v___jp_1581_;
}
else
{
lean_dec(v_objs_x3f_1579_);
v_ann_1582_ = v_ann_1628_;
v___y_1583_ = v___y_1629_;
v___y_1584_ = v___y_1630_;
v___y_1585_ = v___y_1631_;
v___y_1586_ = v___y_1632_;
v___y_1587_ = v___y_1633_;
goto v___jp_1581_;
}
}
v___jp_1641_:
{
if (v_check_1577_ == 0)
{
lean_object* v___x_1648_; lean_object* v_ann_1649_; 
v___x_1648_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__34));
lean_inc_ref(v_ann_1642_);
v_ann_1649_ = lean_string_append(v_ann_1642_, v___x_1648_);
v_ann_1628_ = v_ann_1649_;
v___y_1629_ = v___y_1643_;
v___y_1630_ = v___y_1644_;
v___y_1631_ = v___y_1645_;
v___y_1632_ = v___y_1646_;
v___y_1633_ = v___y_1647_;
goto v___jp_1627_;
}
else
{
lean_inc_ref(v_ann_1642_);
v_ann_1628_ = v_ann_1642_;
v___y_1629_ = v___y_1643_;
v___y_1630_ = v___y_1644_;
v___y_1631_ = v___y_1645_;
v___y_1632_ = v___y_1646_;
v___y_1633_ = v___y_1647_;
goto v___jp_1627_;
}
}
}
case 13:
{
lean_object* v_fvarId_1652_; lean_object* v_k_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1671_; 
v_fvarId_1652_ = lean_ctor_get(v_c_1263_, 0);
v_k_1653_ = lean_ctor_get(v_c_1263_, 1);
v_isSharedCheck_1671_ = !lean_is_exclusive(v_c_1263_);
if (v_isSharedCheck_1671_ == 0)
{
v___x_1655_ = v_c_1263_;
v_isShared_1656_ = v_isSharedCheck_1671_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_k_1653_);
lean_inc(v_fvarId_1652_);
lean_dec(v_c_1263_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1671_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___y_1657_; uint8_t v___y_1658_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFVar___redArg(v_fvarId_1652_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1657_ = _res.v0;
v___y_1658_ = _res.v1;
}
if (v___y_1658_ == 0)
{
lean_object* v___y_1659_; uint8_t v___y_1660_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1653_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1659_ = _res.v0;
v___y_1660_ = _res.v1;
}
if (v___y_1660_ == 0)
{
lean_object* v___x_1661_; lean_object* v___x_1663_; 
v___x_1661_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__42));
if (v_isShared_1656_ == 0)
{
lean_ctor_set_tag(v___x_1655_, 5);
lean_ctor_set(v___x_1655_, 1, v___y_1657_);
lean_ctor_set(v___x_1655_, 0, v___x_1661_);
v___x_1663_ = v___x_1655_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1670_; 
v_reuseFailAlloc_1670_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1670_, 0, v___x_1661_);
lean_ctor_set(v_reuseFailAlloc_1670_, 1, v___y_1657_);
v___x_1663_ = v_reuseFailAlloc_1670_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; uint8_t v_tag_1669_; 
v___x_1664_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1665_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1663_);
lean_ctor_set(v___x_1665_, 1, v___x_1664_);
v___x_1666_ = lean_box(1);
v___x_1667_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1665_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1667_);
lean_ctor_set(v___x_1668_, 1, v___y_1659_);
v_tag_1669_ = 0;
struct lean_results_1 _res = {v___x_1668_, v_tag_1669_};
return _res;
}
}
else
{
lean_dec(v___y_1657_);
lean_del_object(v___x_1655_);
struct lean_results_1 _res = {v___y_1659_, v___y_1660_};
return _res;
}
}
else
{
lean_del_object(v___x_1655_);
lean_dec_ref(v_k_1653_);
struct lean_results_1 _res = {v___y_1657_, v___y_1658_};
return _res;
}
}
}
case 14:
{
lean_object* v_results_1672_; lean_object* v_fn_1673_; lean_object* v_args_1674_; lean_object* v_k_1675_; lean_object* v___y_1676_; uint8_t v___y_1677_; 
v_results_1672_ = lean_ctor_get(v_c_1263_, 0);
lean_inc_ref(v_results_1672_);
v_fn_1673_ = lean_ctor_get(v_c_1263_, 1);
lean_inc(v_fn_1673_);
v_args_1674_ = lean_ctor_get(v_c_1263_, 2);
lean_inc_ref(v_args_1674_);
v_k_1675_ = lean_ctor_get(v_c_1263_, 3);
lean_inc_ref(v_k_1675_);
lean_dec_ref_known(v_c_1263_, 4);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppParams(v_pu_1262_, v_results_1672_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1676_ = _res.v0;
v___y_1677_ = _res.v1;
}
lean_dec_ref(v_results_1672_);
if (v___y_1677_ == 0)
{
lean_object* v___y_1678_; uint8_t v___y_1679_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_1262_, v_args_1674_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
lean_dec_ref(v_args_1674_);
if (v___y_1679_ == 0)
{
lean_object* v___y_1680_; uint8_t v___y_1681_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1262_, v_k_1675_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; uint8_t v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v_tag_1696_; 
v___x_1682_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__44));
v___x_1683_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1683_, 0, v___x_1682_);
lean_ctor_set(v___x_1683_, 1, v___y_1676_);
v___x_1684_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppLetDecl___closed__3));
v___x_1685_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1683_);
lean_ctor_set(v___x_1685_, 1, v___x_1684_);
v___x_1686_ = 1;
v___x_1687_ = l_Lean_Name_toString(v_fn_1673_, v___x_1686_);
v___x_1688_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1687_);
v___x_1689_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1689_, 0, v___x_1685_);
lean_ctor_set(v___x_1689_, 1, v___x_1688_);
v___x_1690_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1690_, 0, v___x_1689_);
lean_ctor_set(v___x_1690_, 1, v___y_1678_);
v___x_1691_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__1));
v___x_1692_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1692_, 0, v___x_1690_);
lean_ctor_set(v___x_1692_, 1, v___x_1691_);
v___x_1693_ = lean_box(1);
v___x_1694_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1694_, 0, v___x_1692_);
lean_ctor_set(v___x_1694_, 1, v___x_1693_);
v___x_1695_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1694_);
lean_ctor_set(v___x_1695_, 1, v___y_1680_);
v_tag_1696_ = 0;
struct lean_results_1 _res = {v___x_1695_, v_tag_1696_};
return _res;
}
else
{
lean_dec(v___y_1678_);
lean_dec(v___y_1676_);
lean_dec(v_fn_1673_);
struct lean_results_1 _res = {v___y_1680_, v___y_1681_};
return _res;
}
}
else
{
lean_dec(v___y_1676_);
lean_dec_ref(v_k_1675_);
lean_dec(v_fn_1673_);
struct lean_results_1 _res = {v___y_1678_, v___y_1679_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1675_);
lean_dec_ref(v_args_1674_);
lean_dec(v_fn_1673_);
struct lean_results_1 _res = {v___y_1676_, v___y_1677_};
return _res;
}
}
case 15:
{
lean_object* v_args_1697_; lean_object* v___y_1698_; uint8_t v___y_1699_; 
v_args_1697_ = lean_ctor_get(v_c_1263_, 0);
lean_inc_ref(v_args_1697_);
lean_dec_ref_known(v_c_1263_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppArgs(v_pu_1262_, v_args_1697_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
v___y_1698_ = _res.v0;
v___y_1699_ = _res.v1;
}
lean_dec_ref(v_args_1697_);
if (v___y_1699_ == 0)
{
lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v_tag_1702_; 
v___x_1700_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__46));
v___x_1701_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1701_, 0, v___x_1700_);
lean_ctor_set(v___x_1701_, 1, v___y_1698_);
v_tag_1702_ = 0;
struct lean_results_1 _res = {v___x_1701_, v_tag_1702_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1698_, v___y_1699_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppFunDecl(uint8_t v_pu_1703_, lean_object* v_funDecl_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_){
_start:
{
lean_object* v_binderName_1711_; lean_object* v_params_1712_; lean_object* v_type_1713_; lean_object* v_value_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; 
v_binderName_1711_ = lean_ctor_get(v_funDecl_1704_, 1);
lean_inc(v_binderName_1711_);
v_params_1712_ = lean_ctor_get(v_funDecl_1704_, 2);
lean_inc_ref(v_params_1712_);
v_type_1713_ = lean_ctor_get(v_funDecl_1704_, 3);
lean_inc_ref(v_type_1713_);
v_value_1714_ = lean_ctor_get(v_funDecl_1704_, 4);
lean_inc_ref(v_value_1714_);
lean_dec_ref(v_funDecl_1704_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppParams(v_pu_1703_, v_params_1712_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
if (v___y_1716_ == 0)
{
lean_object* v___y_1717_; uint8_t v___y_1718_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_getFunType(v_pu_1703_, v_params_1712_, v_type_1713_, v_a_1708_, v_a_1709_);
v___y_1717_ = _res.v0;
v___y_1718_ = _res.v1;
}
if (v___y_1718_ == 0)
{
lean_object* v___y_1719_; uint8_t v___y_1720_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v___y_1717_, v_a_1705_, v_a_1708_, v_a_1709_);
v___y_1719_ = _res.v0;
v___y_1720_ = _res.v1;
}
if (v___y_1720_ == 0)
{
lean_object* v___y_1721_; uint8_t v___y_1722_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1703_, v_value_1714_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_);
v___y_1721_ = _res.v0;
v___y_1722_ = _res.v1;
}
if (v___y_1722_ == 0)
{
uint8_t v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; uint8_t v_tag_1734_; 
v___x_1723_ = 1;
v___x_1724_ = l_Lean_Name_toString(v_binderName_1711_, v___x_1723_);
v___x_1725_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1725_, 0, v___x_1724_);
v___x_1726_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1725_);
lean_ctor_set(v___x_1726_, 1, v___y_1715_);
v___x_1727_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__1));
v___x_1728_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1726_);
lean_ctor_set(v___x_1728_, 1, v___x_1727_);
v___x_1729_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
lean_ctor_set(v___x_1729_, 1, v___y_1719_);
v___x_1730_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__1));
v___x_1731_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1729_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
v___x_1732_ = l_Std_Format_indentD(v___y_1721_);
v___x_1733_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1731_);
lean_ctor_set(v___x_1733_, 1, v___x_1732_);
v_tag_1734_ = 0;
struct lean_results_1 _res = {v___x_1733_, v_tag_1734_};
return _res;
}
else
{
lean_dec(v___y_1719_);
lean_dec(v___y_1715_);
lean_dec(v_binderName_1711_);
struct lean_results_1 _res = {v___y_1721_, v___y_1722_};
return _res;
}
}
else
{
lean_dec(v___y_1715_);
lean_dec_ref(v_value_1714_);
lean_dec(v_binderName_1711_);
struct lean_results_1 _res = {v___y_1719_, v___y_1720_};
return _res;
}
}
else
{
uint8_t v_tag_1735_; 
lean_dec(v___y_1715_);
lean_dec_ref(v_value_1714_);
lean_dec(v_binderName_1711_);
v_tag_1735_ = 1;
struct lean_results_1 _res = {v___y_1717_, v_tag_1735_};
return _res;
}
}
else
{
lean_dec_ref(v_value_1714_);
lean_dec_ref(v_type_1713_);
lean_dec_ref(v_params_1712_);
lean_dec(v_binderName_1711_);
struct lean_results_1 _res = {v___y_1715_, v___y_1716_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppFunDecl___boxed(lean_object* v_pu_1736_, lean_object* v_funDecl_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
uint8_t v_pu_boxed_1744_; lean_object* v_res_1745_; 
v_pu_boxed_1744_ = lean_unbox(v_pu_1736_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFunDecl(v_pu_boxed_1744_, v_funDecl_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_);
v_res_1745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1745_, 0, _res.v0);
}
lean_dec(v_a_1742_);
lean_dec_ref(v_a_1741_);
lean_dec(v_a_1740_);
lean_dec_ref(v_a_1739_);
lean_dec_ref(v_a_1738_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppCode___boxed(lean_object* v_pu_1746_, lean_object* v_c_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_){
_start:
{
uint8_t v_pu_boxed_1754_; lean_object* v_res_1755_; 
v_pu_boxed_1754_ = lean_unbox(v_pu_1746_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppCode(v_pu_boxed_1754_, v_c_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v_res_1755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1755_, 0, _res.v0);
}
lean_dec(v_a_1752_);
lean_dec_ref(v_a_1751_);
lean_dec(v_a_1750_);
lean_dec_ref(v_a_1749_);
lean_dec_ref(v_a_1748_);
return v_res_1755_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_ppDeclValue(uint8_t v_pu_1759_, lean_object* v_b_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_){
_start:
{
if (lean_ptr_tag(v_b_1760_) == 0)
{
lean_object* v_code_1767_; 
v_code_1767_ = lean_ctor_get(v_b_1760_, 0);
lean_inc_ref(v_code_1767_);
lean_dec_ref_known(v_b_1760_, 1);
return l_Lean_Compiler_LCNF_PP_ppCode(v_pu_1759_, v_code_1767_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
}
else
{
lean_object* v___x_1770_; uint8_t v_tag_1771_; 
lean_dec_ref_known(v_b_1760_, 1);
v___x_1770_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppDeclValue___closed__1));
v_tag_1771_ = 0;
struct lean_results_1 _res = {v___x_1770_, v_tag_1771_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_ppDeclValue___boxed(lean_object* v_pu_1772_, lean_object* v_b_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_){
_start:
{
uint8_t v_pu_boxed_1780_; lean_object* v_res_1781_; 
v_pu_boxed_1780_ = lean_unbox(v_pu_1772_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppDeclValue(v_pu_boxed_1780_, v_b_1773_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_);
v_res_1781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1781_, 0, _res.v0);
}
lean_dec(v_a_1778_);
lean_dec_ref(v_a_1777_);
lean_dec(v_a_1776_);
lean_dec_ref(v_a_1775_);
lean_dec_ref(v_a_1774_);
return v_res_1781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_run_spec__0(lean_object* v_opts_1782_, lean_object* v_opt_1783_){
_start:
{
lean_object* v_name_1784_; lean_object* v_defValue_1785_; lean_object* v_map_1786_; lean_object* v___x_1787_; 
v_name_1784_ = lean_ctor_get(v_opt_1783_, 0);
v_defValue_1785_ = lean_ctor_get(v_opt_1783_, 1);
v_map_1786_ = lean_ctor_get(v_opts_1782_, 0);
v___x_1787_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1786_, v_name_1784_);
if (!lean_is_scalar(v___x_1787_))
{
lean_object* v_val_1788_; 
v_val_1788_ = lean_ctor_get(v___x_1787_, 0);
lean_inc(v_val_1788_);
lean_dec_ref_known(v___x_1787_, 1);
if (lean_obj_tag(v_val_1788_) == 3)
{
lean_object* v_v_1789_; 
v_v_1789_ = lean_ctor_get(v_val_1788_, 0);
lean_inc(v_v_1789_);
lean_dec_ref_known(v_val_1788_, 1);
return v_v_1789_;
}
else
{
lean_dec(v_val_1788_);
lean_inc(v_defValue_1785_);
return v_defValue_1785_;
}
}
else
{
lean_inc(v_defValue_1785_);
return v_defValue_1785_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_run_spec__0___boxed(lean_object* v_opts_1790_, lean_object* v_opt_1791_){
_start:
{
lean_object* v_res_1792_; 
v_res_1792_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_run_spec__0(v_opts_1790_, v_opt_1791_);
lean_dec_ref(v_opt_1791_);
lean_dec_ref(v_opts_1790_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1(lean_object* v_o_1796_, lean_object* v_k_1797_, uint8_t v_v_1798_){
_start:
{
lean_object* v_map_1799_; uint8_t v_hasTrace_1800_; lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1814_; 
v_map_1799_ = lean_ctor_get(v_o_1796_, 0);
v_hasTrace_1800_ = lean_ctor_get_uint8(v_o_1796_, sizeof(void*)*1);
v_isSharedCheck_1814_ = !lean_is_exclusive(v_o_1796_);
if (v_isSharedCheck_1814_ == 0)
{
v___x_1802_ = v_o_1796_;
v_isShared_1803_ = v_isSharedCheck_1814_;
goto v_resetjp_1801_;
}
else
{
lean_inc(v_map_1799_);
lean_dec(v_o_1796_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1814_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v___x_1804_; lean_object* v___x_1805_; 
v___x_1804_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1804_, 0, v_v_1798_);
lean_inc(v_k_1797_);
v___x_1805_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1797_, v___x_1804_, v_map_1799_);
if (v_hasTrace_1800_ == 0)
{
lean_object* v___x_1806_; uint8_t v___x_1807_; lean_object* v___x_1809_; 
v___x_1806_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___closed__1));
v___x_1807_ = l_Lean_Name_isPrefixOf(v___x_1806_, v_k_1797_);
lean_dec(v_k_1797_);
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 0, v___x_1805_);
v___x_1809_ = v___x_1802_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1805_);
v___x_1809_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
lean_ctor_set_uint8(v___x_1809_, sizeof(void*)*1, v___x_1807_);
return v___x_1809_;
}
}
else
{
lean_object* v___x_1812_; 
lean_dec(v_k_1797_);
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 0, v___x_1805_);
v___x_1812_ = v___x_1802_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___x_1805_);
lean_ctor_set_uint8(v_reuseFailAlloc_1813_, sizeof(void*)*1, v_hasTrace_1800_);
v___x_1812_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
return v___x_1812_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1___boxed(lean_object* v_o_1815_, lean_object* v_k_1816_, lean_object* v_v_1817_){
_start:
{
uint8_t v_v_boxed_1818_; lean_object* v_res_1819_; 
v_v_boxed_1818_ = lean_unbox(v_v_1817_);
v_res_1819_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1(v_o_1815_, v_k_1816_, v_v_boxed_1818_);
return v_res_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1(lean_object* v_opts_1820_, lean_object* v_opt_1821_, uint8_t v_val_1822_){
_start:
{
lean_object* v_name_1823_; lean_object* v___x_1824_; 
v_name_1823_ = lean_ctor_get(v_opt_1821_, 0);
lean_inc(v_name_1823_);
lean_dec_ref(v_opt_1821_);
v___x_1824_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1_spec__1(v_opts_1820_, v_name_1823_, v_val_1822_);
return v___x_1824_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1___boxed(lean_object* v_opts_1825_, lean_object* v_opt_1826_, lean_object* v_val_1827_){
_start:
{
uint8_t v_val_boxed_1828_; lean_object* v_res_1829_; 
v_val_boxed_1828_ = lean_unbox(v_val_1827_);
v_res_1829_ = l_Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1(v_opts_1825_, v_opt_1826_, v_val_boxed_1828_);
return v_res_1829_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1830_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_PP_ppExpr_spec__1___redArg___closed__0);
v___x_1831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1831_, 0, v___x_1830_);
return v___x_1831_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_PP_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; 
v___x_1832_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_run___redArg___closed__0, &l_Lean_Compiler_LCNF_PP_run___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_PP_run___redArg___closed__0);
v___x_1833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1833_, 0, v___x_1832_);
lean_ctor_set(v___x_1833_, 1, v___x_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_run___redArg(lean_object* v_x_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_){
_start:
{
lean_object* v___y_1841_; uint16_t v___y_1842_; lean_object* v_fileName_1843_; lean_object* v_fileMap_1844_; lean_object* v_currNamespace_1845_; lean_object* v_openDecls_1846_; lean_object* v_initHeartbeats_1847_; lean_object* v_maxHeartbeats_1848_; lean_object* v_quotContext_1849_; lean_object* v_currMacroScope_1850_; lean_object* v_cancelTk_x3f_1851_; lean_object* v_inheritedTraceOptions_1852_; lean_object* v_currRecDepth_1853_; lean_object* v_ref_1854_; uint8_t v_suppressElabErrors_1855_; uint8_t v_checkDeprecated_1856_; uint8_t v_isRecordingDeps_1857_; lean_object* v___y_1858_; lean_object* v_toCold_1871_; lean_object* v_currRecDepth_1872_; lean_object* v_ref_1873_; uint8_t v_suppressElabErrors_1874_; uint8_t v_checkDeprecated_1875_; uint8_t v_isRecordingDeps_1876_; lean_object* v_fileName_1877_; lean_object* v_fileMap_1878_; lean_object* v_options_1879_; lean_object* v_currNamespace_1880_; lean_object* v_openDecls_1881_; lean_object* v_initHeartbeats_1882_; lean_object* v_maxHeartbeats_1883_; lean_object* v_quotContext_1884_; lean_object* v_currMacroScope_1885_; lean_object* v_cancelTk_x3f_1886_; lean_object* v_inheritedTraceOptions_1887_; lean_object* v___y_1889_; uint8_t v___y_1890_; uint16_t v___y_1891_; lean_object* v___y_1914_; 
v_toCold_1871_ = lean_ctor_get(v_a_1837_, 0);
v_currRecDepth_1872_ = lean_ctor_get(v_a_1837_, 1);
v_ref_1873_ = lean_ctor_get(v_a_1837_, 2);
v_suppressElabErrors_1874_ = lean_ctor_get_uint8(v_a_1837_, sizeof(void*)*3 + 2);
v_checkDeprecated_1875_ = lean_ctor_get_uint8(v_a_1837_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1876_ = lean_ctor_get_uint8(v_a_1837_, sizeof(void*)*3 + 4);
v_fileName_1877_ = lean_ctor_get(v_toCold_1871_, 0);
v_fileMap_1878_ = lean_ctor_get(v_toCold_1871_, 1);
v_options_1879_ = lean_ctor_get(v_toCold_1871_, 2);
v_currNamespace_1880_ = lean_ctor_get(v_toCold_1871_, 4);
v_openDecls_1881_ = lean_ctor_get(v_toCold_1871_, 5);
v_initHeartbeats_1882_ = lean_ctor_get(v_toCold_1871_, 6);
v_maxHeartbeats_1883_ = lean_ctor_get(v_toCold_1871_, 7);
v_quotContext_1884_ = lean_ctor_get(v_toCold_1871_, 8);
v_currMacroScope_1885_ = lean_ctor_get(v_toCold_1871_, 9);
v_cancelTk_x3f_1886_ = lean_ctor_get(v_toCold_1871_, 10);
v_inheritedTraceOptions_1887_ = lean_ctor_get(v_toCold_1871_, 11);
if (v_isRecordingDeps_1876_ == 0)
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = l_Lean_pp_sanitizeNames;
lean_inc_ref(v_options_1879_);
v___x_1926_ = l_Lean_Option_set___at___00Lean_Compiler_LCNF_PP_run_spec__1(v_options_1879_, v___x_1925_, v_isRecordingDeps_1876_);
v___y_1914_ = v___x_1926_;
goto v___jp_1913_;
}
else
{
lean_object* v___x_1927_; 
lean_inc_ref(v_options_1879_);
v___x_1927_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_1879_);
v___y_1914_ = v___x_1927_;
goto v___jp_1913_;
}
v___jp_1840_:
{
lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___y_1864_; uint8_t v___y_1865_; 
v___x_1859_ = l_Lean_maxRecDepth;
v___x_1860_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_PP_run_spec__0(v___y_1841_, v___x_1859_);
v___x_1861_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1861_, 0, v_fileName_1843_);
lean_ctor_set(v___x_1861_, 1, v_fileMap_1844_);
lean_ctor_set(v___x_1861_, 2, v___y_1841_);
lean_ctor_set(v___x_1861_, 3, v___x_1860_);
lean_ctor_set(v___x_1861_, 4, v_currNamespace_1845_);
lean_ctor_set(v___x_1861_, 5, v_openDecls_1846_);
lean_ctor_set(v___x_1861_, 6, v_initHeartbeats_1847_);
lean_ctor_set(v___x_1861_, 7, v_maxHeartbeats_1848_);
lean_ctor_set(v___x_1861_, 8, v_quotContext_1849_);
lean_ctor_set(v___x_1861_, 9, v_currMacroScope_1850_);
lean_ctor_set(v___x_1861_, 10, v_cancelTk_x3f_1851_);
lean_ctor_set(v___x_1861_, 11, v_inheritedTraceOptions_1852_);
lean_inc(v_ref_1854_);
lean_inc(v_currRecDepth_1853_);
v___x_1862_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1862_, 0, v___x_1861_);
lean_ctor_set(v___x_1862_, 1, v_currRecDepth_1853_);
lean_ctor_set(v___x_1862_, 2, v_ref_1854_);
lean_ctor_set_uint16(v___x_1862_, sizeof(void*)*3, v___y_1842_);
lean_ctor_set_uint8(v___x_1862_, sizeof(void*)*3 + 2, v_suppressElabErrors_1855_);
lean_ctor_set_uint8(v___x_1862_, sizeof(void*)*3 + 3, v_checkDeprecated_1856_);
lean_ctor_set_uint8(v___x_1862_, sizeof(void*)*3 + 4, v_isRecordingDeps_1857_);
v___x_1863_ = lean_st_ref_get(v_a_1836_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v_a_1835_);
v___y_1864_ = _res.v0;
v___y_1865_ = _res.v1;
}
if (v___y_1865_ == 0)
{
lean_object* v_lctx_1866_; uint8_t v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; 
v_lctx_1866_ = lean_ctor_get(v___x_1863_, 0);
lean_inc_ref(v_lctx_1866_);
lean_dec(v___x_1863_);
v___x_1867_ = lean_unbox(v___y_1864_);
lean_dec(v___y_1864_);
v___x_1868_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_1866_, v___x_1867_);
lean_dec_ref(v_lctx_1866_);
lean_inc(v___y_1858_);
lean_inc(v_a_1836_);
lean_inc_ref(v_a_1835_);
v___x_1869_ = lean_apply_6(v_x_1834_, v___x_1868_, v_a_1835_, v_a_1836_, v___x_1862_, v___y_1858_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1869_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1869_);
lean_dec_ref(v___x_1869_);
return _res;
}
else
{
uint8_t v_tag_1870_; 
lean_dec(v___x_1863_);
lean_dec_ref_known(v___x_1862_, 3);
lean_dec_ref(v_x_1834_);
v_tag_1870_ = 1;
struct lean_results_1 _res = {v___y_1864_, v_tag_1870_};
return _res;
}
}
v___jp_1888_:
{
lean_object* v___x_1892_; lean_object* v_env_1893_; lean_object* v_nextMacroScope_1894_; lean_object* v_ngen_1895_; lean_object* v_auxDeclNGen_1896_; lean_object* v_traceState_1897_; lean_object* v_recordedDeps_1898_; lean_object* v_messages_1899_; lean_object* v_infoState_1900_; lean_object* v_snapshotTasks_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1911_; 
v___x_1892_ = lean_st_ref_take(v_a_1838_);
v_env_1893_ = lean_ctor_get(v___x_1892_, 0);
v_nextMacroScope_1894_ = lean_ctor_get(v___x_1892_, 1);
v_ngen_1895_ = lean_ctor_get(v___x_1892_, 2);
v_auxDeclNGen_1896_ = lean_ctor_get(v___x_1892_, 3);
v_traceState_1897_ = lean_ctor_get(v___x_1892_, 4);
v_recordedDeps_1898_ = lean_ctor_get(v___x_1892_, 6);
v_messages_1899_ = lean_ctor_get(v___x_1892_, 7);
v_infoState_1900_ = lean_ctor_get(v___x_1892_, 8);
v_snapshotTasks_1901_ = lean_ctor_get(v___x_1892_, 9);
v_isSharedCheck_1911_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1911_ == 0)
{
lean_object* v_unused_1912_; 
v_unused_1912_ = lean_ctor_get(v___x_1892_, 5);
lean_dec(v_unused_1912_);
v___x_1903_ = v___x_1892_;
v_isShared_1904_ = v_isSharedCheck_1911_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_snapshotTasks_1901_);
lean_inc(v_infoState_1900_);
lean_inc(v_messages_1899_);
lean_inc(v_recordedDeps_1898_);
lean_inc(v_traceState_1897_);
lean_inc(v_auxDeclNGen_1896_);
lean_inc(v_ngen_1895_);
lean_inc(v_nextMacroScope_1894_);
lean_inc(v_env_1893_);
lean_dec(v___x_1892_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1911_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1908_; 
v___x_1905_ = l_Lean_Kernel_enableDiag(v_env_1893_, v___y_1890_);
v___x_1906_ = lean_obj_once(&l_Lean_Compiler_LCNF_PP_run___redArg___closed__1, &l_Lean_Compiler_LCNF_PP_run___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_PP_run___redArg___closed__1);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 5, v___x_1906_);
lean_ctor_set(v___x_1903_, 0, v___x_1905_);
v___x_1908_ = v___x_1903_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1910_; 
v_reuseFailAlloc_1910_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1910_, 0, v___x_1905_);
lean_ctor_set(v_reuseFailAlloc_1910_, 1, v_nextMacroScope_1894_);
lean_ctor_set(v_reuseFailAlloc_1910_, 2, v_ngen_1895_);
lean_ctor_set(v_reuseFailAlloc_1910_, 3, v_auxDeclNGen_1896_);
lean_ctor_set(v_reuseFailAlloc_1910_, 4, v_traceState_1897_);
lean_ctor_set(v_reuseFailAlloc_1910_, 5, v___x_1906_);
lean_ctor_set(v_reuseFailAlloc_1910_, 6, v_recordedDeps_1898_);
lean_ctor_set(v_reuseFailAlloc_1910_, 7, v_messages_1899_);
lean_ctor_set(v_reuseFailAlloc_1910_, 8, v_infoState_1900_);
lean_ctor_set(v_reuseFailAlloc_1910_, 9, v_snapshotTasks_1901_);
v___x_1908_ = v_reuseFailAlloc_1910_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
lean_object* v___x_1909_; 
v___x_1909_ = lean_st_ref_put(v_a_1838_, v___x_1908_);
lean_inc_ref(v_inheritedTraceOptions_1887_);
lean_inc(v_cancelTk_x3f_1886_);
lean_inc(v_currMacroScope_1885_);
lean_inc(v_quotContext_1884_);
lean_inc(v_maxHeartbeats_1883_);
lean_inc(v_initHeartbeats_1882_);
lean_inc(v_openDecls_1881_);
lean_inc(v_currNamespace_1880_);
lean_inc_ref(v_fileMap_1878_);
lean_inc_ref(v_fileName_1877_);
v___y_1841_ = v___y_1889_;
v___y_1842_ = v___y_1891_;
v_fileName_1843_ = v_fileName_1877_;
v_fileMap_1844_ = v_fileMap_1878_;
v_currNamespace_1845_ = v_currNamespace_1880_;
v_openDecls_1846_ = v_openDecls_1881_;
v_initHeartbeats_1847_ = v_initHeartbeats_1882_;
v_maxHeartbeats_1848_ = v_maxHeartbeats_1883_;
v_quotContext_1849_ = v_quotContext_1884_;
v_currMacroScope_1850_ = v_currMacroScope_1885_;
v_cancelTk_x3f_1851_ = v_cancelTk_x3f_1886_;
v_inheritedTraceOptions_1852_ = v_inheritedTraceOptions_1887_;
v_currRecDepth_1853_ = v_currRecDepth_1872_;
v_ref_1854_ = v_ref_1873_;
v_suppressElabErrors_1855_ = v_suppressElabErrors_1874_;
v_checkDeprecated_1856_ = v_checkDeprecated_1875_;
v_isRecordingDeps_1857_ = v_isRecordingDeps_1876_;
v___y_1858_ = v_a_1838_;
goto v___jp_1840_;
}
}
}
v___jp_1913_:
{
uint16_t v___x_1915_; lean_object* v___x_1916_; lean_object* v_env_1917_; uint8_t v___x_1918_; uint16_t v___x_1919_; uint16_t v___x_1920_; uint16_t v___x_1921_; uint8_t v___x_1922_; 
v___x_1915_ = l_Lean_OptionFlags_ofOptions(v___y_1914_);
v___x_1916_ = lean_st_ref_get(v_a_1838_);
v_env_1917_ = lean_ctor_get(v___x_1916_, 0);
lean_inc_ref(v_env_1917_);
lean_dec(v___x_1916_);
v___x_1918_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1917_);
lean_dec_ref(v_env_1917_);
v___x_1919_ = 512;
v___x_1920_ = lean_uint16_land(v___x_1915_, v___x_1919_);
v___x_1921_ = 0;
v___x_1922_ = lean_uint16_dec_eq(v___x_1920_, v___x_1921_);
if (v___x_1922_ == 0)
{
if (v___x_1918_ == 0)
{
uint8_t v___x_1923_; 
v___x_1923_ = 1;
v___y_1889_ = v___y_1914_;
v___y_1890_ = v___x_1923_;
v___y_1891_ = v___x_1915_;
goto v___jp_1888_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_1887_);
lean_inc(v_cancelTk_x3f_1886_);
lean_inc(v_currMacroScope_1885_);
lean_inc(v_quotContext_1884_);
lean_inc(v_maxHeartbeats_1883_);
lean_inc(v_initHeartbeats_1882_);
lean_inc(v_openDecls_1881_);
lean_inc(v_currNamespace_1880_);
lean_inc_ref(v_fileMap_1878_);
lean_inc_ref(v_fileName_1877_);
v___y_1841_ = v___y_1914_;
v___y_1842_ = v___x_1915_;
v_fileName_1843_ = v_fileName_1877_;
v_fileMap_1844_ = v_fileMap_1878_;
v_currNamespace_1845_ = v_currNamespace_1880_;
v_openDecls_1846_ = v_openDecls_1881_;
v_initHeartbeats_1847_ = v_initHeartbeats_1882_;
v_maxHeartbeats_1848_ = v_maxHeartbeats_1883_;
v_quotContext_1849_ = v_quotContext_1884_;
v_currMacroScope_1850_ = v_currMacroScope_1885_;
v_cancelTk_x3f_1851_ = v_cancelTk_x3f_1886_;
v_inheritedTraceOptions_1852_ = v_inheritedTraceOptions_1887_;
v_currRecDepth_1853_ = v_currRecDepth_1872_;
v_ref_1854_ = v_ref_1873_;
v_suppressElabErrors_1855_ = v_suppressElabErrors_1874_;
v_checkDeprecated_1856_ = v_checkDeprecated_1875_;
v_isRecordingDeps_1857_ = v_isRecordingDeps_1876_;
v___y_1858_ = v_a_1838_;
goto v___jp_1840_;
}
}
else
{
if (v___x_1918_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_1887_);
lean_inc(v_cancelTk_x3f_1886_);
lean_inc(v_currMacroScope_1885_);
lean_inc(v_quotContext_1884_);
lean_inc(v_maxHeartbeats_1883_);
lean_inc(v_initHeartbeats_1882_);
lean_inc(v_openDecls_1881_);
lean_inc(v_currNamespace_1880_);
lean_inc_ref(v_fileMap_1878_);
lean_inc_ref(v_fileName_1877_);
v___y_1841_ = v___y_1914_;
v___y_1842_ = v___x_1915_;
v_fileName_1843_ = v_fileName_1877_;
v_fileMap_1844_ = v_fileMap_1878_;
v_currNamespace_1845_ = v_currNamespace_1880_;
v_openDecls_1846_ = v_openDecls_1881_;
v_initHeartbeats_1847_ = v_initHeartbeats_1882_;
v_maxHeartbeats_1848_ = v_maxHeartbeats_1883_;
v_quotContext_1849_ = v_quotContext_1884_;
v_currMacroScope_1850_ = v_currMacroScope_1885_;
v_cancelTk_x3f_1851_ = v_cancelTk_x3f_1886_;
v_inheritedTraceOptions_1852_ = v_inheritedTraceOptions_1887_;
v_currRecDepth_1853_ = v_currRecDepth_1872_;
v_ref_1854_ = v_ref_1873_;
v_suppressElabErrors_1855_ = v_suppressElabErrors_1874_;
v_checkDeprecated_1856_ = v_checkDeprecated_1875_;
v_isRecordingDeps_1857_ = v_isRecordingDeps_1876_;
v___y_1858_ = v_a_1838_;
goto v___jp_1840_;
}
else
{
uint8_t v___x_1924_; 
v___x_1924_ = 0;
v___y_1889_ = v___y_1914_;
v___y_1890_ = v___x_1924_;
v___y_1891_ = v___x_1915_;
goto v___jp_1888_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_run___redArg___boxed(lean_object* v_x_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_){
_start:
{
lean_object* v_res_1934_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_run___redArg(v_x_1928_, v_a_1929_, v_a_1930_, v_a_1931_, v_a_1932_);
v_res_1934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1934_, 0, _res.v0);
}
lean_dec(v_a_1932_);
lean_dec_ref(v_a_1931_);
lean_dec(v_a_1930_);
lean_dec_ref(v_a_1929_);
return v_res_1934_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_PP_run(lean_object* v_00_u03b1_1935_, lean_object* v_x_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
return l_Lean_Compiler_LCNF_PP_run___redArg(v_x_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_PP_run___boxed(lean_object* v_00_u03b1_1944_, lean_object* v_x_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_){
_start:
{
lean_object* v_res_1951_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_run(v_00_u03b1_1944_, v_x_1945_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_);
v_res_1951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1951_, 0, _res.v0);
}
lean_dec(v_a_1949_);
lean_dec_ref(v_a_1948_);
lean_dec(v_a_1947_);
lean_dec_ref(v_a_1946_);
return v_res_1951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppCode(uint8_t v_pu_1952_, lean_object* v_code_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; 
v___x_1959_ = lean_box(v_pu_1952_);
v___x_1960_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_PP_ppCode___boxed), 8, 2);
lean_closure_set(v___x_1960_, 0, v___x_1959_);
lean_closure_set(v___x_1960_, 1, v_code_1953_);
return l_Lean_Compiler_LCNF_PP_run___redArg(v___x_1960_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppCode___boxed(lean_object* v_pu_1963_, lean_object* v_code_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_){
_start:
{
uint8_t v_pu_boxed_1970_; lean_object* v_res_1971_; 
v_pu_boxed_1970_ = lean_unbox(v_pu_1963_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppCode(v_pu_boxed_1970_, v_code_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
v_res_1971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1971_, 0, _res.v0);
}
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1967_);
lean_dec(v_a_1966_);
lean_dec_ref(v_a_1965_);
return v_res_1971_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppLetValue(uint8_t v_pu_1972_, lean_object* v_e_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_){
_start:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1979_ = lean_box(v_pu_1972_);
v___x_1980_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_PP_ppLetValue___boxed), 8, 2);
lean_closure_set(v___x_1980_, 0, v___x_1979_);
lean_closure_set(v___x_1980_, 1, v_e_1973_);
return l_Lean_Compiler_LCNF_PP_run___redArg(v___x_1980_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppLetValue___boxed(lean_object* v_pu_1983_, lean_object* v_e_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_){
_start:
{
uint8_t v_pu_boxed_1990_; lean_object* v_res_1991_; 
v_pu_boxed_1990_ = lean_unbox(v_pu_1983_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppLetValue(v_pu_boxed_1990_, v_e_1984_, v_a_1985_, v_a_1986_, v_a_1987_, v_a_1988_);
v_res_1991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1991_, 0, _res.v0);
}
lean_dec(v_a_1988_);
lean_dec_ref(v_a_1987_);
lean_dec(v_a_1986_);
lean_dec_ref(v_a_1985_);
return v_res_1991_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppDecl___lam__0(uint8_t v_pu_1995_, lean_object* v_params_1996_, lean_object* v_type_1997_, lean_object* v_value_1998_, lean_object* v_name_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_){
_start:
{
lean_object* v___y_2006_; uint8_t v___y_2007_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppParams(v_pu_1995_, v_params_1996_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_);
v___y_2006_ = _res.v0;
v___y_2007_ = _res.v1;
}
if (v___y_2007_ == 0)
{
lean_object* v___y_2008_; uint8_t v___y_2009_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_getFunType(v_pu_1995_, v_params_1996_, v_type_1997_, v___y_2003_, v___y_2004_);
v___y_2008_ = _res.v0;
v___y_2009_ = _res.v1;
}
if (v___y_2009_ == 0)
{
lean_object* v___y_2010_; uint8_t v___y_2011_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppExpr___redArg(v___y_2008_, v___y_2000_, v___y_2003_, v___y_2004_);
v___y_2010_ = _res.v0;
v___y_2011_ = _res.v1;
}
if (v___y_2011_ == 0)
{
lean_object* v___y_2012_; uint8_t v___y_2013_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppDeclValue(v_pu_1995_, v_value_1998_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_);
v___y_2012_ = _res.v0;
v___y_2013_ = _res.v1;
}
if (v___y_2013_ == 0)
{
lean_object* v___x_2014_; uint8_t v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; uint8_t v_tag_2027_; 
v___x_2014_ = ((lean_object*)(l_Lean_Compiler_LCNF_ppDecl___lam__0___closed__1));
v___x_2015_ = 1;
v___x_2016_ = l_Lean_Name_toString(v_name_1999_, v___x_2015_);
v___x_2017_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2016_);
v___x_2018_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2018_, 0, v___x_2014_);
lean_ctor_set(v___x_2018_, 1, v___x_2017_);
v___x_2019_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2018_);
lean_ctor_set(v___x_2019_, 1, v___y_2006_);
v___x_2020_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppParam___redArg___closed__1));
v___x_2021_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2021_, 0, v___x_2019_);
lean_ctor_set(v___x_2021_, 1, v___x_2020_);
v___x_2022_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2022_, 0, v___x_2021_);
lean_ctor_set(v___x_2022_, 1, v___y_2010_);
v___x_2023_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppFunDecl___closed__1));
v___x_2024_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2022_);
lean_ctor_set(v___x_2024_, 1, v___x_2023_);
v___x_2025_ = l_Std_Format_indentD(v___y_2012_);
v___x_2026_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2024_);
lean_ctor_set(v___x_2026_, 1, v___x_2025_);
v_tag_2027_ = 0;
struct lean_results_1 _res = {v___x_2026_, v_tag_2027_};
return _res;
}
else
{
lean_dec(v___y_2010_);
lean_dec(v___y_2006_);
lean_dec(v_name_1999_);
struct lean_results_1 _res = {v___y_2012_, v___y_2013_};
return _res;
}
}
else
{
lean_dec(v___y_2006_);
lean_dec(v_name_1999_);
lean_dec_ref(v_value_1998_);
struct lean_results_1 _res = {v___y_2010_, v___y_2011_};
return _res;
}
}
else
{
uint8_t v_tag_2028_; 
lean_dec(v___y_2006_);
lean_dec(v_name_1999_);
lean_dec_ref(v_value_1998_);
v_tag_2028_ = 1;
struct lean_results_1 _res = {v___y_2008_, v_tag_2028_};
return _res;
}
}
else
{
lean_dec(v_name_1999_);
lean_dec_ref(v_value_1998_);
lean_dec_ref(v_type_1997_);
lean_dec_ref(v_params_1996_);
struct lean_results_1 _res = {v___y_2006_, v___y_2007_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppDecl___lam__0___boxed(lean_object* v_pu_2029_, lean_object* v_params_2030_, lean_object* v_type_2031_, lean_object* v_value_2032_, lean_object* v_name_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
uint8_t v_pu_boxed_2040_; lean_object* v_res_2041_; 
v_pu_boxed_2040_ = lean_unbox(v_pu_2029_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppDecl___lam__0(v_pu_boxed_2040_, v_params_2030_, v_type_2031_, v_value_2032_, v_name_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_);
v_res_2041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2041_, 0, _res.v0);
}
lean_dec(v___y_2038_);
lean_dec_ref(v___y_2037_);
lean_dec(v___y_2036_);
lean_dec_ref(v___y_2035_);
lean_dec_ref(v___y_2034_);
return v_res_2041_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppDecl(uint8_t v_pu_2042_, lean_object* v_decl_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_){
_start:
{
lean_object* v_toSignature_2049_; lean_object* v_value_2050_; lean_object* v_name_2051_; lean_object* v_type_2052_; lean_object* v_params_2053_; lean_object* v___x_2054_; lean_object* v___f_2055_; 
v_toSignature_2049_ = lean_ctor_get(v_decl_2043_, 0);
lean_inc_ref(v_toSignature_2049_);
v_value_2050_ = lean_ctor_get(v_decl_2043_, 1);
lean_inc_ref(v_value_2050_);
lean_dec_ref(v_decl_2043_);
v_name_2051_ = lean_ctor_get(v_toSignature_2049_, 0);
lean_inc(v_name_2051_);
v_type_2052_ = lean_ctor_get(v_toSignature_2049_, 2);
lean_inc_ref(v_type_2052_);
v_params_2053_ = lean_ctor_get(v_toSignature_2049_, 3);
lean_inc_ref(v_params_2053_);
lean_dec_ref(v_toSignature_2049_);
v___x_2054_ = lean_box(v_pu_2042_);
v___f_2055_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ppDecl___lam__0___boxed), 11, 5);
lean_closure_set(v___f_2055_, 0, v___x_2054_);
lean_closure_set(v___f_2055_, 1, v_params_2053_);
lean_closure_set(v___f_2055_, 2, v_type_2052_);
lean_closure_set(v___f_2055_, 3, v_value_2050_);
lean_closure_set(v___f_2055_, 4, v_name_2051_);
return l_Lean_Compiler_LCNF_PP_run___redArg(v___f_2055_, v_a_2044_, v_a_2045_, v_a_2046_, v_a_2047_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppDecl___boxed(lean_object* v_pu_2058_, lean_object* v_decl_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_){
_start:
{
uint8_t v_pu_boxed_2065_; lean_object* v_res_2066_; 
v_pu_boxed_2065_ = lean_unbox(v_pu_2058_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppDecl(v_pu_boxed_2065_, v_decl_2059_, v_a_2060_, v_a_2061_, v_a_2062_, v_a_2063_);
v_res_2066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2066_, 0, _res.v0);
}
lean_dec(v_a_2063_);
lean_dec_ref(v_a_2062_);
lean_dec(v_a_2061_);
lean_dec_ref(v_a_2060_);
return v_res_2066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppFunDecl___lam__0(uint8_t v_pu_2067_, lean_object* v_decl_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
lean_object* v___y_2075_; uint8_t v___y_2076_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_PP_ppFunDecl(v_pu_2067_, v_decl_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_);
v___y_2075_ = _res.v0;
v___y_2076_ = _res.v1;
}
if (v___y_2076_ == 0)
{
lean_object* v___x_2077_; lean_object* v___x_2078_; uint8_t v_tag_2079_; 
v___x_2077_ = ((lean_object*)(l_Lean_Compiler_LCNF_PP_ppCode___closed__3));
v___x_2078_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2077_);
lean_ctor_set(v___x_2078_, 1, v___y_2075_);
v_tag_2079_ = 0;
struct lean_results_1 _res = {v___x_2078_, v_tag_2079_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2075_, v___y_2076_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppFunDecl___lam__0___boxed(lean_object* v_pu_2080_, lean_object* v_decl_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
uint8_t v_pu_boxed_2088_; lean_object* v_res_2089_; 
v_pu_boxed_2088_ = lean_unbox(v_pu_2080_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppFunDecl___lam__0(v_pu_boxed_2088_, v_decl_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_);
v_res_2089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2089_, 0, _res.v0);
}
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec(v___y_2084_);
lean_dec_ref(v___y_2083_);
lean_dec_ref(v___y_2082_);
return v_res_2089_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppFunDecl(uint8_t v_pu_2090_, lean_object* v_decl_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_){
_start:
{
lean_object* v___x_2097_; lean_object* v___f_2098_; 
v___x_2097_ = lean_box(v_pu_2090_);
v___f_2098_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ppFunDecl___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2098_, 0, v___x_2097_);
lean_closure_set(v___f_2098_, 1, v_decl_2091_);
return l_Lean_Compiler_LCNF_PP_run___redArg(v___f_2098_, v_a_2092_, v_a_2093_, v_a_2094_, v_a_2095_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppFunDecl___boxed(lean_object* v_pu_2101_, lean_object* v_decl_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_){
_start:
{
uint8_t v_pu_boxed_2108_; lean_object* v_res_2109_; 
v_pu_boxed_2108_ = lean_unbox(v_pu_2101_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppFunDecl(v_pu_boxed_2108_, v_decl_2102_, v_a_2103_, v_a_2104_, v_a_2105_, v_a_2106_);
v_res_2109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2109_, 0, _res.v0);
}
lean_dec(v_a_2106_);
lean_dec_ref(v_a_2105_);
lean_dec(v_a_2104_);
lean_dec_ref(v_a_2103_);
return v_res_2109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___lam__0(lean_object* v_a_2110_, lean_object* v_val_2111_, lean_object* v_a_x3f_2112_){
_start:
{
lean_object* v___x_2114_; lean_object* v___x_2115_; uint8_t v_tag_2116_; 
v___x_2114_ = lean_box(0);
v___x_2115_ = lean_st_ref_swap(v_a_2110_, v_val_2111_);
lean_dec(v___x_2115_);
v_tag_2116_ = 0;
struct lean_results_1 _res = {v___x_2114_, v_tag_2116_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___lam__0___boxed(lean_object* v_a_2117_, lean_object* v_val_2118_, lean_object* v_a_x3f_2119_, lean_object* v___y_2120_){
_start:
{
lean_object* v_res_2121_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___lam__0(v_a_2117_, v_val_2118_, v_a_x3f_2119_);
v_res_2121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2121_, 0, _res.v0);
}
lean_dec(v_a_x3f_2119_);
lean_dec(v_a_2117_);
return v_res_2121_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__0(void){
_start:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; 
v___x_2122_ = lean_box(0);
v___x_2123_ = lean_unsigned_to_nat(16u);
v___x_2124_ = lean_mk_array(v___x_2123_, v___x_2122_);
return v___x_2124_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1(void){
_start:
{
lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
v___x_2125_ = lean_obj_once(&l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__0, &l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__0);
v___x_2126_ = lean_unsigned_to_nat(0u);
v___x_2127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2126_);
lean_ctor_set(v___x_2127_, 1, v___x_2125_);
return v___x_2127_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__2(void){
_start:
{
lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2128_ = lean_obj_once(&l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1, &l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1);
v___x_2129_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2128_);
lean_ctor_set(v___x_2129_, 1, v___x_2128_);
lean_ctor_set(v___x_2129_, 2, v___x_2128_);
lean_ctor_set(v___x_2129_, 3, v___x_2128_);
lean_ctor_set(v___x_2129_, 4, v___x_2128_);
lean_ctor_set(v___x_2129_, 5, v___x_2128_);
return v___x_2129_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__3(void){
_start:
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; 
v___x_2130_ = lean_unsigned_to_nat(1u);
v___x_2131_ = lean_obj_once(&l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__2, &l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__2);
v___x_2132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2132_, 0, v___x_2131_);
lean_ctor_set(v___x_2132_, 1, v___x_2130_);
return v___x_2132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg(uint8_t v_phase_2133_, lean_object* v_x_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_){
_start:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___y_2140_; uint8_t v___y_2141_; 
v___x_2138_ = lean_st_ref_get(v_a_2136_);
v___x_2139_ = lean_obj_once(&l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__3, &l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CompilerM_run___redArg(v_x_2134_, v___x_2139_, v_phase_2133_, v_a_2135_, v_a_2136_);
v___y_2140_ = _res.v0;
v___y_2141_ = _res.v1;
}
if (v___y_2141_ == 0)
{
lean_object* v___x_2142_; lean_object* v___y_2143_; uint8_t v___y_2144_; uint8_t v_tag_2145_; 
lean_inc(v___y_2140_);
v___x_2142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2142_, 0, v___y_2140_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___lam__0(v_a_2136_, v___x_2138_, v___x_2142_);
v___y_2143_ = _res.v0;
v___y_2144_ = _res.v1;
}
lean_dec_ref_known(v___x_2142_, 1);
lean_dec(v___y_2143_);
v_tag_2145_ = 0;
struct lean_results_1 _res = {v___y_2140_, v_tag_2145_};
return _res;
}
else
{
lean_object* v___x_2146_; lean_object* v___y_2147_; uint8_t v___y_2148_; uint8_t v_tag_2149_; 
v___x_2146_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___lam__0(v_a_2136_, v___x_2138_, v___x_2146_);
v___y_2147_ = _res.v0;
v___y_2148_ = _res.v1;
}
lean_dec(v___y_2147_);
v_tag_2149_ = 1;
struct lean_results_1 _res = {v___y_2140_, v_tag_2149_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___boxed(lean_object* v_phase_2150_, lean_object* v_x_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_){
_start:
{
uint8_t v_phase_boxed_2155_; lean_object* v_res_2156_; 
v_phase_boxed_2155_ = lean_unbox(v_phase_2150_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg(v_phase_boxed_2155_, v_x_2151_, v_a_2152_, v_a_2153_);
v_res_2156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2156_, 0, _res.v0);
}
lean_dec(v_a_2153_);
lean_dec_ref(v_a_2152_);
return v_res_2156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState(lean_object* v_00_u03b1_2157_, uint8_t v_phase_2158_, lean_object* v_x_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_){
_start:
{
return l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg(v_phase_2158_, v_x_2159_, v_a_2160_, v_a_2161_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___boxed(lean_object* v_00_u03b1_2165_, lean_object* v_phase_2166_, lean_object* v_x_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_){
_start:
{
uint8_t v_phase_boxed_2171_; lean_object* v_res_2172_; 
v_phase_boxed_2171_ = lean_unbox(v_phase_2166_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState(v_00_u03b1_2165_, v_phase_boxed_2171_, v_x_2167_, v_a_2168_, v_a_2169_);
v_res_2172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2172_, 0, _res.v0);
}
lean_dec(v_a_2169_);
lean_dec_ref(v_a_2168_);
return v_res_2172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppDecl_x27___lam__0(uint8_t v_pu_2173_, lean_object* v_decl_2174_, lean_object* v___x_2175_, uint8_t v___x_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_){
_start:
{
lean_object* v___y_2182_; uint8_t v___y_2183_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_internalize(v_pu_2173_, v_decl_2174_, v___x_2175_, v___x_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_);
v___y_2182_ = _res.v0;
v___y_2183_ = _res.v1;
}
if (v___y_2183_ == 0)
{
return l_Lean_Compiler_LCNF_ppDecl(v_pu_2173_, v___y_2182_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_);
}
else
{
uint8_t v_tag_2186_; 
v_tag_2186_ = 1;
struct lean_results_1 _res = {v___y_2182_, v_tag_2186_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppDecl_x27___lam__0___boxed(lean_object* v_pu_2187_, lean_object* v_decl_2188_, lean_object* v___x_2189_, lean_object* v___x_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_){
_start:
{
uint8_t v_pu_boxed_2196_; uint8_t v___x_87__boxed_2197_; lean_object* v_res_2198_; 
v_pu_boxed_2196_ = lean_unbox(v_pu_2187_);
v___x_87__boxed_2197_ = lean_unbox(v___x_2190_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppDecl_x27___lam__0(v_pu_boxed_2196_, v_decl_2188_, v___x_2189_, v___x_87__boxed_2197_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_);
v_res_2198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2198_, 0, _res.v0);
}
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
lean_dec(v___y_2192_);
lean_dec_ref(v___y_2191_);
return v_res_2198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppDecl_x27(uint8_t v_pu_2199_, lean_object* v_decl_2200_, uint8_t v_phase_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_){
_start:
{
lean_object* v___x_2205_; uint8_t v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___f_2209_; 
v___x_2205_ = lean_obj_once(&l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1, &l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1);
v___x_2206_ = 0;
v___x_2207_ = lean_box(v_pu_2199_);
v___x_2208_ = lean_box(v___x_2206_);
v___f_2209_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ppDecl_x27___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2209_, 0, v___x_2207_);
lean_closure_set(v___f_2209_, 1, v_decl_2200_);
lean_closure_set(v___f_2209_, 2, v___x_2205_);
lean_closure_set(v___f_2209_, 3, v___x_2208_);
return l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg(v_phase_2201_, v___f_2209_, v_a_2202_, v_a_2203_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppDecl_x27___boxed(lean_object* v_pu_2212_, lean_object* v_decl_2213_, lean_object* v_phase_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_){
_start:
{
uint8_t v_pu_boxed_2218_; uint8_t v_phase_boxed_2219_; lean_object* v_res_2220_; 
v_pu_boxed_2218_ = lean_unbox(v_pu_2212_);
v_phase_boxed_2219_ = lean_unbox(v_phase_2214_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppDecl_x27(v_pu_boxed_2218_, v_decl_2213_, v_phase_boxed_2219_, v_a_2215_, v_a_2216_);
v_res_2220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2220_, 0, _res.v0);
}
lean_dec(v_a_2216_);
lean_dec_ref(v_a_2215_);
return v_res_2220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppCode_x27___lam__0(uint8_t v_pu_2221_, lean_object* v_code_2222_, lean_object* v___x_2223_, uint8_t v___x_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_){
_start:
{
lean_object* v___y_2230_; uint8_t v___y_2231_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_internalize(v_pu_2221_, v_code_2222_, v___x_2223_, v___x_2224_, v___y_2225_, v___y_2226_, v___y_2227_, v___y_2228_);
v___y_2230_ = _res.v0;
v___y_2231_ = _res.v1;
}
if (v___y_2231_ == 0)
{
return l_Lean_Compiler_LCNF_ppCode(v_pu_2221_, v___y_2230_, v___y_2225_, v___y_2226_, v___y_2227_, v___y_2228_);
}
else
{
uint8_t v_tag_2234_; 
v_tag_2234_ = 1;
struct lean_results_1 _res = {v___y_2230_, v_tag_2234_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppCode_x27___lam__0___boxed(lean_object* v_pu_2235_, lean_object* v_code_2236_, lean_object* v___x_2237_, lean_object* v___x_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
uint8_t v_pu_boxed_2244_; uint8_t v___x_87__boxed_2245_; lean_object* v_res_2246_; 
v_pu_boxed_2244_ = lean_unbox(v_pu_2235_);
v___x_87__boxed_2245_ = lean_unbox(v___x_2238_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppCode_x27___lam__0(v_pu_boxed_2244_, v_code_2236_, v___x_2237_, v___x_87__boxed_2245_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_);
v_res_2246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2246_, 0, _res.v0);
}
lean_dec(v___y_2242_);
lean_dec_ref(v___y_2241_);
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
return v_res_2246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ppCode_x27(uint8_t v_pu_2247_, lean_object* v_code_2248_, uint8_t v_phase_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_){
_start:
{
lean_object* v___x_2253_; uint8_t v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___f_2257_; 
v___x_2253_ = lean_obj_once(&l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1, &l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg___closed__1);
v___x_2254_ = 0;
v___x_2255_ = lean_box(v_pu_2247_);
v___x_2256_ = lean_box(v___x_2254_);
v___f_2257_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ppCode_x27___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2257_, 0, v___x_2255_);
lean_closure_set(v___f_2257_, 1, v_code_2248_);
lean_closure_set(v___f_2257_, 2, v___x_2253_);
lean_closure_set(v___f_2257_, 3, v___x_2256_);
return l_Lean_Compiler_LCNF_runCompilerWithoutModifyingState___redArg(v_phase_2249_, v___f_2257_, v_a_2250_, v_a_2251_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ppCode_x27___boxed(lean_object* v_pu_2260_, lean_object* v_code_2261_, lean_object* v_phase_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_){
_start:
{
uint8_t v_pu_boxed_2266_; uint8_t v_phase_boxed_2267_; lean_object* v_res_2268_; 
v_pu_boxed_2266_ = lean_unbox(v_pu_2260_);
v_phase_boxed_2267_ = lean_unbox(v_phase_2262_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ppCode_x27(v_pu_boxed_2266_, v_code_2261_, v_phase_boxed_2267_, v_a_2263_, v_a_2264_);
v_res_2268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2268_, 0, _res.v0);
}
lean_dec(v_a_2264_);
lean_dec_ref(v_a_2263_);
return v_res_2268_;
}
}
lean_object* runtime_initialize_Lean_PrettyPrinter_Delaborator_Options(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_PrettyPrinter(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_PrettyPrinter_Delaborator_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_PrettyPrinter(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_PrettyPrinter_Delaborator_Options(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_PrettyPrinter(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_PrettyPrinter_Delaborator_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PrettyPrinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_PrettyPrinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_PrettyPrinter(builtin);
}
#ifdef __cplusplus
}
#endif
